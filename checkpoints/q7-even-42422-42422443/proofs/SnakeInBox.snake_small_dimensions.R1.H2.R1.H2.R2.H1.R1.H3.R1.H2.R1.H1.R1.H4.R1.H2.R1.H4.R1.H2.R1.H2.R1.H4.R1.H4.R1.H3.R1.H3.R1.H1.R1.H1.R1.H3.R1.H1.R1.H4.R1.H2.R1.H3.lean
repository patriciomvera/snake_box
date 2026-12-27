import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 140752253861950) (lf 90117)) (node (lf 55528357404707) (lf 9297933719155262193694) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 1035940071327088716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 990910674673270796) (lf 1859755) (lf 1859755))) (node (node (lf 2885787659) (lf 1105948) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1022405085873045518) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 927837186790375470) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 7231844337501482516506) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 94564040146972) (lf 1269787) (lf 1269787)) (node (lf 138551150149804) (lf 138552156323916) (lf 138551150149804) (lf 138551150149804)) (node (lf 17248690337) (lf 140752723837016) (lf 17248690337) (lf 17248690337)) (node (lf 3178785) (lf 140752253616160) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 7822230222052832739358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1135020364117262414) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 6789095451536813932558) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 139646432673799) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252492816) (lf 1022408384810631188) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1728691) (lf 990899680093700116) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 1026922978548154426) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 1022425978204897318) (lf 16577650839) (lf 16577650839)) (node (lf 17249067255) (lf 972880883940524058) (lf 17249067255) (lf 17249067255))) (node (node (lf 18143888187405) (lf 15301640220) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 139652339056726) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 7010429357724455305228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 990896382766727206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 3825541157) (lf 7527109338470707314718) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1144031961552732246) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 1153012773601722382) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590043142) (lf 11543814188) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 9298086849239174463532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1022408384944848918) (lf 6107586579) (lf 6107586579)) (node (lf 16443547861) (lf 1153006177068728342) (lf 16443547861) (lf 16443547861))) (node (node (lf 10256524826167014998022) (lf 1026937269984591879) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416614552) (lf 7896125296833490157620) (lf 12416614552) (lf 12416614552)) (node (lf 16980353237) (lf 140754334122032) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1153012774809681952) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 1144026463994478620) (lf 34636696838159) (lf 34636696838159)) (node (lf 13356277955) (lf 7822347331036307374138) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 6125039685380314759180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 1153035865627951152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 8486430102297896402974) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 1022408384273760268) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638077617) (lf 1153040261392826382) (lf 15638077617) (lf 15638077617))) (node (node (lf 5435957261) (lf 954858787440328750) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 9371756733043346669614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 1022431474957811738) (lf 121510330785989) (lf 121510330785989)) (node (lf 7047159865) (lf 1153022669743390742) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410069) (lf 10603446300) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276715) (lf 1026919677798596660) (lf 105015911276715) (lf 105015911276715)) (node (lf 2105565) (lf 140752723623998) (lf 2105565) (lf 2105565)) (node (lf 3326223) (lf 990896382364074016) (lf 3326223) (lf 3326223))) (node (node (lf 12819095695) (lf 1144031961552699420) (lf 12819095695) (lf 12819095695)) (node (lf 125908377182403) (lf 9372080998813587701818) (lf 125908377182403) (lf 125908377182403)) (node (lf 909411) (lf 846777894411108364) (lf 909411) (lf 909411)) (node (lf 3178833) (lf 1153030368606601272) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 990906280519008326) (lf 548871)) (node (lf 55528894341157) (lf 6862972508620426952734) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 9298194953222417596492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 990873291411587086) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 116553869918213) (lf 10403029131) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 9297942734051098345516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300559) (lf 1022418280012775438) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056437) (lf 846773496901402644) (lf 2056437) (lf 2056437))) (node (node (lf 3422773267) (lf 14362386518) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 7896161322331974303790) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 140752723378208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664395965) (lf 1153009475872096282) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 50031738740763) (lf 918833285130780700) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 13825163342) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 140753059471464) (lf 1876195) (lf 1876195)) (node (lf 3326241) (lf 846777896021721124) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 9297969747952281223198) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 9371981930616901648462) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 7674539167076483022862) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098436) (lf 10604306462) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712335) (lf 1022421578950361108) (lf 1712335) (lf 1712335)) (node (lf 958565) (lf 1153035863748902932) (lf 958565) (lf 958565))) (node (node (lf 83417800140907063963435012) (lf 963882479369502796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 12080332852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401685) (lf 1044959919260631078) (lf 5973401685) (lf 5973401685)) (node (lf 17114783935) (lf 990896381961420826) (lf 17114783935) (lf 17114783935))) (node (node (lf 1279038238836817932) (lf 954865381221548060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196232862) (lf 126459138850916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8707908163813707907236) (lf 8559955859918876213260) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 990893084902883376) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 8412553054010376405022) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1035953265466703962) (lf 13893197963) (lf 13893197963)) (node (lf 17248936169) (lf 7010591488410552565774) (lf 17248936169) (lf 17248936169))) (node (node (lf 6420178585566483398790) (lf 954857687928700972) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 9371900847131911159852) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 124809334931478) (lf 14430134467) (lf 14430134467)) (node (lf 1040503) (lf 7231844335302459260950) (lf 1040503) (lf 1040503))) (node (node (lf 87421443301523) (lf 117653784674309) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 7822347327737772490804) (lf 1531963) (lf 1531963)) (node (lf 1761487) (lf 124809335210040) (lf 1761487) (lf 1761487)) (node (lf 3211529) (lf 846777895753285664) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282395) (lf 1135020364117164060) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 9371873833230728282170) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 7305631306099873546252) (lf 7047274597) (lf 7047274597)) (node (lf 3293509) (lf 1153049059767681072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 3959775243) (lf 954849988461625374) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 138001326899212) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469257216176) (lf 7969669061156398088212) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9731956877) (lf 1144009971790233646) (lf 9731956877) (lf 9731956877)) (node (lf 3288719377) (lf 117659421818926) (lf 3288719377) (lf 3288719377)) (node (lf 119311307415701) (lf 1044959918455324698) (lf 119311307415701) (lf 119311307415701)) (node (lf 1024123) (lf 7674701301061115166742) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 954849988058529820) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 112162668904506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777825) (lf 1022431477910601798) (lf 1777825) (lf 1777825)) (node (lf 3162391) (lf 990899680899006496) (lf 3162391) (lf 3162391))) (node (node (lf 18144022470673) (lf 1144039658134208540) (lf 18144022470673) (lf 18144022470673)) (node (lf 7822338331541218279556) (lf 9371873843126332932172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811083) (lf 936852085981970444) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 1044956072177893432) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 1153040265822011472) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8412499010814847860766) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 954876376740692046) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 6789077437138304417806) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 117656804573212) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 7600869300864496861228) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 124809334865934) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 990893083023835156) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530148) (lf 8412679163596036030510) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384919) (lf 1022421580024102948) (lf 14564384919) (lf 14564384919)) (node (lf 9445872513900345000124) (lf 1153018271965249562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 837756402512576650) (lf 1026919677798285340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 117661971955796) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 120958896865316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 113260301500446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 9371909876321398472788) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 846764700405596174) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 963857190602063902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 9297996777246626889772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712333) (lf 120956211978260) (lf 1712333) (lf 1712333)) (node (lf 8389566549) (lf 1153049057888632852) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108257235091) (lf 1144026464464650316) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 7527109350565335220276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 124807187660848) (lf 14564384921) (lf 14564384921)) (node (lf 17249067261) (lf 990906277566218266) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454287) (lf 1144016568389681180) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825606689) (lf 139654889193596) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 1153003977374351372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 120958896963632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598021) (lf 3187075) (lf 598021) (lf 598021)) (node (lf 15637749927) (lf 7822338308443889827870) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1144052852273938522) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 120958896685070) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574514024582) (lf 1035922481221517356) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 1144008871808548908) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369429) (lf 1022407285701640218) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 1153009475603660822) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 138546787336199) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104749883086422042) (lf 8486430114392524308532) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1695903) (lf 124807321976894) (lf 1695903) (lf 1695903)) (node (lf 3326217) (lf 1153022670414479392) (lf 3326217) (lf 3326217))) (node (node (lf 10805829775) (lf 1026937269984591900) (lf 10805829775) (lf 10805829775)) (node (lf 55530505150531) (lf 963872580879171642) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638257893) (lf 1153009474932572172) (lf 15638257893) (lf 15638257893)) (node (lf 3227975) (lf 120958897029176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 1646737) (lf 1646737)) (node (lf 11611234443) (lf 963857187716382750) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1022435872064864268) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 7010456383720266088468) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 927840484519739399) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 139649654702126) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206549) (lf 1022413883174158368) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072827) (lf 990906277297782806) (lf 2072827) (lf 2072827))) (node (node (lf 14563877015) (lf 1035914782559158300) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 125356808634426) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 140752723689542) (lf 14832836817) (lf 14832836817)) (node (lf 3293463) (lf 990900780410650656) (lf 3293463) (lf 3293463))) (node (node (lf 10625473221738958618640) (lf 94568603549726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167501956) (lf 8486457149184428113996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958125) (lf 990896381021896716) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 120959433932868) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 9298122896727891165262) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 7674521152677973508110) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 126452897726492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 1022399588717477908) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 140750106034196) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 927843783054671877) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 1144009971320176686) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 1044959919126413348) (lf 14430134423) (lf 14430134423)) (node (lf 14093884496544902529086) (lf 1153022670011826202) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102264984453258) (lf 13825064988) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866543) (lf 139652204838996) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 6051198665889813790732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 990888686185218086) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 125354929586206) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 9371981933915436531796) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 990879888481452046) (lf 2089199) (lf 2089199))) (node (node (lf 43433863667727) (lf 1134993975837704199) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 9371864818334892130348) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 140752723279892) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 7010456384819777716246) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 1144027563976278094) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466985) (lf 8412553066105004310580) (lf 466985) (lf 466985)) (node (lf 1558312547386998810) (lf 124809335144496) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195139) (lf 140752253567002) (lf 3195139) (lf 3195139))) (node (node (lf 34636831121423) (lf 112156226453532) (lf 34636831121423) (lf 34636831121423)) (node (lf 175926021586976) (lf 918836584605384762) (lf 175926021586976) (lf 175926021586976)) (node (lf 135805324288167) (lf 7010456379322219577356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 990899681972748336) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 9371864810638310735902) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 1022399588180606988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17248919729) (lf 1153029266276384782) (lf 17248919729) (lf 17248919729))) (node (node (lf 3288473615) (lf 11678031918) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 7527082325669036064814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 124807187480602) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 846777895082197014) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 1144040757645852677) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 8412670159695316156468) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114456223) (lf 16846127292) (lf 17114456223) (lf 17114456223)) (node (lf 3293453) (lf 972880884343177248) (lf 3293453) (lf 3293453))) (node (node (lf 10671579279) (lf 117653784674332) (lf 10671579279) (lf 10671579279)) (node (lf 55531042054213) (lf 1135009369000984634) (lf 55531042054213) (lf 55531042054213)) (node (lf 1049465172316979368) (lf 990883186882166796) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440973) (lf 7969876246530466807864) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7379454317793767374980) (lf 98965106622492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1134993975838195742) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 140752723214348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 918829987535618094) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 138001327063072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756268) (lf 140752253534230) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416458905) (lf 11543085084) (lf 12416458905) (lf 12416458905)) (node (lf 103916332548268) (lf 116561923440716) (lf 103916332548268) (lf 103916332548268)) (node (lf 17248788641) (lf 140752723771472) (lf 17248788641) (lf 17248788641)) (node (lf 3490077) (lf 1153035864554209312) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 7822194193255813709854) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 990900779068473356) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 120960776110168) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 990906280384790596) (lf 155653)) (node (lf 55528894275619) (lf 9371720695450234617886) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1135019264605634636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 1153040261258608652) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 112155286536197) (lf 1812062219) (lf 1812062219)) (node (lf 11068262641749675245580) (lf 95669054717996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12322920481182758551566) (lf 1022407284896333838) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 990879888884105236) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8412643134799017001006) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 124809335013408) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598835820) (lf 7674566195271317061658) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 32437673631771) (lf 1144008871808172060) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 1153042465383121056) (lf 127558584336488) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3211553) (lf 1153049058693939232) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855876) (lf 7896017198347805163550) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 1144027563506221134) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 846761401870663694) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 10603446277) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 11543461932) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010118275088) (lf 1022413882368851988) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9224480056518695862450) (lf 990900779605344276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1135009369605242938) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 113261777895476) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1022431475763118118) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953151) (lf 120958896783386) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10477894764999764770828) (lf 16912449564) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 139650796044446) (lf 15301640282) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307497435301) (lf 7231790286609372577804) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522863) (lf 1153025969352065062) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 7822257243650597011486) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 990888684574605326) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 837764097616855084) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155307) (lf 9371873825534146887724) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430150867) (lf 1022425977131155478) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 6789122477532624715798) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517438318590189256710) (lf 1144030862041055237) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 918833286070501428) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 124807187726392) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 846773497706709024) (lf 3547567) (lf 3547567))) (node (node (lf 10551816850933027127310) (lf 954876376337989660) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13624713411) (lf 7896134307331279798330) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 6789122472035066576908) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 990910677089189936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 9298086841542593069086) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1022413881831981068) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248690353) (lf 140752253468686) (lf 17248690353) (lf 17248690353))) (node (node (lf 3288604689) (lf 963865986695086126) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 1022435873004388378) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693418338862825560) (lf 855787293360242710) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5972893717) (lf 837756396002066460) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 1144013269855060020) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810593) (lf 124809335308356) (lf 1810593) (lf 1810593)) (node (lf 3195157) (lf 1153025968949411872) (lf 3195157) (lf 3195157))) (node (node (lf 7010483411371519295630) (lf 125351037190172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 7822347340931912024140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1007727) (lf 7969822179145682452492) (lf 1007727) (lf 1007727)) (node (lf 3211601) (lf 990906279579484216) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 990910678565584966) (lf 155659)) (node (lf 88253503491431971867082756) (lf 7822203200455068467230) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 9371981929517390020684) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1153002877996924942) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 116557158711324) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 9371729710346070769708) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 1022425976594284558) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 990888684977258516) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1089626) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 954858784554647598) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1022408385884373028) (lf 14564384979) (lf 14564384979)) (node (lf 139104127525053) (lf 990882088310046746) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 50031738707979) (lf 927840484519739420) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228243487) (lf 125358150811726) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 5534662810227242549260) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 7231952429390097743908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 9371756724247253647390) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 990876589946519566) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 927828389891653637) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 7822257251347178405932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 1022425976996937748) (lf 14027448465) (lf 14027448465)) (node (lf 958549) (lf 990910675210141716) (lf 958549) (lf 958549))) (node (node (lf 83418980732527781374738436) (lf 112156226453509) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 125356405981236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 140752723427366) (lf 5973385289) (lf 5973385289)) (node (lf 17114718399) (lf 1153025968546758682) (lf 17114718399) (lf 17114718399))) (node (node (lf 1279039888305586188) (lf 963872580610506780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228325425) (lf 138553766936676) (lf 4228325425) (lf 4228325425)) (node (lf 9003056068993060733092) (lf 1153002877862707212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 1153022671488221232) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 9297996769550045495326) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1135032458745249882) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040927409) (lf 990893082621181966) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600770206283894702214) (lf 963864887183458348) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 963864884297777196) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1044959918186889238) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 7674566193072293806102) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 117656670388310) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751532957909034) (lf 7896134304032744914996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2089175) (lf 138003474743352) (lf 2089175) (lf 2089175)) (node (lf 3227913) (lf 7010591498306157215776) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 1144027563506122780) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7896161328929044070458) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 7674566187574735667212) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 855787295641944120) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 11745468587) (lf 8412670147600688250910) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1022421578413490188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362329948336) (lf 990874391325884436) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10805715087) (lf 12080685108) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 11677679662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704738771093) (lf 140752723329050) (lf 134704738771093) (lf 134704738771093)) (node (lf 1040507) (lf 990896381692985366) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 963857187447488540) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105553) (lf 1022435875957178438) (lf 2105553) (lf 2105553)) (node (lf 3211543) (lf 1153029267484344352) (lf 3211543) (lf 3211543))) (node (node (lf 2214846493) (lf 1144052852273938460) (lf 2214846493) (lf 2214846493)) (node (lf 8412634141899923931268) (lf 7896161338824648720460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 972880883000999948) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 140752253812792) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1044956073788506192) (lf 1138821)) (node (lf 125905692565667) (lf 8486285987109820284958) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 9298113889528636407886) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 846759202847375374) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 8926216220) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 7822230229749414133804) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197967) (lf 1044959917650018318) (lf 13893197967) (lf 13893197967)) (node (lf 2023635) (lf 1153022669609173012) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741530132) (lf 1026916379263713326) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415303) (lf 1022425978070679588) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 7010591495007622332442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86871821664394) (lf 1144013269854748700) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705567) (lf 14227816532) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930430971941) (lf 990869992742436876) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 990899681167441956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 116558836432926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1135023662652145748) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 7010483402019495477262) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891648401540) (lf 86867458637829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 7600977387255553949740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 124809334915092) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 5903651740395191353366) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 954876379626373198) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7600896326860307644468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 977398781112287384) (lf 1022421580829409328) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2105599) (lf 1153035864151556122) (lf 2105599) (lf 2105599))) (node (node (lf 34636831121435) (lf 927853678659469340) (lf 34636831121435) (lf 34636831121435)) (node (lf 1441185969377509408) (lf 7600977394952135344186) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 5903651734897633214476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 140750106263600) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 7896125284738862252062) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 9372081023002843512934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248919785) (lf 140750105985038) (lf 17248919785) (lf 17248919785))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 9371981911925203976236) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1022408385213284378) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 990882088041611286) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 139646903238746) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124557991190806554) (lf 9371873829932193398836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089119) (lf 124808529936464) (lf 2089119) (lf 2089119)) (node (lf 3195149) (lf 855787294031331360) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 1035944469373550620) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 9298122885732774887482) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257833) (lf 846766899294666764) (lf 15638257833) (lf 15638257833)) (node (lf 3260743) (lf 140750106329144) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 94560953008135) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 9298122870339612098590) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 124809334849548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 7969687075554907602964) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 954862085975212084) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 7822257252446690033710) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 792721503602212896) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 1153035863883120662) (lf 2089211) (lf 2089211))) (node (node (lf 10805780629) (lf 1134993975837704220) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 126456320278586) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248788697) (lf 1022435876628267088) (lf 17248788697) (lf 17248788697)) (node (lf 3326231) (lf 1153030366995988512) (lf 3326231) (lf 3326231))) (node (node (lf 10805829777) (lf 6862963501421172195358) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 1153025967607234572) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 140750643232836) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 6862999530218191224862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 9371909873022863589454) (lf 5973352521) (lf 5973352521)) (node (lf 1941709) (lf 990874390923231246) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 138547391594524) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1022401787740766228) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 990896381558767636) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 927843783054671879) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 8486529190285791756334) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141374) (lf 855787293628678170) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18143888236565) (lf 14227767324) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 14362034262) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 6493920523659648335884) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 1153018272770555942) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 126454441230366) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 9372081013107238862932) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 1153009475066789902) (lf 1958095) (lf 1958095))) (node (node (lf 81604190059559036492267526) (lf 1144001175226662917) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 7822347323339725979692) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 1022401787874983958) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 7231817313704694988822) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087049461892) (lf 963886877416013908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466969) (lf 9371783757939645825076) (lf 466969) (lf 466969)) (node (lf 12765696388194831515674) (lf 138003474677808) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326211) (lf 1153049058291286042) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 1026932871938015260) (lf 17044242358287) (lf 17044242358287)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 1153029268558086192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 7822347315643144585246) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 1022401787203895308) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906513073) (lf 1153030365788028942) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 7600869301964008489006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 138001327013914) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139654554501334) (lf 7010591492808599076886) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3825410071) (lf 1144040757645852679) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648939) (lf 9371900851529957670964) (lf 103916399648939) (lf 103916399648939)) (node (lf 139652339712158) (lf 127558584074344) (lf 139652339712158) (lf 139652339712158)) (node (lf 3162383) (lf 120958896832544) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1026938369496236060) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1144016568389943354) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 1153012773467504652) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 990899682509619256) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 229381) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1144001175227154462) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1022398488803180558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 9371864819434403758126) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1130507970812559392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756268) (lf 6789122479731647971354) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 918828887084204060) (lf 14563942553) (lf 14563942553)) (node (lf 1135011022429913260) (lf 117661435084876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248755921) (lf 120960775381080) (lf 17248755921) (lf 17248755921)) (node (lf 3522845) (lf 990910676015448096) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 7895981169550786134046) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 1153030365653811212) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 140751985410136) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 990910678431367236) (lf 548869)) (node (lf 55528357437477) (lf 6641611579735509680158) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 1144026463994593356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 140752253452300) (lf 1663147) (lf 1663147))) (node (node (lf 5033287691) (lf 112159112134684) (lf 5033287691) (lf 5033287691)) (node (lf 11068532859376786292772) (lf 7895990184446622285868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12322920480632667160590) (lf 1022408384407977998) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111830139851395718072385586) (lf 1153009475469443092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422724115) (lf 13691297868) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 9298086850338686091310) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 138003474546720) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304224653501) (lf 7969714100451206758426) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50029859676187) (lf 11677319196) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 116562057658446) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 17181728988) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 990888686051000356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 810734800385507358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 9371972923417646891086) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 7010456380421731205134) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 10604290078) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 125355869110316) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 1022418280415428628) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1153030366190682132) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1144016568860000314) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358887615) (lf 140750106083354) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279039888305635348) (lf 17046683676) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019321196232862) (lf 16912449626) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074085041039229124) (lf 7969660049559096819724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 846777896827027504) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 7896044219945569435678) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 9371972927815693402198) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 1153018271159943182) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 918828890909671468) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 7896161321232462676012) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916739) (lf 1022431474689376278) (lf 14295916739) (lf 14295916739)) (node (lf 16443416757) (lf 846764700942467094) (lf 16443416757) (lf 16443416757))) (node (node (lf 10256777027746147745798) (lf 1144030862511161428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416516248) (lf 8412634130898297126964) (lf 12416516248) (lf 12416516248)) (node (lf 139103053717709) (lf 1022421581366280248) (lf 139103053717709) (lf 139103053717709)) (node (lf 3383707) (lf 990888685782564896) (lf 3383707) (lf 3383707))) (node (node (lf 88521357615255) (lf 963883575726948380) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161584323) (lf 927843783860142138) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 846764700271378444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 1153040263674527792) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 9371873817837565493278) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1022418279878557708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153052362330144976) (lf 1153049057485979662) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5436088337) (lf 95666437832750) (lf 5436088337) (lf 5436088337)) (node (lf 3288719405) (lf 113261375242286) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237829) (lf 124809334964250) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693418338862825528) (lf 120958896750614) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825475609) (lf 918821190502694940) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 9371972909123995729972) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777873) (lf 1044959921273897028) (lf 1777873) (lf 1777873)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 138546787336220) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 7896134317226884448332) (lf 125907840344261) (lf 125907840344261)) (node (lf 909387) (lf 990893082486964236) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 990910677626060856) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 140752253927494) (lf 548875)) (node (lf 88255274414891845003001860) (lf 7895990176750040891422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 9372081008709192351820) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 5682272792713718054926) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 116553869918215) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 1022431474152505358) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 1153018271562596372) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 15301910628) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 9371900848231422787630) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384967) (lf 1022418281489170468) (lf 14564384967) (lf 14564384967)) (node (lf 9445872513900345131228) (lf 990883187821690906) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008776339) (lf 954862082686615580) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 138552290541646) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 5682236762817187397644) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 990893084097576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 102265185058846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 963886874530332756) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 1153006176531857422) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 954849988058529797) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 7896044227642150830124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 1022431474555158548) (lf 14027432137) (lf 14027432137)) (node (lf 958517) (lf 1153040261795479572) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 112156226453511) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 828759095103651888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445881521099734106302) (lf 990899680496353306) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 102260621656092) (lf 1302559) (lf 1302559)) (node (lf 4228325409) (lf 139653278580836) (lf 4228325409) (lf 4228325409)) (node (lf 9003074083391570215076) (lf 7010438364923710062604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 855787295105073200) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 9371783745845017919518) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144039658134208602) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 1153022669206519822) (lf 17248936145) (lf 17248936145))) (node (node (lf 7600842263877932630150) (lf 94566926204972) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 9371909854331165917228) (lf 131404458762415) (lf 131404458762415)) (node (lf 963886882651390098) (lf 140752723296278) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974935) (lf 7969714098252183502870) (lf 974935) (lf 974935))) (node (node (lf 711652314142883974) (lf 1026938369496236039) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909018) (lf 927840485325258804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1761439) (lf 1044959920468590648) (lf 1761439) (lf 1761439)) (node (lf 3260681) (lf 7969822190140798730272) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282391) (lf 963886874261880860) (lf 105014166282391) (lf 105014166282391)) (node (lf 8338874188302428700867) (lf 954865381624414266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 7969714092754625363980) (lf 7047258185) (lf 7047258185)) (node (lf 3162439) (lf 882808893406216248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 11611234467) (lf 9298113863140357341214) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 1022425976460066828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362061512880) (lf 6789095454835348815892) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 11879456911) (lf 837768495663366196) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 125356003328046) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 1022407286104293408) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007707) (lf 1153025968278323222) (lf 1007707) (lf 1007707))) (node (node (lf 10805780631) (lf 86867458637852) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 116560715481146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1712289) (lf 124809335324742) (lf 1712289) (lf 1712289)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927))) (node (node (lf 2214846481) (lf 6420241643651337650206) (lf 2214846481) (lf 2214846481)) (node (lf 8412670170696942895236) (lf 954875277229064268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 614443) (lf 120958896668684) (lf 614443) (lf 614443)) (node (lf 3391829) (lf 1153049060304551992) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 140752254009424) (lf 1204357)) (node (lf 125906229436579) (lf 9297942726354516951070) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 9371900865823608832078) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 7010438366023221690382) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 125353251864604) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 810742496966901804) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165199) (lf 140752723230734) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 855787293226024980) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 17046683655) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1035923578652672046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 1022431475628900388) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 7969822186842263846938) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102265185853586) (lf 12482723868) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216607263) (lf 125358553464916) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 1152999579327774732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 1044956070835716132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1144030862041104468) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7231844330904412749838) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1026907585385365534) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 1712329) (lf 138003474448404) (lf 1712329) (lf 1712329)) (node (lf 7852564565) (lf 6789095455934860443670) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136316053) (lf 963883578881130574) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 7896044232040197341236) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064394) (lf 1022431476434206768) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2105597) (lf 990910675612794906) (lf 2105597) (lf 2105597))) (node (node (lf 18144022421519) (lf 954875276826345500) (lf 18144022421519) (lf 18144022421519)) (node (lf 175926021652528) (lf 7822338323837052616762) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407277777095) (lf 6789095450437302304780) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 990896383437815856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 918821191442595870) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 1022395190134030348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906709681) (lf 990896381156114446) (lf 15906709681) (lf 15906709681))) (node (node (lf 1140973581) (lf 1144008872278605868) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 9372080991117006307372) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1022413882771505178) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783975) (lf 990888685111476246) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 1035953267547095140) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559987) (lf 7896161325630509187124) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114521807) (lf 124809066807384) (lf 17114521807) (lf 17114521807)) (node (lf 3244301) (lf 882808891795603488) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1135023662652096540) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 9371909862027747311674) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 7231862344203410636812) (lf 15638241481) (lf 15638241481)) (node (lf 3342663) (lf 990896383974686776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 95666437472284) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 138003474382860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 990876590349172756) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 98964972716084) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 9297996778346138517550) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1022418281220735008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 990910675344359446) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 1144001175226662940) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248788689) (lf 124809335406672) (lf 17248788689) (lf 17248788689)) (node (lf 3375389) (lf 7969930276531855818784) (lf 3375389) (lf 3375389))) (node (node (lf 88521290481808) (lf 7527046288075924013086) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 9371900864724097204300) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 990899679556829196) (lf 1941707) (lf 1941707)) (node (lf 3539285) (lf 120960239239248) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 7527082316872943042590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 1026933971449757774) (lf 7047094345) (lf 7047094345)) (node (lf 1941677) (lf 1153003977508569102) (lf 1941677) (lf 1941677))) (node (node (lf 42333143932939) (lf 139646432673797) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 1022405086275698708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 1153025968144105492) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 954865384510095418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 9371981913024715604014) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650887) (lf 1022413883576811558) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884832075838) (lf 882808891392950298) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18143888236557) (lf 14362001436) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551768223) (lf 125358687682646) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 6789068428839538032652) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 7010591501604692099110) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 138549069316126) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 1026938369496268886) (lf 6107521091) (lf 6107521091)) (node (lf 1958063) (lf 1153011674090078222) (lf 1958063) (lf 1958063))) (node (node (lf 81605370651179753903570950) (lf 783720902088310828) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 7896134299634698403884) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 1022405086409916438) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 7674539171474529533974) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813060) (lf 116557158760532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716906541208) (lf 7600977391653600460852) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388194831515674) (lf 1044959919931719728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 990882088712699936) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 1035940071326973980) (lf 34636696870935) (lf 34636696870935)) (node (lf 5033746499) (lf 9298077849736501100602) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 990876589812301836) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 1153030368069730352) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 927828390697353246) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022405085738827788) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 1153035863346249742) (lf 17248886993) (lf 17248886993))) (node (node (lf 2214731789) (lf 918829990421299246) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 7822230230848925761582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 1130507970409906202) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986815065) (lf 7969822184643240591382) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972893719) (lf 774706000279355420) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 963869282344288308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810649) (lf 17181728956) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 140750106132512) (lf 3244303) (lf 3244303))) (node (node (lf 10671546511) (lf 1035945568885194780) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 9298185936127558189114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 990888684440387596) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 1153029269094957112) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006739467) (lf 1089564) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 8486529181489698734110) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 1022399588314824718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 846764700808249364) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 1144013269854748677) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187619) (lf 7822347324439237607470) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 1022425977802244128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208915598884980) (lf 846764701210902554) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14564139161) (lf 954857684640038940) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 13690945612) (lf 138551150198964) (lf 138551150198964)) (node (lf 14564335777) (lf 124809335472216) (lf 14564335777) (lf 14564335777)) (node (lf 3359007) (lf 1153040262600785952) (lf 3359007) (lf 3359007))) (node (node (lf 12013854883) (lf 774706003366477854) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 9371909871923351961676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 990906276626694156) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 17181671612) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 140752253911108) (lf 90119)) (node (lf 55528894308389) (lf 95668115193886) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 9371972922318135263308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 1153049057351761932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 112155286536199) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 783720899202629676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448523) (lf 1022413881966198798) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1153012774004375572) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 14228168788) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9371873826633658515502) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 1044959918857977888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224522429) (lf 990879889286758426) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 50031738724379) (lf 12080021532) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 117661569302606) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 17181925596) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 1153018272636338212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8412526032412612132894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9298194954321929224270) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 7231817309306648477710) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 10603446279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 138550008840236) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448525) (lf 124807187431444) (lf 14027448525) (lf 14027448525)) (node (lf 1024117) (lf 990906277163565076) (lf 1024117) (lf 1024117))) (node (node (lf 46732801187861) (lf 954875280114745420) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 124809335062566) (lf 1777753) (lf 1777753)) (node (lf 17249067199) (lf 7674701303260138422298) (lf 17249067199) (lf 17249067199))) (node (node (lf 1279039888305635340) (lf 918836583665713180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139650795946142) (lf 17046683738) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229092) (lf 990873291277369356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 7010591507102250238000) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 7046832169) (lf 837756398149779486) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 9372081014206750490710) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 846777894545326094) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 927836090164428844) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155303) (lf 954857685043019820) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 1022435872735952918) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7010483406417541988374) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044749778950) (lf 1144030862041055239) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 101716906541208) (lf 9371864822732938641460) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297895628) (lf 1022435875017654328) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178761) (lf 1153018272367902752) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615247) (lf 113255738097692) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 8412643141396086767674) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7010483400919983849484) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 140752253747248) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 3959775267) (lf 7896161313535881281566) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 124807187365900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144944) (lf 5903633724897170210836) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 116559910174766) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 138003474497562) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862694456) (lf 140750106050582) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972959257) (lf 927828389891653660) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 9372080995515052818484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2105561) (lf 140752723673156) (lf 2105561) (lf 2105561)) (node (lf 3277077) (lf 7969876233336327274528) (lf 3277077) (lf 3277077))) (node (node (lf 18144022470681) (lf 139646433181724) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377247941) (lf 9298086866831360507980) (lf 125908377247941) (lf 125908377247941)) (node (lf 909355) (lf 1153022669072302092) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 1153040264211398712) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 990910679236673616) (lf 548883)) (node (lf 88255274414894044227608580) (lf 783713202621235230) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 7896161339924160348238) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 117656670355484) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511147) (lf 7527082324569524437036) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448463) (lf 1022435872199081998) (lf 14027448463) (lf 14027448463)) (node (lf 2007219) (lf 7969822183543728963604) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 963865983809404974) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667287) (lf 124807187562532) (lf 16577667287) (lf 16577667287)) (node (lf 9445872513900345131196) (lf 990888685379911706) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102815008776331) (lf 98962086723612) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 139651802185806) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 5903597691702104670220) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 1153022670682914852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 112160789856286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 9298122900026426048596) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 6789122473134578204686) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 954849988058529799) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 837764094731173932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 1022435872601735188) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 140752253517844) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371656237060) (lf 1026932871938015237) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 1022418282294476848) (lf 14564384981) (lf 14564384981)) (node (lf 17249067261) (lf 990900780007997466) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454295) (lf 1135009369000722460) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228259873) (lf 139653412798566) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 990874390789013516) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 882808892869345328) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3539321) (lf 139271) (lf 139271)) (node (lf 12416524455) (lf 7600977379558972555294) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1144040757645852762) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936113) (lf 855787292823371790) (lf 17248936113) (lf 17248936113))) (node (node (lf 7600842271574581174406) (lf 1026915281966759980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 1135001672419590188) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1022405086678351898) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 990879889018322966) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 138546787336197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957843482) (lf 8412643138097551884340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2089167) (lf 140752723574840) (lf 2089167) (lf 2089167)) (node (lf 3293449) (lf 990893083829141536) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 116554273030172) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 990879888347234316) (lf 7047258153) (lf 7047258153)) (node (lf 3211591) (lf 936852088934760504) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 12550774955) (lf 9371900839435329765406) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 1022431474018287628) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153051262549885104) (lf 846761402273316884) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14026940559) (lf 918833288956182580) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 138550143057966) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 1022408385615937568) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 990900779739562006) (lf 1007675) (lf 1007675))) (node (node (lf 12416393367) (lf 1026907583170199580) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 12482986042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105505) (lf 1044959921408114758) (lf 2105505) (lf 2105505)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079))) (node (node (lf 2214830097) (lf 6641602572536254922782) (lf 2214830097) (lf 2214830097)) (node (lf 8412670172895966150788) (lf 8412670172889455689804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133264657432618) (lf 140750105968652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 120959031279678) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 140752254074968) (lf 1335429)) (node (lf 99517413531813) (lf 9371729702649489375262) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 963883575995449422) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 7231799294908138962958) (lf 1941733) (lf 1941733))) (node (node (lf 13624369291) (lf 125353386082332) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 9371756731943835041836) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714383) (lf 140754333843470) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 120958896734228) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741415444) (lf 1135002771931217966) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134471) (lf 124809335046180) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884832141422) (lf 990893083426488346) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102265185853578) (lf 13690830876) (lf 102265185853578) (lf 102265185853578)) (node (lf 105015911243935) (lf 138552693194836) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 5903624713299868942348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 140752253648932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 10603937822) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 9371972926716181774420) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 7674566188674247294990) (lf 1958119) (lf 1958119))) (node (node (lf 43433863553039) (lf 1134993975837704197) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 9298077842039919706156) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712273) (lf 1044959918052671508) (lf 1712273) (lf 1712273)) (node (lf 7852564533) (lf 846761402407534614) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 1026933973664432206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466997) (lf 837768492777685044) (lf 466997) (lf 466997)) (node (lf 1558312547387064346) (lf 1022435874480783408) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162371) (lf 1153040262198132762) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 963882476215304220) (lf 34636831121431) (lf 34636831121431)) (node (lf 175926021652512) (lf 7896125300132025040954) (lf 175926021652512) (lf 175926021652512)) (node (lf 135805324288199) (lf 846761401736445964) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 1153025970023153712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 9298077834343338311710) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1022398488668962828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248919761) (lf 1153025967741452302) (lf 17248919761) (lf 17248919761))) (node (node (lf 2214731791) (lf 810743599364210734) (lf 2214731791) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623812) (lf 1022418280818081818) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 1153018271696814102) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 1135032459349426276) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559979) (lf 954862083089530932) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114521759) (lf 15235514556) (lf 17114521759) (lf 17114521759)) (node (lf 3260685) (lf 936852087324147744) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031887) (lf 1144030862041055260) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530505183301) (lf 1026922976333479994) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241449) (lf 990882087370522636) (lf 15638241449) (lf 15638241449)) (node (lf 3375437) (lf 1153025970560024632) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 98964972404764) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 1026907583170691102) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1044959917515800588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007735) (lf 1153006176934510612) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 9371783754641110941742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8117540287063797563540) (lf 124807187529760) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 1153040261929697302) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 810742494416699420) (lf 14563877013) (lf 14563877013)) (node (lf 139100905971885) (lf 139650460008506) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832771233) (lf 1044959922079203408) (lf 14832771233) (lf 14832771233)) (node (lf 3473693) (lf 990906277968871456) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 7600833264370896437278) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 963882476483821644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 1153029266142167052) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 140751448539216) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 7600869293167915466782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 1035941170838716494) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 5903651735997144842254) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143965709) (lf 139646903238684) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812916909) (lf 116559775957036) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 1022407285298987028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 7969876226739257507860) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 102263507599418) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 9372080992216517935150) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 124807187578918) (lf 14430036119) (lf 14430036119)) (node (lf 14093884496544902529086) (lf 936852086921494554) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 737308) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 138552827412566) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705812644005) (lf 846758103201513484) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408175) (lf 120958896881702) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3506547) (lf 122887) (lf 122887)) (node (lf 3288670245) (lf 139648580960286) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1135024762163773526) (lf 6107521035) (lf 6107521035)) (node (lf 17114718439) (lf 990883187016384526) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 810742499852582956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 927836087278747692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1022407285433204758) (lf 6107586627) (lf 6107586627)) (node (lf 16980549813) (lf 990876590483390486) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 1026937269984591877) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 7822338320538517733428) (lf 12416614568) (lf 12416614568)) (node (lf 14832804045) (lf 140752723509296) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 990883188224344096) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 1135019264605519900) (lf 34636696870927) (lf 34636696870927)) (node (lf 5570617411) (lf 9371864826031473524794) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394310) (lf 1153006176397639692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 990906279042613296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 8412643126002923978782) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022407284762116108) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248886961) (lf 990910674807488526) (lf 17248886961) (lf 17248886961))) (node (node (lf 3288473613) (lf 927837189676056622) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 810743596478529582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1022425977399590938) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986683961) (lf 990893083158052886) (lf 7986683961) (lf 7986683961))) (node (node (lf 2214797333) (lf 810734797835190300) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 9371909858729212428340) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810641) (lf 138003474792510) (lf 1810641) (lf 1810641)) (node (lf 3260687) (lf 7674701306558673305632) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1135024762163740700) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971)) (node (lf 3490127) (lf 990900782021263416) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1812045835) (lf 229383) (lf 1812045835) (lf 1812045835)) (node (lf 24741897609229) (lf 9371972897029367824414) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1022401787338113038) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7010483405318030360596) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 7896134300734210031662) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 1022431475360464928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915598884972) (lf 7010483408616565243930) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7969822190145161576596) (lf 963864884028997660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150198956) (lf 125358016593996) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248755873) (lf 1044959922616074328) (lf 17248755873) (lf 17248755873)) (node (lf 3522847) (lf 1044956070567280672) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 8486276979910565527582) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1026932871938129996) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859787) (lf 1153035863212032012) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 990910678028714046) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p27993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc6e2819f1df91ebe0cd81a11b6d1c0638087aea2ab21843e083b4a29f08248a7515385f60c428a8c03500720bb413582aca29f1adc2c2860f05ca09842cc82850f33206c4258798a29b17f433547d98fb21a128a5c2091a1d452611b8d28a25f44bc02d5147858a0b2c1b740a980b644bc05451458c7612a433251438c721cb26d4c0350072199c2fe82ac9b4700dc01a803b1b5216546d151419fda3e3c2ca8fdca27f413c3de481d906e20723adc03f10a21d6c05e513d8de61bd416583a4a27718b42d9474b90861d2c02d47898fd207c43dd8788a273128488ad11500b5446602d9119041544de357860b0b0a0cbc0ff85990df644d640d884b10b544ce163822ca26320043b4c8510ed120ee42c883b0d0944960f891250ed91d8e4298762a25f447c3a4512d8202050a835c6f320d542360b8814c8ea742343a9512b896e01e241ec84b107a1a123d4c8590f51200e4218802a2531e04893c8510eb544964218784a2471b3c316849907e61c7c41285b28ffb1b4c28287fd0b6544863f1911f90a61d4a88ec17b01ee01e288dc7eb09b144663c587488e9b016c3a68804a22b44543a551179006445642187e4a227407c1da480f82fa01e20cbc6d1097a14dc40788150f6e21b41a785e70e3d06560cb801f0329444614e837ea21f0bb482cc63d05b914f681286b120b113fe1a791090a7913de27b868d09fd443630986fea2170c2418390bea19f1bcc32290cea2131ee43e18810a20f1bcc36a863f0e59428637890a0a1c7438c39647fb90961fea882c8150fbd415e377818720ad440e3e187b8904f20dc413510185ca0b02431c8630f5e1c6637587190cfa0d2a87fd04f10a941563778387031243f41a685ed20a943f61c39022a1f71bd4387868f06cd43e6367862d0e2d43de07680caa1eb0fd42d950b38e8a42ca879c259068d43c605083db08ad43be17283b8a1db110423950eb8e9a016a874c4bd0a0d439e30d8664a1cb067414350e38d2a0d9a870c63d0cd520c641885ee90af1ba4368871a8e7b1cf442b50a98dda10e430890a8a1bf09cc30343e787ce11ca403c865100d42ce37685390a6e1794859471d8dd61c7282dc85710b21efa3a2c6e910c6219c3a2873d10aa202482d50dd8226055286dc6190c0d19fe1c6867e898b1314263802aa1b3096c17b50d78c3a0e02224c63b0c0d111e224844700551be637586f90f46435637586cf0c5a1c62869c44121551c0e30886b10e054346397872ca19f0e6439650cd84a2092c2d350cb8b16163c116482b8e8a20ac2f750c98bde2154432882aa18f12c422547418e82203a862c6110dd6430c37c904790aa1d144038863208d430e21d86310dd619c43398717209a14d2860c859101142fe2228443005542f638b904da09a202285dc027032542e635190b7812e0f2c08d802aa16b0dd431382aa904b209443450b38cf61c5a858c58d0b1e00aa857c6d10e2d1f6e41b87daa15b150c3128712a13b427422b50ab8c5241f2854c8670e7a2024431874510aa1be43398534a14f1bac38c50a58b121aec30f85a6818f031c139839705b9428e13982dc8f47426443147438e861e8a412c84b10491ff641388370ff91c5e3758716a143150435e870ca13f14d422a909d900e21943eb509b900e426643288548f4320dc3d0509781a2033c00f806d029d42561158643045d1d3641a874ca1270f0420143338072092c0fd821e86530ca43478332a123012c12682c7045502ae01a829d0155423e3b1908d90a61e0a845c111021e1a8a844c30106cd3dbe2b7856d0cd5142e285850f0d453db67b68f6f081e3dd27b6c41108363db2843c03702ea01e2842c5bb084e41ca841c1fb0439420602683c708821002248c491078e100283fc40920fe101c202848b078211ca83fc421084611ca204c491081141f637a826f0c0d41ee32090798882181a000c00d0002134c1ee5073809641ca83bc10d026d41d60868175026d41ce1178029080941c628e85170d4541be0bc81f4a0db01342138078a0d71bd41d150698b161bcc36a86a2a0cf0a8c832c03501551e2e429878aa0c3012c83050638496012c0fd822ea0c308bc00b8078a0bf012c1268230a0bb0034003800100b60fdc3a387cd90a21f32380c74510aa1c0282dc5370a7219cc82cc5dd0e01415e1a890558d0614ea829c2090e7d4146378861f0d761c3a81ac43100f11f6641e884b0f651cfe1ed86b5014216142cd881b0e7e1e643ec90350bda115a827c8650f5d413639e8866a06b185481a50318b0a1adc3079030a0970c0419845a58b121692824c2e3050d411e375863108761c5c33d8534a08b1bac1c981832087098c1a7504190de0ee43e0c7430f8140fe37f85df069540f610c858907ce16b281dc6b30c261bea81cc6eb0e361c7433885db0df540be1a68675205d40de43387b190b21ec281ac0a1051140ce17d834aa06308242cd502f869e177c37d502d8dd6201c40487450e7a215443386f90bb61c5a416c75b10a21f8233fc6eb0e36219c39e8809087218541a0867f0a690d06375863304c21c642f7886710b220b219fc34100e60cfa815c6a70c221bea814c307045d409e35683370dcd409637684bb0a69408e3768189069d40861728633071a0ed438c901f8f7a40764328862a0371d0443650198142069a204c3c70811) (q (ReplayFast.packedGroup 6 0x12f429490250a0a1fec40551d582ea04da8e9c27306cd47468d48538a39f023c06851cda11604da886c60d221944ee89d9098a397086419551c990ce430484c51c78c261bea8e2c3db200d14f6860873d0a79470e0a291c18ed21cea8dfc6c10b4946f635d85a487cf129422086210a7e0f9a8ddc6250e1946e604790f6a36f023c06551b58fe6207a8d9c6110df546c684d86fca35f07ac7be51ad8d4e46ae30891a32353426c37d51a781de033a8d2c6250a8a1c328d1c4bd234310e429a519f8172398a8ccce3b036e38728cbc2530445451e21d8534a277135c89bc7ef101544ce089814ca25b0614891c4390a7144361ed8596a1eb09941a950e381da033a868c2611035431e1e08404a13f14a437150998872409284bc6eb224541fe0ed8192a0af01148cc40a9805a02a2821c6e9226d13fe37784fea07f1bb484f50338dd240fa817c047232d408624390c68ffb161c3fe48658872415a0cbc6ef032d14f6374853c90b31ba481748538dd64082428c6d321e9212e37990e29093013483f473f8c2a1cfa421c6f5228d21063779032907f010489648398b0e44ea41bc04b226520d6375909890671bbc82148318dd2443219ec16f06792086024909690331bcc8684001882e00021a7c6ef069d165e2c28596825300bc09445b38b0e16ca106c0310419082e018820a87bb00cc1ee40a7805a029a051c02d0145029601680a4828b01040a241438082050a0a3c041028d05060208140825b00bc09640bb807e02ea05fc03f017d02f601f80bc818300fc06042278086089a114c043045108960218224825f00bc097420f8062083a095c02f02550fe602283f887f701141fd43f7808a0fda1fec04507f91c6e375871a8fdb21643f6481590b220623a8c8650ea11fde43288208fcf21943fb477d90ca1df23e3c8350f8d1e4e41a87928eaf20d43ab475f906a1d7a3e9c8350fcd1f4641a87d28f8b210c3e2476d90861db23b2c8430ec91f0e42187d08f5b1f0c3d6479d8f861e723bfc7c30efd1dee3e1877a8fff20543ff47f3902a1fca3eec8150fb91de640a8778903720dc4184813909621223d5c84b0f551fbe42587ee8f97212c40d47bb8f761f2a3f4c7bb0fd11f563dd87d48f4b204c3d2479590261e523c6c8130f191ce642987388e6f214439b478f90a21e3a342c8410d0920be41f86848ea320e434245ef906617ba3a7c82f0bdd016e3a8805a8e931d3c02d47478e92016a39dc74700b5004639d80108e731ce4008519d87b6183435a845701360ac40ff859a8f731ee43e1886f214d20261c98189069a1a0c375834f0bda19f42f390a710ce2164404853a86971bbc1a543538dde0d4a1a6c6ef06990d4637783508dff1ba437f502b8dd240aa29cc6ed0a7114d637685348a6f1bb429b453b8dda14ea2ccc5850b31166e2c2859aa0a718548295189808e4622255c61d095545f62c6917ca11b012484651438de6450a87bc04721ed45c630d9170a2cf186c8b3510f84d6443a84ac04b212902ae07980aaa19b16248665093809a424a85ac26f2169031e32380c6a1bb012486e50ad8de242b28cdc631215d422637a9088881301342044491809a1242841c24b210541d601b9074a10b09448425077806e41da115c04b045508b6025822c845f012c1174233809608ca202c04d0809100e0268402880301342004407809a101a396c6f30e5908c60258230843b00e410e5029809640a21b7c6f506dd1c463788710816300d405840ad806a02b21e6c58d079904ee01b813a827300dc09c4137806e04da066c0470199034602380d08b8b162c2e2414f8092053a0a8c04902a10556024815482a701240a940cf808e033a064c0470191032e02380ca815f00d405740b3806a02ca0a6c049029904f601b813c8b4f16242d345ab8b1216aa2e1c58b0b8517062c585c08b7f162c2df421b8072086a111c0390445087e01c821e844300e411043eb80760faa1f4c03b07d10fbe01d83ee87db00ec1f643f180760fc21b3c6f506cd0da637a836886d71bd41b5436d8dea0db281dc6e9207516a62c485a88b5b16242d647158de21c52389c6f10e251c3e378870e8e1b1bc43864489808e12228c2c6e92309454630e9150a197012c86547378e6e00428ccc40f2271465e0648091232b024c303519380b604a43b18748a32310142c683c90d45463e351811d23154636300827904ee1a8c264c4c9099600aa8c5c6010bfe0264858501b9eba3f4c1d88fb28fbf009c00f844a8e3f0f2c225801f0999120e375863109061c7c80d87de891303bc24491898126032a8c3c60f04120a128c2c6ed0dd63142255c2f509553e8e72b82b91f45460e749819b1e3146067b485951e7945fe6f88e9b03423d828bec42508560f328bdc19b034236f28bcc17d06793b260e585829c6b38d476481bb1e0145ce1ed9172a2ef3c1c76781bb1c7145d600d801d032545ce7508f2d033e37d28b8c63b094e19aa255c63b095619aa380c6e90e0145be132916d872218cc431c6e910c545ae35791698c161bee37486fa8f3720dc3cd5167806a00ec258847ca2cb10ec8125163833e333a8b0c38d11b1457e80f83b68dfb1ba437e503384ca40ca8aec28f0c0d456e7428dd1033e3c228acc63b095219aa8abc6370ccd426625e853690c71bec84c886291b70e341c488da8f5f) (ReplayFast.packedGroup 6 0x20f418984d10dcd4dae19b9152a6d31b642df536788a6126c33253658ba218dc33253638dc2135a9b0c82b0f2d4d7e40e880c8fbb1f7440f535d885a0faa9adc73523f14d66397870ca27f44fc1da535784c60d2a915c6a1269e48ac1b6503d8c5240f2820c1eb071e410485353558602412c195817502714d4e2cc86e5102b20544235351a03a1c5a08bc117022a1a8a99ac08701d24194056931b019211f622086472669003e007800b090202f41fb87d50ec111d607581c703e911c623e85f508e9118623884610c0d1e26072878909394d3e183827706d91f260b981388f4b105c18787a504161e343e4534d8b62089a9a5c0e50f0a1f940f8849d035a11fc98d507982de093c1a1462187da0fa431090788b3b00b4070873a88cb167423283eaa6930374016804102021d1c3b19344a68f17dc3028478800300040525345834204aa9a1c103033604aa995c42d0c364caa9a0c6170bb14cfe2b985710cd54cf636185ac8ee71f543b947a589a60eec1ee42eb8e921e94175533b871a0e145bb53398d0e1a4c27c53378be217ec23c53358c524a52999d04f26631ef41db532f82fa0d123adc0830eb54cb6209874a88d71174235860689cf0904018804102b643aa26ec4dd09ce1a8a995c59d07d5046608c86a2a6530404095459f8b3e087a993c24b04554c962748138a64714540a85321821a04e298fc08901594c7604a8192a637021c07480ca8e3340748278718a6331efc3de87b1203a1c6298bc6ef262a206c3da886b0e314c5633c86812627429c988d03706954c3e12a821c8edb06d40ac92ff020e1d743b681428b5f07dc10682290b2216bc2ec530da1d6016c3b787d5028a003c1fb530b8836039489c53098d8a131427d53078bb6429a982d1350b2d4c0e33e834aa60305d418f8346a5ff020c05e52fd883635da97dc175066144f607682cb227a40ba97cc78d0e914bde03a807706894bb603792eca5eb01bc0368346a5e712f425c8c34a5e305bc1a252ef8d561ab45ad52078d66481a976c06d06894bae03a8344a18f108486352e985360872973c2cb01da0bda970c30106da48dc1b4512184de4b8489052e582ee04f2971c26f06d54b86347836ca5bf02840d552dd8f461bf296dc0f101654b660b68152a5af03ac06752d58112064a969c08f03254b4631990a69c6706ec71952cf8f560c4a966c6bf06e60c0438785f706d94b2e0938312a5930dbc1848154a58f0e6413990cf0d2a0dba962c6a70df94b0e1b4836b0d2a17f439652918c1a4a423abc7570ecd4b0617d834ca57f09cc1b743c98792133295ec43908ad4aee09384daa573201c3ba52b78d921c6a95ac11b099a008c0c950b9873242e2890c62706ea1c3a053c0e10946448405352b38226053a958c38b04c20b02957c189070e2162956c1ff062d4aae3649284a5531b1435146418142115a1ffc6410db20ffc2df52a784121adc2cc52a58bda0d4a951c3950e354a861ca929ea42312ec3649210a53f18cc38e529d8d621bf294dc6bf0e1d4a662ef86faa52f09ac157529584d6181a949c4bb0a6d4a461ed859aa51f0864198528d86ba1a8a945cf6306b23c22944d04d0a714a1e22386068e871d0c2f751cb8d86472a942c6fb25071e8c38d47ed8fda219a940d18d06d949fe36185a4a4fb17a429a527b810e00aa0cbc187032d49e635986fa8a0f14a428352778a52135a93ac6b3205a42ca939c16b029949c6180836ca4df0c041b4526d860e08aa935c7450e35434631a90d0a4d309e41b5503d8d8240f2933c6b30df9499640986e6858302e431a82c0a4c71d4442a5261a21214e292fc17102a549763bf88108463093c11850b98c8a09cc425472580e20faa391c7250e4642e483e525b8d820faa92cc5ed0a75495e26184f8a4ab05e41a2525383060d32928c3010659493e1ac8194854b0a94303524d82da05328f2c4b923c9492e10c92498c4616b2923c6b12366491684d9098a4870bec1a852418c8e181a91fc4b909ad48f61ac83a2a47709bc1b3523986021a8a91bc273074d445620e8249093f445424f52358e8221b438d52218d924882919c6af0df548c604880d0a45f09bc844522d84ee48ae13c84c4a453022c83252278d92485a108c2110555489625d9210a4471de40d343c5878a0fa2910c6a7243f40b429a85dd0bca487637d921b8f461c5a908c6b10a7a40b429a88672421486681b871aa42f0e3c38d52158f861f92909d01d0a6a48462f28716a41f0f6c30686b50972135c3f887eb103a1f9c2cb8505241b171c1f985be9fc33f842818ee0a41702e472b52098f461bea903c12709b61bec902c7f310bd480e1e08400a4031bec8ffd0ff069947f605c8e4ca04b1a9c36691d70a5240941f9880b23be16fa8fdc6a9097a14a489d51f98a8646ea8fbc83d101614d28fac1af1dd9030e13a80c305b947ce8848808a3e33de47b984811c7547be128822aa3db0c6409b51eba18214d23ddc3dd0f76016a8f4c86723cf43048b251e58a5214128f1c61f0d761c328f0d02f09311fde3fb8844a3bf204c2e386e2a3bb3df47b985031da10f9631083e50b4946f630f91bca2770f6c89d51db811e03228ecc73d108d441612a83449053044c411c16f02991ffe35485c90dc91426409880a890b10ec25e88231052430488287ff0a7612140dd8508a3af))) (q (q (ReplayFast.packedGroup 6 0x4f8e2499188a7c31254200420d846e07dc10653df80da01c429953dd8fa243ac00283f6a7b707c4847812aa7b3108424a9202a7af0c941a3503581f640d29eac08301754f4e35f86bb043d35461d68d50a7a30aac15880f301594f3e2818cca867b096419e53cd872e064a9e5c08f21611db606b876c994f329c6a153c981ae32328a4cc9d02c634025a8c5b116a134660ab81010281342e68591491a314f1e0b3815f195d4f1687587670255336666c819d18cd4f0e01c803505614f0603f80a29a63350c1d88d309a1f05ac0858138994f329c1878d0ea5d7162c2c4825d25d6176297dc46901594be619f92fb0689342e121823d1a15083e97c820ea23307dc88c422d8c4e1a2c11687350e1d4efe06e80e518dd4ef60ba8344a77713bc23683eea7730c842d553b784b20d12694c043190b00fc642450d810e033211cc50d1a7a08e4694450d848e08f468e4425884a143264cccab0a0632629d9c07527654ed60ac815f198e0c64657422d86ee0cfc11653b380ee0d1a116c22d0d16189c39a85630e194ec60b9813ca75f0d340d287790f6d4eb65f885c917dd4eae0a19131a26214b2116c22d2756353a3d2c10d027508b6313822d0bf21a2c39a86650e1a15c4848431982d60c623a9c75303e108b639a822d0b12162c2ec825b0a3508b62168427086210cc03b807506ee39942fc858b0b1e189c13d87350cd6428414e82ed027a08b46b38d1b18f236046b88d79197234ac120845103ee1e929d5c7071a9116ae2c4858f0b554ea63838d82a74f413c3d353a5803e02b29d1ccd719a20c3c64d53a182b2050a991c0450082330a651c3b119454bc6348869d0b161634292848b080548566be86e11a9142466c48d810dc2353a83cc58b0b1e08ba839d25906a139962c4858f04ae087a730cd6709a6360272dc48f2635396617a866a89cb16242c684e507d914362c5858d0a1a101243cc87710f201e2231c4631c7b10a41f54c9785e609743334333806e0cca47cc17502791d3643387b1069916f663981a1196516ee6818d49076234e22d5c255043d148e0af823d2691146e6848d4f076234fa1e4c2ed0ccd0cce08680892161045602081151c390c8e3a6852c839b485424e4115839a010c72090791c9a011472d83230b76399408a86e11cc104560218e41192a325c0228e5b064616f408a8117079104560228e5b0086390419185bb1cca16f40e68115192e325434786c120f20ccc7268e3d0dc2398426e84eb1cb223e47054323808639040228e5b192e3254191822f004a07f4291851b20e60542291c0451cb6010c7208323045e00941e48e61039a045436090791c9a1b8473284270bb10f260b893228647011472d807700e60c8c7308515080a009c0a8432380860c8c7204319821604da0e6c115008639040228e5b192e325436281cd0a2a146c73081fd063208bc191c251049e16ac7324319808a396c0e680431c82145473085bb1cca0c6412785aa8633011472d80431c8216ec73281cd063214541918e608633325464b80451cb6045436281cd0a3605b48488e3a839b010c72080451cb60c640b7817120e639340e68e6086330c6408a86c5008639040228e5b192e325497843198632011472d8425084201d408a86c509f6130c2638150863301d408a86c5008a396c64b8c9502160f2472683190a450f2608a80451cb6109403b80750d8a0f224a0c3c107d904560228e5b0a3e04523e3c7c7100904560218e41008a396c8428e652742398408a807500ee0c8e37083451c9904569d08e61008a396c0218e41210a399408a815102de16aa08ac115004e042c70593a30d860fb472c84d312821b842ca8e4d064638f29d1c0431c8241e42d553a1808a396c0b884250a6523e6187859511f104560218e41008a396c64b8c95022a05c428a842525e3054401381170b7a10121e4c0431c82011472d8c97192a0f24117802503fa148e28d8150879339840218e41008a396c0e6c5bb0dc2399208ac3c91c7605b473080431c82011472d8c97192a04542dd85bd1cca045c0a681cd1cae148c92a85ab8dc2393208ac0431c82011472d8c97192a16ac0138025022a08bc28d8077080916ae0b680431c82011472d8c97192a05440a6851b039a07f472b822f0a4709341278e45075639321e4c0431c82011472d8c97192a424428d85ab0b7a045c1e486a28a37146c29186a2a123010c72093a103fa42449788e4ca1230ec41d68e452122395a9d0c24d049e39141d88e4ca73f1e0c4a6c763025116ae73080431c82011472d90c71cb2418c8428e3d0b5639942ca89410a522532839c07500e641ca9cec24f045d4e6e085816b02a14e660fd821aa34b1af48d2539781e641929cac30704ee0d9a9c9c5c523de16fa9c8c5ad04ae16929c7c17720ed4e3607980fb08ed4e2e32d86510c0d49969328868a6a34d4442251698e7a45a2111c25504454e261b681db074d4aa62c586d925514e1e30c938586e64a6a954c4c3255119be25e937c8cdb19bc2f8866ca7070e3c9425381897a1b4490f537f8c3612c433248518b0e21429bec6fb2136451a9bdc02504554de60b78152a6ef4764373537580da053283dc58b20f54dce1e78596a6a7183c19b820926a51fde12982f68b671b8c3fb85b28f531ea442353718c321c4a9b7d0a70bce0d2a9b6c7ab1026) (ReplayFast.packedGroup 6 0x4a4aa74cfe308a23792a73d2f520dd53961c581eb0771538e0508615050d5386039806d05ed070e0f580b90385537e74b8ded03423d6aa6ec529188d536e39987351761536630a881aa9af096417b43c38786112aa6ac1752641534e137830106e20db2917c371245d534625d94cf887614ea237c45f08de181a95fc399257d533625d94c8a9973c5c7a7819d1bc9467640e87db2339532621c853aa98f4ff405653d1a7a2022415854c581e602caa61c5f10bf611caa60c3c307dd1c5638a836ca97f39447ad81b51dc952f610a802a84374e4410d83e8a177008c85d54bb87860fa2a5cc397292952de038807503e952d636685290dcd52ce78b8f4f03363a42a58ce911e2e067c6f2464785b20b5c32391b6a3c317f4300860523c152be07b81f4a95b3f9474884d31fb552ae19b8b2e899b12ec29d43cb87961332a54c2d921ee0b82a53c30724120dbaa52ca3f29470e2c578421ba72201dc216821b0b4d2cb619b8b2ca9430d1419753918b5a4e4410d40c785da031aa4fc273072e0dba432c38f0e3917be21c85ef1036440c4068864a93b42bc25e91eba3d6219aa4dc08901614c3e180949b021a412c987832ca9370c049aa821d00e6095409c832ca933025c0c9426d8c3a19aa108c26d0421525e0b7814ea92b09cc84454938216053a3a1c63505ca09843a1549185c619b2a47c60b0d5e1662a46c60f21c94c1e36486a70f7e1ef439e901d260e1bea872c2e521ca43baa45c03900d200dc03383450651522697c832aa90f12dc98f5485830a42ca3a1c43b0e860b02a41c61d28fb09bc15553a7a4124d3a89fc20925024e9c89f547190aa179ca3e546584d61874303543f83121c7438d85e70bca19ec27f5357884e1002904c021004a064a8e8c43923a1374e0508dd2a1f7189c13790faa257482485344b5896a44aa929c2fb24a54a0617d93568b5f08dc2d750978dea4a022c3c587212d000e20880028f8f105c3e353e584824f929edc15f27b54f7602293dca6a71adc9a9530b82ce4c2a8ebc6cd23ad463637a918ca32301348c8503f887240fa91fc6b1247d44960839124a8631b24a1f542f820e50ba159c1590565003e06d800ea69305649a45273821649ca98ac5e1262944ee35a913a8517058414553f981b650c29fac0db27f1106620c93f4a7af05d49eb53b582ce4ed264bc61d192d4d160af9344a69b08f49a647ff8d961ffa0a2c257028950262479470a7f7095ca324465886211922cfc2570b3d4c26099930881d303a4a04532582ee4c929b2c42d27f521463178850a5d3185c9b2512186ea448241fc25325d120e60ab883e8d9f1b3c41c4837849a20da40cc63910310b7e39a82dea7df021c9f7548182e64c8208ac03f0229250621089408a1b03a428644e588561392925c6c32495480e2109202a127108484950838072420a9b5c7b70e8214ea89fc6ad26d521061c2913f10814a5e1769296a8ff440c43086fca8fb413c1a543e58baa0f92a3dc1eb076d4a6e1bb929aa8f3177429c54778712061c3dc834ea8eb44241a85473a09a429aa12c5db0bbe4c4a407c259101d0c960ba813d064a5012986c0f5016510be2178532828b10b4a124003808a140c98693dd00061dbc0a2547183ba469aa37c04102ba1d2a93fc21b24fe0872a36c07700e218f417b546b801a02faa34c0ef091e519e0ec91b6a8cb168410f43dd8c3a19a2004c0330f8a1d2c00483dca8c703cca20546181da476a416c82d0939517e07a8469263d51760d893d4a06b096c81a545b812e02543035459812e112a866d0cd045d4c9e0fd9326a8af18ec220861b0c0d515617d8841274e0c4aa29c6110872114a3e3c7c707b948e637a9238a8a30cdc8b591d90ffd513e167944d81da40baa25c43708a5512621184028cf305cc0fa42df8c32428216bc2df0bfa0b5a33bc6790cee17baa23c54f17191c562fb8714a87b50f423954458b1a16241f6544381d646daa20c08920c950fe353921ca87b18a483284708ffb0fd42e487fca653055c994543b8c2e169a08cc11b023101f603e80d5014950e6039806f03e950de0fb8224a86b11ac05654338066105487547538ea60292a18c08327f150be01680e502b206bc020942d8e761da40a04e5b83ba396aa15c423091a1002a14d0eb0f0e07c297dc0f525f5509e24780ef01950ace0cd81af03e10aa615485f705654c2600f801d002a009498454258b421762a11c6170b49508600f90648f8f1f1c296539fa73e07c2a0fc42d07d950762138404a83711b4056494d81e202b23e7c94d0f9d50660789064a82f038422880a4a82b01fc0525413881e0fda892c159035e44940a1541184ba01e2959c1c52565503e08b814ea81b076499a540b810e03a40565409a6360e5c286540782160542996c045265950168458138a8070f0c1f5540184ba17629ffc31f23a94d0e0af9342a0eb0c7c83a53fd8116023430353fb8b420faa9ccc24b27314fe624080bca7ef06ec97f53c5805e4f129fac3bb0b620fe29f9c1d723b54c9608693249cb3187472c53f18a821c4635e8710a7df03a483253ed806a03c403c4841870a21029f5c61722890b3e16282cf0c0d4fa60ea92b288bb03d422e808d015d0a2e081830f02510a0e14185df05154f960fb87950f1a4f929f3c1f700861d1c3a4878b0f2a4f9610582e50449)) (q (ReplayFast.packedGroup 6 0x45c0aa482b8c2e20aa3ecc2650fb153663778263086e5362a48c633106a4134857527d8dda1c5c434927d10cd169625c85a4929b02244a653138c76129ca9e894108e5116605083db0c1e20743ed879b221a1164a7185c70936524288dc6cd223548661c8863304ca4c4a822c393243241120c8d45b0321446e35584b90a521d4488d513789b244dc29a482b8ba2199a3ecc635086e20aa2f4c43b2a610c4e25d81270d560bec0c383130a7617b42f487d906a1568630e82acab3f184ca1843df87be0f329b7d01d209e4dbaacec6310e2d46a630e82aea2db098c309916c905f46a48b2431385f61aac40588110e821fbc3d5910309b20c4c1a886df0bd620ba906c6cd0a5212e43fd88130a0a483484f51d787ea475aa8bc1832a2d566e98694c50cd5566636b86a2a6b318649ac559783d63c1aac9c6150712564aacac3370d92214aac9c263262d169ea5285a6ab2340743cb53178c6210dc98b549382d6524aac7c38d25a147268e49216ab1b0cfc7f552b185ca4ac285ed0bd2131562e2e883feab131864387551f870e547a9b3c60d07b610e431c86192132203440e87db221a171c9b347cb87b61f2aac3c3f12b0b3abc80b84d3200d560e79c819b1d5d49f641e90c124f9560631d84a70cd11a16375868490771bbc3d8883aaa7b129ca9e94ee9def3df477b81af1e6d55fe130948caafb07ac7ae557b8e0e3a2a9b6d04d228d4c561c486c90dd60cdc17d931526da1ece3d9957a8d0b4c54342883d220655ee434936ea62b17ac98a5579a42e0614abbd04d252555d6319838d25ba429a86fc63d21bd519631e9464aae7093417b4e8f8a523a3aab8c6f30c8a437aab7c529235d55b619b956b824e55a67f588f91d5d559e0f581851e1155967c08eaf03423812ab1c1eb03063c22a2ac33728a95536aa6836e909b12e4294884caabf0d7c303483b8d0220eaaaec5d10cd153be30d94eeaa97442494955499caa3bac0da8f60aa8f129c2208476aa8310ec0c4838709fd53fe21483f0909b1aac19b812709b21fd43f987ad109a53faa8ac18720e712ec35582fb20e654527ffcfff075e3f0a8e0d1c1028553f6a2d94fca9ff53fc3735539901a20443cd877b2206544aa7dc79d102153ce1cc91d2a52b189c1169294a9b710ac1f854bd8d76187c2d6533d84c60e1c99e54a5807600e42d645a7a97a169a89dc4bb22753d5625c94f29b8b37147ab84511ea951eea898aa8a73f0ec47e1536383364e7a283c4b90a0d49162288deca1cb184c8e382e504c253ec42e40c7a9b61ac406386fd10aa1ccc40395412a96551a83dd10d07b64d8a2d2c529213e169426b48498fde1ac43748585221a0f6c41e86dd09ad031e39980c7174d11f631e83a6818f031ca6d873313621ac437e8855100e54e2063d24521ca536c35887330dfa215440386f520f609cc063884922ca2e3a063d4db0d621bf442a880722ca1ccca55833f0dea26945c7847d018e352451f857903d633d283dd4db0d621bf442a880722ca1ccca5594db0d621bf443087c1134a5524a52947b147d212630d84b10c76110483d85610a922124a77953da7de1262872d4db0d621ccc37e83012aba4394a4f955f134a061451f50e5a9a6536c39984bb0dee558c872953f134a2aa4309953d05ca2bc2872d4db0d621bf443087c110ba1e6c3998383134a2bc4554861321c9558ea6d95618d621bf4aafc855100e4a4aaaed4db0d621bf442a880703024a4aaadc7650fc9556613082e529c5555e9fe80b08f97215440394cd0976216c3f7885d0fb61f2a922d4db0e661ac437e8ba7248a2e0a3e5c7cb257955564039098a1cb0984872555381c655461239428aa9f060c0f581a6895b11e4256847aaa9b09bc1c0554b974e10ecaa4c551171d551e4d28ba72a8b12ec0c3853a8d0317ac340834aaa8706240c189e6aa832e9ca968a3eaa7f0dbc1b58301070154f6a6d86b10df6216c3f7885d0f36097c2fb860529c60a1c5c1809b033e136c1e784770aea11eaa9dd5191f5154e68b29293179206142a88a4c8ea706bc3a95537833e373aa25c3db289554d609388fe8b4b171c1e785a4aa670604a6855318c6a206aa97c18729a154b6827880720a91e4e11287930edd54ae42d86fcaa530e2c1605519aa323ed2a93c1eb030a0692894d12903e11d4e03f80dd033a1d4aa92c3ab07623d829cfc10302be4e7a847d08f03e1548e017803309b554861d681a4a74b01b49d2551f8312533488492c0a36b46d42cd551d830e545aa8dc5e50a7554661d68f44aa2f0e14132834e87cb1b0c1f25515866e5412a89c26329c6028441983af034d544631b83dc8fbb1f7495e550f870a0994a86c1872a0614c6884834e82ff14c40bf550b900e533284fc6ab213d542629d95078bda0d3aa5ac6ab296949de25c9276a0e741cc3d3550585f64b2aa81c187299941ce403904f20e5540600f8138a13f1b3484f54ff8cfa0c4aa7ec119033153ee3cd8286a8eb51d4a6654f9830e2e9aa7bc18714f51f2e0cf84da8e9f1f2c3a754f58c7e1b542e054f38a5213629b6c6ab26d953c63a5934a890b0fd42428850856317d430282b0855300e401a82a8a6d7060c0c489e4a67b12ec0c4843926d6408a2d3d33d29e2169a283c6cd0a0d12b625683eca9e310b41f454ef894a53b62208478a51f1b0c94754eb830a) (ReplayFast.packedGroup 6 0x37de36691e498a73e7c35f839d0b92314c31b85c70d8a30ec063937f181a1a1c803920f18561b0c90089411bed483e1ff8c470a521b34907520d81da0b24ab95007873a3e7c35f86c30d8a1a1c9008941073a1b147cf86bf187612c460683db0abe401a6fbc39d0b92171c1ed844d1f3e1afc8be89eb18a619b431b86650c3a2b54a628df6a403172462986372bb1071e0e39442a2fb0e74305916b10ba1f6ca25849b07b63e7c35f80c7089a1b0c362868d0a8e401c4a094c107de0fc4806807100ea45f424085831cc607460e881f4a04b14ec34192008aab1afc5c08f9f17060e7430586a50c7e58ac5be920d22d640944178855100e4a4c0c289b30aaa26dab15c39d0d8a45ac42a88072c5629442ac855717c62fac8a38becac572fb4b158185136958ae29b8539097a10ec5f5855517c548361ce860b0d4a1a1c31f916b10b648342a98a5314aa15544178a4eac4b07a404f81a68d9f172436755a58722285291fc529240b0f6c3819205247d16ce2e485b28fbb02843ee521d83d640627cfc6c9073a1b143528f9f2c4a182cad2921d0c6215445c255a58d925894ad287170c6248947cf8551171156961ce95a52c4b1afc7cf961f0d9215445d28b8d23d347a4ace561f8d7e1b145cb5213900e484ab0ed04d2b3952363628b92a7071b24b0f4f9fac4a3e7c1ce86bf0d1658ac25d93832c3a21ac433886f0f3643043e09293213214d40c085ed086a534cb178a0114ae186c86f8973142a0e34a46562fac563e7cb0e886721824a4c35f9625030a268ab16c6bf174958ae35f962517495876b1286c90e361afc1c78a3ca70758949c1961cac531c6cb13c38f12c15896352839d1f3e1b24912860b250a588e1c78a36ac430e544b053838d920e749c1961fa2d6215480e83890e354e0e35f8a3d287e2e927cfc6c50d7e2e5c7cf86c9073a1a943059382ac3b1afc5ba4f9f8d8a28ca728cfb11ca20ae47cf42af832a4c7c13782ae84ff17b413f4df5814237d2266c181086a1332981c71d0e36179c9815619a9c2054ab0bc7332285136e25d83db09b516be3ca878d0b5d58560729428aa97552c40455338e824a4a6fbc0a11bed1b4ea9994d2890b1b4c242537d8dd216142f4885d22d52dc625d860b26f90e7636286c3172a58645b8854b0d0e0e7431f96150d861a94b0b8c3d2a574834a95561796e2152c1ce863f2c2a1b0c5ce90258d4a1a1c812920d0bba475e42d86faa0ab533484d870295db1954303439d873a2bb436496150d4a55d25b8c6c317592bb63618bad0a9e1b0c2a58b70873b1b0c1ce8aec9753186c86f439d873a58643618bad2c321a1c32280c70e592dc65d48ba31716475c5ce439d8d865864b0e8bad073a1b0cb0b8855209e201c51c8b7120aa2e8ab0ec3991759586e433873d2539586636496150d8648945d15617ac2a1a9437e55798d9255e2a39d4731069585635f86c31755070e1c581c284ff09fc22b5613a1324d7c9485611866e583e1c7915f256d58360ca8f38ac17184421c85390e82217c37f541188625042a4ec4392939582619b86ad0dc940fe30a80a1207d581e25e9220ac0b10ec318949cac071b2438b56018c321c32affc8670e7a4b12afed01d2b1d57ee36490bcabf30e3c4d85119846e4462afbc29d28c54e6614c9398a89b03b4a26863b019d57d6215803b008e03b440755f39f8a3a342698fba88ab10e430a80a108aa105495e55f182e641daaf7c3af1fad1d9e3b3812cabdb186c25886688fbb44341ed87dc9f1f3e3c3838f8c909f1eb442794b4abd702c4a4d827906d957a600f806d026d579e32793fcabcb0e9c84455e38c36527c34f910b21bd5786253863b21cd49061399240a28f12f48a355dfa91e44d48b5504981364122aebc61b2bad577608093c4903710e440d543f872650fa86fc6f521bd529e13b94a6801f103c007555d8c2e5572aedc6d12b654a4635a9290aa8f186caa352958de24a52886c6b522194a9e30792a6a1f70dd487d47238dea1c8a9f3c03127cd57662e385c90b7e314a40ac60f0b924a9c40a87fea66f12c423c8471266e110ca0f937eabaf12c433545eb9016204441e91030bd60d42aeac42b0a6546ee35f91baaba718e49bf55d18d7e47e2ae7c7ef10261692ae6c4bb09723102a52c61f294916a62e885a8ab9709941a551ffa3fe1bf24c9c9832536264aae4cad125362d8aae3c2ed07b9571630c87350e250f061e083eaa54b1ec486092a48793171c30e863d0791570631d8498aabb18dcaae49bb8c22182c4dd53738cd211cc2e39372a50f18ec94353ab82ba4eaa1f1c6c509ea13e41f195c0a54b4a9429d55c390261eca9b6d36d2b65570609a8078a537189c94d543f901240dca1f55bfa20621bc3db8741097a546c85355bd8c7a0b6aaddc2ed2b73186439a9158ab6f1cd433346418872185432055b5830e5322ad9c631214d56be31995aeab6317d42fd8666a447488c3db46438db2190c2e055af8c622c122e1c6370b85169635585a4ab5b09bc17b45a78c2e1b0c2d34fd98a523f62ad5d42522554c4e2209312ab53061479c53698c864da2ad3c6370db217442df55a58f4645aa415c637105555de0c295770e2d3d563558f54ab470764969535586020cc40869354a4c71614931916aa59f4b3c42d553d830e14da40cc6871031475e21d91d6aa63)))) (q (q (q (ReplayFast.packedGroup 6 0x45548b553058ae6360a967cd1b1a9e0c3c65c52cb8856511295cc5890b1e0a64952c25304394a5e0059344a51f044c9e552818b9236227c8c30f1f21498ea9a889ea4a710c476c524396ce27ac0938c3aa47f17dc2fe8666a193432443352358d4e55d2919cf3d1e8a0a046e7520f9f8e483c8005223aa9a0da2907c3af1f014816afe8844a4034b3c37d51e78c62580a243c63b0bea121c332510184c244026fac3db1be9475e167902ea39702b4059861d27f9464e0509223106545f67f88e9709a63fe28b4c389250144660939526a1eb016c3a587d50eba51ac1fc50e98c66218a2f3c5e729c5439e35c92caa1a31cf493350c9a1821b1282dc0c923b649a21a9c4bd2b7e4a941a988670bce429a82ac855100e532281bc4bd299d1ece3d587b28847108c20250258cea1bea803d281206e576a7cfc3890da212f40c3853b2b7e541a770c18724851c062c2860b219245aa1a8c70106a13b662c585890bb1218e4318ed90cea4c4276cd0a70ce2218a729c38724a5391e306923298a71d0443688112206313e1c49302985317142e083c726ad307e08493270456093c1954c0b84ae0872604c30704ee0dba600d3fd01552dc6433873d10611f3e21c87ce96db0424198832d04aa495258ecee7036a394a57ece47036a3b62424c807203a14e429b85e50cf6429a3e7c539257240623dcd01d100e12f4a8d90ae8da70a0462e46c5887614e2361c6b9024e0c5235fc61124f11a261b894d306024a3c8e5903d29a919ce044802a8b6748d429c45558d0619ec1c887b921e914161c990a687a71a0c33d867307125094ad594710df50e760848039006e0cba192c10900d200e401b806729410586084832b064a0cc2084c30b0d4a0e7457e86d30d9a12e429485b30dda0424305916b24c6217442d8855103a1fbc3fd8813100e212426b84d90dce1b8c8b283d3020a05842e485550a0a43a41fc8773028115568b284b90a0a4a4c1fc81850f9d04260848733021216cc3698afd0a5212e41ce86bf23f6153c3448be70ffa1552344c1090d4a2bf436286d30b6618e429484b90d9a1b0c9bf85c70dc6211c42290c10fce14141f98689161310d429a46898c724dfcaeb825b0962186c34391430d161a2430392010586507c2168029272617622d9c1090b661afc5b6868702122c2431f86d315fa1a94a954b098b66042435f8b09163a2db62a78c20963b2bf436686a50da614a41ce85c90dc645a44234b098a9e307a2d9c6d315fa14a43668109073a1a94b1685b3240a2c7440986e30b8e2c2439995d2963b1a941ce962d0c16475a2aac6bf0aaa30223fec62f0ff92c262aa8c0095fb04242a58afd073a1b4c084916b10aa201c2a78b9b22ca2e1a57ec6bf173d256e7268ee1036a3d424acc04322311d0e1c5874290930f642e685968f9718e487346d3a91a1a94b0f839d0c161f2c36281090da62db437f8855100e212421d838703124092424c55314651f6625e81890a751f2e3628b850a9e04223cfc6830a7516ce36683f50c5e16ca3bed1c720b643ba369d61f0da60e7430581090d8a1a94343854b0e66433c2a78b0b161219bc57e46e98e4e3e02369d61f02120e7436285530a96153c5c9899b22d62154403877d0da6296c8a38a668da706140e18b84821304243628f9f173117a631b939285e3187494b42c58dde1f62084c7cb058a04247cf839d22d6217442d8855103a204c403910d213e30145fe91650a922fa2162c1091f3e0e7435f86a5058a314430582f11f3e1ba430285fd0c360f3c25880c7240219aa178d30522d50b1617889590da604247cf839d058a45ac29e8855108e201c84f92930a9229d40c289e0858b0bc44ac84a709761ba430285fd0c361b4c0848f9f0d7e1a2c34480c70cd6152462385290d9a427c42287e70a0a0fcc24c82c528990bc6374839d0d4a2dc47cf86bf0da62a042fe861b073a12c4063866b05e221248f3879e85e3186c25885fd0d7e3e7c063866b230a181412f82f1101a4592178c4b10c3604247cf839d0b0a1afc352881d0bd2165c58f83cf05e2401a4acc6d31f3e0e7435f8c2b14ca45ac42a880729d6272a424c2e30bbe183c56a82ed2a522c7a374c6e90f973e7c35f8bb08dd33e7c5d3839d1f3e182c345868928ae1a944178b8e8da73e7c35f8bb10f963e7c1ce860b0da6154437485850d4a1a3c37e8855100e21745c7952f087653445bb818129a6527c55490d115e11f2e7cf8ba68da73e7c4d24109963a1b4c35286c5073a3e7c62981090aaa491c5cc47038e6e027c39d41098b9e17242e6830b1816256c4ac8c3907b612ec305870320aa217442d87cb103a1f6c3f7884928a64af426d84d7021203840b19192963b0e742e48f9f189e2c74369855518a6171c7cf839d18520ffc91f8c4098532c7462986d30aaa3e7c8be8c22963b3e7c3628c348da70e742e485c71f3e1b143698c35189e18dc90746d38c360e742e485c71f3e1b0c36286870da630e431b85bf128212c43348b1d182a11049004b1d88760e747cf86c50da6314c8b58855100e451c618854d14de14e40c289d695a7181423946d3873a314c2e48f9f288618ec31b863d18522c74305916b26fa21541308265100e2b4c3698b72a887171c7cf920f818e4dfa900d38d200d47967dd85951f0d401e34586890c0e11dc9fe829120c9) (ReplayFast.packedGroup 6 0x15846844d3f8b02361269ed44500ea04e2643cc871ac534ce348869d009201342924d2f820e050a68ec04724f53436a95870e99af042c8584cd5aa024192234c469261932a602395729947197428d44238b1616342114c878ac2359a339c58f0b1a00d43394baf849a0b248654917848e4cb248ac2cb27e52446021823d0e8d1f7604380aa8da708ec112433385c2574c16e42d981ae038c64342ab9aa2350a100c1b518fd07beadf81cf835e06c463e41a38402068c1c185f90c0207bcae981cf15e20b8448b8d6505da2aa4a6782ab0b122eb46b2869f0d16452a155d4cf0d3e1a2cafe869f2ae6210c1bf420183de080432f868b03de08b455481a3070617e430095d3039e2bc417089a527de31e405091f917050806100954d1b1108062c58baf0b1217245d641ef8b162ebc2c48bad034635940f785c91a9a0eac69e41ef83460e0c2fc860129820b6457881cf9226245c0d183830c021a7c99d838b06de54a451f41a3840235940d181ef0a36162c5d78911122a16245d685f90d3e17cc3458bb12b56182c35785c7298235846a78d2b22d634fc122885d10b62074409948f0b2e07fca5586cb06760cdc371866b065e4f9420b80f902e61d240fa80d9039e3252102c1cf03e907be0d18d5d03de2ec4100c5f303461a2c38682010b8e16245d6822d1552183c8fc8541174e2e0c5cc87dd134908060d1858b175e16249408bac83df068c2c58baf0b122eb494081a30cc2171c2c48bad0d5e182c95c95d305c6244448a8d651ac2353c68d8d2b22d635e412081f710ba218440e87c10b2e0ee420a816501ca1d243ca8225056a0e841ac89a519d606748728c79053a2aa20d1c1ef0cbe08042c48bad0da62ec40f785c7055645ac42e881d291e07fc42f8779122e18042f982ad01362694102811f0666328c1b88b77195253e40d14ca99aca0794a7c8cd49947359465181e50ac216ea651c589175a1b4c5d8916b10c21f046514205934a16245d686d3176207bc2e382ab22d6217440e948f03fe21843e08d650d3e1a2c8218b2f06fa32a41ac93a3040a328ea5583b6840b066c6518ca48403245c2c48bad0da62ec40f785c7055645ac42e881d291e07fc6b2869f0d162aa49538b2f065e18042fc865f298208041728af105b655cc1bf93ef293e343451f83b119ad08062c48bad0da62ec40f785c7055645ac42e881d291e359455486af0cba0814100865f0c16165c43087c10f36530448889151a5e34cc68e83b91a6a07940b280e5082a1d244d2837f0f2a0d64112957f19a91b4e0f7822d0cbe16242c78c0b15520aac3838bad1aca352468b8d3904120b945978af106e61b4a155c1ef0b122eb46b2869f0b1e1a2c1558bb1045a2aa4605914b8656452a155c5c70b122eb4aef81ff0cbe0aaa0f7c58b175e16245d685c903de55345d841ef8b122eb48b5885d103a523c4d28d831aca35341208855100e244448a80c7260a15e42ba8d7f1a0e35dc97e816903de2e9c985914706450aae2c48bad1aca180434f85f30d160aac1958aa92297452c59755fd865e0e02ae9c58b0b1e09341174cd7864e49ccae993ef19ae57660758678aba717e4300858b0b1e0b6c117806f00e607d466a95bf997a06ec64055ab8bf217cc3335573806e163c2c6808f021a00aaaa1c35906f953deaa194f712e91b4e17185f90c0216242c78c0b29820b6416d83a327de073c36954c18b16163c975c251045d332e6608ccb0b62330a6b2cd6525d64bdca2252eba5d60cfa9d4c54d24e54bae9758d6500761a742c4858d25da4ea4a60834500ea01841f5853f07c54ef69de8cfca91b11fc84952fda5fa107c20e8d72a5fb4bf46bf53ff882610446bf44638b1216342314d239aee16c469153bd99de16c4683537d8b16163c9ce4d65a7fe359497585f90d3a17cc345948d018e4df427d84f502ea15d49de548da7fe359497585f90d3a17cc3458667276e05d427d8e6126fb16242c5937d186d4ffe97593a8a77b4edc33453a982fa17e42f993b72752199a6b2d2eb0bf217cc6c48d6502fa4edc9d4c57b0cd135969d492eb1ab64bac6b28d7f1b124ef49ff952b196e134c5cc53ff8d3a1a2c27d84f5063e1c1c1c053bd8bf217cc97582590cd209546bf8d891aca1a74300868b055a4ef427d84f527fe007c97d53bda5d64ef4a958cb6a77b08b419a948ca7534ef497593a91afe36246b283350d3a1a2c65b84fb291b134ca468c3aa7534bac6c4869f0b12163c345822d043a4ea497c554da752356aa9ac31f067d54ae18f88f8aa5306340c790b0aa370b6c1d3550783b60db2a75c43329a9327664e94e38342067464d525384ba494aa6ac25b1db1533e2c4858f2549532619b8840a98317e42c4858d00ee0964af683eaa94316242c5825d294152362c4858b018e5232a50c42d0bb1523661b8c39291a45aa730ce61197152368ec87fe99af3174678828119d9335666a8cd70762333aa28c6cb28a11b4e1d886d319d951c665d8c7f036a333a8b1ccd119aa0a0462d4c9da2c63272a35c06900ca0bdaa29d09b238d512e32f8d5ca88701c40378ed89a8b031c61d4d0d9a5e34341408c649a230f3c27d4ca99a2235141878ca888cf119c1f545158b16163428a8404a84b13a496550f38d3a16242c6868b21e64ecc0be817509f613e49e5c53f07d54df62e48c38a623)) (q (ReplayFast.packedGroup 6 0x16346bb80e50b96424c21090c7128211fc1f58501099e113488b45cb9a86321c05484631aee03940b392fd0b1216346b780450ce631dc01685cb0e8e016c3a5911f0fd21e140f881ad112251141f78071089a029403e849d00f6324c23f80ca9123350c0b38c870152118c3398c770b9635dc07292fd1ade0114016874b0f0a07c40d687470ec616ec26784ef064632dc28093cf268a05bc07f814e8ce735bc0228d43190e02a42318d7701ca059c97e85890b1a4eec2368cb707de00bc26783230e8e4f3c3b18673268633a23c3c1032789172e6a18c870342067465b8ce909de043469e45bb8152158484843e3995a4c8467042818b12163495940a981521a743458c870f0e10a4a2284f91a860a040ce8d7d19ca355c83a8d4907c61b846c143e39a8602a434e868b190e1e1c214944509f206746728d5720ea079433085ba8503277463940c587623192054c787015219746c240a98f0e27742c5858f018a01bc07d822f015103166a18c8f02ce16242c68c870f0e10a41f5844d0d3a1a2ca2284f913ba162c2c783e3299e172c117823518e634e406292f1218e4ffc9918281195234da062cd4313ba1e1c2c4858d190e10a41f58c8f0d16172c639858b20c634542c7822f046a01cc11983e3299e059c226869d288a13e401d810b19ae053403d80c5014a351c66845cb87c62774054cc730472350c4ee94cf191e059c2c4858d190e1e1c21483eb089a1a74345944509f200ec2c5858f005a349497890c727fe34843a380a9223e09ec052807d00f601fc2e590b10266043411091628b97011c64843e3991e27742c4858b2ba60f8c024804d1a66226444b889119964f3c28185cb1aaa31b21f1d5d3190e1e1c21494450b1216341f589dd00760f8c6398d55aba6350c64781670b121634643878708520fac226869d0d16511427c858b005a037469292f1218e4ffc6908747223e029403e807f192232a46724d259a8603740168167190e00ec66b807b014a447c6c18d27083e2442668cd25225d0f8e34e85890b1e08d468583e3043d0a06016858901521d2c13d82810eaa420ca0a8cd09a8f16242c6842907d6162c022803f2086322a69bc02d0b121d2c054875504f60a0403e908319053496643858b21d64ffa647c787191e198469b8d43190e0ec4a508d46991f1a743458c870f0e10a4a2284f90b1216341f5844d13ba31c46a180dd191e447c9dc802d1afe501c9ff8d251aaa2442647c0a500fa01fc6478ca919c535569da9129063e3552a03c78713ba31c49dc93ff1afe35ac0228d4301ba00b42c4858d190e10a41f5844d0d3a1a2ca2284f90076012ca948c8f01de32a45d78ce31a6e01fc12380a529821d5418c940707c554a606e802d0b16163c03e8755045e501e11a824f22524cb29dccc870b1643ae24590928f0f35f46a18d75190e16242c685f313ba17fc23c83eb0842102c1f784cf1ac6059c3c3852d100a501c0728c73005a35b402290eb0492090c6a493b91a2d501e64385890b1a17cc2ff847907d610b46c147879a8635d464385890b1a17cc4ee85ff08f20fac210842d081601dc03a8d631b061e1c1248d490b16163c9dc822f1a15336662f93b918c91e1e2808cd90b12163c3c3802d1a2a087c1938c6699b3501c99147878a02059c07290eb0f0e54a46b6954d19b24c0490a554d81ca07940f881ad0b061ccc82b847f0ab554a66b685010a064fa46644d658a02140c66281dd292527766a18c8708ce2774689c0e51ae92776a948d832afe1624643869d0d16553427c89410d2235b46898ce50ce614946b289dc9a271624643869d0d16553427c89411ada119c6ba957f1ac611346a193c72ae654a497e95bf1a2614043c48c9103ba054a3c4c1b10f11344e6a18c8708ce54a497e954d278e55fc2c485f90be6163c4ee854d0a924c6c6488669107e344a4eec5890b1627742e489daab7f33246b29124aaff321caa6952908ce350cabf95ab99ca066c659557f8bf217cc6ab95f70cd15536aa6833f2a9a0c7c6ab4cd78092335aaa6d5292a9955ce643952900761a742c4858d0d1601d4039806100da51141f583e309f204c48ea954da42a360a88bc41b093a445c29655299a86321c21681e51db2097412d85baa9f306c49fc54d5835e4f92a67c0e301ba318aa60d4c10e8e447c0528c72a7ff4ffc6b5841f1add53060b38159198d523e28183229a4301140218d20a8bb35946b6512982ce432e0b28d469a2b00c40168c5e9a2700fc6a18c870b1606c489481f1056a1e043c3912725fe11fc84990cb21d600c468a93f91a25432e11a90cb1a1544a60d8912928b94f2607293c89a63162c2c787471a160aac41b8d308f1312043c453f3805e00c464f53cf9afe4f3c6b741d181d607429f2c10727554f2e34e869f023a57dc67b508784ba421a732c3271cc94c162c4858d085a4f2ca0f52b388424f2c4a0514b8bf217cc8a552818bf217cc332527b8be617e4332914ba9aa19aa821c4a72125359e0ab95dc9acb35f42818cc89ac71a742c4858d0d160fbc1f5842b09f11d6e078817b03e91be630586af0df102d606d80b50b16424c863847f093a147c3f081ef0eb5358612083229aa315bc6bc44678b12163421484669a9b05b495947258b121634044846d0e4a506a339c049022619ca6a1cd430ac615bc6c24d439a06) (ReplayFast.packedGroup 6 0x350c6438005284a139401e84670b7a002ca6780a902be358c22692cb099e07c40d680c50ec601f40959329016a03fc4118c58818b350c054815f190e001401e84670016533c02c804b0b8e00bc062937d04720fe43a384130af635c2062c03d000a350c0f2800b0af6146a05ac00b1a860314631404b9a8600f400581e5016a328c02540b5807a494c025407da23e1d8c94b80a48097321c00284e51b0500f600585f90be619ac2b38004801700f4643800509ca50946b1844d2596133c6a180a918e6037402c8d6d0016012c6724059884a0012005cd43190e0014272803d18e603742f994251ac617fc23c86611b0602a40af802f001611342098059192201f43aa911f265a24441248d2726fa352202ccc87000a13942f994251ac617fc01e84790cc2360c63980a92596133c6a1803b008e2ebc9478d270a463322025d3430eae1f0a01ecc8708ce00142728d431a2600f4afb8c8708ce002c00284e5284a358c2268d4303ca012c6568c9b025231ec0d881cf0ec2449c3f4878103e2016424e80b5090232aa0e7cd430362321c00294250b1653e497f948d195504a62c78589107e321c00294250096327c2338cad007a57dc9f9800b09ca358c226842b1a8600ec34e869f008e021c5d795f521623284652811d008608dc0b285151956103ca78404b807a57dc643800b000a4b2c26794251a8600ec34e869f0096011c04390b101fe04749ed810382e206b42888152809700f4afb80f30b1e162441f8c8708ce002c00292cb099e10ac6a1803b0096203c09481cf020632ec2c78589107e321c002942501e600ec215880f007a57dc9d1846719c21a7c345832f0bf217fc2c581710a2a01e424c825b049a334c66f8ce909022d42081c10303624f6a0e7cd4302be321c00292cb099e10ac6448c7f191a320c63e82410a2a322c022840f0f0d04a664380052596133c6a1813f039d012e6a1815f190e001496584cf009201340258129039f04049ed81cf040104a6643800509ca50946b1844d1a86330c63e8cbb081e1e2201ec0f30b1e162441f8c8708ce002c002842b007602a409495f5007a203a025cc870502001201ec04d009600f40248d432792321c00284e51ada354c64380052596133c272840f1a2e332469382371acd0a062728d748253321c6a18467025203946a94129990e001496584cf0152002c6a1815f0b1e162441f9425194e04bc3b1876508ce162c15588371aa6512c6a18d5b190e0014a1293f309ca358c226841d122234c49a58c848153321c002942509ca32ca005cc87000a1394a128d430b7a002cafb8c87000a13946ab400b990e001427294252b56350a002cc8701524c14002800b047a16ec9be823926fa342c95c8d1e801700142dd800b0b560c746ad409981da2452005d37d1a1500162dd8c870152118c97e8d430b1216340028d73001613bc9dd817518e24c84671942f1a1e331a005c005050235ac2dd83f91a86321c05484631ae603946bf92fd0b1216349e38caf005e4cb43a387550ec6026426783ef089a11b40058c70813300146578d43278e16ec14083f9190e02a42318d7301ca4bf43c38ce301321c946384099800a350c64380a908c64bf49e38caf1ae603942dd828107f200bc3a387631afe35ac996878503424d249a281f1198e03fc0d68822800b16ec64380a908c64bf414083f91a86059c19a85890b1a001422683ef07d6133c277807502520264339874b06461e14280875d18ae32649f494e303e206b49bc475d87f2059c26783350ce61d1c3b1832300ea1e1c280816711221d740d08c6d0a064fa462c475d899e17e42f9875c9123133c2fc85f318b6538c3aec12f0cd20c2c87940998152321c23192fd0b760a042c68589000a11341f784cf09de04a404c83eb00ea01c41fc8d4302ce1c94a0580ad003e01ec448802f0f0e1d2c1918cdf18fe1d74280850327ea32ec0d6814e912332ac64d8c7b090253e42e5c76107c71fa4250409987f2350c0b38c8708c60264656802f064504a664384631a864f24a0593be800b321c05484631a8622440548c8708c64bf42dd85cb050200141fc8d4302ce0cd444b88990ce604a43a3805b223e1fa43e18463127e13bc0ba84a307c524fe2518cac925f03b4a33412987f2350c0b383350ce6016c3f481289133321c23185890b1a4eec2368cad19561204a058c7a912f02a4643846325fa16ec14083f91a86059c2c4858d005e1d1c02d911f0ec61fa4005812908da0fbc267832309460262094cc8708c6128c637400b8b76350c64381a1014a002c9a28129099e0c2c9d99444800b0fe46a18167066a321c231803b0b12163400284cf288a0fbc031807508da4efc339874700b6447c3f4849d1ad231bc3e183e319c20684052807d20ba3234281928f19891f0e0ce94148ce700bc018802d19b2315a1fcd37d1a4100166a18167190e118c2c48673112e026424e87e5000a15846b840058f864cb400283f90b9224fc29f892e813314046a18167190e118c01d85ff0c0216242c68d69008a140c662816f27d233843c38cad2776335c6b280988f0f066c3c34897990e118c6a1889181a64f249df8087283519ce0b3852d10021f3433980e501c64f246b48d3507fa2ebc69146738a5a201488b93dd1ad10a0664382810151172e6a18167190e02a423185890b16))) (q (q (ReplayFast.packedGroup 6 0x234c09588ce8a2b444c38e44fd80763ee43838fae85b340ec89a903084031854878418b8d5e46aa094c18b120e080409482278d9248944854129844e13f428a851b00d2019c1a383370a4604a4113818b119213f439a82d88a47062c11385150a36148c8a888c28a47080498a89068a37454445f451589fa089ca45837786ee230227ec22722a2234a113c90f09fa089c03480670a2a0c2c1a382090072146c19b8f888a3700e419b8f8e8a2b2414475810926b51446095890c89fb243c095890d22a2230427e82010a221234481887d0712098ca86890a8a230f6c0348067068a23ac01c803b0412108c7c544fd8316241a275cc53213113960338065006a00ec034806b09ca22fc47b8df510f1139601b8039007613941ed8f931d420824093887089cb00dc01a88cf112a02840938da686f718c485e418b8a22145410084fd02121a9427284eb0c2a09ec16f806700d20d1c1bd86fb10aa413c291851b0316108c01a803b1fa63f346f0857508a23f3a291c91f22d223d228ac4fd02121a3c275827b05be0e0413980150026474c9e6836c89fb080427e85110a2a242a28dc2010a2b581c484451185be243a27ec0370076130c29784fa89d70b7c272820109d6454446990c5118e581c2a488ca89d7454446644e587f6241226fc04123851236180832489170824aef43fb8a7e459a100c20107f6244a236c03900761b0423144678412374a1fdc3fb0aa62292231c6170b5910ae7408dcd033e3c12212c1892c15106630891d087f7106421281ad07f6522c8a8837e8833150420c4425883206b41fd890311d60e1c17d86ad0a82243c8ff818310f9108e19b88ea883300dc01d84f7035a0fec3228065006a005400980190ad2423421184fd0d42153c2b38565019611c4192844b08324fc494a8378884700540d68037007613dc846856907f6019400981090d7a153c065841986fa52fa1fdc03700760fec27b84190ace433a20cc03700761a1c34984fc87f70e6401b803b07f61a3c20c86a109f5106634a8573219d0fee13980150026064c1b743f99dfe38cc76343ef9d0654dc78343c1a3023dfa100c20112250b6601b803b1d263f742698feb0aba3f9a155cd9f1cfa06747374281866e52b2100c20105020054009819885031ccc483806700d6152c2998037006a24242948f371d5a380c0cf887c847324840958922844f2434095890e8403244c10092c70e5e08e4100c2730732089c32280150026005c034806b0e42080417082dd045e41e432c865f2ae216fc2488557032508e61cc827322a254fa094c3750251089e322806700ca01a4035910720c20b84100c0152b45073e1ed9030831700dc01d852f09ed04ae35d94a4825309ac31393c2818b586c85340b788420f02054c18d0612527a043c38f070e2bda03ec0db2865016697281092809015e37886f506f9015626f84eb0d45014e1489228809f3004aeb403d8016013c65e803d000a0f3c2ff85f30252331406d8c7d281611cc2bc8ccc809f013c05a803d00a600141e785ff0be611cca058d7501b63242029c563009f00f40058057001601f4667810700b2002c667803d0b12163c0298c8101b2020c678883f0cc233b4ae9804f091602a2027c005001633f41dd8d07009e01540198cef277a07dc00887390faa1e4420c80b7044d01f6005803d010e01f467f4087807a002c06d80e7190233c40298ca9279501f6a2f8d0280b3002c01e801f25f6340a02bccff01b6039c6408cf10fba33da029c0350b1e163468e403d807a002c02980570afa15c4681405781c2002c67f857f1af1014e01e80e100161a4434e80530a4a1524054807c80a700f40058059010e015c0628053197a04a62bb8cc8818b34042bb8d7c80af00141e785ff0be611ec2bb85751a11014e06f80d50016014c02b80050b12162c05a8c8119e233f43308baf0776140c9de83fb17f2310c3e683db100214b205ac5810aee3612043c03d01c2002c03ecd5119fd016601e80e100161a4434f86970b1616343458423283a464467f80771aee17e42f986650af2495490a403d8016317463c857918e5002e02b800501ba035c005803d277e31543308baf18ee318402c8c6d077616c403e8c5928d2316c08381af010e0fec3b993a0810f016463685030aca31c203ec0dd007a002c9df866118ee035c62a8baf18c2016463685b1010e011c947807c810f00142c4858b007225542ca8c5e80fb037401e8c5b0016319c95c803d01ba002c06b8c55175e318462f8005277e198463b859500b231b42d885890b1601f463581b303ba29f203ec2cb281100f600580e5007a4f243ee8d52807b002c06b803d0cc6325202cc48d015100f6a348047006a021c858800b175e19842c78589107e013c069869f007a123c06682b5108601f40548e5b01fe00142c58cbb197e33046618ccb03ee0eec9a68b7300b21e42054c58b0b1a512203ec00b0cc2198c6c44059800a00cc2c4858b03ee165439c818b189100f60058087008e00d4858858f0b1220fc07f92fb0079012e1dd83f6807b002c5d7805300aa034c68b8d2719ca07dc0d7848f019a0ad43c981408017038c07282d9299e34d404392fb1a7100166a180a902be00bc0058c87000a1394a128d63089a4b2c267803d08ce533c2de804b00b202d43c1878500fa318c48b8c6c816b) (ReplayFast.packedGroup 6 0xaec15c8fa080d7390c71f82b71ca901a6263819280cf3a640d08dee80cb01947b183ab1ea101961d895ee80bb0424182833080773f1ca628e0480731edc881874110c214ec2ee86fe806f036c24080c0802f00cc22884150f75004e09488d9002600dc4814013802e004c1c286a7064a0be4a3f95ca806f123400940198c0a11da00ace4905723e72009c8eb050201a40338347002e1acc19b801522d6216c40980190b8e1b94366812900ca004c399854b0a9e154c47180cd126a47f44584019802a0cdc01c803b0e66450200ac3370252019400987330a960054473854f0aa6033449b91fd1169005601b8e9300763f740338015003201ac236852f0a6610147f384d302a23f8449d4017802e243a01ac70d0c4e0de200bc5110e6a005c094805d11d22394354828705be23749b388e0802f1cd402e812900ce00dc034806b002e51ac14382df25360d1c01a8931124e23bc142854b066e14cc7478928806b01a403387350252005ca35929b068e0b7c02e803b00d600d444f888b10ee152c1ed83370a663f6444740358e6a04a400b946b253608b416f861900ba00d401c812b03320a244a2891d0c720dd4158907c85131aa49b3828180ba244a0ccc2df00ba24f41ed891305be24f40338037007601ac140412b8c1a1cd4094801728d64a6c16f86a90b0a019c01b803b00d60e14095893d07b60664140c54b11ea14cc4a581270a523a7a0ccc05d11fe498ca2a412b84ca0174a8682bf128a18d42a78932802f161439a812b006a00e4034806b05120b9400b8619050e0b7cadc870d068204242ec86370cd60664464888b124e24cc85a82ad0c1a18d449e828104be0afe37685ee83331cd414482e5002e186438681090e260a1c095819906ea139446241998d520a2417286190e6a005c386810905be0a1c02e82bf24c60a140cc936711250a0602e8067124a0a042a5842e833300dc01a8015002600ec142819922e50afe01b8eae802f0afc00285430a82161439a812b0de20174009801900d201ac30c95b908960d042e385d9002e18dc49889451272254c303860d221a18d421b86ed04be1d3a1a0c05d0cce36a431c88d4857f150c2a08735025601a403582bf002e176430c86390ccd005e0948017003201ac154c54f0c7e1b542a5840127250a2639a82890a82150c1548619057e18e4174c55f0cd50afe02e893107b62512154c73500763eea144c73500ce00ec0348619050e0b7c3868109068e3ee47d4833711de0f6c47942878a86459a142c523124d08e6084904a810b0bec90c405d80ba243c144838d0c660aa4364958f10d61e84880886f0f82219c3d882e904f604a4a3582e500ba00dc01a812b010a23dca458373112a08e41dc94e5069e20cc06b93631b350216144838d0c660aa4364958f10d61e8488085850c1e0d04042861904c20b9415f886f0f821e6c174827b025251ac0338065006e01a403583b9050e0a1406b83771d12522c0d0887886ef00dc01c803b00d201ac1a783771f7647942278fc9014a16bc3ac4377886a00d401d870708f6221422784fc869f0684abd8e8c85d30aa4aca828885530a2402e82e9069e1864a458377073a0aa49e182e304de19821cec2e900ba0a241a7948b0c3204a428d88bf0d521b24a3583fa86ef0ba4144948b06ee16a445f437785d20aa4a4585ab05c60a24174948b084621021a7c8d30552187417193c3291609bc47d94c912450ba602e837711a61874144805d006a00e436482e9124609bc1b882ad11f60e34ac782e3066e444a174c6c9051218cc02e8037006a00e401d839104ca486438c931925a219d417c82fb108a219c47d87b124960e741a7895711360cd40c183b5076e1b94174819d26c615d21bbc3770b021cd42d3428180d2019c1a38037007623b4140891c8b4f0dd414485a705c616ec330c8ed0d920cdc1c6911325a116ee14485a90b570a2413286330b75169e30c82890c6600d401c82ad1b52097c2e385a70b5616ee43b86c928ee23d22d5c2890b530bec36492188b4f0a2402e823911da1b243548337240a1b922c0c289025251ac02e851b06ee22fc35b86190d920fee19b958f10d2204c37287ff0b8e234431b95b6851304a446c4227824e3d5202ec22700ba11b4483405d80ba16041fd81290512235c45e88e7041204a445e86f7006a00e443a83811ba50a262c088c100ba2434130863307f61bac033806500d201ac8b5870110ba207414480a1089e40c443c4289a2d621743cd83fb04c21844144820911d5017609488d90b020fec226805d0b56184431985a7119e248413085a88b4f16041fd844d00ba16ac30886af0b4e45bc46145a78d5e45b4481405d80ba0054009801908da169a2d5c12911b20c041ce833507f616ac467889510a6028433890e48b570e343198301073a0cd437a83fb0c22089c35786f9262244ac17286d11192234495488ca8b0300dc01c8581021216ac1b8904a8b57240c1fd86110252236c2d588d88b03089c2c086610c6616ec1fd86110d9244aa2c0c6af0d661602330c5bb07f6089c09488d711c21acc23688e722d6215480e86c9214e18c446f88e52356152447145bb825245821fdc227120a0fec48345ab84ca43a22d4c39110c51606479846d11ed14be30b852e8aeb171c6d18d988a5f00e401d85a88a47221409388ee8a37)) (q (ReplayFast.packedGroup 6 0x24947da493faa7e0dfa49ececf038238e249dcf5f1d9606f47814939811202ba00cc5f7003124de18095ea926b3d6c6f6819d1e4507f683181fd051124ce7a28ddd03423a2a498c5f30bfe11ca464c3ab1e850ca6194832c8fbb4e543c888c886531f74194492986b20dfa493cfd107563ec2199c6010665249615e8f9892131bcc08c890929f9248e03b80730a65248609f8ebe923f0ebc7ea491d853e457248bd17b1cea06746d349159b6a06847364913993a3174a718c570336316a483c0550636241a488c4412815243e6d781a11cd524367678f61037a3c1a060c0c100d5242e0d08df885230a44150860692130e6c0c942a5a87a02b2149c2930549241e0bb91cc920b38240d08d92920728b41c48a3e91ff111c24c48f5805613141e648ed808223b2479c3630d45230e47988f487f3230c1fc48fb8bee2b4a47bc1bd1df9230671381b51d750fe61fc88c11c3e0704759435586aa1a8a47acf8d04863fa2479c24104923e52477ce49036e3842476c03f1c3523ae7a381af1dad23a62d48e571ec606d477640d581c2035472e48e581c203946e846d383ee1b4a461c8c1118606e40db8e0c91c7238c47288e781c2036c6c748e59b96035471b48e381ba039406b8d9091c33c2471d81bb1da1237e1298259051123767998f79035e3bca0abc15f02ad236e13a919505b523660da8ebc91af1b64831412f82be423c09745ef808217ba0abc16302ae3b323b1c15902ce39a20ccc763033111de2f985ff08ed235646a8fa9047e3e3246ac241048a3e12469cdc10476370a468c5190b5d233e01f8481081e43d2466c2c91197093411548c9a4d200aa463c6d90a4923164338185218214da3d7ce311dfa06ec76242ab8f5e0aaa461ceb91dfe06d471248c1918206fc0d981bd1c1d23061fc81b1035e385245fc19d033636aa45ec2d1246122d672284811f7922c66ca84811bf5229670584811d49078e12082451f0d001e20a800682a305440f1489f860226521a5c2630c2640941a5489b8312201c82792592045226635c92ba912f18fc855489586ea42b202cc17901f20162449c4bd0a6d22462ff85f909310b76047809505b9223e089949691170f6c552488598a63e7a43ecc4520a62ff23ccc209230e1e649484353830e0d4a43cce711dfe06846dc48779ec23a6c0cd8f2883fb07f4117413f827e45dc0d781b51c5521d62f9870c90e353dc5264863833e067473f48618d6a1ae45b24849808204048e14841806600c40168dd4907f14d421c8537134e0614520482f85a21224303471582120c041b98714904b07acb08481b8d925822407ceaf25ca405a3ffc5c72c111f76181821c8fab154c1cf47cd81a2033c010806f04551f0e90987ea848f091c19144f58d4613d43ddc3cf000905860b0810900e60954a02832c8f3b1cd49c34793871e44640c288490ee91e46184818d06d11e26841878520c51e1e12b825d05111e162e894228f07186431c872f0cc91dce195830304551d961f483eb0d8213e214ac0f5052a4ff4a1a476186da4d3c34f875d86121c8a2f2c0e50dce1b8c17c91148bc317942f091f68cef098421c95590c2a1e7433b4671a1ce049ca9045b18ce219ec2d8475984a60caa3abc683069914c629894d08eab1bc431b90da8b7316e4831474f8dda206a33ac389214e219c3d8873d0dfa19d48194689806200bc344474b90a220948cd4743806200cc35b859a8e4b1bfc84d91468d131fbc3d595230d060c5210cc62304de0dc4a6982190d124f42009c0132bc51c8e0099286896b004c25a4721802640d2383c01324591c06009922a8df3004c84b44c980261322358c0130e451a86009918c8d33004c8c7468d8026462a339c013216d199e009911c8cc3004c88544478026111a31fc013217d131600984c48c5f004c836402b802600aa03cc01300f1188637a81948bdf0574a4745758c6615d223ec63908f9177637995988b77004c34d8309060e09bc94345b1a36214da2d7c69d0d261a6434695308b574f4c38745a9a33207040dc8ed08b4f056c0a043538da20d4a2cfc03112b11606358882e84ff177c13f45758da251ca1fdc60307f5155637a924080fb00fc03e452f8bf630a2291c6330aa9141631885048a371aac93b44db8d6a136a242c62f0909103635c9504809710340254511846e50da27ec10924a11396084923886570424195433182120cc2196c1090659131e084859e891b186c9b944598d6a116223dc6a920f511b6084930e889f08fc9f3442fa8b641fa211c61b266d101630d931287f717dc8f043f78dda1d0a1ced4450c410c4e084935483871bb418940a58da2411200bc18503850036a929518800705740014009864e4e62003c45100121d540528007001a005a1bbc73d0f620bec93c85df06950d3e77c81bb1cc50d1e0d88e1a868306bc77c432f8be217d424c43258d0e1a3429242f982ce059437342bfa1324d7c88642b9abc245c412d84a70c3618ec22094ef08e603cc1e7800521a6437c17b42b1892e124c30342ad86fe0e041ae828982120cba143c16f029a054c2908116850b174c8ab40598026504202ac17700aa016205ec75f0fa202f400683f6850305d48f64229805a03843a4420d83ee08342e482288333105401980e502ca1d1a095c5b114c104a6017802d1b2d033607c86788183) (ReplayFast.packedGroup 6 0x2c025bac26517d230145fe8187097a10ec67846ef8d9a1bba571cf5d1bde0674792435387120d4a2bac1870ae91d5e2a8875690b3031c671909e8e3309941c886330e322154962479f871a2b8a3abc5530eae2ec45ba8ba5030e221460c86310e3b10ec629879f0e391d5e3ab8d311a4e3494b028b6a8eaf1d5c5d38d1f0073061c1e983890072216484d86829a3f2e2468f8b9a9a632f6c5ea8d1d1791349e6918bc49a4b31c45e1445987b611643f8851a9a4757fc8f34d1f8da2344a68ed1471a2b1d0442f92c4858b413c1c2868105891d5e35387569a2718c433a46ef897a061c3778d108eaf46c41a846838eae54221a8c18728f21bec42a8807030e14e429b85ed0d060d422f5c5eb0a7520b606d882d25fd20ee25c883a8ddf0bec35685eb8dde17aa688c187206d342e25e95b499c7171caf044f58d2213d248ac91519c5341e059906508d61184237861b1217023423947bb92163dc22a2c6190de22384055829d0a8a46940468663195e1eec2394cff8c6e1b6a67ec2732b5933de8ef885a99e30e1427f483b8d7220ea677cf771e6206746fe4cedab56340a4abc63d0e9b0bb4136467f9d32255c7ae40ad803e02b462246778cee19fa338c2fb0ce24b0238ec3890e9a1c72674d58f2b22556243cc38926d9218e43c88631b8e066c6d04ce39cf6370c0cf8efa99c30ec46a54cdf94c23d1a061d095018533662fa85fb0cc9121e24395c099af186489e4ccd82be055c7404ccb821254c2644c68b0d3a34440024477800a0f3c23b4c6398c6281a49dcf4f1d060c3c79e44f58d161a7c34e84f48baf332c49d41bd837a395477581bb1e5106f66448e2b037a386a2eac5d70baa01e2214cccd1c5d0f1621483c499a710a4a5d411da69e0d8413c811d005506fe0dc81bf1e0d334620f841b2025333e7848e3b037e3d8a666cefb037e3d2a464cf5311923d22665cccb036606bc7744ccb9e4e06dc75e4cc7836206bc709493d821a00aa311cc87127a5522109c623042533160ae8cc488d703d4235930c998b05a4761446ba45211aa661d0171df2140c8064cbf8a0620e265ec0b72aba431a65dc16702b23bd265bc6d1133924e607a8938996b06d47254cafabce4e5a656c6ad194d0e56656839514952bd635392aa872b0e5457a4cad87265692655c5f705b5329e36493510dc932967678f710a063dea41dc2fb1075328e98a8b5c9943290c52483db14810d2e3d8873d069512ce3089430895f12cc2578078832304340c84c9fa9a6076c9174c9d92de17244b84c8d8c9a3232224c61d0891326e2fa85fb0cd5126631d84a7093245c263acd05033a31d2487c90f1d9d32664a591a70cd524164828e38992b0e348af958e923f003448f8f4e99271b241c482fb2b86409a647c63904d9117622e8c8d8cae181a644c1bf03823afa48fc00d123e54ea642ceb51c4206d477d45bf8c6e174c2df490d990a2432643cc87036e06d472a4c879dd606e470d4c85990a06dc0d78f28990b3afc0d98eea81bf32147a280df1b9d321607180dd1bb92c8e19b8b228933513c24c4c83874e0dba640c4bb226d14c60c3853085eb0bcc17a807898ff0654ab145818c16160263ec63d074931ee85490f898ef186cac04c71a186411c37e4c6fa5b63812635c289070122c66358e92859f4624167435580ae0d541be48a5914a068445842bb85860b3430342b79f460adc15d8e4098db31b463781bd037e3872637ce2d03823b02636ce571dda06ec7954c6b8342379a530ca611d19239e220918887530d5c1d44839907202f43b747639d4a06846fd4755a4e6559234dc11325a90c0e8008ef90382398a02ac30300a916ee34f85ba800f038400343038d1e1a6a118c23106051a2635c86888503043c14043338bf20cca0afc15f0ec51ac607288e68887162c3aa43df88860f7a11ec3630d61083611e820c98cf1acc9004c659cc63e040d88f3898b732d462d8d0498c70e145164c61a21220ca043c38b010d18a69fe862892ab0e1cafc48758d1621d2032c06512aa3eda62fc6f52519241e1d590008c5318a4832469b8d361a7c483490b92163a8a62ec2a320ce01bc10e4c5b8336339a62cce971eb6066c7914303a64e08cc181832a98af518ca6f4c559eee3a9c0d08dfc989303bc8ed4c459f0238140ce8f388393072480d4213842616b2621c0db01ce3912614c02307d92fe6417902e80cf019c7ae4917a5da406a0bec91702fa0cb248bc32d220a0cc245fd15b117e245c73b4035806a1af41be4035806a0df248ac915033a066c6ce4b519e723abc0cf8e04963b13940ca4af7963a3d72569ce071f0606847584a7d9dae06dc7db48f38e5223ca530c1a11bbd27767bc8dff03423aa2274c4e92ba92566238862523c611e422183ec92af066c79246298c520a5c30349559e8e0eb47d541ef83de51c248bc1a11b7d236648b8955036223624aace29035e38624a9c72b0c0d0d3e1a78f3892970b2c8714945928a3c2476881bd1ec525164a28f2b036e3b024a2c1b323e9249624991d6924306c472b48c19c6a23040d881af1c2d238614e94c48dd323843748e2d036a3b02374c1b1035e38721a0c3410dd1245e7658e3703763c0a475c8eb1e210d061a08f3887df245c1f743479e623a9c0cd8f76827f248409f834722ed03067578f8103363ce2035c0c100d6))))) (q (q (q (ReplayFast.packedGroup 6 0x58145c843178b4a0fd201dd1e30f5a2e4c18b803b23f21a3c2588423109e527c36f86810aea576c4348813296900ee3d68b9300762fdc5ae827da0a630f201dd56d16862d84050873f08b209f401d4317972630745a68c1704121aa419b8127296a1ea418b47ad952a2afc5638acb0d721b24294833724ca479a384c04f0a4615443fe820123c61d5c0d68ba708ae113431284b108464fbc3f3884f067e52ac7ef8f171fc6392c20784811059115e22b870917321eb443a4709959a2b2455c91fb1549115e6128b5317d22b0c8298c148403148c02787fd0aa21d5c2a185410e161c2441d88f908ae0804b0291e710ce43048b28b908b4b18c4b02887884031fc43fa82010aea2fdc5ae80a90142049c09d8daa84031b44294919b10d621a43ed87ef102616948138b4316c210dc10047f58c622d5c5f69595066e1ab40508b0b194e31e486f85c70abe33623f8ca95158e2134565445791f2115c5cc8ba10f5b451c40587ef1eaa049c5974457a5de2b445b18c41180a30d40a08529024e0cdc97984370142185426c87f10fea1f6c3d68457079e0bf247ccb8f10fa0fd448d892317ca2d2c0508127066e379c47c8daa924712ec3688923167a1f0e09387c31ea9248e36884392132203440587db0fde204c10085290b4a409c5a7491b96922f8c0508919866e222e19f8de687eb2acc55d8a91157a10e435683f490fb2d34608884d182d21e655a95fb158921d643e8b5e909f51049ef8ec8907702c4059930d11c2566c011802100e201bc3368637043617623fec7350a451fee05895e901651f9e9018473088a420403890648f0b3d14787819d1bb91dae7488f4f034237923abc73521f6076c890414195a22d8c602814118691ce625486190c7656e486c8664858b185413082c48e3b0fbc1ac917e8dd7031c61a46e38142301236fc33716511afe82a86be8d030e3457545238aa2148a2bacb0f16ba565456545238aa610f21fac12707e9146eb0e86c4897312c430d8478887f0bb431e95d6887b10f425c843e832f065c8d044ff871a43ba25cc43d09722e3c68e8ba0897310f46389607170d10fe5d88b8d2c0a2e7a21ecba5174e348c5c4440d818e30521fac5291901054605880b327de007c0368150879302847024385824e32020cbd4fb2ab1013e2a8804e8283414c626404f8aa6065c3ab8385009e2f245ea8bcf0e6a2f6c8b2880b0fde1fec7aa851b1bee049c1e783f516762dcc08495d10f0a2efc8fd8bde809f0e140cb8757009e10340a08bc305ff14c48b242fd8d764ab423141418eae065c1c2804f081a06b4b0286eb1236246439a86ab0a5212e42a195d123c62ccc2118127013632047aa83c9087e10f43f587f505fa0bfc39c87e70ef61dac28381ab02b2050225cc61909762ecc8fd91a1178e347c405440d809e2f2cb028bc0809f2f445e286c90de22f3425c86190e6a10342a190ad23c621d42118bd70a521ff45b98637009d103625c8bb90d5614a48cd88690fde204c26b86e3079e0f6c2e391bd17ad065e2a98196858b4d84aac41978eae0e140cb82c50e6a4a6cae8840d17322e9c0c3952f101a20443cd877b220651ec5c1440d9836308c5618be9030e54e468542c5832e10345c88b870e6a4a6cae886c9058a2b2cac98bf6881b065c368840d09fe12e443c8735253618c408483892bb621ac43488670fde204c3d886810a46536430c851b0b4a222a291c7352ba22df227fc63106161cd4ae883892bb621ac43390c10f6234443408cf129b22fb2206c3890a450b1625d88788387186439a870c832f065c97782c5183630c46208b5f2b9a070ca97812710161fbc3d584d90dbe1032162c71d0aea0b140c3952f101620443d5877b220619c459742c596c60bec41d4197832e13fc1628ca32a5e14c63a0886d23cd0d4e40891030ef6202c3d58670858b18c429841978da2065c16284b9165221e442742c596922d5c31882c4832f065c98a8352879314a488d8cb125ca35ea1a9c2fb12461cd41a9863107120cdc3569007194e0f24563492386a63042427c885169920ee19b884f21cd1c765ad8c350dde3052298c2c5185913fe6078b4b0722305a1c2c2df0ead0b160c3871c832f0b7c0cb82c5160e2c6458687352a5e061c406880b10221e6c3d5877b220619c4570929b2ba22a2ca898afa858b2b9c162838518a645921c2c38918310b165878b0107121cd436886312bb621ac43387b110761a0456f95d125362be4a6c8a86832f0b7c132819709fe1cd41628543237615d41c2853119c62d8a2bacc1b0aea308a162c73509fe248c5ba950f19c60b14ae44ce3824e1ae4a2a492399c62fa22bacb530d9a070a27fcc15186230d468888112206547461a419785be065c2a1873509624dc48dd91e306f2108c286829d2bae19b431b94c3085a176449182510b06074c03543918d92070a0cbc2df0e6a0e4413284ff0aea14c40cb8bf7262a4c5c5ae861525362b2a162d5590c2a0b143cb419787221b44aed8197010a219c3d886810722576c435863316fa5364594929b154515d627f839104ca3494291c197171113fe1c882650aea349c5f58c2d086e061c29184fe9a4f0e443688197010a2fb46748cf09a4b305ca868be48aeb0e446088575181d347e3f788130d761692678cb5725362b1a671cc232a1e305260ccaff032e) (q (ReplayFast.packedGroup 6 0x5241858373032a06b400283cf1a1232e4730812e82932ebc0a492ce82d717cc34581a10e1d05262fc85f302d5001e23b85f30d161c3c60792b9045a180434f800703be07741b7868d06f205240ccd3b70511001e48985f30d161c3c60792b917aa08b434f819906f20a249be8005079e39840034199922617cc345870f181e4ae4300869f0b16163c966836f087a20dc694833d033111de3458c0f0d221a7434f86970d3217cc345870f257208b4300869f08ee0de41b781e1087911de34f8b8f051110f6076822d0c021a7c1b788430e72252a1a1c543045a17e42f994c5016601c40378ed90cd101162b18561008a357211bd3b7065505ae332914b00ea096c1a140458ac22f5c5e3847717d6303c95c8c11179208dc576810d1952238c2a384cf087a05ac9f485010a3e011400280331b02346c6b08d4e887b1a442fc872d0d3a17cc2c7866524f6109c29288ff087908de5e38beb181e304423b8547099e574c95c8bc91632001e0028d7918f208dc003428b800a00cc6848b190515304612c930097d711dc5f54bc7978e304429f8c0f053a03cc66a807524f530462fc85f311c219aa5e3cbeb0bf2303c14e937f229601d49db8bc6981f17e42f9866a97d732242a34baf800a16244c8898d07b62622145c237285106660028d091af2346c65c8ceb1a9e09040cc828a808b01145d78d208ea700146818d7519ca31cc66484510ea52f8e0ef93788bff4ea49cd42379a3608dc69542a5800a0f3c2ff869709ea54041524bc99792432c6804045808a00fc6454bd7800a105420b8d7297ab4f1c8a44bcb8be61a2c2a08d0c979305a40b38cf48087010c0208cc0978f1a7c2c4858f181631aa5e1c54d009d067e6728c73033e32ca5d9c03b03e9007600e806102712e86079805323952e460ca931d21112e3e97b927a8343342465c819b034233acafb8c78971b07540ca4b758c722a2a5b9d2e915152d867958f63033a37ca5afcc9b2b812d56249863b091e513c3354b4f8a42146427247f586fe24fc60487f496970424b004b499e823a1c0d08dda95db076c927464b8c962bb25a0c8dd08363bda59ec02316652cee30b90829667185c30d932b1c7a19b243cc8791ef906462fe86030bee0642578c19d1bb105960b28af0965f131427c46e39c021b8c79a4b25999e06e40d98e2c92a71bd41b28952963331e4684819d19d52c2e364923495f72be4478491b92363c5257cc33714312bc60ad81691d992b9e7638dad033a3ae2570c6c9147d2b5e38590d6958f23740d7930b1e6d2aee78a81af1db906ee6428abb1c5e06ec7614abb836206bc7084ab3891e469a40cc81926b116f62de8d0291ef5184ad1830923a509c65598abb11ee3b1200dc0210036007c1388722958b187431c94c701ea396241cd1dd1071285e01d819493db28544f6959f142d2b0e7b18e9d03363caa55fceb7036a388a55dc1b703663ada559cf531dc606bc78d4a9181a257a40674a8b8cda4d043354a879c9e3b8c0dd8f1a924f19ac33686370bb1248e7038f83033a3cea48dcf4d033a378a3eed5470882431c24c42d185a20ac2015c7dd031e00aa41ccf6d1d0a38ec76891f110723dca47cc35329a123d61ac837888d311a403248f19ea23c640ce8de691630e5c139905886cf541c1b34469885611a4afb8fd28e7f09bc914446991623d42215d1831ea10f1e39f842a857b11a406042a7854e4ff414b83c7005508ce15b8fb71f360af4722422b846608aa142c5f7229908ce142823290fb3b040ce8db090f33cdc0ce8e0290eb1fec8d2884e90d71bc407994c5045a472a427c13d027601b4a10445f88be0f0a426c9271fdd0f0691983c1154919868f79511046511e69a384790cc20dba407c3b11f591ff6a5586c90a351fd613c88f484fb09f499d8af08077153401d415f8dea557a0abc15f02ad0a5e14b82a70c0d05066f681411e451fc619b8b248fdb0cdc56b451b8dbe52ac28d8b228fcf3d840ce8df08f873cd43d6ce01033a3dea3d4ceab03363cd23cfc41b081e402a3abcea303363cba017c02f006239e20abc157199a0574733473f8e7e36940ce8e728e7f06840cd8dba8e231c447ba84171ec91c4620d84151ecd1c260b38cc488af3d6422b8f20859b03cc16694c688f73d4c78d819b1d29118666d8cf9033a31a222bc19d1bd50c5e6f48f1f033a3d5a13ec3890f3d089e20d83228077154c01d405381e6014c2304141833e3a5a01dc5230ffa00ec85693f1009e15443ab9051044e115c0a042278ffa00ec9f890ad20a2013c2a88757044e1864387868f2bd609f418b8b4b16822d5431895fa862f581459e8b4923f62d3a13ec47b1bdd089e3fe803b27e242b4828804f0aa21d5c30c870f0d1e57ac18b822704fa37bc0508be505fe2faa13ecbf704fa2e4a113c6d1044e581425e87c31709089e3688b9310fa18c411387ed0e2d0c5e18b87ac8dc7067c75546818d920cdc17d838926de4cc227fc38d09fe407c9684035806a1c422d2ceab1ef6068470045758b6249d223dcb4301422a520a8d49b25b6054222cc6e315a10fd69d88b508403066c704403b8a460b7c29187fd0402478c02785510eae1c2401d83f503861a9417f84592ada2d2a22cc4bb0da214a4909880f202e205c3f58845005e049c2b28569296a2d3c47890151f0211ec2f243f5970a) (ReplayFast.packedGroup 6 0x3f409a838103c719fc3fd8ae2826b03f41109309026a28f4984846703c50b360c2869683c7000437a855b08fe133c97088bf10f2524c193831f0e121ba446e8b41108223c45aa849511ca12843f288030dc214b449191dd0caa21f40f18041158d04d622d855b09ea1b2409a82cd016209e449f92c507064a0a09ac6c902124b8496288bf10aa138c09a8525203a1c6c38b90f9070618cca53953f088e17dc13987f5228a16dc50944f588ce042496288bf0b12215427181350a4a0e0c80e86c70e35116e22d84778ba62a0222dc58d08b6119ea0580b300da053c374445b8d4e163422d81850ae613d4603860f1571116e22c81eb1ba108862ad863b0c2e1b04acd8221050f4e441c093a68443000436086170b5a1bd498482150e461c1c27d832715c5077e0f587ce81fb1bd42ad92092176526c34c80fd070208847ae8ff31fee37bc22881de84434824110838103020a1c34e86c908cd0a1e1c0806729260434ad18af681fb156c37a920921761a640c0863b2612568c47f828701fa11dc5408a7914ae29cc50086c908721ee43e7845b0b661e5c1d785e688ef4c2423b46978d9e18be3a0886d244d11de86e84768ba71a5c60640fd830203f42c692c510aa201c8598a368b1b163453d4287800242ec904924f050e19b4605941d047216dc2718b1c850f4824952873881fb568c180949b21764824143866d01fa302ca0e85d30c5e04d411c8289249e223c23b42878002568c180810924121bd4952873911d21624143828889eb1bfc42a885f100e1de42eb84f503d6406460247398602493c11c832b026a4eda367c539106a10e45fd469fa1ba23a2233c6a7205a42cc4fe8a7714aa119c512469d94f6582c52c4699800218ec30b92e927d61b049c88b55283a4c2447f43f9874a021c1fc949310c51a5e6288ad50d2307ac0c287ce8d1b296c52f89f720a6287a345c5fd08fa54fa330c0010c3a534c217922e88ef162423b460184e6529c1b781932b460b74177c2e105de08ba2b9d1ab0ae610622fcc9c12c0e26da2f9c9ab2c0e26c22f7d1b11125178eaac89f08bc3061444986c50a7210e45f245d7830a224c362853908722fa42a48bfc8b7b3c0478184511b6516ee084822b02aa138c2c54589a92616222c7d53d107d163652c91ad14e9162e00086f3128a1ba4394940b0d460c6c571458991d225142bfc10d2b4515f60c288708ae7061453a452580021bd427291cc89eb2b3455c91a315a10b3e871800101da0b3a23bc45f032a4b54ad1806706b223a222fc8bf28161ba222dca7914e6527452b443da43a2a7a16bc8d91296175a061c0b3298a01bc06142a180020a82128c67f11c222fa0fec25103f9030ea0580b101660b5c01080c287e71b2437242cda9a624da150d4c505420b321ddd4dd18750d0e45f8ac32816068a115c8bf281608aa19ec9550712258a199c9730cea258a152c0c713ad0a2e4d989b70e9626f2116c0c714dd08ae3748153274a05520f7c001052e555a0efca5703d626fa0d1c3831649068619b8b26833f232c115416b919619820a4c61d0b7502d6046845e80c7116c6694033806649f2022c0db119d00f637a87608067178c2f0400b882217ba003cc5718b100168d289588003001c00283cf0002360c022800b096224c2005c00700c631cc00580070d2e13d46ab952b2429002e0038d7d0d2e13d400580051966134c01e84511a7e35d2000c007000a0f3c01980b512620002019c00b0afe15f4219927a8003002c00380050d2e13d46be841700c631cc05a8d7508a2038425187e50fc61f1488f80330002505c659807f29023392019c00700c600146be84170d2e13d4005803302921f249d8810b199251bc6ab952b064e35241208d168293001c6be80051966067c2698163029102d605a800a82931a5c00384f50d16162c2c481c30b1a2fc45f78bf30d52182c37d885d104e05241f9941d0d9e152c0d14149800e35f400580051ada0eec3e385011a9a5172031c007001617e42f98d5711c23dba005c0070d16070c0058045800e159c6c2403d8b12162c9d6400b807a15ac01e87330346002c022807100ea001c00283cf1262340c6be81670d2e13d40318d0f26420a943a94063800e001465984d300c50116348869f0d2e162c2c6868b23221524201400b8292001c6b68d751a0635f40b3803d0e661a5c27a86910bf21a742f98d0f0a4a05ac33480071a06002c00280330a4601142ad952b257211fc461905682d7197c0038d03001600140198523008a156ca958e6508fe235482b4149800a001c6be803d0e66068c34b84f50bf217cc65984d3029219a40038d6d1aea00141e7893100c603b40798c91112216f424089c28293001c6be80051966134c1e789310d2e13d4a2180638b16018c4da89cf13aa31ec4e94063800e33b498f85bc808b001c6ab40438952156a01ecd85000f001c03185610abe49ea003c55f000e15cc2fc85f3007a53ac332403d8bf217cc99f40078ac6011439a8045068608b42a085f30d161c3c0038bcb181e00f4654932115da0ccca70403d9a1e303cae980430be61a2c38792b9007a2f241168bd72502096c14581ef25ce2512003c0450be61a2c38785410a860d0c0038c0f257205245c69385067a06849678bae829301142f9868b0e1e15042a18343000e303c95c803d02d6))) (q (q (ReplayFast.packedGroup 6 0x308458b8c4b159e10dc31a80b90b0a0b14172846119e5077e0f581850f9e077c18b8a88831718e43798463174a00040f581850f9e2a9c30e907d0fbe1984a4c8b2d1df5053e0dc8eda808b006c399854f0aa6152c022814f14a6295468e8a4e829f18e40a781952afa0dfc647895721c61094a4986e8829f000431c814f0c3a323c4ab907d21c61f7ca4c81550dd1053e2a3814f219e059636a845e829f07ac2a381651eba060486e91cf0b524a2a022c0010e66153c2a9854b0de601140ca814f03162b144ab839f18c62d820c5c001032a18e4379837f15c62e8448b91ca829f07ac0a791072afa0dfc0b5c957073d053e0ca85470c72119c6e2837d06fe4c24925861d191e255c10a866521c60bcc2e385d907a601d40a78426808b1844399854f0aa618e42a580450daa4ba486780290532062c37f885d0f3655644fd91ad13f900a6000861d20fa14bc0b580290042112a14cc1eb0daa151c03b81659eba08ac1c084f109c6524c2c5404580021ccc2a3854f0aa618e42a586f308c6119c0b280450532187483e87df0cc2526457d42998c22154c2a584590dfe21743cd85e282cb255c22f40458002119c0f58dc50a8e118c31c84770c3a323c83e837105321994871905f0fbe1024a4c88410b8e055416b88c1037611440d08b2302ca1b7c6c78dc911a61214213804488ef119c0f58dc50a8e0e0498481550b76473c57688e888cf000431c86f31742472c038806f16e9118e19f86f30c724c2433092ed25ee117ca6b866d04ba2dd2213c2d7118202e42134461a1c65314a70815311822364213c4511b1a362c0d78d8e80ef482485d85e9080201c403b842705ee19b222fc639219e42e41cc869507024c24300445b80021bcc4794459941e46b450642158c22085435386fb10aa201c82785e12a2e2f12212c1950cfe0944136837e862f0c5c2f0418b941e28340c58a1087a70f4c8b58b131636121458843d390ba215441388070bc22c3c4288b14842b2c0457f818b160503f64cf922107a617ca00dc01b0ac203f42a68549042a268a19ed36b21921412199c33d0d922bd495b85db0c22219c19989b9134e1ec439e92ae850f25d44e089e7084a26c210ac9a5042a255c4c2962115ea18444cb42158d4e1b2414386fb1a4621544b3901d242d03f600d89a30036151c2b080fd08b2116c2a8821488b7116419e8af50c220a2e2fc89b8850f184c308897a81fb006c2a3856101fa154422c8215842a05364dd86ff10aa40748f3814c842b185c97491bf0b8e1a9c0a6828b23661e8c8f3414d938e27148d689b281fb006c2a385610ab6116465b80fd13761bfc42a901d2c5103f600086f50c2e4fac360915916aa171c07e8287000203f4360846325d2185c31d86f526120854223872321be1c1c4c294e1029a13ecb1083270b0e2bdc4b844599382279c8d689e088ab27044f389e90316278200dc01b07f31534291424796de31c45b5402ba72a00aa073c38f03d615849138f6310ce43040738957074d039e567912d156d006e0738a3d0036039c12383518a920a366918a30848f039c51f41a98dca091c37340e781ce006a096cd150d89039e28085610a92151c267812d04420a6c4ab95af03522c5c6108951129e300c1c680b9086e1b240f59041090632543888f7d01ce0b9c19d832283530614364828d03510c5e92e801685372e940c281df051b18bc36241df830a2b040ef8be684434b14109c855203a489a0f3c6c90d4e40b4a42412d8a92079c0968c2b18a207a62eb88110efe005c4ab8b1e825b152409681e9180a07ac9628f791ed6217c22887791ba206ac0d3940b023e06048f8851f08bd07a668a85d6825b1a9c09641e78ba604d635381350c221bec42a88070bae2e9a0f1cd230966293a0d4cc2117ce2c140c2843925124a8a09acc051572514c2eb412d98462fa40c284188037006c2a341058a523d5408f83c6814b29bc2948a748037158400d4069a58a215480e96028037156c31d80a50c3a12ac136874d228a006c0ca80690ab604b409a8105062e291c9c18a76826b1634540412d80020e94043812d11c2218c1fc949316aa2b9c66e81af19f504b623d949304e101a6000861d0d82492c92482130baa0df414d828d055611840988722803700042ad863b04da0bcc171874d0c3a1bd40a4826f20fa2d5400d80fd19060604904949900d20434984811309f6087c35293d1249e04b409a88e914f229cca488a14826b1bf447488550d92201c80e958f2166283a096c12d1502311c6288b67163e224c0f58337071620443e083b2825b23a42c640fd8002187437a801b0c7641f413786c12492084c14c8447098a00f408684fa814b156c23f9185099e03f40ca837f025a04d40d48105014a0c2c0f1410594f229cc4428a4a814b04145ec8c3f014a2b3a0d4d2c51e4a19fc5718f5d1fe63fec7fb88552926531420a901d1dce3ecca6a83af10ad04d61bf84770b1a088409a885510be026c40387790bae553c5ed412d8c76185cacd8ae2820b0614367880d101620443ed877b220620245e98bbd17ba2ac436484bd014211542c286a9107a40fc0d381a903d2079c082812d2ab6128218bc6c90d4e581c8168351148908868b586ff154a18546034135826a2f6c22c94f71b6d04d62eb857d0e82217c18b8f1d1b6e45ac2288c0681fb) (ReplayFast.packedGroup 6 0x153c2a580e7016628c2073ca671a3a296a00bc0130036039c29f8185035a005c0ca81eb1e0a152c5cf8529172d005e39980010a7e06140d686f30a9e04bc408877f002e19141cc92c704e6529c883861b0f96516c97594a8802f511c00b8aee81cf004c2a58185025a153c5c3818500d33454449401380262e9400980e700d2006c29f81350a7e06142a4862f025d04d61fc8549026a14c4531413594da4594531412f8d8a4a4c609401381ce004c11083f9146d004e00d80e7025e14fc0098039048d004e0f386a7051a4b7400086c92b3a4b14ac78855100e2b945c28013099a2ea2097c54900d104ae0c2853681cf039c5d840fdaa5a2f3a073c01b00d22e9c2a483f90a7e039c5378a65016702cc96240e78a7e15240c29561030a04b460a40b3a1364592034c01b0ac2148c29f80690166039c6198c3f2ade29e2073c0b30ab611fc22680e714da1b2445c88b714e612ec29486ab24263df480888450bc9039e059818501ce30bc317929281cf18bc44940b38ab602cc35380e714d229c436495e1258a14a467b40e7a2e20b8c0f5838f260e0ee2059c1e700ed02662d8926a80d3148c2ad853f00d20eec8d78a8080d3148c0348c35188255bc53d40698a4601a453a8a6f258a476442c40699a2a01a203bc6c9244a581c5334069830a4a4c4498c30808b0614515401b8036152c02289a3133a265c8d6899e8037006c2a34067871a261200dc0450036019c2a4854d00d20ccc4f289af139225cc364833c80d30a1c4f54067803601144d280fd137e27944ef89af097a0e248d08037a09a4ada00dc0450036268c2b08037134a1b242a696272bfe1c6a01bc9a300d232dc01b88670e361c5c1c18633130a09cc4ab953e806f1cf4815828a8037000400d84ed09c213bc022856100ce063c2a8854d03b60f0c901803700ee317c1c08ad719fe41f203bc18d00560f8403b814d134500de0ea815703b2076c0d684cf0616327c0a888e300d220e40f8812f0f023aa474e8ea51c16449c1c6803680ef11544f540678ac20604022806700ee02642a4833f134a589c3fe8fd68133006c2b084ed09c213bc2ad863b217602cc0b2861d26ba199203bc0010036011403390bb0ac2060437a84ed09c213bc1b183650d461b1c03b85490a421b64a2c833f08fa181c30b8b332656026428d895b193a3fb203bc3a712ae02ca034c9e113d627048d689e680cf000485d92090ac20d2400d84ed09c213bc022889f09ca019c91780690512039ca1d807681cf00041a4889f241242ec272922f00d20a2419a932b26ba4ba436d8549134a516409a92ed219a589c86f862b23b6261415b851480d3000437a93650cda336495285a327d6199486f944d0ab618ac29089a511d201a44b940b5925e0192033d0bb09de2bb411c84fd26ca4bdc1f585a308fa1992022c547008a154c022854b0036011403381950a9e1584277822b00021bcc45f867f016a0dfc14b872b0c8a318c5614067803601142a792030ac213b427084ef0c72077c233814901ce585c0c586950cca488c09580668293000431c84e506021ca4a53922f029254fc96385f7050a1994a7081450331077e31c86d520d216fc2e290cf24d9062e31c85f715ae212a073c0010e52039a0a4c301217604d4336866511be185c10e83eb25ee0a2209ac145047204ae00090bb28b24cac0af40e788b60d5415540b78c7a571a03bd2f707d50116022801b016e01dc09585470ac2255c1fc84ef074a039c2128ac30c5618ec0f18394825701dc05b804500360fe42b0854729a613bc19f8af9085501de05b8561003601dc2a3837f09de19fa073ca59150229ec353857d083101de05b801b0a8e1bd41fc856109de01dc2a4868b117e19fc12880b1016a2cf40f740778ab601dc45f40b787f21584022801b0a8e13bc0ca80b712ae0e9c917833f15f211a205bc00107f242ec90481950c42006c2a384ed09c213bc2b08045293602dc2a4945913ba019c472835d0702493c83892a9169e039c3368ad32372237c41c822f0ec622940958b4881cf0004033835f26564bac325815f21be337c31591cf056e27b205bc3f90167156c0b280b6808b151c0d68045032a158400d84ef0166255c1d28342816706b41bf82ab016202cca62802300e201bc336935d16e618f41d2808708f501de000863b2816566c5d08cbd065d01160228546805304ec09e8027005101162b081ad003601dc09a8549008a0a6c13d80e6808b15241e78c51185607a40224135800213b427084ef0dea15840d6855b0c7604d40c58957029209b416686a305c62c5c36386332081062e0d6855b02ca08ac05bc0b7241242ec9ae83eb0cda121c97b92a501320ab447b416580021bd430b92e916aa431c36d95c10d461814183875c826b000431d86f50ac20f3c62885d710221f04022861d12ae09bc13691450c0e2c7c171842d03d60e2ca01821916ce0cdc1d94045981a011430a8ad480ef158411081eb035a04d44ab83a7245e52ac19f94a31e9501166068c5115aa175c21c80a1213900a603a83e8803700a44d18029132e00a400d854b133e46b44ce4029808a2e04022801b0aa628f4000801b008a1ccc2a3854f0aa6152c37981eb0052065403b85bd158a0dfc77e4077830a4dac5ec40298052433c4ab8164805307ac31c818b0daa4ba4014807703be)) (q (ReplayFast.packedGroup 6 0x279c22f89ad139e26e430c87351302098c30a8393244e4c5c43489c7102645142e38549213e276201bc2d1039e07fc39a85430a820a0c13d929b006e25d44b48963262a257a01bc03703120bf4aa58189136a10e4930880885fb27044eb951f13250a0e141897512d225942758962850700dc0c4828310120e4c3db9533136a25f421c926110650a0e4e089d7267a260a01bc9b1134e26a44aa8037213107fe39a854103fe0a0c53d8a4714d211742a08a69148e27f422d83890a86295430a80a104c6150453486190e6a0424387931714ba56e447085491c0614a4538428383fe065439a85430a820a0c17e929b069a060c1c9873503d63bfc1d2855f12ad0d365e68b3703d6049c19b8f5d1d0a54ac7a842fd8a82150c39a81ff050631fc30c8bb9155e0e3c0f580a11ba23d8c63e959a85072f6c61a94f7050609ec17e95c88507301456881eb089507fe39a85430a820a0c20481ff253610ac2248187069a41cc50e434d830e1cd494d9503101620443a087ab0ef6440c43683892a1e19c41a68a050cfa56ecad98a1e889310ac25d8a1b0892202c2c744498d72049c3f787ab11320f3c2318ca083ff065421581ff148227d40c39293071231820ffc42b03fe314ca8141ff8e6a10ac25d81ff089220342c744498c32042438789f30de21f6c3cd86412ab20f3c6508a09297a18f419382b7117d10ae5218a51030e10e4629853883ff27cc50d905314921ae409380a109764684406880b10221f6c3cd87ab0ef6190496f83cf03fd1026526857d14de2964a66845914de15f452c94cd1022440c3bd880d0f362934a898a0285fb0bec09381eb070e4eba141c1950e6a559a0e7c2d10c321cd42a185410f3a0abc2158283039e25b44c789810d920e3c91383372b2a21a4437898510261f041159609076a171c17195b0839f1cd4157879d13360bf44b2895f12ba4264406880b0e822074409886d039e25bc19b82ff21f210244b3958b12e10bf639a82af133612ec3ce861905fa26244bd92272b2a219c4c290c1161208aa17ec62f21310a0e168842b0a861e74224828305fa106652a882516850bf62a18735055e1e7430c8541083228944fe905314ee414435d821b10760bf220cc42b0f3a07ac36f960e85070b4421584490f3a186439a854309760a0cabc8a1d0d920bfc9098a4f108a1ffc8a242838856150c39a82af0f3a55e423380a1050611a217ec33708310a0e05081270d72414c84c880d101620443ed879b0f561dec32092df079e28e40ffd4bd05fa07fc1d8828288d31cd417f8a1f2b7218ec43585491c0614a45114467897627bc09386b92132202c3f787ab1132136c1e78aa508c70cdc17e44618c5e04aa224c2d10a861e742a0844914a2209459f444985a21e742a0844914d220945ab444985a2150c39a82af0f3a18642a086f108c228844fc80a1066e5654505863d0891118621c81850c5e14e2215c5430a8210ac4d2421ba176482410d442b8e6a0abc3ce8a3f174e10ac21b8b4722321dd440385d6886f06140f594cd10221dec80c8436885710ac5fa445fa5364c544c7445da536116e98a8a2488b30d4c94d8a2a88ab0bec09393ae88970e1c8c942af86ea0aba217c373274e10ba224c2b711150abe9d3862704de44849e885ab00de094c157442fa0a210ba21bd119152d10be23692cc885729bc3488ac8884f06140c38a428833106447844258a5221e220cc8bf2a562b8a209d1a705330b5414c440992d652d44b442d18abe004a000c00105a10fae0008b4e87d300044a943e18002192a1e9c0010fb90f0e0008ac4832300040c842a780020a9a0afc00102bd0eee0008d068773000466b43b38002332a1cac001195d0a46000829086bb00042354355800232321a1c001089101560008054867b00041aa42bb80020aea19ac00108b90cce0008628865f0004a0742f38002531a16bc00117f10b36000891c858b000449242b78002555a158c00112110a4e0008292854b000444b429b8002236a14cc001105d05860008160852b000414a4297800211ba146c00105610a2e0008554850f00045d4426d80021772128c0012395091e0008c00847b0004a27423980025132115c00121bd0856000945a83df0004ab841e9800251920f1c00128ad077e00084e483b300049fe41d58002503208cc00102310666000938a822f000408b418d80024cd20c5c00109b90596000823c82a30004817414d8002422a0a4c00120e104d6000850a825b000483e40b3800210ba029c0010c0d006e00086a28027004c4cf80131346014c009801b0a9e14fc4cd80b31331014e00989a30036004c0299211025900662b0853f0aa2152400c412d8a7e04b2097c6d1097a4e0490986b30d5e21544c689d1106208644be412dac0e27342a48d231385014e009801b0a7e275c02989b1258a2154403952d22ca25d42a889ca80a7006c29f8013054a275c37a853d0ff2211c02985490166272a029c9d7114222744f080190a52141c6fb909f296a06b47be901102b2104c19c96148033000430d855b025a1104a2b863b22e21264974805312820062096c0010c36156c3ee863b00a645c2073c1eb0a523c1200bd5631799004e009855300261ccc00b8a370036004c00b854b0a7e2e4cab78b9a802f004c00b80e70aa628f2073c0130aa6005c009801b0a7e) (ReplayFast.packedGroup 6 0x11c223418b808e18fa09ac047098901e6023807881cf3ffc7bd40958e6612c404a83710c72186c379866b0cca096c07380f705ee33f41cc92c703c6441c0e381cb0cf249540fe82e081cf0c0408486f301ce04d4073809506e24e1c18080470c72186c33284330cd6096c3798247265e062c883855d0bb211e423885a1264a0ab20c5c6390c361994219866b0de60e64a7085330a7e11c4394818a81cf011c9c38012812b011c18081090c3618e437980e7012a155c36b826d0df2132c1c940e78c72575a04ac047060253cc31c861b012a4d3ca69836d033e53840738605276e115c195825305ee12bc9c681450cc9025604a86f30c72186c10a81090e520ac204ac63910964b0c04a91430d264e54883922f060253cc37983d30ab20c921e9c095245e4e5c9ca83010c360f4c192c04701ce53841f293b7080e0cb41ef893c80c312942ad405f87de537c1ac862280930c942ad4047808e018402f845d03e9011e231845d1152011c024813f08ba117c454446388ba45d222fc049008e1584374445d84be220222dc63900a505a60ad816888b312043b644578ba253d2057c0f5015d0ede19b86a70d9a0ddc3df884705f20ed41db9609204e038c20f955083df158c0f7444b8c6e112639a82fc887b15bc7f5431b8d7a070a159c38f16ed0a6e7b189211e5507c6082829b019507568988146838b106c2ce41698476137a081c41b02d21d22080c31b0035013601d8984801f3f1c0ea800f1dae01242938563002d007608981c52499003e7e3800f0abe3f02007c2b31f8a106c0f88e45020210f47a381031f8e005c026801d1f7a133c281800f27550ace2ae8fc683e310f47e3804703dd040621e8f4701ca05640818e8d020229840f887810ed23462080cfc7020207562ae8fc482033a3421e8f4701ca040c7e38d410a4e106c0808f1103aa005c722804d1f7a22d465f41018a4e3a3408080e502060acc0cd8781224a4f6c89385010a0657cc7de93d924063914621847f27ed040e0f2810311d629f45768fb2820707940818049002e3f1a187c10109ce0c3c3b3443d8ac63f1a217ccb51dbd10ae798856b1e71109630c822a881304fc1ac94be87ef0e9c23e82da85233fc49228ff483b3186c220863b22e2076414893968027004c2c1412f93ae273409789ce878f0fb40119396878719143964393842a064a131c24d04c50cee44a82ae85f30be419d83b6839b0dd439a90ad055d012e2078451039a012a168c5630aba0b4208bc11702a90dee1d3836a86a70e2c3be434d886a0d0a082d231020a034218bc2df26b6150c25895d70d76108ca61866d0c6e507c21680230bb201bc83242fd85be1864378935b215a150caeb86bb048e108a141c4bd1135098e993877284bf00ec5e1879d07f108de0f483a08437061c79c40bd81b6120405e41ffa9ee26c42be8bda83df157400b41cf849e191a0cbc633071a1452096c1092911047e30e812c81cf53849528236806f255c0f48489221d005e00b8037133d005e00b855301cd0416049805281cf0b442a18017006e15044d2899b0aa21b244cb837b133100de00b8bc3002e00ec3ce82d0802f04144cf8105006e0b440cb854b032a150c2a08017177229545f68bf70306039a00bc105146e041416880370e62065c2a58195002e047c0c1838703d6464c78284550a522b2c94d8b5c823f0b4401b8197032a1bc42a187310c32098408280170a9615045e881eb0a52115c1e38dcd2a56028448d8aaf066e4a6c59b40178e62150400b410585a2150c0828997020a25841688037020a150408f821b1335047e08281971329041616886f10a8600dc39881970c3209842a581950a82041408f8a51084a294a08fc7310a8615040c281eb1e0a073ca9687752a4e047c45f41cf8a96073a082c2d10de2150c01b8731032e186413081950a8204140c381ef2a06203440883530f361dec881951303fe540c40891030ef620343ed81870872186431c86f103d6549c87e8f0509a6097c2ef8f0108a6014c24d94bb085a1e0a0f7c541146654b43ba9527023e061c2a0843d0e624a6c0f741058a96098c1418a45020a55543f542838a961cc40c281eb299a1f3c40588110fde1dec88c8105155a4a6c59a42638a961cc42a18541148606140f587cf1556157c2a7895717820c5c57942618c720f0cacd421baa3e4cf439889792536261a0ffc9f1253628620f7c541067e1fc448a41cf976a14a45db419785a200dc39885430a82065c4cf8a3716fa0abc2178b9303d62ca40e78aa2832f065c4b082d1032e150c4cb82d10a82150c01b8731055e10bc2a5819703de26144cd861903fe25e413082e50f3226844ce86bb04360cfc19b852905063d34b0c8aba83ff25dc84c880d0a9e1e84958898a832f0b4401b87310a860abc2a581ef0a820bf40cb81ff145e12ec13191a0832f282c52889f914ce12f40cb42fd8a961cc4157842f030a07ac17e834d0f9e2c8488c8775100e224c5bd434d830a0d3440894cd11262ad21a6c77b22322a3217ec1eb030a2a7c3e78b7883df1cc42a190b9258e1c2c85d854f28b207ba141c2e50c2a34b41fb854f1331073e09382af085e414c96f87770f3655645758ba3039e4b1a131c80d0f36556450341ff855e27c20e7c61f0d76086a01bc2d10a86150439a81cf03fe00dc4b689ad139e)))) (q (q (q (ReplayFast.packedGroup 6 0x6b4486894b27c60b2c973849507f60d0a0d5d2f503e902f620780bc834b011c7fe4123820e01040d780e528590486182832a80f305cc03c40fd885206cc0dc8e20814f084c4184081810230da051c1df0745027e0a986e8813b238431280ab088a008c079829d245206641f0854508e642941f6407f80fe27a2015c7910055021e2bb801680ff004c4f3404596ca478c5b3401997be478c5f040138026269401d81950afa00641be80471e45006600989a5007606542be80110a861cd417e863b0c7a0ed41d280871e51004e4d280110b22004c25880190a861cd417e8423062e51b41e394c28033164400886f5002600642588381013e027474c8081024e490c2c08b52803312c400c840480271bd4008826f03c609ec040803b0b22218422681cd0962027c04e8bb10c161bec42a880700260114a688b528027182c37d885f0ef2216c3f784bb024e481c26c83d90a4e004c0f281ab034a01fc0538ea8813f02046a285810819027697293b1002502065ad8081179e275c01d845d14dd02060408b5b0022027437a84671876275c564860b24f2061416c848b10aa0f3c2e388070d8a305430d954718ee0e54af0409d88ce30ec30586f516b6004413789d7007649e45378855030a201c36281e3182902062428a6e80232e6404e83db097600440fc8081136200ec44c81ff2a161faa040c09d07b610e410481f904de028c406880b0e821fbc42f80811c8e027c4f540a3a132027204fc3750c4e467204ec4bb002208240fc8bbf0dea09bc4e0803b14b2061404e91650a760d345f4409d90221dec88c401181fa07e4090859502461fac0088bf51382020625d88988023048c3f587d701fa04842ca81f9040e080c2c9803105f6082413d86b70872004425d92bd1132058c26b845301c2107c4508747223e4f04051808128e9004621c894713ae00ec0c392bd013e29bc229809d083a394c3db87412b6a1b1425f84c107c60042091cb9903f25554827880717ea270477085ed2a89048610585ed0242201c0918bf52a8a2702091c1210416177c0fc82fb01fa1adc5cc85850dda12ec1ed87510dba0baa090c20b04ce09a42ef81f905f603f435b88170eea1e9c112859b0e864a441eb83d113ae251c01d818714de0c5418881230242092439b96250e75082e0fc820b09762de44eb81871dc21edc3a091228417082c0fc8817044a4a444eb95b522123b82112c7a705f62fd436189c0841707e48278ee1138207e48278ee12c26275a104cb83173207e410582092c25082e0fc8b99130600ec82984371405069e1128795045103f60fc86b704162de430680fd18761bec42d881313ae00ec53781850d7e19ecb0440fd84162de40fc846713ae00ec5378bcf030e0bec3068943128e1adc07e81eb070e205c3ba93af0b2e16640d3812302420f5c1e88203040e0274381420b83f2082c4e0803b14b2090c606873522321ddc3ba952d103a2efc95382af1571090e09386b70c161bec19b885b18ce204c33e9608841707e4886881f0fe60f6c25d8899134907e60fc8b46808b00ec022416389760f6c26d816309ad07e63068b5b07b610e447e89010b0a426415f913b2c26203440587410b8e090c20f87db0fde217c22992bd09b6126c07081630e8e1e2c0fc874f0c56082c8b58b6684171cd430c866483f307e413f820a890f0cdc4c344678f3a07b60f6803b133507b62438467039a12cc5bc8735094a1b2430c8b9303da266c67480a1096a12bc0f5863d1442566c48c44b58f9e061451944b38e6a47e42a186bb080a156a233c99b094a18642438b930e6a073419f87f108ce18f421282fd2b3615243ef813b008e5264a5844678e6a0e9c2598b7905fa0c5ca368466896712bc0f686330ced12be56e8825141512962438b93094a12ae02395c4894b275c01d8a6f030a07ac5ad837515921f3c5fa873523f20bf422586bb0c7a30e461b8b0d0b92453a243cb93090e1cbc1ba86f10c72186417e833f0fe22de413085531336011c40c8de506b2028478b818513f11266a7094ae890f1cbc0239370890b00ec4eb4483a59a158438a428b88820a2a23dc6ab0d5a1aa45ac447988d24ec400b43b98c320ee40d4866a88ef524c92f815502a616bc27c84f7004e01d492d446f8d4e4ddc8e3446da96a142484c446b918a2192234c2df25c90ed65328a7b14de28ac47c8a4c85d71ad48da84d685af2eec98a8b4483db2a4c4be8825007627e20d4c0ef05ad038e0f681a8810b1aa4364838905f60cdc3408c93227e02149b7846902ce1ef44228207076a582407185cd05d5117619b838703d64ccc7294059850a016491f42f18c7211720cfc63d292a0c0408482730dea187408f82ed05e251f4108819f048e03a400d88d705b511a617d83890f66454a1d5d00107563faa233c54309621cd49ad82fd062e001434785fd28c60dba231c3df1515117e4b0868d149d117691794d302121bcc30e82b1842a0ac20f7d1e3008f011c0f74013808e004a168c04705a1005e02380168057011c0154059808e016222bc047165d0a9e02382a6823b011c08e4447808e12ba17ac04705e90a9602382a4807b011c01e43e5808e421a1efc04709690f4e02393ec8727011c3904325808e1c1a136c0470e01096e02384c882cb011c0b24253808e1a82123c0470ce507f60238666833f) (ReplayFast.packedGroup 6 0x1af413d844d23c6048c7418e391e8a00bc79e8125024e00fc06c823f02623da4a7f94db0b0504c61ed83d5041d048e04d8627024202b438686bd089a2d2c01d91e3296e1d6cac341218136189c3898375169600ec0ca8b51015b026c313870d0d7a11345a593b10159040e04d86270e1a1af42268b4b03ca040c056c7a5027a04ec03680ac8207026c313871306ea2d2c01d81952b05026e2268b4b01360794081809b03ca559404d81e5188a2d2c08ec7a50d7a5802081d49b10ea0302050cb4b08d2160a04dc10301363e040508b4b06360fd2050cf81020604745a5803b0142113416f91e3296e0fc455291c503d904765a58a16821f071c1814103889a31bc7c040ff832a086a076c6590575037e067863b02a103760ad830e81971bcc13040938e3a537a02ac35700a9024632683348083125c020402187360082043c6b502c5016e2b8808680af0d04486405586ca0472025c33305e5010607682c480530a541ae402183964b0a006d2290775002e1948139004a4a9409040098c2e08f4aae400399ce002c63a8d5918b6341437a86f100ae44440044001800200340c68003001715bc6c3400380024fbc005829d001a063469d80031abe0ebc682400d800600049f7803b245e2f0a005c001001635640c6400b8002000c9f792e31785000e00081e10005002618f8ce11a75000e835818c8003000c0f0800103a23c1c0e68003007624d418f8f17075a3ca2001c1cd2bb2000c00081cd126a002418f8f171e0e0ec478780ed0592032401088cc800700040e6893500120c7c78b83271e160c2c6de8f0719ce49cc75f815900823c340018f3500aa002c23f800d091e3cc2006c00d081e10547978f2d0a260772006c24101ba00b402d859f0fd2028424e400b83ee3afc1208f0701ba0564020800d1e62002c20784151e5e3cb42899202801b15ec79c40039d7e3c341208dbd1e0e03740ac8041005a000c0068f3101de469c15a85110f1e1cec205852b0196469c0118093012203fa006c1f70482106c005c1a7089e0ad48718f0e800736f478380dd1d7e11fc0018028801300046de8f0701ba24d40e692731d7e00b40068023003e024c04891d5026e04ec78b807502ee133c79a800901be012c9398ebf02b2010454880ff1e62089c005850108023cba07fc04119ce002c797942b0806140432185b50646014c20b84651e59037e0e68001001a007c8ea8f1700423c1c46683b10f09002611d8241048a3c3478580091e1d00360008dbd1e0e03740e692731d7e00b400691d5026e04ec78b806d02ee133c06580c91e6a012c11d82451e1a0b24787404b801600a624a8f2e801b00040068f2d284e3cc478382051e6a106c0e680ff004e36f406e8ce724e63afc0ac802d009611fc24a84971e5e140c06f82350052133c09893ab068a06cc78b82450f0900a609e802900ea4d1c1ce40df8836010424f800b089a133c014404b800200347968f07040a3cd40e6810f004e36f406e8ce724e63afc01680cb01be01c4036813d099e13cc00582071e5d003600094271e623c1c1028f35083607346de80dd24e63afc01684510096003406f946f0fc9012e23f84951e5e140c02540df800243dc065878525ea091478b400d9e623cd420d84a2800307340e289352a6a0714a658c75126a00340e680010bea17dc104814312961e140b48cef03e2037c02a850f0ab5037e63a81f1048a252c06f927303fe01043d685830e0a06bc101803102061e5409183a6840f05249f041af8bea17c41938293070105a60e28c750415050e2a48495038a532c10481cd24e607fc2548cef0a9e11fc10681430a0608143d64143881e07140e6927303fe056c0838935001a0e0c0a181af030a373c4a480e102d2081c10990568287103c53a8a7102861dbc3e8941307fa0ef41df91eb21a908367b8819d1bf10006104800084170d546224123856a0b4c3698206800300040e28c75126a00340e68413024607c6393872900aa160a091c1c518ea003409182991565048e0e294cb000200344a58785039a49cc677820b0f5a106c12281ff020e252c06f88bd18ea0e9c16982d5040e07c40298071041a05a409185010921083601683b11b9d048e0ad810702d2048c652420b838a0812000c1c518ea24d400682090a9e0002104c1e10019000600083a9051908162b38c4483bb05dc27441c5801a07340758173040900360e6800d03ba49ca006c209001a07340e887e704161eb410694cb038a0eb46e7420d849e4c02105c00d04120734105831f049e45e2105c00d041207440e68c75123e05dc12682c9241a4dec14f8137041a08e20e2c1cd001a082410581d12996084c0ff8107121a169c3b4815b00820714677866303a2247a109c241048a080c00487848413073449a80eb02e62ecc104800d109a0b241314209839a24d4075800d049e0a0483793d700760c8497c41d18ade082a006c1cd03a20034104820d9786120c1fc400d839a082449a831f29960c9c10182070616082c939890d03fe041c10985a7075a1dc400687950f1a083432f8f7e841307341048319067e243401d8af92995082610481cc842707346f8819d2bb23d82105c1cd188a07460b981d0841305cc0758bb2840f2bc479f42039e7a06746eb41ff9b5e067476741f98ade0fba0e6c3ef0ade2d420d9c1e501da)) (q (ReplayFast.packedGroup 6 0x12c42b6805b02961cd403195c4825b04b44f3416f92562ffc6028b43125a02145dc4063937218645a5802f1f0225841bc80631cc631940dc88f520010586a748fda829f121ca56414b974e052c3ce803b133d052e0a2803b05be04b6096898e828b1cd40a1c047169504ae8f9812a826b12ec235412d97264c544d641258e6a07ba08ed4191852049204bc37300760dd404b9439296e03dc24c81fd0cf2186421290a12976011cac2803e812f0dd41b9812d298a025c08e412d86ea5314088c0472ac90406889871a81fb0dc40d240fba39e0002024c04909f103e61c38283097a550442a929881eb00ec24340ef885203f478981b11c91037e4648fcb075e3e92066c8ef036a053a057c30116d9025e2a08478812b04240804079a412302a039cbdf186e2d941c3818308a9010e02180730a9a2e72021ca3900f2010c5d6407980e6152c5ce407380e628e428089a1009f00ec027879d0a4501ce0218bad00e62eac5d182df172a1ccc023854f26b22d2c5c586a5165610ec2948385134101ce35389a1174606142f7406b830a0e3c2d940598e6a011c017404380b2010c5d54059974601645c5863b05be2e54364844923922dfa02ccba305be2e5436486312aee2682021cba303ce2682015c6490ca6014a010c6f5011e063c04b847d074e03b416d400b805600840058042805715ac180806b00e648fc218807901f201645b6802b065501e603580730ad648fc218827704de09e49c380210016077418081090dea406c97683e504ba0cc410e882b0b421b6c00d8135002e097cac2812280d70c041b340638dea1224077822b01bd00ae12b807880431ccc2a9802b00c6008408687291721008601580210e5248ba010c02b06020cb497694f300c6312401086d50462025449c94d70e52011c03594df1309018e01583010e520da2010c301004203345b6402b8dea0c04084801b005609b41929089034a042431c8657056100ae37a81090602006c31c8095078a00ac1cd922f211249bc9ca872d02c20c4c2fb865d24fd00ae37a81090602006c005802b0bee4ad41b6405d843a04b2015c00b02121bd4015805d02de0cba02ec109012a011c37a83010036002c31c86f50952585c209871f0ada0fa4097811f04f202bc49a813f12c100ae37a81090602006c00584fd02220f2c09780730e6615b480d400b8a96002c180805d06da00ac37a80630332520c8d4821701ea111c98f406381f6002c180805d06da422401585fb00c613f4086819f2711018e64b8344801700ac18080fb028a050c005832b025a4edc12e95b0801703ec0a28143060201741b6802b28d242241d3847d0dea002c954906305b6073c1ef400ba1120e9c23e83010212018c3c482db0726073c9db800a82871bd402e819906020db4844847d074e014ca34814303b207840964145860201741b340fb860201741b386f500ba195c331864d0602422401581a907be0764a8d405d8a9a09cc1d3854d00560c0493783df1722043402e8255065901ce18080fb039e33f202ace51130900ae180810900e601b42b581e50c0a09e413b825304b61b640bc814b005604b467e923f028a07240ba81ab00a9072613781c880570c0408482530db209e413b825b04e609bc302802b03e20cac0e681d083e31b64302806d00e6042497c94d703a348fc0a281ab8a3a0f320bcc1e504e609bc2b5806d03ba07c40e8817502f2535c39f801729be06aa0e8c1e504e60c04137856b09fa0cac0b981d083e348dc0f2c30106ce5794180836d0ad601cc37a94b9025a078431e946905b6196c0cc8215217640820f0c30106da422408486f5058e07ec831882b0db2087408c819e83bb15c42bd8ffc83b3093c125832a83a3073480d41cf84b21d620e4c30106560e5c0e681c906da0c0419581cd09fa48fc12b83df02e6406a0e6c0fb0fed06ce0d9833e838b063437441b3821256220d7c37f0349019e03389a483574e54a4a8301130a416c60f82328347068c14d40c1a4e603020d3c1a7035618ec22441ab834e150c364803b05be1cd401f91e92ada287a0d3c03b147a069c01d8c711461069e01d84410a92069c01c9607161629141438a0c834f00ec3648a2914e60cdc4428a4b088218ec30d822b023e28544298a0082ef00ec5248a27072229aa0b4caf92b1904f60bc813c82c718e4224415b81d615bc01d81f501f252dca1c94af193619b4142844303de1762075c0eb0ade00eca5b943907a604f4a57815902a2003c0238ffd2a86241a0a8c04716a103ae2b7813d01d605440acc0471fd503ae01d856f2be207d4075804706320d3a0a8c03b15f1050e2f88caa827b00ec0d5413980de073a09bcf911fa104c62a981948017508c005412f8de6116a08ecb4b188a0474ab24127951e0b9456c861921c1049696d94190c4a242a008c011180d048e09789d48243005c2c141038282506462c40ddab46023c904810d08ad03660ec94ee815b0dfc04a8380813b17149ab85c0813711248cb946d013900fe5a5803b03da2e4c213960c805f2d2c01d91e30de2113404d86270e261c341ba86bd015a04840c6829d054600bc01f894d01e252dca73875b03ea0fc40b68b93084e38ac7878f0b1e5a39d478b8f351d7e036420b80dc807f040c7c0402f8136189c389812105460a743788b4b0076063405681030e1a) (ReplayFast.packedGroup 6 0x15240178a8114c643248f3402f8a9615242a68745005e42cc87c874110be499c418916b00ca01448f38a1e80a30424180814900a101962a4854d23ce297a028c2192b4e27fa017ca65087614e43a0885f24ce20c48b58a2b1406086453f402d800a01ac032854b0a920b442a685011e7200047318ef9022a00b4017856900e6405c02888b3117622ac17f93e4805f0014280854d00d60b440328ef91e72041c0008e630106152c7c080d727421dbc3af80bb056a0e9c800838d005d01ce79c81070a9a14042b6856901e2405480b80db083605748e0906f06723faa016c00505a23ce40838001022a31145a88e050ada15a40b9802d01aa405480b94af034a106c0ae93ab001e470426782452a563faa035c00500ca0b44034c001069d0196002854d05a203042a5800502da03ac1f5803307464002031c05b00c6153403180a706a1018e00280630a46029c51a4063800a1b44418960710aa407438d85232c45016e002805b15522a9c03280630c622a742a48aa127022a8a032c0050d4e2a9a031c00500b62aa455386a70d92018c54d921b2365018e002805b15521b245538aa300c6186c33a8a99051631c454e4063800a016c5548aa716162a0a02dc9790aa627c40028aa3154e06142a58069154101663998045800a06ba01fc8c901be0eb44074035874621da019c903070e0aca017c38b147d00661c18f81241e0eb49db8fea80270424917816529a500460668ec31c5e07047a54005808e004439a91e30032004c31290ad234a154c2b694b72872001408e829d124d004e00c856900321cd45a582df2762478c009802f29ce52dc1f88033029e119a019c019002200bca1c94b70e6a2d2c0098961130e478c378854b0a9e15b44ce86190c72571440c8927132a0de41c182e3059a0bb417d8435130a572c13287b50f6e1e843a082c10fb2271a017c5530021006600c802f00221cd430c80ca805f058c00840198e6a478c0088019005e18948fc90ad234a1a1c2a990bb249e12b42fd872c805f00442a9854f026242eca2c86190c72057cae2401985be00bc00c8735002600448f186f1006653fc2b285530a96153c4b086191032104c01a9379027d00d639a801300222d2c4c3854b0a9e154c4b091e308f600fc01a94ac807f004c5c989c308ce26a44e68189097a10ec17d86cd0bd500d600987351696121a019c7350026004437885830aa6152c4b08639103200cc1dc8171027d00ce008853308661e0a017c73523c64694211401985be004c00887351696154c4b080a1063204ec00f94270dd1004e0088047028a00ec31c87351032571492784490a9600bc5bd861905be00fc0658c45276215a429486e28023051403180110026006401989870e6a42b40929315132a0dd404d4033897611840d340198026150c16f8011028a049439a81ed007e00ca009c4ab05be00440a28063024a004c00c8b79006600ec21c86c900d622bc5108a43115a02145354033930e26a44e88889111a021200cc013003205144c38011262a265200cc059002600440a2812505ae00640a2803b0022018c0198b31287e2872019c01100c61e4c98a812a8033261c4d38883110e0212009c013132e004c03182df08ce0dd40088019028a049439a803b05fe025c00781270f2600ca009c06305be119c1ba8011028a049439a801300761b248e482ff012e00ceadc845e8027018c16f846700220514092898700261b2419b91c908da25842a689da8027051416f898700c6119c21c8375002218341ed8013101a202c40e87db0fde1a24818910d08a64af40438873083a173c07082ff2271004e16f80632132119a008c14500c6049439a80110026150401a4013802601fc01d8a7f03d601ca008c14500c6049439a82df0026020403f8b6500760cec53f818522321dd404d8807299a004200cc14500c6049439a86f700b6019435e801908ce00cc0098045066e55ac03f40338d92051403286bd003203fc4c3806308ce12ec352805b024a1cd419b95691fd606cc1ba82231f2e0c3401940ff80ca1af400c846700b6051439a956d00c6019435e801908ce016c39a802f028a00ec25d8461034e287200cc0650d7a016c0a28063024a1cd437b801901fe265401d802f032a56a4095c1450076018c0d38a4081ff1cd40928063028a016c03286f70d7a006409580ff007e22244468085130d03fe39a812500c6051402d80650dee1af400c86a501fe261c17d84bb07121b24342412b8d7a04b4095899516721e4c0bb412d807e2742095c12b262a2642095c4bb025605da00cc01301020064022951500fd03fe01d80fe80cb016c0e140638e6a050c03280630296049439a82df1726026c096816f034904b609689e681370b7c39a86f1013505be36486190e6a0de40bc816f154a278caca8175162505e61bc86190e6a263c54a8a2503d613fc56f81758c7a112404b866a82df2a8c19b86c92b2a4d4c40a85c70cca18dc31e8b14813742b42a183170136108a096cc4d16c630148298ad080cb1cd431390a102960cec0318125025a42b42a18423087e1124225829d074a530c336842d124e5004a1c8064825b011c39a86272142052c19d929b024a05bc09640638296049439a805b1696018c313833b214204b4258816f805e05ba031c73500b62d2c0a584b100c600bc20c8c0480c7))) (q (q (ReplayFast.packedGroup 6 0x9ec0024097a38e0b948aa40958ade330a045c00312c102261399230810f06b4939862280330064800408587460a1c1d34005800a02b2041c005024501f6002893e80e70014494406b800a0ab2032c00506fd01460028b9e8093001451e4031800a268a017c00513bd00b6002837c80570014055829d011624fa00dc1371d2d000e2a6854b005a00ac001801b005e08b417f806a805f00145378b9318e229b2001c0050a9a000c0ca8621030200ac2a48a5d005e298a00dc0050a9a000c016856f0ace0b44261801b00a200c40ca933903be0cfa018c005098615340018195005a159c168856f00a24ce40ef84f7249e152c2a48031022601240bf8421000a247c17a83808063493c310803080a3493c310810d20ea00c60c98083123d006e00284cf0a9a000c015802d0ad615bc2b382d10a023fe47ad8ff502ce106c072852d100220143b487d3094201cc0a38ee480070014001802b005a15ac2b7856705a2000471c8f771ef63c1c20d801b1d9e147c0288f7080370014001802d0ade0b442b58f770ace3dec20d80011c72036c783854d005614040ae806527c9000e002854d05a20004015802d0ad615bc2b3854b0a92006c01880030a3e49cc04287570f3e1ea403e8e2b1cea120426a84d114ba298c53285b1243d01f6002819b1c12120452e8a63248e20b2001c0050a021534168802d0ace15bc2b5802b003600c40018001010e01f479a87c31ff2066c04c8eab0a3a145ca9580951fca213c14e939e810f000c75f8ee5033a066c6d78e6b2a563b7c1d880871da901f665d80e500fa026c032c097000a031c20d87e100c901f6002841b01ca34bca6a876f0fa6031c032c4a105fe0192018c00319de0d1c7fa952b1fc60ec40438fbe803700142a682d1000600ac016856b0ade159c2a48501099e130c042803108563bc48078cef068e3fd49f28cd1082e1044801900909e6424c28e801b029a16d404a837d07020c1c15340319976130c26780010a02022428e8005099e026c0cd819d01ca00040188e5f0f863bd47558ff91a5e02543b7875f27aa0e0414e80e71f860cf417384f300fa4012018c00501ca23b420d852d27ca20046d78e1b1dca39ac893809527aa0e04151829d1da63b5401882e7044d026e79a8ebf0836059c0ea40978ed2051a044c09701123cba04bc79f0132059c04b40999cbe3bd422c900a812f14b49f288051c3602f477740858002140428f92730eae0d1c207808903363aac0428e088113103c79a8e2b010b059c29680bd100900ae0f580050a9a0b442a4802d0ade15ac0158085263604fc04d8f771e0e147c0c28f7109022e22042c005010a00ac016856f05a207e4085807e810b001401582d100020014015802d0ad615bc2a5854905a21534042813f01361464290851f24e606fc1a38c5910ee208c0518381054607ac7838f71127606142408b4c810b0014015802d0ade0b442a681f924e604fa03dc005070100ae00280970a9a021415a802d0ad615bc2b382d10056147c34d811324e631540c995a30d621e7c03d809b0b9602fa015c005005615340ca802d0ad615bc2b3854905a20262015c005012e15340ca8621010a00b42b785670a961524168810907d60c040a480a7017600ac04484cb118e03141108c20818b00140f38c27182618b409a4089832a064cad1808900bd00ae086802a8177042492b81330055029e00281950ade159c168840d01ba028204bc0050a9a18840c08085005a15ac2b785670a9615241688097087614e43a0885f10da029c084802b021a046492b86c72b3a4b146a240a780e6065404cc0a1032a140498d94672b4624bc069810d1266055c0498c55121e169497a81b708361dac7418129048a212204bc0050a9a0b44016856f0ad601cc31080850ace152c2a48099021200ac086811924ae1b1c5c986eb0c620e3c06280968057065418086210212052431e82732412064ca4c95a301060b7401582db249e4da40ec822e81330cfc36f80991e9e3b7c08681b52b46026a04cc33f0dbe3f447a7876b249e4c6c6434097800a2e92039c51f0d36044c93987bb18aa568c2408072810b0014042802d0ad615bc2a5854905a2153407d809b012e04fc0df851f24e60d1c04c84810eae3dc204cc00516022c1458381850131025e002854d05a200b42b7854901f6026c042856b0a9606040ca80970a3e49cc34d83eb0f7631542408b01160a2c1c2ba8ada812f00142a6802d0ade0b442a480fb012d0216002802d0ade1524168854d01f6021404dc09b032a01cc050c4090c4501ce9398072813738e409f8e2b24e60802042c0050a920b442a680fb005a15bc2a580b9010a06040c18185027e308c6108bc525420fac43390d116990216002854d05a2152407d802d0ade152c04292730135021600282d1005a15bcacb800505a21534016856f0a9203ec2a5808501370e9c3114085832a1a6c0424097812e188a001c6210005025e2a5854d074d021e079829d0c9e0032042c38b0125020e3278659042901fe000813e80e71a6c482405181b612042e593f8805b00142a482d10a9a00b402881a500fe00740394081800a2cb203fc1a5249e01fc3aa95650afe23a203fd31b0d3623a2039d24f021d01462a6854b0a92014453d8a5d00d70014032cd2314f10146002854d005a065431081810a96) (ReplayFast.packedGroup 6 0xdc00880df01dd004e005804701020cfc00a8013004a302401e95a3116100f601d80671fa9005630e856b0cd1004e005833f010200ec009811f008e09bc32e803d2b42005445880a9054a502a00ad1ef009a019c7d380151222143201ec33f01020a8c9fd847102c2265a009c26f2352004c01e836b01ba253401f403d8dea18740238029004a02cc9a7402984de46a4a4186f50c3a00a41ee82570016087caae804306da00f481480e92b7a0fdc728804e80871bd430e948304de46a401483dd04ae002c10f955d098e010c1cb81d7009e4334728404384de46a430e86f5031a43341fb4013867e002e13786f529a60dc484480fd0c3a002c02c91a9290608440098c9f031a022c08f83dd048e010c05185b92b79022e137837108fa422202cc26f06e24224a6982ed03b6010e1378371211203541d3402d80b2065401681a50086014402c8037011609c418c80968117016404540978ac23162045c727074501de2bc8140809305ec0ad4043805a031201cc0030ab500de01b80390092010c5154049806e00e40248a370d4e01dc0558a1d146246ac2a48a2280ef00dc51b81a712c100e601c8043806e1ccc0238168807328fc364803900921a9c51b8c7114621bf4aba84a910b6204c40d85c7016e281a01cc05b0072010c05280770092184c0724077809220c442d881315c258242e383ff146a28fc03b8049146e1bd435395952356281c517827303c5010e01b8a188073016c03b803700921a9c021800507060e6401c8a048087016c0028337009201dc35383830732025c50340398102025a01bc08b006e00e40218a4480ef00dc5164043809200dc01c86a7008629349c08a468087010c0248a370a9e02f2021c039021200dc02486090c1618443098a4916d2016c81e8a43253a216cae7854b148900e602480390e66153c0d28a3106e202ec309805a807328dc01c81a512c2000c05f80490d4e4e0451a40398dea011c024837112c2016c30986a7146e000c2ad804300ee033406980d90071010e02480b510aa201c42e879b103a28dc353805b0c26010c53a84bd235a14d401c85ed01860ae2021c063009100e60248a5516f61c94b038a310a9e296201bc0390692012450c8043006600dc51f40438086152c51a40438072286445188a70092153c5188005070628dc37783b6807303ac02480390dfa21544038a37008628d48a380ac8087152c01cc0390092029c51f403981c2016c0218961207a0124517902b10aa201c8278a37007203cc51f404381ce0124021916b10aa201c82780f3946e25840c3868307060012073c0430092039c8b540eb8d4e0122070c0eb0e660382075c0491062039e42a904f203a313c51f40e184f60d2402240c3895218ec02486130c3611041f3853f14fe038432f848c814b28ec073804900b640ec42d88130d9658242e3833708de514442a901d0c2628dc05280bd0a9e03ac53f8a7527d60f9c0618a5881d7012402d903b10aa407407940a581d628c42a780a501e718b48578a3481d7012405d959d0149039e024805b0c261524072c0bd146d020636f80f501021ccc0d280e501d6039c0164081810252ac07a8af9090e079c36f40eb866e2c82073caf90c720014017854f0e66186c0238c990fda467c59140e58a9e2c8c0408611218a1bfca5588550a96201c8a381a081c3129c63b904929d9013e2a6804f13090136917804c81bf044ca4c40dda72a48ec18482a481b7158417440d784b204e206ac00f05e1034e399822c805757dc01540cda356491c61840cb8c424e3c08681210cb6194405940c783160a1a020c041059d03162b781a481871ccc8d68a7a817f1ccc51f40bd817a28c405d86ff10aa40748f3808b14e902f63928a30817728dc2a586a70cde28d205ac83100b502b62a78a30815728748628a24814f01dc4b0409b8f5e331c55f40778006013c03b8a3681332604b03897e811301940ef807a80af0d3c96b805680b300ec028c031132a016436480511a26266202cc9a500a21a9c4ca854b0aa626744b0899901f2267a028c05900a2022404a84a912ad025639989a4811326541c486c90d4e19d42ed928480b301643ea800480b326944ca87191309014602c8979132a26941c4834b10ce4ada01bc37710ce4c0c87f9038805f0e64002c02f0e66154c379803707860014022402f8aa61ccc2a5854f2c2e01440178821239e4b5c4a240518e66011cb0b800518c64002017c7330a9606b40288005032900661ac81a4801f1ca4002c54f0e661a5400292bf0aa6003c01794a7003100be0e380b4803309cc32286d505de428a007c0050aa61a5495f82730c8a153c36a92ed28ce529c9ce82e0800b003c002833f25da48bca6b4005808e1b5c39985530d2a153c01780050112003c7f58af9245e538400c40898d3e068a002c5530a9e001436a86d7008e15a496c94b7080e0252007c7330112003c02383aa8113154c976804720de1ccc907405183464b6463640058de61b5c002873300a20e642a98037154101463948733000a1b5c34a854f0aa601440178089150a27ec9058abc81131ccc36b922f067e06847eb4051946a0e2c574402f8112473c1b740058dae00142a98a3500a2267457486a703d60d4a002c0050e6609ec1cc80c30dae2dec34a92bf0302011c1e4802f2c162762002c69529e6)) (q (ReplayFast.packedGroup 6 0x2c00784fd06be15b42b7830100520a2400180f70092042431e800d00161bd4a53821d0c2e4ba48668053004e0b82007c07b0189000e004800d0016000c03d8081008e3f42001c00d0016097c2b6856f0cda0024003800106020a2403c800304be003c2b7861722b2156a004c56d0ade001c006813d060200a492a4007800205cc0e58475008e15bc01b8001003a0c0a002c00f008e097c01b800700020014086801b010d001e1d180050002008c310810d06b20d8c005800908fa48240c98021042a001c0ec861700b9002600c8000800b003437a80010016004c00292ed25ee5104a6f809300e60d7c18e825f006e20a400b91b7007a023c06484a9051a006c06b90bb0c2e046c997876502421964329890f036e0f02002c25f001a0054000800b002613f41af807300d6042437a8017000a000c00d8025023200e436d863b092612540048c0b2106170a00dd2d30001005e01b805f07d600c200ac00d0016004c27e800100e64fbca20806d04be00dc899862280270cfc040807b1fa10036000825f0329000612f80150ac2005c006801329a6003c0008034802f006c00640138ade0052006c01f002e0034032807d0026074c0214013801a00042b78150801b0004022801f00ca003c37a80170002003404882bc801b011c9f7801f00f6019418086f5002e01f4000825f000611f41d3800d00260a84ade92ed056e2cec144401f84be00040178017005a4b6c30d9419011a04bc00f924d27de00dc0159271010a00cc543402d80020102015c017000200ec016836b005600fc33f80438dea03c423e800c807f0004017c047028100ae000802b00ee0aaa015c02d002e0db4184934f00760dac393837b018e11f437a803727de4b6c00693750135005e3028603002e00bc01f802b0bfa17dc02180f71edd010e000804300f601941ad8273009200ac2fe85f71edd012646f82f6808700ac02180010282158c015404381e248a2015c001005601060238c588057010400b85fd0c060004032807b06b609dc13c804305120124058835d00563174af685a1008e23ea024c001008b011c1f740438082019413986050bfa180c2fb800125da535c02580db07dd010600b802f0c0a180c01fc00b03d2003c13e40178002003c01f8041008609cc1b083a7007602bc62c817d002d010e007803f0bfa17dc00083a104ea0b0c06d810280831814301800b046d00fe1ab83a104d60192017c001005e15842b78876805f17f42fb8001008e21dc7f7802f28723dbc07b828f19fa0192017c001008e3fbc43b86050bfa180c2fb81f300962d42000c0470001004e007861b0025000612f9273005e000c007803700fe00fc000856d0ade19b4142803916be42141fb402f84be49cc01b802f00fd005612f8047006e005400192d900d100d60198034807f00040de40159b0e0052018d0dd259100460188041007e0144008800b0131010613d8063002100fe2a680110d920144005805b00222dc4b144011801e2692002c25f000a493c008402386ca0642008c56b0349001612f80370ad651a42b6800524e623a2002c00504be000c0088061290d00462b5856d0221001e01d800f007200b437a836503c618ec254804706b200ec85d80070016526c00895f1009215bc7b78b3309ee45f41488b78802300b437a836503c600ec005949b008e0e0c01b8093063204340114007805a0d640628011007600b437a9463008e537c003810d29c2526407680ca800f001c83b8934805f05cca57402991be1e1c3364023ab46028200ac1ad01820714622400f8aa600dc2a58733005200bc0058023007e010c00794e1013d003e021803f0052003c023802300160014017854b0de601042ff8be311a20ecc0448c59002901063998043007e00a4011804080871ccc002924f034900fe014800b0e6600bc2b694b7287212645ba803f241242ec154403f8e6600a4017854b25b2011c2a78057006d00a62a58733000a18e437980470e5200a42b6839f12ae0112014c19500a200fc2b2802d0212045c0288037005224d40c6809a807f160c25b84b104a23112011c54f005e152c3998639019e438c3e680d100e201bc0368023007e118a020c6e9006d00fe36a809c804f17d40208026807b239c25c402982d60192013c4891935006e005802c80270a5c00d400b8022002c19f8081008e10f2008c00b067e0204009803b0dea011c0018027005200447a74029806e06ec0c694ca802300ec0238011006e0434ad1842e802300dc37a876b29660634008835915f9009e01d831921ba52ca00dd0ed0ab500564c38055264e006a009c00b01020cfc0ac8015007a002c0408987004e18f417683970025009e04a86c9035a013c033929f10d221bc40987c100521ab4373841f10fe009a014c6331959009e43d819705f2554c64a4015801602044c38037007e025436496270d5a0054280871b10d2204c37383f3083e21bc3e0803110fe21ec4cf960f0202484417c80e2802b00f4023800b067e020413786f5002a0c6492f85af02a6055403a80270ab6078c23b8765295a020a00ac03d0ab600fc01e863b04de1bd41a1861d008e00dc005833f010215bc146801503760e9c904923d05da00a201fc00b067e02040ac403d80161bd431c8553005e153c399861d020a00dc4c2833f0102393405c8998802b) (ReplayFast.packedGroup 0 0x11000a0034000800306b20312001c0010396003400080070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27993 : (runProg 6 (evenMask 217) (s27993,get4 s27993 0) p27993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h120 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R (R Z7793 u46 46) u64 64),(R u1 Z4 1)⟩,⟨Z871,Z4919,Z871,Z871⟩,⟨Z1813,(R Z5682 u109 109),Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R Z6874 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1088,Z5056,Z1088,Z1088⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7077,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5260 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R (R Z3183 u30 30) u46 46),Z7299,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z599,(R (R Z4760 u78 78) u109 109),Z599,Z599⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5452 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2500 112),(R Z6686 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3469,(R (R Z7485 u46 46) u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z4942,Z915,Z915⟩,⟨(R u68 Z1848 68),(R Z5730 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),Z6921,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z248,(R Z4047 u78 78),Z248,Z248⟩,⟨Z1118,(R (R Z5093 u27 27) u91 91),Z1118,Z1118⟩,⟨(R (R Z2055 u48 48) u56 56),Z6118,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2944 121),(R Z7148 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z446,Z4398,Z446,Z446⟩,⟨Z1328,(R (R Z5315 u27 27) u91 91),Z1328,Z1328⟩,⟨(R u111 Z2234 111),Z6422,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u111 Z3243 111),(R Z7357 u30 30),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z663,(R (R (R Z4807 u27 27) u78 78) u91 91),Z663,Z663⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5480 u27 27) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,Z6739,Z2602,Z2602⟩,⟨Z3540,(R Z7601 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4967,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R Z5795 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),(R Z6970 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z306,(R (R Z4130 u27 27) u91 91),Z306,Z306⟩,⟨Z1153,Z5146,Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6182,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2980 121),(R Z7187 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4567,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5354,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2386 112),(R Z6492 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z7422 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4848 u78 78),Z722,Z722⟩,⟨(R u65 Z1689 65),Z5532,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6780,Z2661,Z2661⟩,⟨Z3619,(R Z7677 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z5007,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨(R u120 Z2904 120),(R Z7030 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4214,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨Z2167,Z6270,Z2167,Z2167⟩,⟨(R u60 Z3072 60),(R Z7247 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1484,(R Z5391 u109 109),Z1484,Z1484⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z6598 u64 64),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3390,(R Z7457 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u111 Z751 111),(R Z4875 u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1746,Z5586,Z1746,Z1746⟩,⟨(R u53 Z2726 53),(R Z6829 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3689,(R Z7717 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7819 u46 46),(R u1 Z11 1)⟩,⟨Z882,Z4923,Z882,Z882⟩,⟨Z1817,Z5700,Z1817,Z1817⟩,⟨Z2753,(R Z6897 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R Z4009 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),Z5071,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2007,Z6058,Z2007,Z2007⟩,⟨(R u121 Z2931 121),(R Z7108 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4334 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),Z5268,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),(R Z6346 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3203,(R Z7306 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z615,(R Z4787 u78 78),Z615,Z615⟩,⟨(R u32 Z1557 32),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3475,(R Z7512 u30 30),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),Z4950,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z5746,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z6926,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z254,(R (R Z4064 u27 27) u91 91),Z254,Z254⟩,⟨Z1123,(R (R Z5101 u27 27) u91 91),Z1123,Z1123⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6134,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7162 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z461,Z4478,Z461,Z461⟩,⟨Z1335,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1335,Z1335⟩,⟨(R u60 Z2245 60),Z6442,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u111 Z3256 111),(R Z7366 u46 46),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4816 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),(R (R Z5494 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2609,Z6746,Z2609,Z2609⟩,⟨Z3564,(R Z7639 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4973,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R Z5823 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2890 120),Z6983,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z328,Z4150,Z328,Z328⟩,⟨Z1161,Z5156,Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z6218 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7194,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z520,(R Z4589 u109 109),Z520,Z520⟩,⟨Z1447,Z5363,Z1447,Z1447⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z6518 u46 46),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3352,(R Z7434 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z734,(R Z4857 u78 78),Z734,Z734⟩,⟨(R u65 Z1700 65),Z5541,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2668 60),Z6786,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3639,(R Z7687 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R Z5013 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,(R Z5992 u30 30),Z1965,Z1965⟩,⟨(R u120 Z2908 120),Z7048,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4250,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1190 32),(R (R Z5213 u27 27) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2177,Z6286,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7259,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4741 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R (R Z5419 u27 27) u91 91),Z1496,Z1496⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6630,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3422,(R Z7464 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z760,(R Z4893 u78 78),Z760,Z760⟩,⟨Z1760,Z5662,Z1760,Z1760⟩,⟨(R u53 Z2731 53),(R Z6842 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,(R Z7728 u46 46),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7836 u64 64),(R u1 Z18 1)⟩,⟨Z895,Z4931,Z895,Z895⟩,⟨(R u4 Z1827 4),(R Z5709 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),Z6906,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4016 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1105,Z5077,Z1105,Z1105⟩,⟨(R u111 Z2014 111),(R Z6086 u46 46),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2936 121),(R Z7124 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4365 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1310 u30 30),Z5279,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2222 111),Z6366,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3207,(R Z7342 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z646 u78 78),(R Z4793 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1568,(R (R Z5464 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3500,(R (R Z7527 u30 30) u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4955 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),Z5760,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),(R Z6936 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4086,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1127,Z5113,Z1127,Z1127⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6153 u46 46),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z2952 57),(R Z7172 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z470,Z4510,Z470,Z470⟩,⟨Z1339,Z5328,Z1339,Z1339⟩,⟨(R u112 Z2275 112),(R Z6454 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 Z3293 112),(R Z7384 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z707,(R Z4825 u78 78),Z707,Z707⟩,⟨(R u32 Z1623 32),(R (R Z5508 u27 27) u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R Z6763 u64 64),Z2623,Z2623⟩,⟨Z3591,(R (R Z7648 u30 30) u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3866,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1006 68),Z4992,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z5837 u109 109),Z1937,Z1937⟩,⟨(R u120 Z2895 120),(R (R Z6997 u30 30) u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z333,Z4170,Z333,Z333⟩,⟨Z1169,(R Z5171 u109 109),Z1169,Z1169⟩,⟨Z2140,Z6238,Z2140,Z2140⟩,⟨(R u57 Z3011 57),(R Z7201 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4643 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1472 u30 30),Z5368,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6534 u30 30),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3359,(R Z7443 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u111 Z740 111),(R Z4862 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1718,(R Z5551 u109 109),Z1718,Z1718⟩,⟨(R u120 Z2693 120),(R Z6792 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3645,(R (R Z7693 u30 30) u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z5021 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z6010,Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z7059,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4271,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1218 120),(R (R Z5221 u27 27) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2181,Z6302,Z2181,Z2181⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4746 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R (R Z5425 u27 27) u91 91),Z1531,Z1531⟩,⟨(R u112 Z2491 112),(R Z6650 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3428,(R Z7470 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4906 u27 27) u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1764,Z5667,Z1764,Z1764⟩,⟨(R u117 Z2737 117),(R Z6852 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,(R (R Z7744 u30 30) u46 46),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z4937 u27 27) u91 91),Z908,Z908⟩,⟨(R u4 Z1834 4),Z5723,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6911,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z225,(R Z4032 u78 78),Z225,Z225⟩,⟨Z1113,(R (R Z5088 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2026,Z6102,Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4377,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R Z5291 u109 109),Z1317,Z1317⟩,⟨(R u111 Z2228 111),Z6394,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3233 u64 64),(R Z7352 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4802 u27 27) u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1594,(R (R Z5472 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2582,Z6734,Z2582,Z2582⟩,⟨Z3530,(R Z7574 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4960 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5782,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6942 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z301,Z4115,Z301,Z301⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R Z6166 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z7179,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4550,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5334,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6478 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3319,(R (R Z7394 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z713,(R (R Z4841 u78 78) u109 109),Z713,Z713⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5524 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2648,Z6770,Z2648,Z2648⟩,⟨Z3596,(R Z7663 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z5001,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),Z5962,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2900 120),(R Z7015 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4194 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,Z5196,Z1177,Z1177⟩,⟨(R Z2159 u46 46),(R Z6254 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7238 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4705,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R u111 Z2447 111),(R (R Z6556 u30 30) u46 46),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3378,(R Z7448 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4868 u78 78) u109 109),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1726,(R Z5564 u109 109),Z1726,Z1726⟩,⟨(R Z2716 u124 124),(R Z6814 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3674,Z7707,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3988 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z5034 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z6026 u64 64),Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z7068,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R Z5250 u109 109),Z1235,Z1235⟩,⟨Z2185,(R Z6312 u30 30),Z2185,Z2185⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5444 u27 27) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2496 112),(R Z6670 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3456,(R Z7478 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),Z4911,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z6865 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,(R (R Z7759 u30 30) u46 46),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R Z7804 u46 46),(R u1 Z5 1)⟩,⟨Z873,Z4920,Z873,Z873⟩,⟨Z1814,(R Z5685 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2750 117),(R Z6877 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4001 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1097 u30 30),(R (R Z5058 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2001 u47 47),Z6046,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),(R Z7078 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4314 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5262,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6334 u46 46),Z2198,Z2198⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7301,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z602,(R Z4767 u78 78),Z602,Z602⟩,⟨Z1553,(R (R Z5453 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u112 Z2506 112),(R Z6694 u46 46),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3470,(R Z7488 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z916,Z4943,Z916,Z916⟩,⟨(R u68 Z1851 68),(R Z5731 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),(R Z6922 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z249,(R (R Z4061 u27 27) u91 91),Z249,Z249⟩,⟨Z1119,(R (R (R Z5094 u27 27) u91 91) u109 109),Z1119,Z1119⟩,⟨(R (R Z2056 u48 48) u56 56),Z6122,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2945 121),(R Z7154 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z452,Z4414,Z452,Z452⟩,⟨Z1329,(R (R Z5316 u27 27) u91 91),Z1329,Z1329⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨Z3244,(R (R Z7358 u30 30) u46 46),Z3244,Z3244⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5482 u27 27) u91 91) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2605,Z6740,Z2605,Z2605⟩,⟨Z3543,(R Z7604 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4969,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R Z6978 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z310,Z4134,Z310,Z310⟩,⟨Z1157,Z5147,Z1157,Z1157⟩,⟨(R u121 Z2112 121),Z6206,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z515,Z4585,Z515,Z515⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5355 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2388 112),(R Z6494 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z7424 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z729 u47 47),(R Z4849 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u65 Z1692 65),Z5533,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z6782,Z2662,Z2662⟩,⟨Z3620,(R Z7678 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z5010,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z5982,Z1961,Z1961⟩,⟨(R u120 Z2905 120),(R (R Z7033 u46 46) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4218,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,(R (R Z5208 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2169,Z6274,Z2169,Z2169⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7248 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4737 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5396 u109 109),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6614 u46 46),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3413,(R Z7460 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z752,(R (R Z4877 u78 78) u109 109),Z752,Z752⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R u53 Z2727 53),Z6834,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3690,(R Z7719 u46 46),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7823 u46 46),(R u1 Z12 1)⟩,⟨Z885,Z4927,Z885,Z885⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u53 Z2758 53),(R Z6900 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4010 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1102 u30 30),Z5072,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u111 Z2008 111),Z6074,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2932 121),(R Z7114 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5269 u109 109),Z1288,Z1288⟩,⟨(R u111 Z2216 111),Z6350,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3204,(R Z7316 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z619,(R Z4788 u78 78),Z619,Z619⟩,⟨(R u32 Z1561 32),(R (R Z5458 u27 27) u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6714,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7514,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),Z4951,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z5752,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z6928 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),Z4077,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1124,Z5105,Z1124,Z1124⟩,⟨(R u120 Z2066 120),Z6142,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7163 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z462,(R Z4481 u109 109),Z462,Z462⟩,⟨Z1336,(R (R Z5321 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u60 Z2256 60),(R Z6446 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u111 Z3257 111),(R Z7369 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4817 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R (R Z5497 u27 27) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2610,(R Z6747 u64 64),Z2610,Z2610⟩,⟨Z3566,(R Z7642 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4977,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),(R Z5826 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2892 120),(R Z6988 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z329,Z4154,Z329,Z329⟩,⟨Z1163,(R Z5157 u109 109),Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z6226,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7196,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z526,(R Z4590 u109 109),Z526,Z526⟩,⟨(R Z1469 u30 30),Z5364,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z6520 u46 46),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3353,Z7435,Z3353,Z3353⟩⟩,⟨⟨(R u111 Z735 111),(R Z4858 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u65 Z1703 65),Z5542,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6787,Z2670,Z2670⟩,⟨Z3641,(R Z7688 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z5015,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u120 Z2909 120),(R Z7049 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4254 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z5214 u27 27) u91 91) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2178,(R Z6290 u64 64),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4742 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R (R Z5420 u27 27) u91 91),Z1497,Z1497⟩,⟨(R u112 (R u111 Z2488 111) 112),Z6634,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3424,(R Z7467 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z761 32),(R Z4903 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1761,Z5663,Z1761,Z1761⟩,⟨(R u53 Z2732 53),(R Z6843 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R (R Z7729 u46 46) u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7838 u46 46),(R u65 Z20 65)⟩,⟨Z897,Z4932,Z897,Z897⟩,⟨(R u4 Z1828 4),Z5715,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2762 53),(R Z6907 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4018 u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,Z5078,Z1107,Z1107⟩,⟨(R u111 Z2018 111),Z6094,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2937 121),(R Z7127 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4366 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u30 30),(R Z5286 u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨Z3208,Z7344,Z3208,Z3208⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4798 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1569,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1569,Z1569⟩,⟨Z2573,(R Z6727 u46 46),Z2573,Z2573⟩,⟨Z3503,(R Z7542 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4956 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5766 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6937,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4089 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1128,Z5127,Z1128,Z1128⟩,⟨(R u120 Z2072 120),(R Z6154 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z476,Z4514,Z476,Z476⟩,⟨Z1340,Z5329,Z1340,Z1340⟩,⟨(R Z2292 u124 124),Z6458,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7387 u64 64),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z708,(R Z4838 u78 78),Z708,Z708⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5521,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,⟨Z3593,(R (R Z7651 u30 30) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z4993,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),Z5868,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2896 120),(R (R Z7000 u30 30) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨Z1172,Z5186,Z1172,Z1172⟩,⟨Z2151,Z6242,Z2151,Z2151⟩,⟨(R u57 Z3013 57),(R Z7211 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4646 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1473,Z5372,Z1473,Z1473⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z6546 u30 30),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3373,(R Z7444 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u111 Z741 111),(R Z4863 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1720,Z5557,Z1720,Z1720⟩,⟨(R u120 Z2699 120),(R Z6796 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3647,(R (R Z7696 u30 30) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3979 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z5027,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z6014 u46 46),Z1971,Z1971⟩,⟨(R u57 Z2917 57),Z7063,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4274,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1221 120),Z5225,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2182,Z6303,Z2182,Z2182⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4749 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,(R (R Z5426 u27 27) u91 91),Z1533,Z1533⟩,⟨(R u112 Z2492 112),Z6654,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3430,(R Z7473 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u112 Z793 112),Z4907,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z6855 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R (R Z7747 u30 30) u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,Z4938,Z911,Z911⟩,⟨(R u4 Z1836 4),Z5724,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6913 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z228,(R Z4042 u78 78),Z228,Z228⟩,⟨Z1114,(R (R Z5090 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R Z7141 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4379,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,Z5298,Z1320,Z1320⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7353 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z653,(R (R (R Z4803 u27 27) u78 78) u91 91),Z653,Z653⟩,⟨Z1595,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1595,Z1595⟩,⟨Z2585,Z6736,Z2585,Z2585⟩,⟨Z3531,(R Z7577 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4961 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z5788,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6945 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z302,Z4117,Z302,Z302⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨(R u57 Z2089 57),Z6170,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2977 121),Z7180,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4554,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5339,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R Z2320 u46 46),(R Z6480 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3327,(R Z7397 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z716,(R Z4843 u78 78),Z716,Z716⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6774,Z2649,Z2649⟩,⟨Z3613,(R Z7666 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z5002,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨(R u120 Z2901 120),(R Z7021 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,Z5197,Z1178,Z1178⟩,⟨(R Z2161 u46 46),(R Z6256 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7239,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4707,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1478,Z5381,Z1478,Z1478⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z6562 u30 30),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3382,(R (R Z7449 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u111 Z747 111),(R Z4870 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1729,(R Z5565 u109 109),Z1729,Z1729⟩,⟨(R u53 Z2721 53),(R Z6817 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7708 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z3989 u27 27) u78 78) u91 91),Z175,Z175⟩,⟨Z1076,(R Z5035 u109 109),Z1076,Z1076⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5257,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6316,Z2186,Z2186⟩,⟨(R (R Z3180 u30 30) u64 64),Z7296,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4756 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1548 u96 96),(R (R Z5445 u27 27) u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2497 112),(R Z6673 u46 46),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3458,(R Z7479 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),Z4912,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R Z6868 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R (R Z7762 u30 30) u64 64),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7808 u46 46),(R u1 Z7 1)⟩,⟨Z877,Z4921,Z877,Z877⟩,⟨Z1815,(R Z5686 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4002 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1098 u30 30),Z5064,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2003 u47 47),Z6050,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7081 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4322 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),(R Z6336 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3199,Z7302,Z3199,Z3199⟩⟩,⟨⟨Z603,(R (R (R Z4769 u27 27) u78 78) u91 91),Z603,Z603⟩,⟨(R u32 Z1555 32),(R (R Z5454 u27 27) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R Z7508 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R Z4944 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),Z5742,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),Z6923,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R (R Z4062 u27 27) u91 91),Z250,Z250⟩,⟨Z1120,(R (R Z5096 u27 27) u91 91),Z1120,Z1120⟩,⟨(R u112 Z2058 112),Z6126,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z7157 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z453,Z4418,Z453,Z453⟩,⟨Z1330,(R (R Z5317 u27 27) u91 91),Z1330,Z1330⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z3246,(R (R Z7361 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4812 u27 27) u78 78) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u96 96),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2607,Z6743,Z2607,Z2607⟩,⟨Z3550,(R Z7633 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4970,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z5806,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),(R Z6981 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z321,Z4142,Z321,Z321⟩,⟨Z1158,Z5148,Z1158,Z1158⟩,⟨(R u121 Z2117 121),Z6210,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2982 121),(R Z7192 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4586,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5357,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2391,Z6498,Z2391,Z2391⟩,⟨Z3341,(R Z7430 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z732,(R Z4850 u78 78),Z732,Z732⟩,⟨(R u65 Z1694 65),(R Z5534 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6783 u30 30),Z2665,Z2665⟩,⟨Z3635,(R Z7681 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z5011,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z5986,Z1962,Z1962⟩,⟨(R u120 Z2906 120),(R Z7036 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4222 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1184 32),(R (R Z5211 u27 27) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2173,(R Z6278 u46 46),Z2173,Z2173⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7253 u30 30) u46 46),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4739 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z5407,Z1487,Z1487⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6622,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3415,Z7462,Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4881 u78 78) u109 109),Z758,Z758⟩,⟨Z1750,Z5654,Z1750,Z1750⟩,⟨(R u53 Z2728 53),(R Z6835 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R Z7723 u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R (R Z7829 u46 46) u64 64),(R u1 Z14 1)⟩,⟨Z888,Z4928,Z888,Z888⟩,⟨(R u4 Z1822 4),Z5707,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z6901,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4011 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1103,(R (R Z5073 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2010,Z6078,Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R Z7117 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4346 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5276,Z1296,Z1296⟩,⟨(R u111 Z2220 111),Z6358,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3205,(R Z7328 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z637,(R Z4789 u78 78),Z637,Z637⟩,⟨(R u32 Z1562 32),(R (R Z5462 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6715,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z7518 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R (R Z4952 u27 27) u91 91),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5753 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z6931 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4081,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1125,Z5106,Z1125,Z1125⟩,⟨(R u112 Z2067 112),Z6146,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7166 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z464,(R Z4483 u109 109),Z464,Z464⟩,⟨Z1337,(R (R Z5325 u27 27) u91 91),Z1337,Z1337⟩,⟨(R Z2264 u48 48),Z6449,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3259,(R Z7373 u46 46),Z3259,Z3259⟩⟩,⟨⟨Z705,(R (R Z4818 u78 78) u109 109),Z705,Z705⟩,⟨(R u32 Z1612 32),(R (R Z5498 u27 27) u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2611,Z6755,Z2611,Z2611⟩,⟨Z3570,(R Z7643 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4978,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5827 u109 109),Z1924,Z1924⟩,⟨(R u120 Z2893 120),(R Z6991 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z330,(R Z4158 u109 109),Z330,Z330⟩,⟨Z1164,Z5164,Z1164,Z1164⟩,⟨(R Z2131 u109 109),(R Z6230 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7197,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z540 u91 91),Z4599,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1470 u30 30),(R Z5365 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6526,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3355,Z7439,Z3355,Z3355⟩⟩,⟨⟨Z737,(R Z4859 u78 78),Z737,Z737⟩,⟨Z1706,(R Z5543 u109 109),Z1706,Z1706⟩,⟨(R u60 Z2680 60),Z6788,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3642,(R Z7689 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z5019,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨(R u120 Z2910 120),Z7057,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4258,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),(R (R Z5216 u27 27) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2179,Z6294,Z2179,Z2179⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4743 u78 78) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R (R Z5421 u27 27) u91 91),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6638 u46 46),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩,⟨⟨(R u32 Z766 32),Z4904,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1762,(R Z5664 u109 109),Z1762,Z1762⟩,⟨(R u53 Z2735 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3708,(R Z7732 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7839 u46 46) u64 64),(R u65 Z21 65)⟩,⟨Z899,Z4935,Z899,Z899⟩,⟨(R u4 Z1831 4),Z5716,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),Z6908,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4026 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1108,(R Z5080 u109 109),Z1108,Z1108⟩,⟨(R u111 Z2021 111),(R Z6098 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2938 121),(R Z7128 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4367 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1313 u30 30),(R Z5287 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨Z3209,Z7348,Z3209,Z3209⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1573,(R (R Z5467 u27 27) u91 91),Z1573,Z1573⟩,⟨Z2576,(R Z6730 u64 64),Z2576,Z2576⟩,⟨Z3505,(R Z7562 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R (R Z4957 u27 27) u91 91),Z970,Z970⟩,⟨Z1871,(R Z5767 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2822 53),Z6938,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,Z4098,Z281,Z281⟩,⟨Z1129,Z5129,Z1129,Z1129⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6156 u46 46),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z2954 57),Z7177,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z482,Z4518,Z482,Z482⟩,⟨Z1394,Z5331,Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u47 47),Z6470,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7388 u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z710,(R Z4839 u78 78),Z710,Z710⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5522,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2645,Z6768,Z2645,Z2645⟩,⟨Z3594,(R Z7656 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4994 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z5954,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2898 120),(R Z7005 u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4186,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1175,Z5192,Z1175,Z1175⟩,⟨Z2152,Z6246,Z2152,Z2152⟩,⟨(R u121 Z3036 121),(R Z7234 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4674,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1474,Z5373,Z1474,Z1474⟩,⟨(R u111 Z2444 111),(R Z6550 u30 30),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3375,(R Z7445 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u111 Z744 111),(R Z4866 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨(R u120 Z2704 120),Z6798,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3651,(R Z7701 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z5028,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R Z6016 u46 46),Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R Z7064 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4282 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1224 120),Z5233,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z6306,Z2183,Z2183⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7283 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4750 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1535,(R (R Z5429 u27 27) u91 91),Z1535,Z1535⟩,⟨(R u112 Z2494 112),(R Z6658 u46 46),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3451,Z7474,Z3451,Z3451⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4909,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z6859 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3715,(R (R Z7755 u30 30) u46 46),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4940,Z913,Z913⟩,⟨(R u4 Z1837 4),(R Z5726 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6916 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z237,(R Z4045 u78 78),Z237,Z237⟩,⟨Z1116,(R (R Z5091 u27 27) u91 91),Z1116,Z1116⟩,⟨(R Z2052 u48 48),Z6110,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),(R Z7144 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,Z4382,Z436,Z436⟩,⟨Z1325,Z5306,Z1325,Z1325⟩,⟨(R u111 Z2232 111),Z6402,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7354 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4804 u27 27) u78 78) u91 91),Z654,Z654⟩,⟨Z1599,(R (R Z5475 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2598,Z6737,Z2598,Z2598⟩,⟨Z3534,Z7579,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R u4 Z980 4),(R (R Z4964 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),(R Z5790 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6958 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z303,Z4122,Z303,Z303⟩,⟨Z1146,Z5139,Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z6174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2978 121),Z7182,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4558 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5352,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2321 u47 47),Z6486,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3331,(R Z7407 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z717,(R Z4844 u78 78),Z717,Z717⟩,⟨(R u1 Z1672 1),Z5530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z6775 u46 46),Z2659,Z2659⟩,⟨Z3614,(R Z7672 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R Z5004 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨(R u120 Z2902 120),(R Z7026 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4206,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,Z5198,Z1179,Z1179⟩,⟨Z2164,Z6260,Z2164,Z2164⟩,⟨(R u60 Z3060 60),Z7243,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4733 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R Z5382 u109 109),Z1479,Z1479⟩,⟨(R u112 (R u111 Z2481 111) 112),(R (R Z6566 u30 30) u64 64),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3385,(R (R Z7452 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u111 Z749 111),(R Z4871 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1734,Z5575,Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R Z6825 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R Z7711 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7072 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,Z4309,Z384,Z384⟩,⟨(R u57 Z1244 57),Z5258,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,Z6322,Z2187,Z2187⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7297 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4758 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5446 u27 27) u91 91) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),(R Z6674 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3460,(R Z7482 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z851 65),(R Z4913 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5679,Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R Z6870 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R (R Z7814 u46 46) u64 64),(R u1 Z8 1)⟩,⟨Z879,(R (R Z4922 u27 27) u91 91),Z879,Z879⟩,⟨Z1816,Z5697,Z1816,Z1816⟩,⟨(R u117 Z2752 117),(R Z6883 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4003 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),(R Z5065 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u111 Z2005 111),Z6054,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2930 121),(R Z7106 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4330 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5267,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),Z6342,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3200,(R Z7303 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z609,(R (R (R Z4784 u27 27) u78 78) u91 91),Z609,Z609⟩,⟨(R u32 Z1556 32),(R (R Z5455 u27 27) u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R Z7511 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z4946,Z940,Z940⟩,⟨(R u68 Z1854 68),Z5745,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z6924,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z251,(R (R Z4063 u27 27) u91 91),Z251,Z251⟩,⟨Z1122,(R (R Z5100 u27 27) u91 91),Z1122,Z1122⟩,⟨(R u120 Z2059 120),(R Z6130 u30 30),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7159 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨Z1331,(R (R Z5318 u27 27) u91 91),Z1331,Z1331⟩,⟨Z2242,(R Z6434 u46 46),Z2242,Z2242⟩,⟨(R u111 Z3247 111),Z7364,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4814 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2608,(R Z6744 u46 46),Z2608,Z2608⟩,⟨Z3563,Z7634,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4971 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z5816,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R Z6982 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,Z4146,Z327,Z327⟩,⟨Z1160,(R Z5149 u109 109),Z1160,Z1160⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2999,Z7193,Z2999,Z2999⟩⟩,⟨⟨(R Z518 u27 27),Z4587,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5362,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6514,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3351,(R Z7433 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z733,(R (R Z4851 u78 78) u109 109),Z733,Z733⟩,⟨(R u65 Z1698 65),Z5536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6784,Z2666,Z2666⟩,⟨Z3637,(R (R Z7684 u46 46) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),Z5012,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z5990 u30 30),Z1963,Z1963⟩,⟨(R u120 Z2907 120),Z7038,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1187 32),(R (R Z5212 u27 27) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2176,(R Z6280 u46 46),Z2176,Z2176⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7256 u30 30) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4740 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6626 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩,⟨⟨Z759,(R (R Z4882 u78 78) u109 109),Z759,Z759⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u53 Z2729 53),(R Z6838 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R Z7726 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7833 u46 46),(R u1 Z16 1)⟩,⟨Z890,(R Z4929 u109 109),Z890,Z890⟩,⟨(R u4 Z1825 4),Z5708,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4014 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1104,Z5076,Z1104,Z1104⟩,⟨(R u111 Z2012 111),Z6082,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2934 121),Z7123,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4362 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R Z5277 u109 109),Z1302,Z1302⟩,⟨(R u111 Z2221 111),(R Z6362 u30 30),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3206,(R Z7339 u46 46),Z3206,Z3206⟩⟩,⟨⟨Z639,(R (R Z4791 u78 78) u109 109),Z639,Z639⟩,⟨(R u32 Z1563 32),(R (R Z5463 u27 27) u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6716,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,(R Z7521 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3805,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4954 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),Z5759,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z6935,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,Z4083,Z277,Z277⟩,⟨Z1126,(R Z5107 u109 109),Z1126,Z1126⟩,⟨(R u120 Z2068 120),Z6150,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2951 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z466,Z4489,Z466,Z466⟩,⟨Z1338,(R (R Z5326 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u112 Z2269 112),Z6450,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u120 Z3292 120),(R Z7379 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z706,(R Z4824 u78 78),Z706,Z706⟩,⟨(R u32 Z1614 32),(R (R Z5502 u27 27) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,(R Z6760 u46 46),Z2613,Z2613⟩,⟨Z3589,(R Z7644 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3864,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4991,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R Z5831 u109 109),Z1931,Z1931⟩,⟨(R u120 Z2894 120),(R Z6992 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,⟨Z1165,(R Z5170 u109 109),Z1165,Z1165⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨(R u57 Z3010 57),(R Z7198 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,(R Z4641 u109 109),Z541,Z541⟩,⟨(R Z1471 u30 30),Z5367,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6530 u64 64),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3357,(R Z7440 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z739,(R (R Z4860 u78 78) u109 109),Z739,Z739⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u60 Z2681 60),(R Z6789 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3644,(R Z7691 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z5020,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u120 Z2911 120),(R Z7058 u30 30),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4266,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1215 120),(R (R Z5220 u27 27) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2180,Z6298,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4745 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6646,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨(R u32 Z772 32),Z4905,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1763,Z5666,Z1763,Z1763⟩,⟨(R u53 Z2736 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R (R Z7737 u30 30) u46 46),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R (R Z7845 u46 46) u64 64),(R u65 Z22 65)⟩,⟨Z901,Z4936,Z901,Z901⟩,⟨(R u4 Z1833 4),(R Z5717 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6909,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4028 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,Z5087,Z1110,Z1110⟩,⟨(R u111 Z2023 111),(R Z6100 u64 64),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2939 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4368 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1314 u30 30),(R Z5290 u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u111 Z2226 111),(R Z6386 u46 46),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7349 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1593,(R (R Z5471 u27 27) u91 91),Z1593,Z1593⟩,⟨Z2581,Z6733,Z2581,Z2581⟩,⟨Z3527,(R (R Z7563 u46 46) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5778,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6940,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z291,Z4113,Z291,Z291⟩,⟨Z1134,Z5136,Z1134,Z1134⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6162,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 Z2955 57),(R Z7178 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4530,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5332 u109 109),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6474,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3317,(R Z7391 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z4840 u78 78),Z711,Z711⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5523,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2647,(R Z6769 u30 30),Z2647,Z2647⟩,⟨Z3595,(R Z7659 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z5000,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z5958,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2899 120),(R Z7008 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4190,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1176,(R (R Z5193 u27 27) u91 91),Z1176,Z1176⟩,⟨(R Z2157 u46 46),Z6250,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7237 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4686,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1475,(R Z5374 u109 109),Z1475,Z1475⟩,⟨(R u111 Z2446 111),(R (R Z6554 u30 30) u46 46),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3376,(R Z7447 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z745,(R Z4867 u78 78),Z745,Z745⟩,⟨Z1724,(R Z5560 u109 109),Z1724,Z1724⟩,⟨(R u120 Z2705 120),(R Z6802 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3671,(R Z7704 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3986 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5030 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨(R u57 Z2919 57),(R Z7067 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),Z5234,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2184,(R Z6310 u30 30),Z2184,Z2184⟩,⟨Z3158,(R Z7286 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),(R Z4752 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1544,(R (R Z5430 u27 27) u91 91),Z1544,Z1544⟩,⟨(R u112 Z2495 112),Z6666,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3455,(R Z7475 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),Z4910,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5672 u109 109),Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R Z6862 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R (R Z7758 u30 30) u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,Z4941,Z914,Z914⟩,⟨(R u4 Z1838 4),(R Z5727 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),Z6917,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z243,(R Z4046 u78 78),Z243,Z243⟩,⟨Z1117,(R (R Z5092 u27 27) u91 91),Z1117,Z1117⟩,⟨(R Z2053 u56 56),Z6114,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2943 121),Z7147,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R Z4390 u109 109),Z440,Z440⟩,⟨Z1326,Z5312,Z1326,Z1326⟩,⟨(R u111 Z2233 111),(R Z6410 u30 30),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3237 u47 47),(R Z7356 u30 30),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z657,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z657,Z657⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5479 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2601,(R Z6738 u30 30),Z2601,Z2601⟩,⟨Z3538,(R (R Z7593 u30 30) u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4965 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R Z5794 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2843 117),(R Z6967 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z4126,Z304,Z304⟩,⟨Z1151,(R Z5140 u109 109),Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6178,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2979 121),(R Z7184 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z493,Z4565,Z493,Z493⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5353,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2385 112),(R Z6490 u64 64),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7419 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z719,(R Z4847 u78 78),Z719,Z719⟩,⟨(R u1 Z1674 1),Z5531,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2660,(R Z6778 u64 64),Z2660,Z2660⟩,⟨Z3615,(R Z7674 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u120 Z2903 120),(R Z7027 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4210,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,(R Z5200 u109 109),Z1180,Z1180⟩,⟨Z2166,Z6266,Z2166,Z2166⟩,⟨(R u60 Z3062 60),(R Z7244 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4735 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6588 u46 46),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3386,Z7455,Z3386,Z3386⟩⟩,⟨⟨(R u111 Z750 111),(R Z4874 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3686,(R Z7714 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1082,Z5046,Z1082,Z1082⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7073,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨(R u57 Z1245 57),Z5259,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z6326,Z2188,Z2188⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7298,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,(R Z4759 u78 78),Z595,Z595⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5448 u27 27) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2499 112),Z6682,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3467,(R Z7484 u46 46),Z3467,Z3467⟩⟩,⟨⟨Z864,Z4916,Z864,Z864⟩,⟨Z1808,(R Z5681 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2747 117),(R Z6873 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,(R Z7787 u46 46),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27993 ok27993)
