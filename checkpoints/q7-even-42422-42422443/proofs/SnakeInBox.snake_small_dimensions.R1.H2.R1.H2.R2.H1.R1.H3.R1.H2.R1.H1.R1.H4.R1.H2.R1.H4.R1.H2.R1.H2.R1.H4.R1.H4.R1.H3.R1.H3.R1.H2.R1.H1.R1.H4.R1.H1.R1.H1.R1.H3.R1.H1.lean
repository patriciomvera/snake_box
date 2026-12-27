import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 8560226095687728234544) (lf 90117)) (node (lf 2617548835) (lf 10603986974) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 1022425976594284558) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 7231844330904412749838) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 1135002771931168814) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1022435873407041568) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 7969840197942238478356) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 95666572099630) (lf 14027071633) (lf 14027071633)) (node (lf 105015105904783) (lf 963872581281824826) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901283135817486237712) (lf 1022435875286089788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140753864818904) (lf 6493974574551758274586) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 102815008776331) (lf 16912539772) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424645268) (lf 8412697194487219961932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569883) (lf 999883789067042828) (lf 14698569883) (lf 14698569883)) (node (lf 3178773) (lf 7674728328156437577760) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3490127) (lf 1153025970828460092) (lf 1138823)) (node (lf 125906229436579) (lf 1134993975838244894) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1022424877485293588) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1153022669206519822) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 12080382004) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 124809469263908) (lf 13758980235) (lf 13758980235)) (node (lf 13577312604388730732592) (lf 936833390257324054) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182836929063844724740) (lf 1026919680147488820) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 688206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 1022435875822960708) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756220) (lf 7674692296060883664922) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1319061) (lf 138547525812302) (lf 1319061) (lf 1319061)) (node (lf 1515701) (lf 1144052852273938510) (lf 1515701) (lf 1515701)) (node (lf 139652943757470) (lf 7674638245168773726220) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522847) (lf 8560081973902582349860) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1220741) (lf 3440987) (lf 1153030369009254462) (lf 1220741)) (node (lf 15503515811) (lf 138550008840236) (lf 15503515811) (lf 15503515811)) (node (lf 918844288368394372) (lf 124807723646998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 140752387686414) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 86870478979102) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 1026919677798547508) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980293) (lf 846773493613166640) (lf 13758980293) (lf 13758980293)) (node (lf 2056419) (lf 122056796831766) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 638981) (lf 3825410071) (lf 3825410071)) (node (lf 12148170899) (lf 17046683732) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 140754334384208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773386943) (lf 140752387784730) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 34636696870935) (lf 1135026961791287386) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559979) (lf 1144052852273938544) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 1153035863212032012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 7674638259462424887334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335877) (lf 3424615) (lf 1153040265150922822) (lf 335877)) (node (lf 12416524455) (lf 11677728814) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 1022425977399590938) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980484325) (lf 6936696429023057936404) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 11543830572) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 12483035194) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364581849158054887438) (lf 1022424879901212728) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980549861) (lf 936853181466918934) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 786439) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447603) (lf 17046683744) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 7231790286609372577804) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227913) (lf 999895885037305888) (lf 3227913) (lf 3227913))) (node (node (lf 999887088878043278) (lf 138547525812336) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 103916399665325) (lf 1022431474018287628) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 936826793187524622) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 1153022671488221232) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 1153049059767681072) (lf 548871)) (node (lf 12013838499) (lf 138549069316126) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1044959917650018318) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227497) (lf 7674584203072756809742) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 1026916379263762478) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 140754333990944) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 7674728321559367811092) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 102262098362426) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 1044959920737026108) (lf 114912656949392) (lf 114912656949392)) (node (lf 140753059381432) (lf 7674566195271317061658) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 120409073868939) (lf 17046757502) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819259559) (lf 112157703012428) (lf 12819259559) (lf 12819259559)) (node (lf 9224371956382669815962) (lf 6493974566855176880140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 1153030366995988512) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3473749) (lf 999907981544439868) (lf 1204363)) (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1022435872601735188) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 1153024868229808142) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 138550545711156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1022418281623388198) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 747685501624123414) (lf 958515) (lf 958515))) (node (node (lf 10268876947) (lf 12483338298) (lf 10268876947) (lf 10268876947)) (node (lf 97318524526737) (lf 15301640270) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610133) (lf 1022431477910601798) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249050813) (lf 999903581216161818) (lf 17249050813) (lf 17249050813))) (node (node (lf 1220749) (lf 125353251864660) (lf 1220749) (lf 1220749)) (node (lf 12416622745) (lf 1035953265466703956) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 7674674273965792755724) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277089) (lf 7674692301558441803812) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3318163) (lf 999917877283455038) (lf 122887)) (node (lf 2751782949) (lf 94564443078700) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 15235530774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9224444023323630321834) (lf 828743699054903316) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370651179753903570950) (lf 86867861291015) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 9298140896832749518900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1022425978875985968) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 122056931065878) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 688133) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 14362214486) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 127558584352872) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555359906676926) (lf 6936714450018637217824) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551816850382935736334) (lf 8926396512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150620029098) (lf 124803965173772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 5682263785514463297550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 1153022670817132582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335897) (lf 3211625) (lf 8560262142076933308496) (lf 335897)) (node (lf 15637749925) (lf 139649654702126) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1044959918455324698) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 1153009475469443092) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 138550948364346) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1022435875017654328) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 122058944577558) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404369013426501148682) (lf 15301640199) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 99517816152213) (lf 139653278580836) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 720652908340887564) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 7674674284960909033504) (lf 3178765) (lf 3178765))) (node (node (lf 999903581552459918) (lf 94568603549726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 140752723214348) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 6051225688587089690638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7674692308155511570480) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 1153024871048380472) (lf 286739)) (node (lf 55528894341157) (lf 918821192918990878) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 1022401787740766228) (lf 17114325151) (lf 17114325151)) (node (lf 15638257893) (lf 7674593210272011567118) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350187) (lf 9298185929530488422446) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 846766896543399972) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 8560226080294565445652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 98965106835508) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 117661435084876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022424880303865918) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 6936723453919357091866) (lf 1007675) (lf 1007675))) (node (node (lf 1319067) (lf 112157702848519) (lf 1319067) (lf 1319067)) (node (lf 12752191654) (lf 6443139150) (lf 12752191654) (lf 12752191654)) (node (lf 16913219788) (lf 1153009474932572172) (lf 16913219788) (lf 16913219788)) (node (lf 3227927) (lf 1044957170078908448) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3490135) (lf 8560226102284798001212) (lf 1597587)) (node (lf 8412526040113757855876) (lf 11543363628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 124804904730646) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133264657432618) (lf 1153029266276384782) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 918833287546896436) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 1022424878693253158) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974899) (lf 855771894291628054) (lf 974899) (lf 974899))) (node (node (lf 10256524826167014998022) (lf 102263507550266) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318457409680) (lf 17046683726) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 972891875365814352) (lf 1761367) (lf 1761367)) (node (lf 69826975227967) (lf 7674737332057157451802) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302559) (lf 1026938371845161046) (lf 1302559) (lf 1302559)) (node (lf 33539064422427) (lf 1026940568519573594) (lf 33539064422427) (lf 33539064422427)) (node (lf 811075) (lf 999902480764993548) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 7674701308757696561188) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171591) (lf 3473761) (lf 8560181070686570725444) (lf 1171591)) (node (lf 3288670245) (lf 810743595673223214) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 17181925398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 122055722975252) (lf 7584194637) (lf 7584194637))) (node (node (lf 6420178585566483398790) (lf 86870479208478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 1135006070466150452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480325) (lf 1022435874480783408) (lf 15906480325) (lf 15906480325)) (node (lf 8389566549) (lf 140749299908630) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780629) (lf 14362386518) (lf 10805780629) (lf 10805780629)) (node (lf 33538930286613) (lf 126458467762266) (lf 33538930286613) (lf 33538930286613)) (node (lf 122060220809414) (lf 6493893502061884063756) (lf 122060220809414) (lf 122060220809414)) (node (lf 3195139) (lf 1153011675298037792) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282383) (lf 138547525812320) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 1022408384273760268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 999880490666328078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 1153025969352065062) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3391851) (lf 140752388292696) (lf 1253511)) (node (lf 1400875) (lf 981880382318821422) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1022413883174158368) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 8560027921910960783380) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 1135001673023848492) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 918836586081779770) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 140754334187576) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248985273) (lf 140750776483862) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698143899) (lf 15436144742) (lf 14698143899) (lf 14698143899)) (node (lf 134702591025301) (lf 16912449648) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064346) (lf 122055186104332) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293453) (lf 7010609512704666730528) (lf 3293453) (lf 3293453))) (node (node (lf 1297054836638023696) (lf 7895990176750040891422) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091061) (lf 1022401787338113038) (lf 16980091061) (lf 16980091061)) (node (lf 131407143297191) (lf 7231817309306648477710) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 1153024870511509552) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8560226100085774745656) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 8412679154799943008286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4765294659) (lf 1022413882368851988) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 999895883829346318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 12080234548) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 1022425978070679588) (lf 5167996939) (lf 5167996939)) (node (lf 13577312605488510992432) (lf 792718200033984534) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 981883683739484212) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 126457528238156) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 124809469476926) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 1153018271965249562) (lf 2056379) (lf 2056379))) (node (node (lf 1269901) (lf 8926265422) (lf 1269901) (lf 1269901)) (node (lf 1405154423310975000) (lf 1135026961187029070) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202699579551) (lf 1153011673955860492) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 6789194542823244169252) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3277145) (lf 1044957171957956668) (lf 172037)) (node (lf 10847144904496058220550) (lf 11543511084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943860034904068) (lf 124806381305878) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941707) (lf 8560226076996030562318) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 10604306462) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 98963563331636) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 124809469280294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395718072385586) (lf 122056528363542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777031044682629126) (lf 13690830853) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 15301640276) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832075838) (lf 8560226083593100328986) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18144022421519) (lf 119855693693018) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 125351842578528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 7674728317161321299980) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 8560226089090658467876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 139271) (lf 3424613) (lf 1153035866970128452) (lf 139271)) (node (lf 7046832169) (lf 11677581358) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 1022413882771505178) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 1153006176934510612) (lf 7315693613) (lf 7315693613))) (node (node (lf 783713206178758790) (lf 783720902222528556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189349391) (lf 12482887738) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 140749300523056) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 936852081955274774) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563942553) (lf 14630469639) (lf 14563942553) (lf 14563942553)) (node (lf 93089501971846011145191444) (lf 15301640288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348761) (lf 1152999579327774732) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 6789194540624220913696) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076303) (lf 126451354222599) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 1022420478901846028) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 747675606019391502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 1153035864956862502) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 95665028448302) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 7674674278363839266836) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 102262098214970) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 891816086956720188) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248887001) (lf 140751984590870) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111115) (lf 1106032) (lf 14698111115) (lf 14698111115)) (node (lf 9002857885867424759972) (lf 112156629123148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 6125012663782550487052) (lf 14967070931) (lf 14967070931)) (node (lf 3244303) (lf 7674701306558673305632) (lf 3244303) (lf 3244303))) (node (node (lf 10805829785) (lf 10603839518) (lf 10805829785) (lf 10805829785)) (node (lf 34638576082975) (lf 1022413881966198798) (lf 34638576082975) (lf 34638576082975)) (node (lf 1071983720075411622) (lf 1153006176531857422) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 1153029268558086192) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1153035865627951152) (lf 90119)) (node (lf 87650737709102135901454371) (lf 125354929586206) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325087) (lf 936826794463068174) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243913) (lf 7674566188674247294990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 11745452195) (lf 963865985285799982) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 124809469231136) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 105015105872015) (lf 9298122885732774887482) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 122058407960636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140753864818872) (lf 6936696432321592819738) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 120407194820747) (lf 17046683653) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819308723) (lf 981896876469731404) (lf 12819308723) (lf 12819308723)) (node (lf 14698504347) (lf 1153006176397639692) (lf 14698504347) (lf 14698504347)) (node (lf 3195157) (lf 8560172043696106668064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3342673) (lf 999906882032795708) (lf 1204359)) (node (lf 99517413531813) (lf 8486529181489698734110) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 1022425976996937748) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 7010609502809062080526) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1044959919126413348) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 122056125661206) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 1035926879402246196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914795094032) (lf 14362001486) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 981902380672499858) (lf 124809469526084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1711436586065690684) (lf 999902481704517658) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894349) (lf 117656804573268) (lf 12684894349) (lf 12684894349)) (node (lf 1515689) (lf 1026938369496236116) (lf 1515689) (lf 1515689)) (node (lf 53332287299617) (lf 999895883695128588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 1153018272636338212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3473755) (lf 999913479236878398) (lf 1351813)) (node (lf 15503581351) (lf 139649520484396) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 124807857881110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 1153049057485979662) (lf 1859787) (lf 1859787))) (node (node (lf 43432789811215) (lf 981871589111578654) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 98963563380788) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 1022420481317765168) (lf 13758980237) (lf 13758980237)) (node (lf 2056403) (lf 828753594659684374) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 1089614) (lf 5972893719) (lf 5972893719)) (node (lf 1532083) (lf 119861129461846) (lf 1532083) (lf 1532083)) (node (lf 122610110882003) (lf 124809469689944) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153061709118554334) (lf 1153049058291286042) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 34636696870927) (lf 1135026961925505114) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559963) (lf 138001326563388) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 999917873928011788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3457383) (lf 140752388145222) (lf 204817)) (node (lf 15637749927) (lf 125356003328046) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 1022431474957811738) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 7674566191972782178324) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 918828887084204039) (lf 5435957263) (lf 5435957263)) (node (lf 34637770743823) (lf 125356808634426) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 1022425979412856888) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549813) (lf 122058541875222) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845061103626) (lf 1106016) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740197) (lf 126459138850916) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 7674512144379207122956) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260681) (lf 8560081971703559094304) (lf 3260681) (lf 3260681))) (node (node (lf 999903581619609754) (lf 139646433361927) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12685107381) (lf 1022435872064864268) (lf 12685107381) (lf 12685107381)) (node (lf 65427989127239) (lf 122055320322062) (lf 65427989127239) (lf 65427989127239)) (node (lf 3277113) (lf 7010609521500759752752) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7674692312553558081592) (lf 155659)) (node (lf 8338730055520019054755) (lf 139648580960286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866527) (lf 140752723230734) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282128667113555558440) (lf 8560027918612425900046) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1035923578652721198) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 139654017630382) (lf 999907978860085268) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 1135009369001033786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027423888) (lf 140750105632828) (lf 14027423888) (lf 14027423888)) (node (lf 1024123) (lf 999887088541499418) (lf 1024123) (lf 1024123))) (node (node (lf 8043618172539877081226) (lf 963882479503720524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104465954128038) (lf 9298185946023162839116) (lf 104465954128038) (lf 104465954128038)) (node (lf 1794253) (lf 6789122472035066576908) (lf 1794253) (lf 1794253)) (node (lf 3326229) (lf 999913477223612448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3490133) (lf 1153030368875036732) (lf 1335435)) (node (lf 8412490009117514285188) (lf 7527082324569524437036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 124809469132820) (lf 46734412161093) (lf 46734412161093)) (node (lf 811083) (lf 7674701296663068655630) (lf 811083) (lf 811083))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511147) (lf 139650057355316) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 846767996055027750) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 792721498568917014) (lf 1007735) (lf 1007735))) (node (node (lf 12147925139) (lf 12483354682) (lf 12147925139) (lf 12147925139)) (node (lf 797232803100295312) (lf 15435874382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 1022435875957178438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980484285) (lf 8560145018799807512602) (lf 16980484285) (lf 16980484285))) (node (node (lf 1548437) (lf 138547525812308) (lf 1548437) (lf 1548437)) (node (lf 1531963) (lf 1144052852273938516) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 8560117989505461846028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293473) (lf 999902482375606308) (lf 3293473) (lf 3293473)))) (node (node (node (lf 188423) (lf 3375457) (lf 1153040264614051902) (lf 188423)) (node (lf 3288670247) (lf 963864884029325356) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 16846143510) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 846758097832820756) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 86870479077406) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 1026919677798645812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906513101) (lf 936845486160740400) (lf 15906513101) (lf 15906513101)) (node (lf 1126034062429536434) (lf 846773490995822614) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3825475609) (lf 1089620) (lf 3825475609) (lf 3825475609)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 122060287959250) (lf 140753059471464) (lf 122060287959250) (lf 122060287959250)) (node (lf 17249067261) (lf 7231862355198526914592) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615247) (lf 9060614240) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 1022401787203895308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 5903624714399380570126) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 7010609516003201613862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3309929) (lf 1153040265822011472) (lf 598057)) (node (lf 12416589993) (lf 918829986730311726) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 140752723329050) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 6936714443421567451156) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 1035922479140667399) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 139650460008506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 124809469427768) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 140750642249750) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 15301927012) (lf 10671579283) (lf 10671579283)) (node (lf 103916265447589) (lf 15435956326) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 792710503452557324) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 999900283083882528) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 774706002963824670) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 140754333827084) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777095) (lf 6493947546356924235790) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 7969840213335401267248) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 8560145035292481929272) (lf 548883)) (node (lf 88253503491431971867082756) (lf 86867861684254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551768223) (lf 1022405086275698708) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257833) (lf 1153012773601722382) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 9298194936729743179822) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1022420480512458788) (lf 5302231115) (lf 5302231115)) (node (lf 62129722499121) (lf 1153035863748902932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 98964972666932) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 936853182742134846) (lf 5839167571) (lf 5839167571)) (node (lf 2072827) (lf 6936768489915630878746) (lf 2072827) (lf 2072827))) (node (node (lf 10403094669) (lf 9060384846) (lf 10403094669) (lf 10403094669)) (node (lf 12752142502) (lf 117655261069390) (lf 12752142502) (lf 12752142502)) (node (lf 140202699612375) (lf 6789140486433576091660) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 140752387833888) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1153035866433257532) (lf 1597603)) (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 124805307432982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958125) (lf 7674737325460087685134) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 9060614149) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 9371864822732938641460) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 1022425978204897318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811091) (lf 882793492458504214) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 981886982408585274) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457376912) (lf 14362001492) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106587207) (lf 1022435876628267088) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832141422) (lf 1153030366593335322) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454295) (lf 1035945571099918422) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576050203) (lf 119854284406874) (lf 34638576050203) (lf 34638576050203)) (node (lf 811043) (lf 8560136003903971360780) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 8560145024297365651492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3490145) (lf 7969930296323065118788) (lf 1368199)) (node (lf 3825541157) (lf 102266258800686) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 1022405086678351898) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 140747420647444) (lf 7584194605) (lf 7584194605))) (node (node (lf 711647915559436422) (lf 1134993976442454046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1433647) (lf 1144013269855109172) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1044959919931719728) (lf 13758931085) (lf 13758931085)) (node (lf 8389566517) (lf 936849882931986454) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 14362402902) (lf 12416393365) (lf 12416393365)) (node (lf 31339638464533) (lf 14630649946) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 6936615359831718608908) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 6789149504627947126816) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326799) (lf 1035953267547095140) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 1022413881831981068) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 1153002877996924942) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 1153030367398641702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 95663954706478) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1022418281220735008) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 6936768486617095995412) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 1144008871808172039) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 102260219166778) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412305) (lf 855787289937690684) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443580633) (lf 122059749982230) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627475) (lf 917509) (lf 12550627475) (lf 12550627475)) (node (lf 103915996881045) (lf 17046683760) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547386998810) (lf 1044912086343401484) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326221) (lf 7674692299359418548256) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164884619280) (lf 98966650126366) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16980091053) (lf 1022405085873045518) (lf 16980091053) (lf 16980091053)) (node (lf 1071984270166999238) (lf 7674539167076483022862) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3244349) (lf 1153025970023153712) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1153035866164822072) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 981871586628550686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 1022418280415428628) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1153018271159943182) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 12080283700) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 936838889090973732) (lf 6107553867) (lf 6107553867)) (node (lf 111225344864161882050265136) (lf 846761396367736854) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 945853788618653843) (lf 981883683873701940) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 62125695688721) (lf 13691125836) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134467) (lf 1044959920871243838) (lf 14430134467) (lf 14430134467)) (node (lf 2072701) (lf 7674674281662374150170) (lf 2072701) (lf 2072701))) (node (node (lf 1548443) (lf 126452897726542) (lf 1548443) (lf 1548443)) (node (lf 171527639466008) (lf 125351037239374) (lf 171527639466008) (lf 171527639466008)) (node (lf 139652943790294) (lf 6936723446222775697420) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195163) (lf 6936768495413189017636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3342681) (lf 140752388063292) (lf 303109)) (node (lf 10847144907794660253702) (lf 125355869110316) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907571876035) (lf 124806918242326) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941675) (lf 1153035863346249742) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 918821194328277022) (lf 11611021453) (lf 11611021453)) (node (lf 130304812916909) (lf 1135006070466002996) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531337228) (lf 1044959919260631078) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 1044923081459761174) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 13691297868) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 15435874388) (lf 1482931) (lf 1482931)) (node (lf 47834326425623) (lf 140751447810128) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358887647) (lf 1153035864151556122) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 34636831121431) (lf 119855827910746) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 1135032458745249888) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 999906878811570188) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 1153035864822644772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204807) (lf 3457381) (lf 8560262135479863541828) (lf 204807)) (node (lf 7046897705) (lf 11677630510) (lf 7046897705) (lf 7046897705)) (node (lf 963880284776317062) (lf 846761398985261082) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 6051252713483388846100) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 810742494416699399) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 12482936890) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 140754334122032) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072821) (lf 972880879511109654) (lf 2072821) (lf 2072821))) (node (node (lf 14564139161) (lf 14630838362) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025198314593337380) (lf 15435874400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 5903624713299868942348) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592731) (lf 126452897808486) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 1022421578413490188) (lf 68723570810925) (lf 68723570810925)) (node (lf 8707908163813707907236) (lf 792711602964185102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 1153049059096592422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 11745468587) (lf 1135002771931119662) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1022424878290599968) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 8560117993903508357140) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 95666571952174) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 1135009369000886330) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 936852083230507068) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248886969) (lf 127558247841814) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698373275) (lf 16912449541) (lf 14698373275) (lf 14698373275)) (node (lf 9002857885867424759956) (lf 1026932871938031692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070923) (lf 6789095450437302304780) (lf 14967070923) (lf 14967070923)) (node (lf 3260687) (lf 999903581618815008) (lf 3260687) (lf 3260687))) (node (node (lf 10805829777) (lf 10603888670) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705583) (lf 846754801915494414) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 6125039686479826386958) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7674737344151785357360) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 1153040263674527792) (lf 155655)) (node (lf 11208532131) (lf 126454441230366) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1022431474152505358) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 999887087736193038) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 8486484154289517969454) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 1044959918857977888) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 1153024868632461332) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 12080021509) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 981886979791339578) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 124809469460540) (lf 14027423944) (lf 14027423944)) (node (lf 140753864687800) (lf 7010483408616565243930) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 120409073901723) (lf 17046741118) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416606375) (lf 1026932871938179148) (lf 12416606375) (lf 12416606375)) (node (lf 122610245066907) (lf 6051252709085342334988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 1153029267484344352) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3375445) (lf 8560172059089269456956) (lf 1335431)) (node (lf 125905692598437) (lf 1026907583976079390) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161633475) (lf 936830092997951508) (lf 14161633475) (lf 14161633475)) (node (lf 1007727) (lf 7674692289463813898254) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 126455917625396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 140752723410980) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 1044919782924828694) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 98963563118599) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914660876304) (lf 14630469710) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 1044959921273897028) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088513050675347516) (lf 1153024869035114522) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319053) (lf 6443139079) (lf 1319053) (lf 1319053)) (node (lf 1515673) (lf 7516979284) (lf 1515673) (lf 1515673)) (node (lf 193520556769360) (lf 1153018271025725452) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211553) (lf 7674674287159932289060) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3490139) (lf 8560226103384309628990) (lf 1613957)) (node (lf 8486285992611741450374) (lf 918828889500385324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 124808529051670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 693635708220522516) (lf 1859755) (lf 1859755))) (node (node (lf 43433863667727) (lf 981871589245796382) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 1144013269855010868) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432133) (lf 1130506872374657072) (lf 14027432133) (lf 14027432133)) (node (lf 1859795) (lf 846767993437601814) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 638983) (lf 2214797333) (lf 2214797333)) (node (lf 1466531) (lf 14362083414) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 1044959922616074328) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118554302) (lf 6493992592248802672672) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636696838159) (lf 125351037239303) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399648923) (lf 1022395190134030348) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 140752387670028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 1153018272770555942) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3506535) (lf 1153049061244076102) (lf 335889)) (node (lf 11879653541) (lf 11677859886) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1022435873004388378) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7969714097152671875092) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 981879285827190828) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 126456320278586) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 936849884207251512) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443547829) (lf 1044939574134423574) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033136959498) (lf 15301640197) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101716973740181) (lf 15301738596) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 999880490532110348) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293449) (lf 1153018272367902752) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104910) (lf 1144052852273938439) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 124809469067276) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 140747017994254) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 7231970450385677025328) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 999902483717783608) (lf 286731)) (node (lf 1351717) (lf 918821190637289502) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 140754333843470) (lf 12819226783) (lf 12819226783)) (node (lf 13282160193960348811304) (lf 1153011674090078222) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 95665028595758) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 62129856913489) (lf 1153030366190682132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570207763) (lf 918833288956182580) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 13690847308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027391120) (lf 140752723607612) (lf 14027391120) (lf 14027391120)) (node (lf 1040507) (lf 8560009910810986151962) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 112156629106695) (lf 10805797013) (lf 10805797013)) (node (lf 12752191666) (lf 1135019264605814860) (lf 12752191666) (lf 12752191666)) (node (lf 2072795) (lf 7674566187574735667212) (lf 2072795) (lf 2072795)) (node (lf 3162391) (lf 8560226086891635212320) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3408215) (lf 7969930291925018607676) (lf 1597579)) (node (lf 8412526037914533249156) (lf 102266124582956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 1044959918052671508) (lf 55530505183301) (lf 55530505183301)) (node (lf 811051) (lf 999903580410855438) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 918833285265195060) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1022420480646676518) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 828750296124751894) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 918836587491065914) (lf 12147957909) (lf 12147957909)) (node (lf 97318457409704) (lf 917582) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308436063486623764) (lf 124809469542470) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445872513900345131196) (lf 1153025968546758682) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1548429) (lf 981902375437156438) (lf 1548429) (lf 1548429)) (node (lf 34638710399019) (lf 117655261151318) (lf 34638710399019) (lf 34638710399019)) (node (lf 827491) (lf 7010609501709550452748) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 8560136017098110894116) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3408225) (lf 140752388079678) (lf 319495)) (node (lf 3825541159) (lf 1135001672419639340) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 127558583386134) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 936830091722407956) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590043142) (lf 1026907585385365534) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488486540) (lf 1035926877187604532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432077) (lf 1022431476434206768) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 855780690384781334) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 688135) (lf 5972959257) (lf 5972959257)) (node (lf 1482805) (lf 14630518874) (lf 1482805) (lf 1482805)) (node (lf 118761685926086) (lf 5903597691702104670220) (lf 118761685926086) (lf 118761685926086)) (node (lf 17249059068) (lf 7674584212968361459744) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014166282395) (lf 138547391594592) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150619963546) (lf 1022405085738827788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132901) (lf 6936642382528994508814) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457327) (lf 7674692302657953431590) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 140752388227152) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 918829987938271278) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 1135037413527748780) (lf 7231862348601457147924) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436088337) (lf 94566926385196) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 918836583800078394) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 1044959920468590648) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248985321) (lf 936857579513495574) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671579275) (lf 15435874309) (lf 10671579275) (lf 10671579275)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 846753699786309644) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8560118000500578123808) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793625) (lf 774706003769131038) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 1022398488803180558) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777063) (lf 6936669404126758780942) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 999902483180912688) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 999907981276004408) (lf 548899)) (node (lf 88255274378863047984037892) (lf 86868935426078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196232862) (lf 1022407285298987028) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241481) (lf 6936768483318561112078) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 102266661453876) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996995) (lf 1022421580024102948) (lf 5167996995) (lf 5167996995)) (node (lf 62129454063665) (lf 140752387735572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 98961684070407) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 13690994764) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1022431477373730878) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 7010555466210603302938) (lf 2089211) (lf 2089211))) (node (node (lf 1269909) (lf 117656804573262) (lf 1269909) (lf 1269909)) (node (lf 1515577) (lf 1026940568519524430) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 7674584201973245181964) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 1153049058693939232) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 999917877149237308) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 117659287601196) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681079912863791333380) (lf 124805575901206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 1153030365788028942) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 810734803271188510) (lf 11610988683) (lf 11610988683)) (node (lf 97318390243469) (lf 98962489589812) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 936839988602601510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811059) (lf 936836688792256534) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 102263641866298) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97318323159184) (lf 14630469716) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106587159) (lf 122059750137936) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544902529086) (lf 7969930273233320935450) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022454287) (lf 1135024762768031830) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665770) (lf 1135026961187078234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 1153024868095590412) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 7674728330355460833316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3514795) (lf 999913479639531588) (lf 1630343)) (node (lf 7046766629) (lf 837765194645454894) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 1022407285701640218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 5903651739295679725588) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 1134993976576671774) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189349415) (lf 9298194940028278063156) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 140749300326448) (lf 15906480269) (lf 15906480269)) (node (lf 7852564565) (lf 122058139172886) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877013) (lf 14630469637) (lf 14563877013) (lf 14563877013)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 7674485122781442850828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 8560036935707285307424) (lf 3260675) (lf 3260675))) (node (node (lf 122608365609119) (lf 1035953267681312868) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 1022418279878557708) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705543946405) (lf 693632409685639182) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 999913477626265638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3506539) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 1026916379263615022) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 846764697520144416) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 7674638249566820237332) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 810743599498428462) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 102261024473146) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 882808887701962812) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443580601) (lf 1044949469739221014) (lf 16443580601) (lf 16443580601))) (node (node (lf 14698111123) (lf 1089648) (lf 14698111123) (lf 14698111123)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 140746883776524) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 999902482107170848) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 102265185058846) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1135011022429913260) (lf 1022407284896333838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1071984270166999206) (lf 999883789201260558) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309885) (lf 7674728336952530599984) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7674701321951836094524) (lf 1335429)) (node (lf 99517413499043) (lf 1026907583170740254) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 846758100450377748) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 7674674275065304383502) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 117659824472116) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980291) (lf 1022431475628900388) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 855768595756695574) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 98962489376775) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 138552156323916) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 1153022670011826202) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805747853) (lf 7516831751) (lf 10805747853) (lf 10805747853)) (node (lf 1405154423310975000) (lf 7516979278) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610177982622) (lf 7674593209172499939340) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244315) (lf 7674638258362913259556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3359067) (lf 1153049060572987452) (lf 565253)) (node (lf 11745435815) (lf 126455380754476) (lf 11745435815) (lf 11745435815)) (node (lf 125907840311491) (lf 103360737280022) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 999917874062229518) (lf 1958115) (lf 1958115))) (node (node (lf 13758734477) (lf 86870478929950) (lf 13758734477) (lf 13758734477)) (node (lf 130304007577741) (lf 1144013269854961716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432139) (lf 140752723427366) (lf 14027432139) (lf 14027432139)) (node (lf 2007251) (lf 140748226035734) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 13690830855) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 917588) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 140752723771472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358887615) (lf 1153040262198132762) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636831121423) (lf 1035947770123173978) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 1135033558256894048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1153030365653811212) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 6789194543922755797030) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335879) (lf 3506533) (lf 1153035867104346182) (lf 335879)) (node (lf 11342766245) (lf 117659421818926) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 1022420479841370138) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 6493974571253223391252) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 837764097751072812) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 117660227125306) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 846777891659677752) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007269) (lf 122058407641110) (lf 2007269) (lf 2007269))) (node (node (lf 972878685320454292) (lf 786437) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 93091568025198314593337364) (lf 917600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7010555469509138186272) (lf 3178761) (lf 3178761))) (node (node (lf 122608365592719) (lf 1135033558995271782) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900734477227950124) (lf 1022424876948422668) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9003056068993060733092) (lf 855761998686896142) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 6936804530807277813808) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 11611234467) (lf 1026916379263664174) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1022425977802244128) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 1153022669609173012) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 963865986829303854) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 102261024522298) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 1022431477239513148) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248755897) (lf 17181687830) (lf 17248755897) (lf 17248755897))) (node (node (lf 102815008776339) (lf 16912523388) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 112156629172300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 6936669403027247153164) (lf 14967070875) (lf 14967070875)) (node (lf 3293455) (lf 8560145022098342395936) (lf 3293455) (lf 3293455))) (node (node (lf 88521290481808) (lf 117658348077086) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705567) (lf 1022421578547707918) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 6493974567954688507918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 1153030368069730352) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 140752387964976) (lf 286727)) (node (lf 11476967587) (lf 10604118046) (lf 11476967587) (lf 11476967587)) (node (lf 105015911243935) (lf 1022435872199081998) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454227529) (lf 1153009475066789902) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 140752723378208) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 8560145015501272629268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 9298140900131284402234) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912656949392) (lf 1044938474623098940) (lf 114912656949392) (lf 114912656949392)) (node (lf 134155989614776) (lf 7231844337501482516506) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 120409073868947) (lf 17046683655) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308711) (lf 1035940071327137868) (lf 12819308711) (lf 12819308711)) (node (lf 122610245001371) (lf 6125039685380314759180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 8560181050895361425440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3424597) (lf 1153029269363392572) (lf 1597575)) (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1022431474555158548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 999902480899211278) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 12080513076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981896882577490058) (lf 1022413883576811558) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 140747823333398) (lf 958547) (lf 958547))) (node (node (lf 10182981059645284720644) (lf 98965107114036) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318524526761) (lf 786510) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 140752723673156) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436585663037500) (lf 7674701303260138422298) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1548449) (lf 9060483156) (lf 1548449) (lf 1548449)) (node (lf 12416622761) (lf 138546787385428) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769312) (lf 7231952416195958210572) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244321) (lf 8560118002699601379364) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1153035866567475262) (lf 1105927)) (node (lf 1384489) (lf 9298077842039919706156) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 124809065988118) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1663147) (lf 720657306387398676) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 86870344859678) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 9298122882434240004148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1022424879364341808) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 891803990382395414) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 1105998) (lf 3825410069) (lf 3825410069)) (node (lf 1466515) (lf 125358687682646) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 140752723837016) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153061709118423230) (lf 6789140497428692369440) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10551816850933027127310) (lf 125353386082400) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 103916399583387) (lf 1022398488668962828) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598382910851810972958756) (lf 666610811652964366) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 8560118003799113007142) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3178857) (lf 999917878491414608) (lf 598033)) (node (lf 12416524453) (lf 138550143057966) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 124809469181978) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 8560009907512451268628) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 94564442800135) (lf 3288473613) (lf 3288473613)) (node (lf 91277957880799342247591950) (lf 12483166266) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 1022431476971077688) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 140750239547414) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426501148690) (lf 15301910628) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103915996995749) (lf 138553766936676) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 1153002877862707212) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 6936804522011184791584) (lf 3326217) (lf 3326217))) (node (node (lf 999903581619609742) (lf 6420241643651337650206) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12685107373) (lf 1044959917515800588) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 5903651735997144842254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 7305757426680649449520) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8560136028093227171896) (lf 548875)) (node (lf 55528894308389) (lf 918821191845249054) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 124804502044692) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960214593576) (lf 6936723447322287325198) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 1135002771931267118) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1022418281489170468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856913457) (lf 999913476418306068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 918833289090400308) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 13690896460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 140754334220348) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007707) (lf 1153009475872096282) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 112159246516300) (lf 10805797005) (lf 10805797005)) (node (lf 12349489318) (lf 9372081008709192351820) (lf 12349489318) (lf 12349489318)) (node (lf 2072781) (lf 999887087601975308) (lf 2072781) (lf 2072781)) (node (lf 3211543) (lf 1153035864554209312) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3424599) (lf 999913479102660668) (lf 1335443)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 140752723279892) (lf 55531042054213) (lf 55531042054213)) (node (lf 614443) (lf 1153025967741452302) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059301) (lf 918833286473154612) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1022421580158320678) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 846764694902669334) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 102263641718842) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 16912449614) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 1044959921408114758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 1153029267081691162) (lf 2089087) (lf 2089087))) (node (node (lf 846764701211852940) (lf 981902375571374166) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638710399003) (lf 1135024762163822678) (lf 34638710399003) (lf 34638710399003)) (node (lf 843875) (lf 7674692288364302270476) (lf 843875) (lf 843875)) (node (lf 3359011) (lf 1153024869706203172) (lf 3359011) (lf 3359011)))) (node (node (node (lf 581639) (lf 3440993) (lf 1153049060707205182) (lf 581639)) (node (lf 7046766631) (lf 98967723868206) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 17181728790) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 972858889278242836) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938911371) (lf 86870344990750) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 98963563479092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 936845487771353136) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566565) (lf 122057602236438) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 1106004) (lf 5973155865) (lf 5973155865)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (node (lf 122060287959238) (lf 6124958620587021942796) (lf 122060287959238) (lf 122060287959238)) (node (lf 3162371) (lf 8560027928508030550048) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326811) (lf 138546787385351) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224218816401005428890) (lf 1022407284762116108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644037) (lf 7674512145478718750734) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211569) (lf 1153024869840420902) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1153049061915164752) (lf 1187975)) (node (lf 15637881001) (lf 95663149400110) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 1022408385615937568) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 94565516541959) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 918836585008037946) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434569) (lf 140752723574840) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248985305) (lf 122059078811670) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550660251) (lf 15436128358) (lf 12550660251) (lf 12550660251)) (node (lf 134702591025317) (lf 139653412798566) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064394) (lf 936825693675896844) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260685) (lf 1153022670414479392) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793617) (lf 95668115193886) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100905971885) (lf 124804099391502) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 7010456380421731205134) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 8560136023695180660784) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 999913478834225208) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 86868935475230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 1022408384810631188) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 7674638246268285353998) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1022424878559035428) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992464) (lf 720660604922314774) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 98965106884660) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 125358016593996) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1022435875420307518) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 999895884634652698) (lf 2056411) (lf 2056411))) (node (node (lf 12684845197) (lf 119855827861582) (lf 12684845197) (lf 12684845197)) (node (lf 1405154423310975000) (lf 119854284357710) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202699612319) (lf 999889286625263628) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 7674593222366639472676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3227993) (lf 1153040264479834172) (lf 106501)) (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 124805710135318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056429) (lf 999913476015652878) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 10604290078) (lf 13758472331) (lf 13758472331)) (node (lf 130304007577765) (lf 1035926877187457076) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 1022431475763118118) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 679987) (lf 972865486348091414) (lf 679987) (lf 679987))) (node (node (lf 10256777031044749778950) (lf 102263507779642) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466419) (lf 786516) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 124809469624400) (lf 65426915254343) (lf 65426915254343)) (node (lf 1720444884832141374) (lf 999913476820959258) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 34636831121435) (lf 1135024762902249558) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665754) (lf 9372081016405773746266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 7674701295563557027852) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 999913477492047908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 57349) (lf 3375461) (lf 8560226106682844512324) (lf 57349)) (node (lf 3825606697) (lf 112161863598126) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 1022408385213284378) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 7674539170375017906196) (lf 7315693645) (lf 7315693645))) (node (node (lf 783713206245908614) (lf 783720902088310828) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34637904994347) (lf 112162668904506) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 140752723509296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 855787287454646294) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 14630821978) (lf 12416458905) (lf 12416458905)) (node (lf 64324987297813) (lf 139652607492186) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 999877191997177868) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 1153012774809681952) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 125351842578439) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 846753702403866636) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 720654007852515342) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326257) (lf 8560226090190170095654) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1187973) (lf 3539307) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 1035923578652573742) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 1022420480244023328) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 1153018271562596372) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221927) (lf 1026922976333381690) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 1022424880169648188) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443449529) (lf 140751447654422) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627467) (lf 917511) (lf 12550627467) (lf 12550627467)) (node (lf 6936804533563976614036) (lf 963882476215320652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 6051225687487578062860) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 1153024869437767712) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 112160789856286) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 1044962122311188646) (lf 8559982882616152113166) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 999903583497863228) (lf 1597573)) (node (lf 125905692565667) (lf 86868935573534) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1022420479438716948) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 999900281875922958) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 119858847760436) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 1022435873675477028) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488242360368) (lf 882790193923571734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801155093) (lf 98965106982964) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 139651667968076) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347516) (lf 7010609509406131847194) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894357) (lf 9060614222) (lf 12684894357) (lf 12684894357)) (node (lf 12416622761) (lf 138546787385422) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790238) (lf 6936768482219049484300) (lf 139652943790238) (lf 139652943790238)) (node (lf 3277083) (lf 999895885305741348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3391835) (lf 7674728344649111994430) (lf 1155205)) (node (lf 11745419427) (lf 11543642156) (lf 11745419427) (lf 11745419427)) (node (lf 125907840344261) (lf 124807186710550) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 86870344761374) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 98962489638964) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1022418282294476848) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 936838887815544854) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 13691314252) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 16912449620) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 140751448006736) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358756543) (lf 1044957169676255258) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 17044242358287) (lf 119855828041818) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559987) (lf 138546787516512) (lf 105016045559987) (lf 105016045559987)) (node (lf 59930430971941) (lf 8560226075896518934540) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227943) (lf 6936768496512700645414) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598023) (lf 3408231) (lf 999917877820325958) (lf 598023)) (node (lf 11879653543) (lf 119858445107246) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1022424877887946778) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 11543814188) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 119859250413626) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322785372643846045710) (lf 1022420481854636088) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007221) (lf 140750105313302) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1089632) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 16912449632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103971162662587912732344344) (lf 6936642381429482881036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 7674638256163890004000) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187406) (lf 138547391594608) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1423205656064065580) (lf 1022425976460066828) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9003074083391570215076) (lf 882783596853772302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211577) (lf 8560118009296671146032) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 1035923578652622894) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1022431475360464928) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 7674692292762348781588) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 981880385338818606) (lf 11879587985) (lf 11879587985)) (node (lf 96218744414351) (lf 1135009369000935482) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 972880880249536572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15638143161) (lf 140753058463766) (lf 15638143161) (lf 15638143161))) (node (node (lf 120407194820755) (lf 16912449543) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857884217955877012) (lf 963882477960216652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569931) (lf 7674539165976971395084) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 1153025968949411872) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 119857371365406) (lf 1335331) (lf 1335331)) (node (lf 69823216607263) (lf 1022424877082640398) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498697) (lf 7010483402019495477262) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227973) (lf 999913478297354288) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216444887c6a3d70104021833b07420df28f4c249197547168e2806ca3cf01b48e280b2a3cb154c2d2483d907a229c42585a4a3c74424258486190c2224440e51e19106216a8efc6790bcd1d86447876100d947764f783fb13e9469e03691a70425476e1c0838ea3b32164448889ca3af1e8c87c51d585e60912419c8330f1b224c3c651d390c6210a8d7c157235d222644d88890d7147468e88a2d07ae28a28e8c3d907b62a523b1c76300d9473e0f991b7a36e1e428e6c2dd0a7223f28e5d1c9024620d43c1c8950f0547262388564a38f01b405691c5a36a1d7a8e1c7a703ed470608481328ed70c8c1cd87e10fa105a60b4876aa37f2dd41fd8a66a37b014c1c9488b9122222c35c4837911e20da8ddc7a30eeb224c3ba51b983e620dc8dbc88f0f4d46d644a876aa367135c2c851b182b246be07f808aa35b122438051ab8ed622543c751a980da08548d3c7b30ebd1d8e3b1812310f21e1a87fc06d21fe20e28d2c3a107e9468e3bc87b5911e1ed28d0c0f70115467e0ad808aa33b420c368861f0e3915de1dc87f10aed466e28c842308b546660b7908b87ce422a8cbc34b069245028abc7150d12455a3f8c7f10ff2211a8cac7150d0a1d128c9c0ff03f920be448882ea32319d4276863110e21372410c8551041463e081808aa31b1fe43f848639106218a452c8a50fce1cd638687350d620ed28c5c84d0b4d462685a8896a30f1a64189830a8c6f18dc31984110e91461628b856ea3071c440b08572a303226c426517f912e20664538818a23716bc88d517d8dce19e4399517b81ea034a89bc44f0bcd20fe41f9136a2f3121c045479991261e628bbc7a922eb43fc03651738f4e1f8644787e090e321c444d881a8fcb21243f251718a2e14fa3adc6730eb545be339873290e721cc31851438e321b241a4834b228616223abc757113145b6276869ca2d70d0c1c6475b8e1e20fc3ad9136a2d305bc8af51678e3210243448748a2c719ac8b1516584fe0f9c8b1c0bd05991d6e41e87330eb61a8c44b871ca2c3229c41e51378e1e15cc2b88627226d1ce6386873883131c641458189079d214e33f8738907f1c2c45288a90eb61d5c44b883f22c11d663ac8852a20301b4880839ca2c315cc2b8861f0d4e1c7288ac719068644528afc7190686100c1e551598cba456439943318e32102c3a4432d86620204196515d8e320614899515b8e1a1b9c33c87348bd316bc2f447278cb61b443935159a2421c8a8abc4090e8945562078744a2a7098c12e85d8a2a316dc2dd824490df1d6c4378630a29f18c444b88a710dd21163ac8844a29b1c348a4871d2297225c3ad883d114a428a8a4c49b0cfe1c3435186a70e66142c2b75147913620fa8a2c4a52287128c01a51418942127401a513f8e66142e285883ea27b02942128119006944ee1f48669059144e688e88aaa26f1abc39951358b7216ec01a51338a3216542c451318dd21cca897c89f102b220c40a512d8d3244ae44c889b10f944a683e887aa24f1c3439a51258b6a1b8433085d8a24716d433290dea2434414452511f8d92154288ec89110c142168428630a237113c2f4511981f60cca88bc6311086220c439511588060f22889c0bd059d4446310862f0d3a0b64271510f8a2614f2886c5190b2a1542399c70d0e65442e2b784b7221320f44538810a20f20f4882c8a7112d1f3644187cca2070e6c03691018fc643fe43c8762a1fb0d1c1c645ed8836117217bc0530bda0bdc122438180860974102822c86ef0ddc35f8380a1f71e0c0b4c8950f49059e0b4800b02cd43e607281f0a1ef045408986ca80c301940308091015943d619e83c8a1e70cec1c650f188fa1422877c5430d953d8e8778f5904b63d8a877c25704b23db2876c1190b0a148a875c04102a6022a2f8c5b70be21922874c2050455439e36f837aa1cb014c13d827d0489438612f825d05913e368708f8308de3e32871c42108b5438623b84731f01437e38c827f0c91000600780010a4e10ca86ec05304c2022a86dc257072d436613d866b093e192286bc5490d95435623e850ca1a70154240808aa1a33e5434a8f8ea19f0ae419a50cd8b6e432e38a86ca8f6722543d950c982ae07f2863c00f0006000403684510eba201e44988068e4b1d6c44b8724a18b1c2c3f387ef0eb61d6444b88450ae215cc353861f0e49071e1fc80c5038d430e13f82cf03320f3a860c7130cc21b8439650bf8916022a85ec07f0ad542ee40b86310eb221d285cc5130aaa14f285bc5190e2e1624251845ca16b229c3f350b3a13a1692285c7571151141628280830a1542c62758493096d41ee83d8588a15f13ac2d450918b5a1b5c32c9090a15b078c17c81e0a15702a410682cea15315542d250a78b6a175a852c791111e1de2851c70d0cfe126c39986af0add42862428700a13f05841de509da0fa212a84dc43d00694266369865d07b61c7a84bc70d0e6e1ce4351861b0e3d425645487e991361fa2849c3390769424610885c8a11f13ac2d2508d8e1a20f441f875b0eae225c454871d0c361cca845c27f079942260b082770ae21adc1de50878c6222a4842c89b10e1420e38785150add420620d847b0dba111283fc70f02c20ee283ec8a7114941ee28f8521006941e62db8687048617e283bc42108c541d6249844f09b941ce03f80850669) (ReplayFast.packedGroup 6 0x1fdc03645d78c2a175a21fc663087e429a444c889115148fe330923ea35f10c48d7525d813a034292dc6db23be1234382525984de186292bc27f079d462e2aa88a7231549561f183ce8a83126c28b885f10ca451c41088310aea13940df8540a4a71d7c3e182348a7b14f44178840a4a31f543af524f850a0f22926c09d01b1492e3af87d50645461632b9184a35f46bc8855249a20e1c7a923c65d0e3d229e8a38757114d49163a88776a4870424920c1350f1a1d5291fc6e1214d48f604e80d2a4771a243a145c38b8614ac91cc82b10b948de32d871c911f13ac4475235a20e1c72919c0f701ad48c640f8842a45f199c396522d836a16a2915c7590b4948a628b9205892e15ba8fcc89f103e480a8f3ce07037637928efc6db0e0547561368618a383126c2b751af8a56209c420519d892e15ca8c8c75f0faa0c928c2c4310b85207640e9159905e14f28aac0f501ad44de139886aa22721142b751118296440a885c497210543b636b91f8a19f00dc8f345778e2215da861c493232142de3419110a13f1c3c88550938e32430a844c3f9211141ee2da9204a0eb1c2c8ac48a78e16467244dc71720f5175e2da85d6912b1bac89b489380aa42da448c711213d223e33d9074911b12f428348878e2a4552441c7112125220602591c090f316bc8ef487780a6475243ac26b235d21ce387918490db19ac889400188e2000242ac54321d9204e07d90ce87731c441dc45c38b5a170a090c0390241179e2d785e6843300ec10c42158076085210bc03b042d084e01d8212886b00f421a4433807a10ca21bc03d086d02c601b80b0815b00dc05640af806e02ba059c037016504d602581348267012c0994139809604e209bc04b026d04c60258130824b00e409240c78092031a065c0490195032602480c8819b01240664237809a08da11cc04d047108d60268234824f00e40934439807a10e210dc03b043508ee026823a824700e40914453809e114a22ac04f08a9114602784508e6f1c3439b480b9136204a3b3c8a70ecd080e4538202802f21e400b480190f220023e0c8790f811ede43c87b68edf21e43b747d390f21f4a3bdc8790ef5202643c880a8ea7223c3a947ff911e1ffa3dfc88f0f7d1e4644787908f0b223c3c247f9911e20223e5c7f90f951e863fc87a090632154418482b90aa20aa40bc855102d21ae441887290b3220c44047db91221f6a413c891104d201644888588fef1fdc40248498fee21b241dc7f71075208e3fb8822901f1fdc40747fd909221aa3fac8490fe91f5642487d48f8721243e147b990921ee23a8c8950ea11eee44a87fc8f3722543cd474f91261d3a3d7c8930f751ae644686b88ecf221c35c463190ee18c23b2c8750c61080e3d7820280db1d9c036475f8eca01b23aec75f00d91d563ae806c802f1d5400b47538ea6005a3a8c751002d489e21886570daa12e405482cf041a1722912c8b1224d214e3868852876b1c441da43bd8e220ef21dbc711076d0eee38883ba8e3b1c2c38e47238e161c8a2b9c70f0ae515be387856e8ae31c3c2b845758e1e15d22e2c5ad0b89171e2d685c68b9316b42e4520d80aa4832905c051241547fe2dc91fea2f701448bd51658cd645928cdc0552335422e38c908aa3331c648cc42f784be0bda8a9c5b522a517b602a85eca27709fc89d52238cfe44c2899c717226543d638c90f4a1c7015487150e984ba43a2122c0530489117e02a845e88c70154231445d80aa117222dc05508b5118602a8460a0ef015483b47478e2a1d1a3a2c7150e891d0e38a87428e931c543a4422b808608aa1e8c71907a1162638b8588841716ec10544278b72109a06ac05101a9036602880d88bf316dc2fc40d780a2035a068c05101a1034e02880d2817f00fc05f412f808204ba2ecc5b50bb117762da85dc8bef16dc2fb45f58b6e17d22f9c5b70be508a602182288463010c118422d808608b2117c043045d110e0228442888301142204447808a111a222c04508891126022844887931c641e443cb8e320f2a1e6c71907990f3e38c83cea1331c2c84c45db8b6a176a2efc5b50bbd1cb6389872c9d17010c745515180a64542840c045210121c643886309b330a6c14b8d988e9f1d3c00b52218142192290fc06d02421e0c3af521d9fb61a547ec521b96e2299c18b8a40a433117c2dc84230d95485e365811b241d4856322828b05121b2c909c51b0a3a00d2908cf772066168c81b520f8c8a483a8e5c149007a472a907c643014e44d2906c42108b9482e05080d2a413196410882a2a40f0d0c2018392a403480402a854ea40b16ec322822d0595480e24984eb09c53f4671782dd1fa13c1e1d28f068baf1b7485085d6a403153c2a5842308b947fe23f8485084d3c1e1d1808a9d672db42278b4a9d1701cc012822c9ba33a3c6e884d91d1538067008eb3037e3c1a8fec3a507191c963858724a30341f442b4899a3022262452c70b114947ee0a39102a3f316b442b87d90b8a0d6c2fd83950e0547de36786550e3f1c2c38f51f58fba1f2644187c8a3e73ebc7428353202147c624d90828e431c2c390509384ee424a882c2ab0c91229638f91051149207e441881e8fcf010401f801b003206bc2be818a8e4b1c943f351cb8a4e472a8f5c6df23d547be0208043067a0f8c1bf485b86b6216c44187dca3db)) (q (ReplayFast.packedGroup 6 0x181c10a53c188664efe3fb8772a77b040c28753bb81fa1432990c08526414ee6098801104694ede199826b04da1c229dac48108c10bae33582eaa7671fdc3c553b182164daa9d7c03b0c0617f48d453ad81120204286512d8c9e44b29d5c46d0ec14ea6081850d274f022419953a586760e2a88fd11f0725133e34382430be912fe25f84cf0c914e8e129803b009605048ba53a18292042429c8134a73f151c2b549ed862e27b29cec4d308814e6e43186b8a6af03c49ab53998ba611129cbc1170d954e560848122a7270cec3655391841208b21bac269005e43dc1ba938f8ba208b29c6c121001602b29c5c5310ad54e260858122a70f131422053858f06048a9c1c00b015d4e063d787b0a6ff1ee43c4537d8f1a04d29b6c08f26d94dee8da8776a6f3199432482b10bb14dde0908dff02654dd620d8440a6e70d1c01a5349a6921de29b6c0c926da1dda9b8c10f02ca04cc3c8879ca6df173c222536da36a02ba9b5c091015a05943cc8768a6d3026407880d2a6cf1b1c1c7473590d61fb44568734a6cb449c84ad09507694d8e132822ca25b44b438e536184ce08aa9afc0ff21914d760dc813f269a043c3bc8791026545e60229178a6b74744554935994820f545745357813202fa9aac5190a954d4e29186ca8d631ac41da5351821e04c29a7c0e101be3d7a9a6c09701914d2e07680e31bf94d263c88130a68f00e401e803b1cd94d16125823aa68711d469c5341840208e2307c75f0ffa183a99fd2130a9521e6373915b227221e299ec11b00694cee1008212a6730ad4115532986aa327464f8c6d192e168c8e552f5985a0d546514ac381ea0caa0e3d3290b1616342bc857d038e4ce45b88ac32676225c83e931325e94cee91b8b1aa6730f8c99c509d8e7242742d441c7838e2dca99cc719067a1b7c1e786450d954c0638c9300a63f0d0c98f53378a2614b299ac0f301ad4cce0908dff8f061e3a522c1bf1bfd0d763ed835c838f29140e393318b1a2d4a522d3290b2615f42c592cf0e7e2dc4963908b148a22843ac8b5d16922cb459e8b1b265f13ac8544b7f89d62dfa996c3531b152ae61428ab8a65709548ba5329838e2d4a522cac31489491e3689246a60f0d0c202930726114c9e1a1840507954c9632b92e2a6471dbc3c3532180fe0cca98fc401050a0f4298ec49709714c668ba9318a63720cc2b053199072158298bc6db0e014c5690a83c8a6270d0c20092d8a623090c1c9530f8d5e4c36313856ea5b30a1496c924ea0ff0e8483f530b84fe0f9c1e44af195f213ac5785309880a1d12983c64107a14c161fe8ae6a60719a4396530186861b2a943c553250d4be636f92f8838f071c2b681b10b3d4bd69598a64a5cf211c422918d115e4b9a975c2110dae1712973c3fd0e721cdc31486b107794ace1ff92b2a56b0f5c44152b38d021ce283fc33b21cd2916522871c8f431b4439042e9a5660a7695a872c838f071c97a92ea838f4b9c573888714ca2cf40b0897312ee14542b88b2d108e463497d86b507f209dc83f87a11086207c3e6870f0936071c174829d226d221e3448886a5ff1b6c38252fd868a091297dc3f904ee224297cc3a10e094bde1fc8277108e463444852f5a5ce2cf457392f38da214540b08571108a228438e87210caa19741e983d716ca28fc55392f18dca089c977c33b07420de2192c27b0599071e1fc81c685d709ec32441c981ca02ca0e3c27702c2126c34180c5256e071c27282e903920bac076846904960c9409f9250a5db05841dd52e7a5ce4b3c975c74b16e14b9e1a1840525cd4ba6108835aa5cf2cf436892e7112e45848f88b2ca5cf1c8438e83d30cba0f2413f8a3ea59f10141a192cf0e89291632d8a44a5cb14542b852e388621722970c22706fd2ae61f190f495632ac42758ab8a58f0f8c96352df867a485487a52dd84ca0cca96dc6a7246d4b660cd83d0a5af1c748908736a5ab48541e752d38dca429a315c62b0add4b4632d8b88a59f19041e8819b07914b3604c8034a597197438e4ac38da61b4456152c9844e1762522c65d14894b1e19e83caa26f1a0c89b52c589a21922961c161077a18bc8c142e9818a1a0c174461d8c3a1c72960c7f30f0a048295fc767112d4af60769177a2ee07c295dc0c50d06480a95cc64705994ade24d80c50d06138a95ac6330e894ace35f87450c820f22958c6890e894abe3118732a55b0cf41bd525787ce495a160c2c10c914a7633f885309d64a7490152ab8f061d72954c227254f19942ef52a58da248dc883910aa54709d419c83baa543144c295529f84fe0f2294ec1bd0b514a6e19e86caa5331b442aa87211132169a94bc6550d9e1c7294ac09f01b14a2628a9288a51b1b443748555251a169a949c41f08814a463428742a11b42342b7861f0c4e1c748908732a51f1b6444552898da2229c846856f11524a22946c84d10961d5c83e928b8e3a186c39952898c4e1cca943c5fb0e014a162fd844b0be54a0e4228570a503448438f527f8d0e17ca93ec209045149ee41588a0a4f303dc18652778452177293ac3d724dd49ce20d845aa4e348dc275922ba4562282937c71f23120eda936c6570aaa1b5428984310a5612c4414c815105149ae342847f091a17ca934c1b31dcd499e7c78f8909b2381a932d1470add498e3689236a4c31554833525f8866) (q (ReplayFast.packedGroup 6 0xdec1ca86fb0dfa535465387f3296a0f7c9608cc718be32c4075810b009a52b2a5ac465277652ea960c7f329620f7c9608c6518ae3164293804d01d652d21efcc19182e03ac02683dea583042c96043dd87ba19a41f994e5034241faa72c645034a530e16794cb05991fd634a8c7e8ee3304c0a48c8087bb0fcc63b86690d761cb432285b50b6e16ec2dc828f0e36163c2238c7b007a53943b68771236a1fd4a6181950352314c16782cd179a0994a65834d06da0f7463983af18f221dc637804d049a53a437c8c8508e653ac3ae94ed828230caa75c0db01ba0ccc17c8bf2a9d331cc01e85b50b6e1aec640870708e2053c8ea8761091603a463f54c3a9ca1db43c285b50b72111c32286c70d76304ca618199059e0b34a65834d06f61bf4640947d0292049aa72c5b50b72111c63d864529d6530c0cc82cf059a41fca6554c3982616d42dc844718f631dc36386bb18a606bc08580b5298631b41bf835529d231cc37d86fd190a51f4a7254e998ee0d540a3825327b5530e60985b50b72111c63d8c77056a536c6388c6f009a092ca74948f298631caa74cc1318a6042c2da85b9088e31ec36386bb069a0dec37d86fd190a32042398149295a03bca7454eb851e06a45e694e729d3141463f54e7895e03a405954e58b822b02a71c351028e0482a70c13d29bf042409854bf8d8e07441c954bba97634942378d38a3d352fc8f48ca2a9bb0d5499d51a9a96234246498c1f19ee32b467e94bf297605142e0804d040203b48d447f3829a051461443df8ec21fcc1ef54db8c8a534436286c729b3014ca6bc11b22695356a588d091986337c62e8c1f19ee0964075948f028a042c239834d02421e1c8ba804b187d534e078809901a15346021803f059d4b0696083dea99f0394a66c0910159532e2da85bb26c5532607780e11809531e0e98310a98b531460f834f182953161a883531925530e1a8949aa98333f42d18d00a97f09541278c8aa97b00f401d8c96a97711dc2398d1ea34f08048d354b9895e433aa5ad4b50eb952de07280ed17c14e363c1938ca96b1e0c09354b389a6111aa58c039007a3082a57c0f505f20ccaa56c039243d52ae1b6948ea95334e42d18d44a8d3015432285b70b7211f422f93bb059e0b34021810328d2521265dc09901a9329e6538cd3049632ea653c259049e329aa3ac47f28e9529e64194a59a6e168c6a154a39852168c613549781ca0244a4b54a18216472aa4fc86b0fda0eeaa4ec0dd22e9526e54d8aa308622a5aa4cc0e5012206cca4bc0ad292b05a40f954938f4652463c68130a91f16d42dd9464a91b339c67084af17a9522e2e08c7aa91304fc099548790021e4a621c04f0096310aa42c6c50b6e16e422e854ca9071b1c2db85bb048a103c1c654818b6a16ec134822c8b87195c21885c2a8ff13e42188d1ea8fb31ec2938c80a8f7145c2b854798b6a16e422254778ffa1d7aa3ac5b70b72151c22f5473a36a02b2a38cd471a7a168c643546f898a120c221409b8082026aa36c5b50b6e01d40398618a88f1d84a235251a4a20c82a34c15b011609aca34546b87020c2aa34c2670595519e07e8506a35b09141c741838d76122c8d6417f830605fc89a546584ce08b2a31cc7318da0d4c60954619a5a350c29c8c488137044404d9134a8bf16d42db8087010a18621dbc847231a0edaa2ec48b28b7040c286545982f205d401a52c98dca4b2298dd31b026943fe0258de48abf43fc2af50db8ebe1f9486d54578c6618ec18654558ac2202441c545387025114a28c665214d513e20d8444a89b200441c544b83ea51263d287830241511e3d381f4a88b0814114544385ca3efa1e4c34905120f22a20c5df04d2429a535c4f909e229aaa1fc663087a177aa1ec66b059d36c66d88fab05323fb2a1dc0fb0206135aa1cc6f10d9550dea1983cea86b0614a1983d0a2871b248a154338c8e0a24145889aa863145c2ba542f805e08b2a16c77b0f3d50ae374851721194a069408732a853145ca1348958b5e2252a13c71d284b441c8e05423907a4702a10c66f0e8948b6278849b0cea193c38e889f112e228440f91610eb2138c9168572a75f09549d7541f8b261d22a0ec89f10b21a5a8a1c589094a450a8e1c7612385506e24984dca83345740c2864707a145fe8bf871ca82f41f48be5415893e44ca3e7c0e7064202b48da87cea8270d0c1e4541190d61ae2a07d1e11085503640b885ca143112424390a0a81709a411854098c221c1aa03c44f244622b440f84dca80b470442288a10e45500e38a9392a80319cc32884f90d2d4ffe13a83b4a7fb05649fdc10103f94fe61a0812b06f54fde16882cd043a0a0401a53f5874243ca9f9c6d327e30f5c38f53efa2521cca9f6c1550ad54b2633292c8a5bf1c6496f53eb8da21c729f4c6f30d954cfe0178029267d4f9e1a982128eff203c3bf53e5a7a61d529f1c527021204929f0c6330c7e135a9efc5f90c31130e26a84c30c914f761a48289079d4f6e090839727b31f943c453d788ce106409193b308654f562f28236a7a71e343d78131046a06c416980d0a7a300dc0748754a79f17ac22e53cd81ca00dc02581090ec54f2e1b6812ea7931b942ef53c7901e1e5a9e2c527083210ca777c04f00963bba9e1c6850e9141c62d19070a75f013401d8201275e08dc3d787b10eaa) (ReplayFast.packedGroup 6 0x10ac09153e382b20404a97415d8dea3f9c0ae93cf89021746018951b1fd9057637a8fe7271e3f94739813d00960dd40838029003600bc7f585272af617342e88229279e4f8c869815d0ec606946cf82cd01ba09ec06a8e14a7c7149c09e804b06ea041c06d8762a79f00bc114813d00960dd408387630902006c0188cc3198a036c86981571eb603940768d9f1fd20ac49e784bf897e14222e8d57b0ba216f473986f51fce4e3c7f28527027a012c01c83750052006c1a68341044e4f8c1bd8787100245d421c80db0952434c05f81571b3e03947ad557b8dea3f9c9c78fe51ce604f4025803906ea00bc116834d06824f8c3c3917521ce006c06d90d3005e0ea411646f58dea119c9c78fe48deb39cc09e804b00720dd437a8feb091a1bfc7ee91030046006c06d808b02b23d6c07280ed1b3e4eec7f45571826a559e9e38454a71f00c49cc46f5805e00c4ab893a10f1e1e0c09e948727c616f41a6822c83eb168c0fa43758dea3f7412d8fef04a63e6c6618cc506ea1bd47ee825b1fde094c7cd824d1f7e091c01780311986331473993991fca55ec116938f0b7a55f412283472ace4fa416986f51fba09347df8ecb00d20194083811921fa3c4c1818e15037e55fe9a494c4aacf1bd47ee802f068e096c7f78ecb00d600a4011801b0062330c6628feb290e3f9cab3921321ae152aa43c52708324e84a438436aafb1bd47ee82531f36096c7f7802f048e55ec308822caa070564a81557b8dea0d0487355798332046a9c2c561270a20d2abbc1f7271a1e92a24c5a3289207daabac6fb1fe155962d18fe9263711f422d46f58052008c00d802f0062330c66283472aca3e6c12482551f7e3fbc98d85ef2ace484c37a86caa63755947cd82551fde0d1c765806b00d2041c6618cc51fce1bd437f90f71fd639cc29c931b2742149c3c78fe5236a01940188cc3198a121c22284410b9e12a436581191e26134caab8d9eaae7121c2225571a7323f92ab3c48108bd55966628cc3068e559cab286cb005e091c1b786dd045955be07980d2aad706a416655659fde093c7df83871fc63b2c35e8115023239cc78981c12aca55ac7f5556d84525144116556b8dfa3fc2ab2c0691d96041c098878f0f0655941a68120aacb01a4765810702621e343d1878f236a0194123802f045208b41478665214e55ac7ad81f3299e168c6cf8fe9099a120cab2556b80c25512ab3c3a12acd55a6240845aaacf330c66283751ce60d1c123802f045a17442e986cb1fca1474765806b00d2041c01886110dfe18547f5845f0a4e3f9c29c931aa927524c0f85539aa720482ab2c1490062558408381230f061e9403281f70b4614147f4556383723b2aab0c5272abf11047f2555d883611ec220555b890a15aaaacc0e9095e02baaabc091015d55560d08e72aaa711a422851cf827e06cc8e78132aaa309bc045554f82b203cc0fe554d82b207f2aa5c14104b604c4aa4c39b2a8f1f943ca54df827a048c3c0878d29bd55160d28d9eaa8712140455541839e07f2a9fc08f01ba0322a9ec1f122e745cc1cd553b824654e63c195378f4a07c2a9ac47f08b554ce1c186caaa6309a486953ab809e4eaaa95c0e72a5554be00d8023011554b600c802101150dbe1b783630d954e368da938caa57051c12b829b06a20e6c9ed87df001651ca093d3d9024d54a602581b322ed549e025813d0eaa1e349c58134aa4b1224a91c1010a0d548620e8442aa3f1224286551d8912546e2a3845aaa33013c20c925eaa2f122c287437186c608b21b2c12f06ca0dc43655515828a4e22a89c5d308854e662439398aa230b94063544584ba5112a87c4d9019154360df82dd018d542e0408089017e00b42205509837e4d323b1c0390ec549760eb925caa0f0aec1965505811e12bc0585503807e03e404555018912143aa7fc79f0ede02baa7ec41f088d0bf62c8819b21810bc617882fd0c9153ee29c8132a9f3042c1a98120a9ef0a64058407f80fe021c28654f5890217bc90654f38f8608e2a78c033045953be01d8143009611e499554eb827e043c0d991cf026153a623084630106539601680d4a17b020c85e54db8492080410b54d983e643ec091527388f649ca85fc103217d535e17a824500560352a6ac03d08e245d29c3c483270d531604b80c6a98714e462654b197c2168c5f154ad96b217f45ad4d179a2e168c68a535d81be4d72a34cc650b46318a487c64529850f7e1d0948e87bb0f7433486bb07e61cb432294d10d8e16d42dc871b0b1e111c1ef890f059e532c132907f032a0db409591a9241e508e0299366a35303d4199892785f20bd41c549218a2a508a48bc05100de0c44199490f8b6a16e422383df0c8a534436286c70d76066405d80b503520ad41bf91a929ae16d42dc844700ea245c4908927123e243c9dd947ea7ab339c2d18ce8a653094c1cc51a9856a1914a6886c50d8e306c37d94d92351306ea628c8f19be0d5460d51a9a96a0ad4a6294b10c8a534414791e9235230b46108c17183630542e0804d040209ac37e821506661fcc3d887b305a61ebc3ae93d501da308ca348c26a3531b1c36291a9277601d4a6b51a9a98a07ac8d4835518aa323c08586fd26510f7e32294d10d8a1b1c2da828f059a0b240cc80b50352536c1ef8e8b29ad4b0606f8c0487bf52c436386bb069a)))) (q (q (ReplayFast.packedGroup 6 0x50c0ae81070abe006c04480310a4e55842628fe49f7f057400d80812a3d367e06e80ae8b9f12a4a92415d9fd2057409e85ce998b198c2ec415d82ba173e739811703423d6a158c2b10c91005600a821486eb1064aa9415d8072012c00d8375006205743db85cf025245d47f284771fde098c134826f1f7e3e6c7ee820106a6085c2de95728b9f03a46cf81172abd05763c98119820e04d208bc04b06ea041c018813f02ba3c4c08c8117022239cc01c85cf1fd203b466292409fcf080411a415d82ba3fa42e7d3ad00350576025813f020e06cca4487930f1e46d400d808906ea00c407681291fca4e746cf933f088104a601e846f22e9044e262850680370dd4083803102ba04447898ecb0096549c7ad81b3027e044c7f494951c2a037c0948feb003603f46cf80370b9e3f9ca9794890f2645d423393871fc954be29890bc8b9f044c7f481290b9e3faa094d52f2a4e3d6ca4a8e1501be044c7f4815d1d9604fc0888f130366012c1ba8107006204a47f393871fca53543c995628253549c7ad94951c2a037c0898fe902ba3b2c09f81111e2606cc0258375020e53ec235879322ea535401b8fe51b3e03f4094552faa4e3d6ca4a8e1501be044c7f4815d1d9604fc0888f130366012c1ba810708fa12242418fe71fd63f94a7d94d50f2552560898fe902ba03dca4a81a91b3d52560ae81131fd2006c7f581291fca3b2ca938f5b027e044478981b300960dd4083803101ca52540f994d50f2604cca7d85312aca3f9a00dc02300360554244808aa92b04a47f2803d02ba3b2ca938f5b027e012c1ba87a70f521d84a6a84651fd60554a97412982263fa40ae8483025254ba376d495015d044ea938f5b02ba3b2c0888f13022a044c1ba8107006203b466295291b3e562401e8fe52b1a03c4aa18feb0b46473c29886ecaa87008c00d81552a8556360ae95271eb603b4765813f02223c4c0d981071c2a56347f393492a1d5636ac4803d1fca00c423d84412b1200f47f2837502ba04447898ecb2a4e3d6c0188113022a3314a9484d31b3d56260ae8ecb2a4e3d6c09f804b0062044c08a8cc501da0dd4ac4558b88fe022aa87c0972a1d56263aa810702ba04447898ecb2a4e3d6c09f81b3292133162328477198a3fbaa94c03701da4dbe09f9528998b330c662846f1fca4dbc3655563826614c422d55458dee43daa93c1a102b94cfe2549556897f070ca8742d189061324a33415d82ba3fbc25f8feb08f24cfc7398375020e00c4765804b05a23f9429387630abe14c429c8fed1fce116c23e8fe901da03a40718f5b1b3e38549bec1d326d1157e091937d0f010b46765804b02ba3fbc25f8feb08f24cfc739803906ea041caa295271eb60b44091855f0f023fa43c6956311010b4623c95892a8a012c1685589809600e41ba84831fd203b42d191c285a311e401c83750062558416884c51b3e3fa407285a32b0345d441c8562aa8b00c429885391fce11ec22d5527aa8a549c765815d1fde12fc7f5933f1ce63f9c23d847906ea041c01893852ac256042628fe8ab03012c9be93d0aa4f3b2c025815d1fde12fc7f58479267e39cc1ba810700624e843c7878d0f06048c0d28d9f27a23fa424184c52ac1174625480ae8abf03b42d1855e897f12fc7f3847f0ba1547623991768deb4eec0d745cf8062547225fcecb1ce6173c7ad95271fd2122499f815d1fde0dd40838023003600bc6618cc52ac61bd406d80e501be022c6cf81311c2a056c3ca878f1fba1f0c3c18121069a0d4c7cd8229056232ec16984bf060a560225fc489097d1bd62e78f5b2a4e3fa437a9563836200a4ab18e152b0f03dc06955278b9e3d6c07686f50b9e3d6ca938ecb036606ec7898fed1fc605d47f895858e7e167aac0cfbf0bca08eaa93c1b10b9e3d6c07686f5809e0dd40ae8fef08da4cfc73980390b9e45dc7ad45cfa67e05747f78e7306ea008c00d81590b9e3fa423b8ecb2b023f9c37a808b01b6056401c81072a4d1bd62428fe50dea00e41ba93ab0eda06940c88d9f1e26560e0489558ab033fb4abec47f02b24e7aabdc76d015e55d62548440a7c7024407491c52ab14cfe99f8e728b9f12249f1415d9ce6008c2e7815d028a05247ad957b1fd5557e0d28f5a8ddb14e49398fe682bb173c0ae8f9b1ce600c4376955f1fd6149c7f284872739557e1ba81072af91bb60ae9575020e39cc09187890fca3e6c1ba8fdd06a60e722e7c5cf0dda3fc29e7c45b1fcd173e73985cf267f04f476545cf9b3e173c739810702464f3c06d80e501d203747ad8fe91c2a122c9f18feb2abe4cfc7f3555f9d961e043c693a0a67f00a4011801b0062116c06981d3267d4f3e6cf85cf020e39ccac1837500621d8c232958109524f3c238955ea79f39cc6cf85cf2b0212a4ac1810706ea1d8c23280311fd6557c23393cf1fcd560608381230f0e1dbc6618cc52b094ca61a993288b9f560c739803906ea00c46618cc52b023fac0a485271fca121c22284410b9e12a42628fe901d211d43ae91b52b0b02bc0488f13272f04649cb558380963b2aac0c15d1f3639cc7658375020e04f4abec6ff1fba0d4c9ed557b891a540a168c5272ac2134c7f242c7858e18ec168415d82ba3b2a37ac0e92a89057601886f51fce4e3c7f2815d08e211bc7f58fe92a3b54747f6551b811e019c8da8783015e) (ReplayFast.packedGroup 6 0x4bab39c5af0cf6126c43556718a3a046a963c16f258d0d061a0966f8c861b2ab35c6df067a48542c2442b885659aa1a0c33f068159b62a99664acd713dc258462d8c5a1ad41da56698bf65992b33c2330725599636f83a10e0d598e3fe860aacc3170421a52558dba573a2c2c33d24a9061e0c38585226a4c02b2fc5fb0852429ab2ec2852cb7101c1e65635886258d2b2cc6bf0e0d595e249886aacab1a0c435565380a601542fc56518c8e0b2ab27c2350f821e4ab26c0890489592e24b84b6ac9308141c75647840a09128ddd1bb03e51bb604880e50dd9591633190a6ac874ccc098564182160482a25c10b028a512ab1fc039007a14bab1ec6630bb558ee1a184052ba958e62029412ac4716bcb11563789da5582b1ac52f263a047405481aea5df1b7c9775633881a4c42b18c863112958be2d7867b10d50ee63f883b8ac5b1464365562b8cf621bab14d445068a0e4ab12c6752c49589e07691cea47348e4297562589da1a5aadad5b52c01588e375888aac431a142fa561f84e221aa1dec7111082211c445918d0c5a0ef2b0ec485088115de0b085768a83113c2a08894abfb50fcafe560d8e22058424b960cac3318e432382ceabfb16d4332915b2bfa5862b0dc043007e0b1ab0bc689081e1d229e4d3c92c2e1762b0cd15b2592585e2438440971719443268b8aac2b00c40c55613a72e062a970c6e525c1584624984b8ac1f03ec05f560da22e5802b05c193059d582632f886aac0f087416755b99dba06e47134f6b9ed656e476a56058a2a126c2ba516d8cea45b2a19d43322860f3a84dc6e521355756aea83d0abff1b5421895ff2c031454b005603a3c220549135601892e15d2affd40f0b9157f620e8648abf7107422355f9890a1112afbc6770d31426e33190a721361762afac221006952562009494abe7573caeb8440abe3107422055ef80da208c27f55ed88ee3d6aaf5c155025d57a602a84590069579e1308244abcb18fc2c455e384da0cd2af0c3350619577e28a8574abbb040c19a4425884a148aaedc30b22f60c42aecc02d01a5575eae78089090e575a8a9d1530489575e11485d8a827504caeac6410e91574e0b795caaba350cc8a183d0a137088484d55cf8bbe510411455cd82de4c7aae5c34308060f42ae4c285080e0f42932d1310a2e499445455c790de21eaa1bc28521e945160c294368b8b195436785c486831b241a091450b11571619e9256a93f1c44a4f5309a6121904adb51878d0e133c12185fb230d570e13f9412aad341e4ab484cea87b426489092b2a6c719aca1e93630599570635b85748f970f6c1398317213248243e588a2ab7f4fcc8c492b4a7ff0ce41ea93fea5ab1c6496a53158e324c52843c70d210d546e0a2951aa70b05249c2551988ce54621b2c15306c9245e0398916a9b30514a6c55bd88fa15aa9edc14727b54de62da9378a42b1c6490a521980aa4862861c6512185427e24b909ea1131c44844543f87da50faa26c46b28994a8636892a0861f06fc18751cf821e473a25fc0e3097d521e2359486aa1b025ca8653cd827e4f32a03c67f280d46be36a91aea0f718d483d55ad828656b2accc0432b3142fe24190bea9f3051ca7c550f81c6543aa7bc0e729ed53ee0a194faaa0b038ca8254dd84925372a4cc13f2931535e07a94d6ab770514091536d81ba4db29e2c46b27894f9e12993e6840716cc10155b181f656c2ad0c4812b41566e134959a8173128405c437184ce0dc2a89c4872a254cee124933a921f18d448753cb82a64f2a9d2c3a12749225633d8894a673099499c534f81c64d3a9a5c0ef2695220609e888090ef097c43b4855883e2152409c26b102543fe02490fea89f11eca274cbb81e232ea954c48528f1456e37292a88bdb11ec2f650e9808643a2843c5af210e456aadcc1b91c3d56de2029412ab230d04ac85197a282465c0b983ce83f74634451872083f307ec0fc808aa87f1b94113886d287e0a0413e8035068204ac1bf55b58fe20eeaad9c5992785467e135919eab63099415a8334a89b050c20c8539086e51342b04cc58882331422255af88fa1182ad6c539021e04d2ad5c04b02861d82969c22925a608aaad4c24f0b82080410a55a78dba17629dfc06b00ca02cc9df8434ab4b003c06555a3850e0c1491055a18bde1172acfc0f72b3b076491e559b8ba608b2accd0e9288a1b9421f5597807a1ffc3b08009086556560b490f8ab2706d4a6250bf808a03f4264808b004e110a3e9c7d30f513f9607e8fe4814b09b485f40a3814a028c3245591867e00d2ac7c5470b394e1e20d9386ab1b03dc28355898cb6125c258529b8e324a6aab2c68908261d12ab1c17702e644d2ab0c49309614d26895869c8d5711f422e430faa12043c9a44309861e190418446318d5a1aac318555f88064b1aaaac5af0ce221baaa1c611099d54be4588738aa4f44d4840841b0d960d2401a54df913e47842e454958686493aa1ac6c90af250d29e7c64f27e502e605c905f8502029a71ece3d20ce136482f539d8b2e1d1a9cac7990f014cfe08494de9fdf04f49ca4feba36a555a00dc01b1d953f9626480be9f7f13242204f5ba8ee182a6cfd175022f1e4c098401b822e14c400d8089010a367c2b58fea9b3f045c298801b011200c429c93ce82bb023c6cf4117822e3d6caaa8fbf1fd6)) (q (ReplayFast.packedGroup 6 0x5e5c8c2579b912e4584bccd1f116615aee07a82f52d4944362fd844b2d05224eb5d910d08fe224a950c43124c649ec9505797a3b2498ab68c2a701ce0a8a152d6d10b5203ac07282a4ada303bc07482a48a1747c428596d0af271a04bc95795a2421ce2b96d40d2e594cde2aa9336af270fec39c52e7892e19fc8f892e710850a5631782948d631ce439b86290d615e4621890baaf1f165cb3e578d84ee5952bc5d24923e15e261de8574a8ef10c432b9476af0f021c0fe57818a265e02bc2c8ad25655e0e28a84310a5d4cce084813d26655e062aa852a8e6b1c3433f84930e6951de27590ba8973125c28a865708621c342d69765221646bc421884123c220544358827230a12e425886790a5e095423b80e9029251dabbfc7b70fc544be3268431225e498a8f1c64d0862125c88584f923c54a263749288aefb19cc39c577b8b161672bbcc4f127d6226485445418dd61502897d12f2c6d5dde2fe9724aeeb155480257738a2a1954a135631ac62210abb8c10b2a730514a9c56358a2a58d2bb7c4f121515db6b5185972bc942268b090b521115dae32793eaad8f5b1c9f5576989e247c491892b6852b0a5425c526d89d6124c9365477a8ee1832bb3c4f921655d96885940f2649584e23f845ea45b1b4c91640a38146584abb1c0ff06695d8626c8ef6aaa3122caa8575f9c8206e477e575d8ce64992badc4f10c9e169444c871caeb310443a357578e725d5645388a8aea71a9c38e51a78492469a9dcc7910f7e4ee2ba8c08f018d5d3e254955cae9b07cc8dbd1b729c15d2e242804500a203d48cf5749a00a39dc2938ff8ae8f0f9cb2d52ab8292042c95541258f0e0492ba2c0fb0669176e2fd85daacb70a140b7965aae87145c8e045c58b8a476494b558988e211d4ac4574190a21692b9fd1c5299d5cf624b886aae774494a2285f4ae730f5c55554138d8e504ab9bc4732cc112fe04b84beaa1b0384a8653258daa4c922f4c6e70bd1461636a91849717193c5c552eb8cb24baa1b8c20906e14f9602693e4aa4f0154a93485b8cb24bac108885aae6b05143b157338cae5cb2b98d1f1161920a641484b8ae5f451c43954378cc250dab96c4312e515cae44f88152e5142ee24990baae5313acab0484d909a1692b93c67509e21a5ab92c6710d2d5c8e2498870ae23025cb885721817a0b1ab8fc58f16255c7621485fb247d5c6e52b8317145d5c665538a4f062e28a2b8bc2590f9d4dde0849376ae2b09dc1da516d8ca245b2b89cfef1d09106e20d8442a98f0754a635711837e4dc2b87c6b324095c36278869cae1713e4328869cae1319cc34b565f8cfe50625c6c4f11719506e275941a896b1a5cb2f84b4acaf196cb2b57078b5a195c388868104ee21aab82c71104ea194c4354b7b89e213e45bd4aad89f22ab2b81c0eb22ed5c0627c85a4a5574aac09256ff8d6615d29e4c67f224d0aa615482b70c911b9637293c8adf7008cb7d56958e4a0ed21e6c3cd0c825a52b7ec64f0e395bee038812eadf319cc33f8b9cadef01440ef435d86ba2272b7ac4930d2e4a1426e56f3a46e448491156c984ee5b72913d227176158a613a83d92d9246241da42e987d60ba2b04c71104ea50662499608a5bf06142ca914328310a8614a82a110d51b8e37085df2c52573a1f2c6e307ca4b7ab78c67322615bbe32c87648c571c3c39988ab0c5622a2b76d0e9071d47b68f69208add70ff49ff536587f61a0413b9364add3222c420856eadcf06d48bb56e58e1a16bc33c9410adc742d442b56e18dc60fc439656df8b1a2d32b6ec683092621bab2ac49b2ca95b6e2ce8746adb346dc09b5159a2b222aab6bc51525c55b5632082ccada71b249b984a30b1112960bc84a50b1108fe11f95daada319fc399562b8b5e58aa2f4c6790bd15b3ea4a83c904895b3619c96cb84ee0eeab64c3d9248d07ee1eb81faa57f0ce495f93f2ad8f441c97256c58c9a21aab61c447091d5b0685a92eca9af097ca6b56bf87f256faa09c6bb0b6a43a41bc4aafa8262abab5ec17b24ad5aee28c85950a955ae62c99616ad6f08243655373868a4dcaafdd5fb29fa1622b50d6a12d360f0c31f8188a8272b3c2768ab4a79350dc9e4436786ce1b2a316c7e90c5a4212993c19b0b11062628c85930b11061e1a18189264e10140c39412ad6b010c020837eac3f1a24a0f50878cf2421a973c81523c216b432b961f244d44fe89f910aa5c705849738570a473195c91c92e2ad67211488556b18cb656fab57c50b23e118ae44591470c555ab61f59168ad57103487941e783ce078c04e80d483f707ec44156a9a06e409c2938e84aabf05bcaaf56a78d7a1542b52c25f06555a8e2cb9690ad43164c3a353a781064e9a86cc7150d124362b4fc5990e8d5a760b7859ca46b48d48f8569b8b261d0ab4cc4110e8957562cb840b030a5752b4bc73f07a15a562cc8330ad271fc4972569188221d22b47c48308915a36208968b8b321d22ae1c3e92b855a260ef873f03c1590e084813d2c8510261f28408a53f0fa494f568787d65252adbc3eb04fe56dab42c27b10d95a0e34285f2ad03121422450bba1765582afac6892be959ee42c8850abeb1664b3d5437808a010c2ef53c9abea4f22204c409286d59fe2059198acfb1a24b3dc4130e9146be28a91aeacf310442cc81e6acef01bc01a567582a6) (q (ReplayFast.packedGroup 6 0x60a60d18cf6b04f06945ee4233872a08cc9b35825828a0482c11d7d3051e02b2c10d2191a39607e14f933ab03b093411a581b82da44d2c0ccb4f042228da2ffca3b0bfa17fc8c84bf981be03ac5fc57df8c8a18d4bef581792ce4bac46f580fb01e06cc0da8beeb02b01440298310b0271a6489597b29a2f19c48964c799a2e31e2c08d5970ed9603e61981bf17e5044602085bb0b7202740888034b01b02443e755e3aefe578ac05c0df3013031cc03c775300b1e8c0f85803afb22dcac00d7ff1a515ff6bfe8c7ca6874d0c23c84771a654d0e9a18d44a8df16d42dc946eafff34e42f28cb6affb31bc2f28c84a9bf195436794df252d560629c9580aff734742e08c98aff32f745f18527178d5fde13595dca8fb51f460957f59a96349c2e08ca4a7bf4f7c642547fa8fe3342be5c6450d8e5f2abf9c5b50b6e122c92c57f183a24322bf7c5b50b6e4962b71d2eb2dc64ffabe9c5b50b765f4abf6cc9d179e12bc64b57eb98e20a5c63b41c9a36a0722b9ccb752e722baa67ecbd919ee12bc67e57e9979a31c414c8c6cacef16ec2dc80772ced5f9e115836b05995f966188bf10372314abf1c26304895f869758805113a4262befc0b5059d5f766368c73069e31dabedcc9319860a645ec57d7997e323c14c8bd499c7094c12b8c8c995332a42f28ce2af9f322c2e08cb0a5b34b641fa57cbaac60f3aa45c6c70b6e16ec1c6887726cd4f7ea458c6c930f530463b442f86a64f6a18fc48d27bd08f611e8b730b6a0c7c3a683dd07420f7c37d8b69085e290c4c38aaaa8ff30642938cc6994701f403a86c50d8e1b0435d81a10322485a4c3c21119450c7e11e8b73085e352c5b085b516d2190c31a85b724b21bfc245848728e22d04a3f8b1f034a135a11ec6c7047a0c7cbe5838e924f329466b829917d10c7e2db85b5047a1be449385fb16e61b1c2dd86bb0e9a0f7439497ad06f22da45b789871306290c555864d0ce208449758c8f191a327c402814f063e095c43f910308ea1a5abcfc6c50d8e1b0435d81cd242d5dfe2da85b72973020c040861887330e64bbf933aa1b716dc2dc979e924f16dc2da823d0d7609b48ea8083091a0cd438283dd0e9908f65b986bb0e0e08f4217c5b50b6e5f5c5b4423daf9e436c5b98ced1946249c604842f190a056411e8cd329725f665348317148552e66048cd301c20124129863d0c8a0c3420681fd189a020c08080f9028251e469c8be71a4a52ec14c94b8847b1b1c19680ff23260cd4206823d071510be0248ced21b6328c129803b01be052c2da842f16d1249e67690db1946094c01d97cf0b6a249c66997d9190a052c0758b69130e10be5a0910308ca10bca3c8d24afb3056407986c703fa07441c64927924e0cb2bebc5fd16dd5f4634a8cd6a1b716d42dd90db2f9e08ba86dc5b50b76436c132822b2f9f0f743a697ce924f1b1c49350db8d8e1aecbe8837b069a010c5b986450b6a18d42dd85b927f25f5c11582cd22c6067405a8447006a436c0298ca6afaf1b1c12e838ea1b716d42db8b6916de261c4c18b410bfa33b46698c851a4a052c075842f21b55f4635d97d10e055f562da85bb05665f4e132822aafa30fc43a647f5990a1fd463857cf8d761c0abe6c3390dae09d4108920923ea0d6ab9fcc7b17ba317c07281452e7d5f2e2da85b70d76098cb96c7052d9f123430c567181ca57260a281f0a42b125c24d8b0ca34312248d051398c9e45322f4d17d227217a2903cf511b220a647b2515f8ae2441c3d0511594be0c5c51b43c7967a2cb45b2972d163505f60be97c9080645ac1a1920704c246f40b7834907a20f1c90a828b0d7a1bdc2a695e9035659c20bed7c90686100c8de916b22be445498a817d0d7a1bdc2a643c7ab920d2412241818066090422e417d82fa0604be49207080645ac13083c7051257a4b6757c982de100c1a195c90796069c03b801901aa077a831d06d20c6136472057c78a325f0296dc4eb109a451c3ab92db24095f163429652aa63010ca984db79b3a36dc1c38da8af871b6c98057c180aa1542bdfd24501915ef61a286caaf7705c489955d5830a575436495e49297252c4a7808aab170154ac5508b82f6422a833c4eb0a0a419aa0fc1890c7e507a3b5c2570ed5474e24d887323a6446abdcc8ab0fb622b43e491e10cb209d419c83d50dae084497582a306b65b441af85c908e609648fd55a580da1d8440787792b4a114a452c681114938b60da8e2caf6f11f422f569586721b4cb4a511b8dd6446ab37c7172cde16221a0c6df0e2e14642c9834103115b164569222a51f145494753c98b5a5b12893c0f506651c9639283baa12b18c49e444bb81fa545a259c4bb0c3e12ca452c8a5224e1aa484a5127a24e1a8c45257b5a32a0912bd9c64f0e3d5bbe2d6871104ea5bbabd8c5ad0cae124c3b257af8c9e56fabd6c26904550d261a4828907a15eae76f81b91c51446e33d911aaf531b9c940562d8e2e58b2bd3c5e910c21392bd2c5310b395e8e0628a66a8ef47c459747d18b5a51da109c25106421f443da8761000f001c10957a18b162b7a8d3c04d234d4bee38892faae430fb4b9055e5abca1d22bc6d727164157060b092ed0d6e15c297dc16109365e343f688432b824beab91c5ad0cae5c8c901579f89021172b96c6572e5a4612b64c7112d915e760d684d6af2f) (ReplayFast.packedGroup 6 0x1c1c24291b09a4f309c06086c70b6e16ec35d8d2710ee600486d8ce706f632741be8353156d436e2db899b01fe01140d2979f2191349e01c8d390092030466694c904b24aa469981490ec21db4692c5b50b72111c25484d302ba2f82691c7c30ef934860df8bc89a3f16d42db91d48a0351bc63f40cb819a11a46708d1d09ce038c2da85b928f2111c25484d3179a023c05787690ee61dd441180cb0a020b4c9d387f49a3b16d42dc957299c333840664cf787b21c7a670c1a50182328e651947898f7352cbe88d3c98bf16d4a274c41a14a2202610d37b01592ffe07291ce84671b1402a854c819b31040668c21032a068462f8c7b17fe08ca663c05125992f763c69804846704fc0668c21035606a467b8bdd01ca08cca6791b52a6d32c6244856a97ff033461081b30372317c0888bfe8f830504c0e839b0f821f8a088c0510221325e2db85b92f6d08ce147829f0536325cbe98cc6819b08cc0668ce1023a095c1298cc706f6325a119c233019a33840a38c41021234745ee8d1f0242348c6584d1f819a33842da85bb069a0d4c1a88c9719ee0afc1174d1d988204241198d1f019a33840a385b501d232c4090834d06a6325c1c09366996304240258d1f019a33840a380390b6e16e43c087870f1a45d423284691a3a117c29881349027097c2ffc2f522a10cae04880e7015908ce0668ce10bfe16d4195834d06a6325c1c082328bff16d42db824704b634942458618846708cc658432b819a338486d93da83af1e9c3f081cb828e4ca2066cd27019a072c63d814503ae00e437d8d25198e0964075982f0c8a16d431a85b70332066c5ee82cd065617fc51e444d811e02b215cc2cb07e9072e0c881d6819b075c22687830b6a16ec0668bdd2672065c64b8cf706aa063c90c40cd819a11348da8d2103962ffc04782b90159072e40981d7089a1e0c0e5921998f6051409090db82123102690c1d701ca037463d8bff0397055c0e591929a230be492e4813869a523c64b835519ee066c0eb42b9851e5fda0ebc813057231ec22691b518be075c5ee810b019a1e0c09080630292555c2e78d2090270ae463d834d291e325c1aa81a719ed0ae662f81d717ba033422691b5299e0a3c19597f7198d075e62f810b305e03342268783057231ec0a28121069a523c64b982103ae0954bf98d24857360f4c14810b089a1e0c090834d06aa523c64b41d798be042c226878318f60514090834d291e325c1aa8cf703ae204c66341d798f6051462f803901d61d843bc81d717fe564c16e82df19620e1c68841d7807e047436286c70b7616e4028933c819b047401c86c50d8e16ec2dc80cd1962013469182b9198e092c86d8c7b028a486416e8bff00a2075c9b0803f267b026499e536183ae436c0668cb10572331c125804d305600e45ee832b2e7d075e15c8cc7019a32c401c804d1a46092c86d8c7b028a347cc1593611a22486416e8bff05a6075c92652199a3e4864c15924aa6c3092c02682db2496486690c8d26a1b70ae4663844d1a4646d4c13832b299a60da195c5b50b760a3c14c9361192d0ae622687b3019a32c469191b521b62ffc15c8bdd011e0cac63d80ad051e5f4cc198c968657436c5ff82b917ba023c22680cd1962348c026982b1a3e46d401c81453046325c0ae82490ec21e9c3bc9825037a0cac6885825819213ac0f9432bb06a310215cd0db17fe09ac0668cb11a460134c1580390b6a16ec99c80fb192e0924c1282b9032e0cac62f82d3012e068c63d8145036a1d843bc80c6b04b16ec2da9339192e11343c18cf706aa06640d28c5f18f6042cc1250db889a348c3c18051307e325cc1c8c7b028a436c01f8099226a041c0d68cf724a70d5409050db80720334658844d0f66348cc1f8c97049260ac026983918f605145ee90db19ee494c147819b2e7d494e64b824901ea09ac19582d324a560fe135844d0b6a16eca47822b26720d341478bdd271a60f609e8c40b07311343d980cd1962325c0d28bdd3067069c67b90db853e5372691cd1f01d203b45ee81a518f50336c158d1f04c2454406680ef01c6331c17a8bfe819b0334620813d04c245441c38d11305e00e431e864522ea1e4c69140cd84c2454416983871a2231042da85bb30721e4c3bd9833198e0bd45ff81c52ea203345ee84d92672347464b90db04aa3492c19c25107be325a691d83329c20c340dd81c11a4631ec62f983b81e65672226c78f089a60e61c38c411a2253840dd81c118f660de0c88c5eb04316dc2dc846530421bfc692846d08ba3472c10c4650d8e1b042db86bb1a4211aca429820b057347c23a94bb0dfe348290cc6950df63492226ccb1009a1ef43c780390d8e1b042db86bb18820e4c09e810929c204d42989835198e092c6919839306e020c06d982b24321d745ff8d1d05ba11349a25837836260dc0fe8bff037231eac1cc13d021204d429886c70d8216dc35d808702b6486469093a11a3960ae36386c10b6e1aec04180db01ee4864c15875cb06f06c40fe8c7b0366567462f5835836260d45ff80f505f2497462f81b3219231eac1ac1b103724d7c63d583384d60e1c8a882f51a2231045ff81c529c160c6026824f0eb960be0258c40b05b069c39654bd801a02b2929c04d192e52f41009252b057347c2348d1c86f71b1c35d97d506f6532a90fc109243d))))) (q (q (q (ReplayFast.packedGroup 6 0x545427fd3232aad04462349174819711b48ba4069819a347462f84ff00d20f7c2e84069819a16d42dc94b309fe208c127811118be0334a3780cb17e232dc2d1806897e3044427f882304aa317c1238259182201945f84c118c8a16d431a85bb191a5f9ca474bf18b6e16ec12282d3070e032c40983df182a2f3c64a8c3517ea06ecba88b87a14a5382034c06900ca091c2da85bb182e329c5e891e9186e523c115834d051e4e34a4c87a518ae07cc0dc81bb17ee2adc6574823822213fc0348065048e317c066946f019616d42dd94a9185a208ca47822b069a0a3c68a957717cd2ade07a8d10904701a403280cb23d20e1c68d8c4d03765d32088c4ff18be0334a3780cb0b6a52aca2781950ba2208ca548110904752ac0328255259a326461a8c550b46473a2e8cd4504aa327a27fc0cd28de4d0c06585b50b7213fc69985d129662f8c0ca88228ba313fc55b8d2b0ba2032c066946f1a6603b46a287f3185200e49d58d288ba303342da944f1a2a13fc5f180cb019a51bc699934328f21744411cc652a52311a2e8c0cd28de4d0c27f8d1517c6317c1ca93291886174425480cb1a6603b42da85bb011206543f9875d236a02cc147822b193e0a7c0cd94c08ba3494c06644ff819a51bc06585b50b7213fca5994b689ff032c27f80cd28de4d0c55b8c4326c205342da85b9104600e43ae91b5088e0334a378ab70196168ca52814d0d8a12a42698be10ba205742be8c0503b215342ce4823819613fc2d18c5f019a51bc9a18ab7188605341ca85b50b7252cc223927926522f8425485039fd61d7227fc0cd0b6a16e487580cd28de2adc06585b709fe03b407585ff296e3334269881330022e1a27fc0cd28de4d0c62f9361156e13fc62180cb029a0e549b38d152652431c3ae806d236a208caab8503184606546304503a8de3044a55947924f2065404180890a06136462a8bf10d2a316419a881306660a3c62b82d3275d30466138c110a06136434a8bed185630649bdc0f52b39431e62180cb029a0e54994806d104620ec42490c6a6cf0334a379343156e310c065814d00721d84694c7a71a51431e065814d019a51bc2db8be117be140c26c8695178a2f4c07a826b066a204c1998563051e0f745e882d3089e4ebc30594df177934a60fb80ca89ff310c065814d072a0334a3785b50b72111c26994b726521d7403691b5104613fc6948be1015e431c29c8c44a65300e401d803726522f1a9b0c0cd0b6a513c06580cd28de34e407694a9029a4d0c2da85b91a5e013c68a8be7006e1d743b091b50f4e07cc0d89479088e020c25480af02ba02340698c089a2b3454066533d82161d8a93ccc27032a318a62fc6bb0e0d2ade62f80cc8ba3032c066946f01ca51a455b8091006e16d42dc93ab0eda17428bcc5b50b6e186286ec26f22f1098631e86450b6e16ec130824521ba0e1c0819278993352ac64c853918694ca65e794ab17a94b3612d825519ce52ac64e52c1836a543a3e9c1f70fa60c82921c0eb01ca2f4a90cc14d027e311a659c04f009a32ca65cc14b19d1328e123915123d117fe07692c0822331a469c8c4d0222589a280c6c70b6e16ec1228303071904466a294c31a5d032e06580cd28de4aa42ff8111034a0684a3c8087011211ec9a180f300a201142dd85b90a0207f401a81d3019e310ca30915119722f9469b8d4318923524615824f006e03a40a492428bff032c06681a51945044668e80cc819703340658bf30b6a16e4ab9946f190a17fc6368255007631fc23b9219255232049668c7101de0444ad58c3282230444629876d0b6a16e4a598447179a12a404894f6a59b31fc2da85b9259a03a4a598bcca59b17fc636881318de080407a9219255232040888c8518fe11dc12a803b00a201142dd85b9259a2f3404c8035020e30cc0a193e4a59b31bc0268c53190a31fc23b8c6d04aa00ec2da85b901224b343ae91b50ba3174422352cda552497664081431865494e2da85b9088d48666428c7f08ee304c68a8bcd01d248649298147029231ccba58c80a4a717fc636881318de08040268c8504aa00ec02285b50b721d748da925318a643acaab5253902631bc07a80510b7616e404e80351866041c9f2521998fe34545e680e91826321423b85ff18da095432286350fea5fa416588ef186604f42da85b9219e43ae2548446a1b731b44098c6f0402041c04c80f118261b143638c330236065c9e98c770f02494a68ac5b90b6a52ca2ffc5ff0d764aa438345ff990a51bc63f85b50b7616e4133948f295608ac1a6836b18264aa46408149296600e414784770c8a18d45e682cd01d24e34c1885ff18dd338613790ea8a03014436286c71a2a046a065c0cd019633842804d2787da08aa692c13d26ed34560b581fc8a0316dc2f68c7d09b21402065c0cd0196338462f8c7c82d705acc0d4ab78b6a513c69440cb819a032c28081a11a3a51bc69c846d089618f406086450b6e309c6938d15156e055c86d80ff1a4a600465b831105ca29da692c04521ba12146998c4527421e3c8da8d24a1b7345469c80c10c7a19142da85b7199a0c3416f8a7514ee17f453c4ab79a2a309c01c8d3908da18f406080490c8a16d4673825b028e2adc666830d29920b7cad2924b0bfa29d255bcce7184e011436385b70d760dec64e837d06a62adc48897ff04be) (ReplayFast.packedGroup 6 0x17c02e8d71009a3b2477790e900b63b0477d899d13ae26442e0805908363ba202fc05d1ae206040268ec91dde19ac332805b1df6017c23e80591de626744c8405f8302199433580491bc63bbc20d8ee900be5634779405f9dde013476481810cca016c77d866b00ba35c44ce84af1321017602b80491976378a02dc263090217bc30c405780ae017c6b8405780b60a3c02b80491bc6013476482f51d9e001402e82991d8251141a6836b06e63b549ed8e5080bf06b402b405b80ae06040248de3060a35c40788099058a17a405f405988fa11ec77984af1dd1015e0268ec90092378c17a8ecf05a6000c02e8edd0842015c3e78d7080af0c8475c804d1d9201246f182f51d9e1084169818100ae016402d805f0bd24d5c161819d1d8239441aa82128bd3013476482432c2e0604027866b11e617a44754321809a3b240248de305ea3b3c1908421830201246f1804d1d920a3c14b829b1d8235c4874866326ad0c860248de3009a3b241818ee305ea3b3c169800300b2016c02e83210faa1eac3e781f11ae206dc0cc8ea2860b01246f1804d1d920bd476782d3000601743e741818092378c0268ec91dde312c62484210106060417f830517de19220c0c0491bc6108407b8ef301ea0204041804d1d923bbc0c082450bde25dc77d44218092378c0268ec91dde312c21085f0933b2f8c34a8ece92ef3b3c34a89768be30354016802b013e02842f8964d08b910860248de3009a3b247778c4b18920bfc17a83052b463b3c32480d329ea3bec5f68eef084212444ce8bef13b255a483b49d98092013402784572bea27644f1867b2f4d2fbea7a84cf24192fb6777869521aa3bca5f1c04d1d9201246f182f504be449a5f0c0f708fa539422e4bdf806e0124a4e4bd1a7ce4dfca7c4bc58d2a11dc9254a4b838653124e9ca6910ef0ff4529454b836604fca49419786a63a0a008c09b0022065c0d28c32832f00440d480110332065c008803f0136018c06d806908521b1436385b50b76046c055854b18262fcc08480e301c231fc6388489267230546168c6d27be31bc0d68c7706aa04849bf94da832f004443b89d3032e069404d806300d232046098bf318a6149c08480e3301e048c63f87810a9a325c3c694fb18f9065e2dd85b5267201a421486bb01361b1c0c781971902304c6368bf318ee0dfc293835501c62b0463f8c1527bd274e2dd80110b6a4ce404d806300ca1b1436380ab0236063c86d48778d8a004404d86c70a9631c40708bf32af202aa2a5c1a5002102ae01f85bb0b72331a008c09b00c601a421486450c6a152c0738bd110ee153464b8011199231c461c8cd10a7206840d38c1928fe0b3408493d70156292a008d48b17a2152c06e809b01b601a4008881317e62fbc60390c9036220340d08bec901b149c99f4011a91621dc60a8bd10a9a325c2a580dd0136018c033806501b601a44e98bc5190231bcbfe8c7d083214e422a9571101a0044a794bc5a1922f14a5f8c0a978b4324135863d0c8a5fdc19983dd298e59f43a649d3a916152c06e809b01b61b1c6198bc517dd153636289d30a992f462ff88778a9603a40738ccd01ba3014409809b18fe036c3638877178b5fc41c948778a9603a4073948b199917fe24480db0a19152e2ff8bdf01362f3443b854b28ea074c5e280e317c2325c4e9c47d2909152e2ff8bdf0d8a16dc2dc89d30a96286623f845c93a716dc2dc846290ef026c5e681a10bfe2f7c2db85b908c601a421485ff17be2f94a3a97f9178e2f24298810901362f340318fef0f021e34099887703222f2a43bc0db038206fc5ed8bc50d562f8406b80ef05f22f4a2ffc09b179a2f9443b8bc503a617fc5f080ef17a6274c0ab948a93a7026c5e680db03f917fe5f2809b179a21dc5e281d30bfe018c03380db13a612a4aa68bc9178e042403484292ff24f5a4e9cbc9178e042403484292a4a5fe45f18539270921de2ff8bc910ee026c5e680e117a62f1c0318191034e2f2c5ec8d2126ee0d341aa94cb179d21de0718be101362f34298853917c621a60ac8cb08bff026c0d08bcc8137019c03480e501be2fc404d94b7178a30544098be717a21aac5ef84190bca2f244348bcb021e06cc2ff887708aa4f1ca4448778d562f7c298853917c612249f645ff813603945e48067296e037c5e28bf110262f4460a8be70d562f7c2f28869179606cc2ff80690832014406d8bc7104614e45f18489185121a6acf8be49047559c44045ff80d216d42db804313a617045e7409b8332026c41185fe813716ec5f885b52672037c03485b7182a308c6048bf50b82309c62a886900a621dc5fe8c07180207ac03486c50b6a2fbc2a68539290e06ec5f68a190136077a434c0df184631546138c0100d22fc460a8c090b7616d499c8bf50b82019c0328bf70bca317c30588690f665fdc14795a898ab037c6118c27180201a45f88c15181216ec2da933917ea170401f80db0b6e12246168bf70bca27546144c3584020194a794c2d80a630a68cf948a984f11f49dd4c238332208a60bc06908525fec2f297ce9047014401f8099104644d2355c5b70b721aaa411c6c50d8e208a60ac48b1a3d304620c845097f3593c0984bf18d8a1b1c5fc924300a2026401f91350332208e0d4811a819b091c12c825b04aa304465f4069819a4aa403445d181ca)) (q (ReplayFast.packedGroup 6 0x1b4c385807700fa12a428480c5119e22fc16f82e311865b7444b871c9187017c03b807b0666332a45fc01f13be196c1f789072b7e59fc49b48bb803e277c32d89070da61c2c341807700fa12a428483ef0032017c06a80431936382406288cf246e227c44b96572d920b8c49b840b1f61060600e818085ab194416f82e322da5b7443d401d8ca2241c38586d30e3a13b43288683092601dc03e84a90a120fbc00c805f01aa241c00e807b113e225c40f88590d3a1a5c2fd88bb09c2300c22596dd2d060b541228e10917713b4328804100860b7c16c82dd2dba32d46898c2519360e1c1a98ce49163191c26b47eb8da65bf2253c3531e890b161fb91948303007c4be4079a7fe084485a90ec803f007c0c0890712be01dc03e801f00f21b6c39686670a1e017c03d8669065e0b1402188f712ce25d446f893b04220c5c458428d9fe2369414f8fa280f31d2c1f7401f87e20fac1f7874b0db60b1403c807b00fa007c20891952d3e18642b58700803f017c00c801d0fd60fcc14683ef0d0a16dc3898019003e1cac2c7858d094e192245bc38921991fae1f988bb07ee241c1e988b7072a24a419c87ea916f0fbc3a586db058a01ec03e86190e051fae1628929116e1faa45dc01d00f6017c122807707de1d2c1e982c5007e010c03e874506661864319864123be0b2c1ca8393066e241c45d88d7125122ee2c6871b117e230c45d88c691af017c46b83f911ed235e45b82c50fd70ed43f587db11be259c466c6d725d122de02f827704ea235a0cbc197201e0d5473d43ef87de261245ad733221247c22e5c6590b95176e24d911723e10fbe02f8077008601ec4e085db066625d41f783fb125247ac89d88df062e22d21f7c9c10bb625d41f788df062e47ac45ac95f058a259c4ba805f00ee01ec199804300fa241c108858f1276143c458c4f91f390fbe4e085db12ea017c03b807b0666010c1f7961b2276241c1e9892911064634458977c8f570ce49b245db8bb625f21f7c05f00ee01ec1f783332c35065e1a781968bb7270447189b911c6176c45b89750ce61eac18b912d0bf622d43e58903121a5f24466490d80860114b1e49038bb625d445b896f256522d64ba85db116e25bc47197c9256622d23d5c5db11c61eac46f48e392ea193c4e088e3114a24a2471c5db138224b44ba86731206244c1fd858b2eae2462452c3d7114922de36686d10d9e238c4d447ab80be01dc01f804300f619ac13f83330595176e8f58975121a270449883ff0f560d0c36883f70ce6010c022930b120e22dc46f816f062e1f2cae5912d12ce18ec2ed4931927601e403b807b00fa24c4454875724c6252a498d77d12e9243602f88f712ea193c496890d07f62b0a486c90d1262498c44b90b5148a24b64ba864f03020f4c49488a587f62292486c9750c9e24b41fd88a52b7e0f4c0c0890c958756fc48348a584ee2292522c929120e0fec95a49c180be23da4dcc6df23dd25be89096fc92af10c452248e9915a2164b84405fa3d6017a471c043008a198c2ef464b8ce61a622f8c7290e99017e3d585f10086011448386d900be237c4718967058a1b742ee85df0c2225f44ba864b12de0f6c33997a891c7237c10888e312fa163c3d580770086011403e893b0862257c28788e912e9238e46f85bd0be20f6c8fb889f112e478483e98170bf6270202fc5f1007e0074021827b12ea238c4b389b9127619ac9b182cb07a60c4c02f864d0ce600fc02291f7113e216434e84e709ae127c4a1914d12ad238e021804511c526e64ba89b900bf017c4be49b98f565e5c2fd85fd1371291684c91d9212112e636a84b893c71b3c91b49d98ce6193c94049d785e60e3a4e6c04b248127068be89b9899e25ba4dac6af22dd26b627c941c933b0a6c7cf49998c9e50124c8c64f0e4525de8c1862f2b8125460df8eb891df12bc0ae48d39e8e0d547b347e79e0a291475845f1930a1eac46987e70be2455c49445f18be2459c49445f18d1217c439f892900ee01ec142908b2bc11f9e47788d3110e1d2c4af83ab00f201dc0fe96172d721f9c1e9897d0f4222843ac895112865dbc4ba48d392ee221a45dc8d3119e0b142c788cd23c622ea1dbc3b70ae125de4ba88ef0e9622dc4ab897d0c9e5b1c0b09313125123beafa95652f1e1d2c3d58977128623bc4ba4977937226644e489cd11e71b44327923491df13c447789c1136a47c42aa883c91df1b4432792352ef226b2475c64f2ef123a627c8fb491c71b7495347d5889e443a3d5c07d00f201ec03b894a8be301dc00c978f01a517a604780dd18425d422e5c5ad10de1f1490445c38daa170a263c45d0aa1108697583d523d9106e13d833486e70ce436c865b24e90c8636f833b2c590c162189090858b1b84a1b405f87e6017a0c0c6df06765ad202fc27b0cd2534202ec0530d920e4a02dc05300a2191c31f831080b31064036880f2716114200ac5c1002a5cda02bc04d00923bbc7648de30302015c02e8d7100be016433190e900b63b0477d82c51d9e0a6447788e9133a170477984c71dd10b1607a96a480b301246f18eef00b23bcc109c0f721e1016602e8d711dde084c77d899d1322016416242138426017c02e8d7100ae06040248de3009a3b2413185cb0b9a3ba476084af11c60a645618ece858b01746b88eef132212bc9ba8ee88427) (q (ReplayFast.packedGroup 6 0x2554828897b12ba171c39587290b1e24e44a496e110521b6448245c78db6260c860872d12ca199c2e3893893071d2c4c1917d115a205486390daa0f741442c6897aa0a341ec828858b1271414632d9051102a227c8755051a0a22502875c65b27d6252283dc95512e641ec4a445c78b8e503486350db8b1e24e2863c037007a431a2e4c03b007a19542e4507b8da241ec93d96fc905300dc01e84970ca220a483d45c78c9a171a197c0fb065d434e87b95ea9093174c7a847d790921f5a2e3c03b007a17f42e350c789f212ca84dd40d212141ee28a963ea0cf0d7c8fa82a6a0a300dc01e96108b931b3c2e4504f95ae0f5c54b504d821e07040b1500f81ce092c8e2832a903b53741aa87b70f0e003a031c1bf021e1dd43c694c500c604c2130c6eb089e19ec24d8517103a137200cc01904c105ae00c816a9fcf00648d04fdb8032558a7dac0192f3d3e7e00c97ca868300641a041f9803207e27cec0192b153d9e00c95d09e8f0064a194f4580324dca783c01925bd3bbe00c96d287cb00641f241878032061a774c0192cd53b5600c95e89d93006484d4ec1803257f2758c01922893a0e00c91969cf70064a1f4e7580325642728c019233d36de00c95269ac70064a1a4d4580325162052c019014905fe00c817e9a5300649fb4d218032450a68ec01925a9346e00c93149a2b00649094d11803241ea67bc019242d339600c920e99a3006489e4cc980323c1a663c019236121d600c8874996f00648a04cb5803244d244dc019113532be00c90d2806b006401a408b8032022a64dc29b052e365264cc46700b1325e6da82991f5d0f360b7840b0799325628f851908c531bebca97b298cb1a24342824498c3221cbda4c59803212248c74c57a3ce07140de8ebc98ab05040984c4b81121324a858225089130e625490668223013c0884c2d8e1e4a3a2a5c10f0a95005612a80148f8309343e04c2987ae5a52612c03b234d308e36a9772852b188414a4c218da25e2a60cc6d12469238e02788e290c34aa4430457589da15d243bc3ff10ed30462459178884309d42104c0b87aa5f32604c65d19ed300e07997f0912716544494bfd8daa5e0a2a0c67b0a812fde32b95fe801f04f40074bf58216538a5f8c46718212fbe1248fe697db164c9aa4be381be564a5e8c40b2ba92b0e06e9750948b1b7c95649df8dbe4a6a4e4c6df27f1270636f940286f31b7c1bc437f8dbe0dfa02bc04b00ad26e62c997c68dc7198437149a98dce5b924c2c70b2cad25f6386965e90b71b5c42d41fb8da607ea4bac70f2ca925be01e9518922f014c48b49678ca258da01fc019091a09b48d8400f82120482001c4af2b2e1db40578003001e00fa4afc41f2ae504460768110929712bc45149439286282249dc93b1f25250e4fa83d913d124ee82681bd1c810ed63ab87e906724fcc31083b4926f00640bd85792ba124c6037802107e602fa496c1bd038a3ad2494c07100de07f248cd10b281e4612489d2292462223a486d76b22425bc2483c3d91411240e1008bd086fb1b7c1be48f7a372158a478c0f3219123b600c955091c711b416b4503806e140a46fc1b30265075e0a381d721f111463bd88090192003c22848d78b82149c56048cf8832119c21b48c784ce0db4a1793ca918711bc01e80ed02961d72430c155090a15ac37b86ff2a8a0d949e5851b1989179e2f3886109b922fe1c892fd071922ee24493bc91470394aab47cb88de11dc82844b5807200dc6ad43e993fa281c33a89f7092613b432887cb14161c34a039223140a22b440f88590fde1a1c4f784b5216e4f241f48a028f97281c4fe88a30f962802451c9fd1402214499789fa8f9719443e544b593de27d413b8711140e27dc32884ed092619d4505841524460fec456886b0a0a344a1f4c65109da124c36e86751146282c38694072446281445688a90fde205440f88590eae18cc320916d216e12d4189831710d602a44f486a5059a0fa41e997b31411228e328874b14022824bbc89fa8f97207c3e5888f14091fbe33a8859103e13b4b7a47cb89f2207c42c9727221a15d6249867509b914261cd9547026d0a8e3298273062e0a8a1f7c47108650d5e99d91a32a190b5e01d932a83030524076944880fb050c099407b89f213b457a40778fde463442288a30aea187c391405f8032022c8cf826d0e05011636892492bbd010e95b92312c09010601b80e526dd00fe01e84af08de497a00fc6330c820b3a00cd1eb003e25f400c893b007e237c02f88f7120e01042fd890d12ea1f2c4b3404192ea270400c8907003e19dc4be893b0da6193c01f88df07b60c5cc09403f80be01dc03d8333007e010c022807d0cd60b2c323850d09ad0076721904f05ca3f6a00cc9431382007400c84ed12e9006603b805f00f60604197807d0952142400c80d5120e00fc020831711760a6416b8d548083197c139807700be01ec0c0832f0d06124c03e84a90a12241c00f80410086333c73a8f9d19960d5c1aa9085283221f444f869d0e3e277a00ec181003e23b400e88f085af010401f80431ac636546d0835305be0b746db418183020b5c27589c885af007c0c089df0cb6241c369870b0d0601dc03e84a90a120fbc00c805f01aa01ec45f8c03246e227c44b96572d920ccc49b8e17080a0b5c71548bf8302007c4ef865b120e) (ReplayFast.packedGroup 6 0x3bc29d9c9511b913fee80080cb1ff54ebe4968f789c3306e470c538d9c7606e477b4e49829604fc724537f80a203c4045537792a237aa9a7c0df1c754d2e9a7934b1c2d3f962418fe49aa3039406f8d5087d30fa44fc46a19ad237aa34fc4a902b9186e350861b0d3d3f9607e8fe4a6eb240c7ab4e4d9cc639340dc8dcea6e723e418b88e0a6c33cecbb88f8e9d6f1a1cb294e559e763e3c0d98ef69c8b051475b4127828e049c1ce4dc99b9239540dc8e44951b4d84536c4f909da2c9a535ca6b151a29b29b2d36526cf49045175365862e449c2768a58a6c32c742e28b16a67713dc27d8b149d13393472b8e89009604fc0d9933a9d7f35bc75f91851d414d5614c80b2a6a703840738d4c826b042409a5343acfa035299eca3b062e298a99dc03d2a394cae0dc8efaa65306e46b84eb7829204f475b5323b00e0322727c13f029a393a7f2d52d1fc94c562e082991475032e02780caa61f28e418b8a60a61b1e0c461530b8cca4bf636e90a688670514a8a933d0f0e00244008432a5d3012c01c87550f1a15ac29888809bff22046ff8feea4b70564aad51cb88de4f8a850c46f083244d27e4c6350c86135a3bfc4d92a1e1dfc5f84fc785f245527e1c6df06d21b2a7dec2b52c1d37ee02680491bf53d567aa8fbd04b2092c7e34fbd9eaa3ef41278fde9eab093412d82571f853c167e4824b1fc13b0e127825b1ea53a767aa824d1ed937be9d988ce9bc704f4a708397aa8e0e5a6eec5152219375e83c956924e6362e01995ce8aef125c2bb4d879d3a3c140dc8dee9ad335a40e181b70382375a6b4c7e7036a06cc6ee40c785ba031a4a8cd5b12a206cc6f1430186024a521dcc2770771356e78589511c090e666c38d5b1ad2362c6c2813d049a0d4c1cc40138122023c6f3400ba396149c005801322693a3612582571d85109e3a586db084e4ba43a181d50e89109e21381570e961b6c38981fd0b1a069c041872d218218cc31a87430e8a3a34380925907060e1c2fc90d70b393a3685e838321dd366670d84d91ff9109e0c8874b084e1b6c2c781a721824282213c74b0db6109c9748744992f374c26c8e8c800711bc00144278e961b6c382815924b61c4c97e81fd034e069403780f30e5a4a1c31986350c7218ec3a180a721de150c2a384271e890a361468d99192d4bf63a586db03aa1d0c974c633305939f673e8dd31cb2394c0a0830ea5bf1664bac51c584ee4712315c6230c554b2e32e82730e16126c34192df10d6210c44f91c10d4e4b2a96fc6b30d4a509a96ac49109b94b3643f9726a0eb037c712497d8cfe196c1ec827520ea1c8c356897d113d14f628b853d2e854afe3288859102a12c4b8e8696a56f055c08088eca56b09ec923c5b50cca192241fc83f0a2a229c3d088a9112e1ce48b0930c907f0ff41ff87a1112e458441f91f102be296498f8ad8a20f4b94883924686cf1b7c1b34fe78e1e13e424b869d10fa451cb879084843701447f34219801e1e1c3b787b70436086403294bca55b043c23a8832a54f136425f877f08a54a6e07981d32bb2116a947c48b0a191dce4078772890f040ca8b42f7840a0bdc02984870ba643a41548cb72a414a1e0ac856aa5071c2c95f4951836a254292ac5b50bbe4954017820926a537ae6f58f0103723a6281fc5552ece5bc27d8d0451f62170481f52798b463cea920c4f9248149d607a808aa4bf174ca05525380a60e42925c1612d264bb2924c05304c6022a921d0272d1e40ca859d0b32ef9426e104822e80f30ce41ea80789b635ccc218909a9b2f19dc33a867114ed26766d8899d052e0a7c6d1499d933a365a838d07120d92a3654684ed14e549062768a48a46b0a7c7eac5c114752bc603d8af1161101ee03d8aef09e22bb27a1cf191e761a547a14fb79c762b0c6e048d786aa235a3e0cfd5202e3edc3e08ef2a46318ec3199814a45f1844b9d52179d4606e46fa5013811202142b54e879d0e0d4c80952138b8211cc30747c184021f02907c61f0d4e15ba857c8af0eb242ba8fbd3a521d2477a19fc33f045547d628c90caa3df1b7c1d08702a3db10143a351eb87d64f7244cc5a911321c8a8f3c6db0e9648ba8efc33b07420df28ecc5fd25d546e60af91b8a38b19dc43751bb902e12c28dcc6530e1e09cc33b83170d3a21f48a396ff210946c634382850802090c98f95db013a0c428d3d1952e5a1c0a8d1c26904de0df28d0c65109f25c928cfd54316d5465e0db936aa31f13e458951858532533a8bcc09102c54516072854a885f042c21751438212538a8a0c0dd299944f601b80e722e920ce0a18563106601f289dc0e92aad430e2d7844f21850ed61eb83b492cb19d427889648c47189c31196e8a26b556425793c0a25b043c0df81649ecf05ec7b3512796360c5c52b510f8b6a1b74365510da50639b2884d6b31cd91cde73687370e72211498750f192324a1c8d750eb8cca569a5fcc33b06f12f1612c8bc4818f092c9dc8779018e002c0068bf8a1b70554aad50c783aa464a83dc0dd23762b0a828c6dd0e0539b6457977d10a62cb24c1c3eb0b210ee61dc960492e70cec1d083f1071e0de44b6c25d2c8d089e1f095c504fe0cf49708665044e582a4b2c5a52cf61a5a482c3172bed20a6387973c887f040ca2e843f0a191cae01b803b007a00e46ae84d31cd9171e4b6897320f6)))) (q (q (ReplayFast.packedGroup 6 0xfb40d385790b2e15ec5118d9d85764412511d0130e2a1be498586ef1b1a42f4511926b2d06116c0168d5d81a645aa511c6f90dfa1bbc6c390bd2a0235547248d61051e0b046ae827b061a034c0468a231ba9361e6ce8fa71f3209547ef4a239ac2288c1f48ecd1b0e399c9d5876d015a3afc0d98d7e94472ab44648ecd0d2a3a1a464ca23141a23226eacf631cc63e347a68f631eda3aec02591fa9abb035c8b54a23941a3cc2301d26b1ba910761b38d8c86af404c37786fd0df242f4147871524b6436c242841d0ad612a4335813b268643ac662944f005a00cc24e968305d60ccc1228f551d2e4d2c3a484c51aaa035491093590d4235743018a131cde3ce48008fb91dea38e41ab8fd6942713bc27d8a128c07180c3038a229abb35748bb53599aaa3a5c7aa83991f163d24867534b8df21bf437784850e2a10749a190eb289e5a0c6629013093a0bac39f88bea6871c5426082ae883b1214b40844121d6107415743c586ee0dec15443c3878a1b1c31e966f07861d221e2c7150d963fdc1e295e49d0f3a1c995c1b703763a927b4ca050bfa280a55dc37716f63da455d8a99153a2a7c3679428a647052c88052b989f22c628edc6350c8a0b3a15ed07f2722476a156c2ad057a1922920c6350c8a0b3231cc63925713ab631996d49c93392475642c188fe1182157c2af0581488639e87152d12104c06a8281244145ae3f383e89fbb0f6c5174f9b9f660e3cb0b818b0056091256acaad00f63e6c56a8e729f3747441ea8a409ce73e6c7ee83531ce539c60cb93db1ce13ece202916a9d0f3a1c7d95173a3a24d62161c94709e2258a158c2c30561444631c9650a1f72a642788aa0a033193c3268b669f5b2b942fe8ae29f4b296418b8a3095ab1a5456a4f6996c62d1c5948261169d3a460a29176885f3ee4748901920023ce4128842e9e9b398c7a68f09085e3da2759c473222139861eb8ac69cbf3acc5974e5b828a45ccae442d985260b642f448d391a6396c72f834f1cc13d66ae490fb2a292dee5bd8fa51cfe0d4c7d44e6fa0323ee41a98e90894f39742538f5896f73e941a8834f1cdd2b560cb8fac95932dec5ac4ac7963a13e45af4abb95762b545648261158d402e0a5953c9f4b3e9473c83552015291e0158a46a2a31984ae74d61807200f401b8d609b1b55b49c8940494d70e14365864514d535566aa8d8c9e2b06ec0dc8e2a9d5b3ab472381411cbd3b3678a81b703663b3278acf1503763a627d0c04f00963bb2556caaf09e22ab26dfc5990b26062a3e9c7d315ae2a5cadf8b1c9b3b3e9c7d04d959ade36546ce8dbe9d5301340258ea89aab03ac6aa4d8d9aaa03bc0738d8c9abb00e401d80371ab93cfe01696149df727bc18b89e8916f22dcb104df79e7e06cc77d46a192a21a846fb8cd38d2a3bca646d3df2fd228ea5e9c069058e2f4c6618cd3246a32324f6c69313d93df67be86951ef1411670c8f609b0f3bd40dd904494d70c348a847cb88d21f2a3f3cd870fcd291e017818a8d271a4c03d8a6b062e490452396bf145541d604b93229ea7095c1258f529e97046c65a49ed94d628344f64df7a65637da781c1c11e0503c6078809926864da2779cf3703663bca75dceab0d2a3aea74fc14102524e8c7a54dd9809637626f8cdf103723a7a496cde1125a3b82798c0ed03e61e9c3d4876102221f2a763c03d01da4fe274bc04b1d8d399e77681b31e61379e075934a9ad303b483a47e78fce35a46f381c51d2d398e7338e62a81b06cc0dd8f288fa703ac3e9540b97ba5222724c1451c91501e09f96d903e1386670c8ece9fef1c541df86ca9e9f0c4c34a8e671eda3d3c2178f0c9b9311cc2e08dc926a93e9e12c825104ae500c7d347e5811e06e487c98090f4a0c5ca3947898f121f941cd4f839ade1a546b94f819f061a542828f809b8f3fdc6e34fa1a8063e8284dd09b045e50162dd86caa807091ca298f549fef11bc23b8ff69f43094c12d8fa0a7f311bc8e14e679cba1a547334f6d9eb21a547b6412784a6049a6dcc40f072136760a58db91afe3674ad481b3021e52443d853f7954a17f455153eda3a22aa29f3c1770069049e1a98126a7cb0d4cb214ec7809e01347634dd9809a01246ec53e3a9960994b5b956ca65b014c12f808a9f0f4cb46c24f4989ce3e3423b846924e63e1a469c8d306a20d4c7a453db9f4e0d447d64e0ba656382a9e9ce1b1e3206fc7684dc99b921db29e0cf651c3606e476853af9eca06cc7685377941a280262bcc571c5e3dfc0dc8ee69b931ffc21c4d799af237227cbc255049e3e5a9a7c0e901ba38ea761c1c129c128865068a209d3b03b49a74dfb9f1a37ec74e875c9d5b051c0a2813d1d593a767618e9c8d431a8439f9376a4eb03b4801444d9b82113471d50e3a9ce02b40478e30a0f700f49b74ff580a249d27afcf191b4a252c7fc4e7daa5a02fa6e5c0530115371e80084731fe935ee83d84f109f24db26bccd79036a06cc6e34d799c8e06fc6e54d779af235ec6bb82013039375687196829b0f35a46c381bd037637526d0ce1b26da36926aacd5501ca03b46d04d559b1203a47af4d519aa237f406e8d889a9b35546a68e7c941b13e42788a0c9c074ebc7014d4d81d2038c6a64e7d9b1a03747014d5581ca03b406f8d54992f325c73e53bd9e1e381c0df8ebca7733a9c77b8de52582) (q (ReplayFast.packedGroup 6 0x591411884c3a1f60fd42e386951ce1129e05b874b06d315f42c8430b82f65a7205bc6ef0df242f4a8f873f000a1c5418580b702aa436c2b582ff21a64e94acc833f83564bba186d0f706d208ac36580330a450bfe0d48fc8816f0c2c2c5859d000a1cfc39d86f90dfa1bbc3a5830d2d124fd405b42f39aaa12d417940b78b160c3485e90132a3e109438a8553094e1f2c05b84d309aa06b465d87df214e130c118833f05fe58823e5c917035d129e2c5859d03620cd4a8f8715122e06bc05b84d309aa32ec3ef90a7098608c417f93471b0e588416087cb1d2e392495e84a6922f3ecc1fa44a79ec63d3c7318ebb094e590a458d1f707e90c3685e9013066a547c92d92872a9a074c93581a5117e0c34a2b88b08cdb128405345c7a2e639ca1bdcac9158e0dec3678b152eb62c32185c005217a404c19a874b0dde1bf437c873b0e7e1c542e385910b2e035c069802d00560a1cb0e830b0a02568c33693f524ed171e3a585910b2e1cfc8b590bd0b8e553245bd249060604121bbd37713da411215ec2bd21cd0cfe80c8aba857b0cfc1bb4005800a02f415e47df8d8e1b147a547c193fa28244fc88eb13f51a8673a90e68b8f165c2c8437b958e13e45a28b3725422d6215ec6f9057a0dec9e196830dde54d421188b6857b00140cc86f90e2a0014377837b0e9642f4a8081a50b8e1cf4350930b01e20af2350d6810d424de22e3d0bd2a02404c37c80050e921a24078911903ca0e6220ecc1b29350dee002837b03321072212c07500e215aa20ec73f000a02d485e874b0b22165c6ae437b834a001215ec1e10439001685e891720260014b0b8332843b0fa46ad89511bee3bcc6f88ac90b820dea002c005122e42f480982bd02aa3e7437c96830dde1bf438a9241058e434c1b4821d0f510dee5648a8d295a17f495c42bda17a547c48b8005217a404c51087490dde1bf415e841d035e171c19991672d0a59f41bd84248b8f001448b90bd202628843a482bd083a06bc2c5866b0dde1c5492091652d22028a179cf4905e510763359013217a496c0ac81fd09ae104c1998638878b3e34179ce631d76012c90f42bd8df2171c00289170dfa1d2c5e481af0b2216042c1817b02be42f480986ef261628843a483f70e961c5415e833305e60b4c1e2890f27c61b2c19b87c115e22ab4730841c857b4c2c15e82c68b8f001448b86f90dfa1d2c5e481af0b2205c42c190bd2026288438a92a92d02557487592472d0648f415490e51eaa3a5c6a68e490b8e0fa47b5910307364cec3ef87e3205e39343c18ffb2a56450c6b74bc9a17a404c5108b8b82b25a440fe4a2395322aa454d912f15450bce179833294431a241998eac922f001437e89172916490248bd0bd2a3e245c377871521a61cfc37e90f2922f1d2c37e86f9202642f439d873f000a23242c8866b122e4c2c26b82bd2c31245e2c887152026130417592731b29240e00a84fb09de2c9a464c57d0b2e55340d7488d82b25502002c6f9035a001444683dd2552190c3628635217a4c9ca8f91b2911b06ac37e9013217a1cfc00292a90c7a190c36286450b6a18d435d828f0e2a520c1f68d111b1a245c1998dd523d216dc2dc961318861bf485e92a92a0252ec0cd82d3002201a401e86c50d8e046c65a808d034e39243b091750ebe1db43c987c3015a35dc5e38bdb1d862f223e9d5352d051ea6b0b91ac8d431214af846039eaa3a5c3b0442f9bee334c27b44258d121c5433590d9014510765c58af1155a2b2436b926f158d00160cd81ad00090e661f482ab8d42356a002c2ab00090d5e1028c648557404c34486850e7a1bf445f40158b8e45da002d0bd2a3e0012009c9f513de27ccadf8a08800b1bbc30187490df20d5c98590130dfa42f41478715000a12a433584d7093e1274a9a83ed034e06ac2128e4924423584888920b0666353416982f3002600547798d930bd202cc71c8e330eda3e5c9d54015855600540f88f6b04b637da00ac7a30f4a1dd43d791b50f661eec0598d77002a2f8c1268d4e85571f2c74b87610eaa433c3bc87af1aee2f8c6ab40058dde180c3a486f906ae4c2c809874b0dfa42f4147871507da434c20e81a70b22001415d82ab0666192416982f3215a0be42518d4d1bb254d400983991de6364c2f48e1d1b9e38246f989031c210e665568ac9073218241078df70b8a28821ccc7cb1c92358446487611ed625449d9876d06a636046f895051bd1004e6a68e491ac20e646fd801328e500163a58749034e16442b686fd1c9235841f383ed0df24c2c5c583f70dde0a3c6c38d5514460014779842f1cf23b4c6d48f1b02124daa217ce5b1d1210ba002c0051bee1a5427bc88d1d9d00163d4869509ee45dc02580051ae64dac75244f789ee13ec3e947a99b8e1ea402580051ad64dac74c47a9a2ea1ea40f984f9219e368a511cd551cc63e347c58e491ac23db475d804b02123a7c3b087870eda04842538f8729ce3e02446c1b31e2d10761f6930b20261c54157841d0afe1092301c6f906ae404c37e90bd0e2a1cfc51186030912223486a82eb1b2b5a0c45f4603a17a19ac73381a707da1cfc37c930b20261bbc37e871509ae180c2ce842522225a24a6b83909b2736546d440159b4e364c00a8daa884b1074ab6802f0849399e24f8dd5aa3e135a511c73f06ae1d2c38a81ab0b22) (ReplayFast.packedGroup 6 0x3d826d3c30d000a5d626d1c28d117e474452048bfaf563dda186c30d032a22fa6cac8870489364e76881bb1fe535e606f80e51ab122fe45f8d73a17a547a2e3c7cb21f6171c90d91d123e5031e7b28e071d7a031c7ab4693a6ee1a4c9e048bf861a066445f48c9884a1c0c9cb97bd02b600d48ff856a86c30d841fa48bfa17a35cc46488bf0b3935de9c68f8e9ae7066c18648bf861a06646b9830d000a076c45f4d73800a0c340ed87450c66165c2c88d6b8db635760cd872c9a9f15f4b6d4d11ac863b424f7c7a30f4a1dd48da934d11463562186d0bd2a3e0c32261c9ef13ea28240fd89f282d307c40b488a2861b0c342c584c30b392e2e5c59008898700146889565197606942614d11861a10446884c2198422cda688c005117f404c8ca874527c212142b5815b117d334e7c28d911eca3c3c7a991ca996b1aec36386c519ed3196c0797e497c703ac9a94bdb8cd60b325e4ceff1da21a5477b4b8b9f8a17947fe4b7ba0063f6480d8ef71c76065e070819685570aac7508df3038a3c9a155cb7b055637825bdc1c3037e3b821e2c6db26050c360029013217a0f1418644d58e0643dc1b2437b8f360592186cb7b061a16342ce430da17a54045bd954d000a0c340aa90db0ad6119424681e71e8628849bb90031dee416483780eb04b241ea186c30d16f6164485e95012a9a0014464936906f61bfc19893771f1e40cc749901b1d3a0d449b0437b96f642f4aa6830d0b2223249b49501000a079c6f3855321fe2e2c36f86dd0dee0dec26a90331d26406c1a889f297172dec85e954d000a54040f3870302b628842b5937708ca49ac77b900320de04fc12c801496f7165c002830d0b221b6c39686332d312b561aa8fa29577385478981bf1d952a36039805e94db38ec79d81bf1ded288e76c8e25037e3c82510c1e71e8606cc72a82bd0d2a3bfa4f6c26724f924c6196915707e9245e4818f0f1d7a07047bf48bf910e22fa481c9031e5a06ec7534903836e49a22fcd195219a0e242fc48d3836a38ba186c1ab061922c6157927c90ab095c8bb47d38db60fc486947c19c0237c40da81b31bbd1ea636d80fb1262017a26ac1e71e8606d471d4331a77a0cc46fc81b91d4d0c3685e9013000a0c341e2c88706650c361e281a70a0a42f400281ad061a135400285239aaa400c7c78e931dee38ec6e081450fc90c361e29377034e14140d68005217a0c3426ac88701ad0e666b081b31d1a35d48e58eea861b0c346bc93bd028a0e621e2c0052aca404c85e8333217a404c00285050b2e55941e281dd01aa1d14016802b0c665874632859113060fc436d83f32be608a48d383950dfe1354801930f222a487499e8fb105b6296c8f18a5689ab01ec5568ac926ca302c9b343c5878a130e20881de878b165c2138590873335349de837786620cfe6fc8d830fca3a9a198c1b503663792186cdeb061a06d40d98dda861b37f40df8eaa860703d402f42f39f1e3bdc2a58f3a857b4ebc78c42ab838238aa10eca6d161a13c458a41e7a1a23d920e6c9fb141227a4b1489f482eb4cac79581b31dc9028e05180b79ef23ad40e08f0881473aec05186951efa070478640a39eba07047804005814606540ba90bd016e001420882f2800b404c85e80a302aa436c37786f92a3e001419a80b70e2a07340fe839905fe59142c590d3061a0cfa0e6c1a103c1065e0a080c682eb404c21290bd01460554045926b21b61bbc3a586f92a3e02dc3a486330d12429c0ba81a927c105d60ba80d70342079a0bac1e903fa0872051c2ab033242f41558303039a1cf40ba86ef0dfa1be4a8f800520260cd405b83c5247a066c2c580a3057a3cfc3e995351aaa1d2c83f8331071e065c26143318e2a520c1c493971f35065e1c78f551d2e49f40cb42bd8dfa3eca0cbc3771c3243ec34a81971c15028e6aa87151ec61fd49cb8fb301463cfc7c5866309a2148c15e909b06610f16208830286ef39244814175800a42f480983352a3e1bf43a582ab060607343778425016e1c541e2923d033616440bd858102f205d465a86cb2c2e1d2c83f8377098749f43e54221894e477c19d82210f510f16155874b02e216420e6c1cd2a990cc69a38e4911a60f12155c0b706061cf485e969105560bceb0b80d68557001405b86f90dfa1bbc3a582f306061cf41989691217a404c19a951f0555129e8ef833b2dd90fa695492c485570aac3e08a00866342f480983352a3e496caa696450662069c15e8231098640bc5bd93ec860702dc3a486fd20264f0c34488be85e7001485e9013066a1be4a8f80b7094e1cf426a82f3035e4d5c0f0839885e7001405b86f9094e1cf426a90bd20260cd4a8f82f32d220fa42178f8a85e71bf400280b70df21d2c253873d09aa21541fa8e49069a42f40d69013066a547c458969101ae4ddc181842f1eaa0bca458d68905564dda42ac0b72c75135685e8b8a894f1bbc37c80b70e9218cc3a585910c7e162428f961d214e10947b38005217a404c19a86fd2a3e22c415e823115aa2dec5118a96816f02dc0ca84a7016e1bf437c84252026001426a819b0b160af44e4859d02da3b2226ac0b7000a1cfc37c86fd0dde1d2c253830b217a404c19a951f084a1c542c5859d02d613543e594450721135626a88550d9649f426147cb87ea2dec5548a99153a2a6c4758aa089ab))) (q (ReplayFast.packedGroup 6 0xfa62c5858f06030f4c4cc41c997c6401c6e28efd0fca3902082c58b0b1e066c0d681ab00260f4c30b84a90dfe1be42b4848d1c920c040e4810506621144924808b14da13c446543019c9212d47c78f651cd23dbc6c88f0f1d7a44ec12b804b0eda472c3c28f8529f221220e4c6ff0cc61be42b4848d0602135c25080d91332240c00d88b71b72167a05cc5310172072480343018df213044cc890300360c042cf87150e820fa20e4ca131c923a5402b81c91b891146198833f97c6368419f8d7a8027069c009431d910211443c941c9ace25c0c3d2831d039115160278c9883cf1e94b3840138336004c0d585690ace14c42a281e71d7a17fc3e0cd87277917fe0f393bb11be36247808e5d11021e3c8da85ff0f82555a46fcf0f1b22039c25a8d911cd23e54440813d04b21e3c3c992e9019646d42398f892aae5d3c7c245458026151446f8bc9036606e46c38df897933a9c0da8d871bc9237e2a285ff0356159c2a293bb11bd28863d187a50f1a46d49c181328a8b1514075927491bf14c446f8d75094e360a46fc8df0a62129c09f81f10f461e344408e5891bf3a9c6e781690f8312a4282454583ce14c45108f431792129e09f83c1821e502a194cbff110213e46d34013834e066c00985f10b3210440f1417582ea220205cce491aaa02e40f84175a356555a05cc7a30f4a1e348da80b911463a844408e56817335fc6b780a3821e237a009c5f1017206b40cd81ab0dfa1ca40098e490652151c39f8593014616447668175094e12a434a82591dda3e0c7508fa10781004e2f8872907a6004c2c9899880271ca41e980130aa214644cc40138be20f4c39486ef03361f042a290cb1fee0cdc00941cd8a8a0154261401387ee28240e6864f07da585c00947c1a83e2662261c4a51ddd129e7668175036606ec34a8f26878311b428140b9834e37ec2828d870172162c0cd872907a6314205cc567277606ac28284c50dde132c853850d01b601bc25e8d870be21c546fd819b0dfa1cf432480b907da129a05cc3c10dfa1bbc39f83f71ac21ca41fa8d85017209ec13e8d1521960e246ec84c30d26356c3e08eb31ed537ee2f88d872cf137debaf8f928cdb02449b8442f9b0e4eec3368504865310bc194400381d2000a637c67318dd37ce0e88fb49be356e47ba4deb81ce4d524a8c15f12a137a63879672920b194c48248df827e237a6f3c64f2e4d37861249340826b04f409a4ddf828a393a6edc4831f7d0d064dc8340844b185c112435784ba0d5a5e8c59717a1375632b96349b8f1c349734db780724aaa2f3c67b0bcd140e0728502978b03bc5e24db38e3236da678c6471d0531463f38998802b284c00a49d38dce44fa4ccc9fb13f228244ff8515133121de4e9887707f22baa277c4ef22ed2fae5f18c5119e2336c0a08bea9b5716643a14da7a356228a6d1cda30e06185c4af8da6991357e4a27851b0aa13036080850c97d72fac6448c510fca30326d3d44f0aa1368e35e90810aa1361e07b951e9b0b500c6c349ef812e44b219fc33f13de07c26bdce0726da364227fc0e909fd35ae0a28d7a86533e447b086951f150c9e1948327011534467f690390d2a40ba3e5c0df01ca354a14bc29705363612112c22521d50c369f7869c84430834151401b9f263d040d98efc800b0c34002822102aa006c91d93a70ad5006e11081a91b4e0c3400287430c8218cc11081ab059a1f2c2828221061a00140d081550356065400d8943891a15aa00dc7430c66357431e87150c8248ec5108efb23de434caf586bf00360f3c4a147cb8352436c688422184422dec1868005044203c43e58d6b1ae706641984d6b800a0c3411080f125220b046d38d509abb1b6c3964d51a0c627e25bdc4cd0a0929b65368b7a9193038c0778e1a8f97069411046939bee3e42291c0e701d2400a110c523044241fa2e3d025095e36ca110c005061a148c1f687430b8e34442429291202615ac0ad8220876f14541db45c78a460e842918005061a1b7c381848d07da1b7c3a1863d0c664a444e084a704424a4ca2045238a46001418687431a2212142e3923b0f95171e18680050e86148c68884c5061a00143a186410c662324166852323ce3444242923b0d26404c2b5815b0b8e497c82882309193001418688c9217a48ecbac80d69a2318fc3198d7309ad232618680050e86148c4648d1103360cc25f1cbe31aa134460cd8005061a148c3a188c90e8e0fdc91d81e10b1e4c1c26148c98c7e18cc85e925b1ba9148e18680050a4648ec9d387cba64215aa349c30d000a47b2291c30d000a148c3a186330d261bcc6ae8005061a148c6d5923b0d265d6492687150e8618cc320863d03360b343e590130b2205ec2c093e924fa368a3e5c6ff1df63fc473b86f79fc20d4468846938a460c3400287430c6635ac6d5830d000a148c3a186410c66066c1669759000a0c3491d924d0e8618cc38a87470c7a371c97e863f202614142c8823102f205ec2c0869311921bdc3e54dc7890a5a0436e8dc70e05373e0a2813f1ca536ae0c88523800a0c3429186db0e8618fc35e85890b21148e002830d2476109485e8523274e4c8402f45239b5600141868505217a48ecbac80d706624ddc2914dab861a00146d587469b8f4a4ca994daba17a1044aa64da99c92334c1cc8f1d1e5e095c76344f789ee) (q (ReplayFast.packedGroup 6 0xaec5b289a9233e0bd2193cb3d16e22d745968b1b0da249c218fc58b0b1e0c0e00983d316e22cf4180cb530a2a0bce1798b2c85eb2b9c1fd8a6485e750943d040798cb201e2178ca1109d6285215dc67f0cbe09d49ff8735231a1ab49124225a3c242420bac3dd065a1d2c4434013844a1ca4009401580d210a4a5d8c851a722f9c63495291899004e00980150c8618d4260806908525e74bea8174844b004c00a97d50982190c31a806908525e74112819b03121642112c74d02eb34f403484290b6a16dc2b391d52fea2b220b6d20b05e1005600a8729002600541f986db0ace41cc0b68051060505b6009801507e60cb4112816d044a004c00a83f30ace1b6c0ba90730b1e1ea438987d3065a0b4c260923b0b1a0aea112c013002a0fcc2b390730b1e1ea438987d3065a0b4c2608531036208742284175a0e603fc546976282db1634443859e820b128406a405f8bea131a00ac1750a320054377874d2196164c4dc84a50bbe128c7a2401582ea1c5c00a801302da017c260822505e6164c082937b02f6161c62b841505f60c846ce83f485e7130400a821d20d908962b6801300be14c49bb8f8f1dee04fc0cd81ad1e7619b46e04175802a164202fc159232500560b68013034e066c2c580150dfa017c0ba8fc705ea0e420bac74d02ea1f9c39f801a82eb05b4180405f802a1d342c5819b0026069c0b683d322aa017c39f8c5080bf004c0b6915507a6006c4cc4015835a06ac0cd8013034e12a42608531044a0b4c02f87152476455c34485430a8e1d1417c8d4d066200542288175051e0bcc6e789310f020d3436f86130d960d8464b405f844a004c0b6831f00a23f1c07a805e863f069c0d581ad044a162c0b6859f09820b4c15dcdf70b3e3e4c8368e411b8a35ac74a42258b1606b40d5819b0026069c19683e7098205b4254801322aa0894196828f0a620aec2a38015866235340ba8dcf05e60c7c3b481f30bfe005215dd2910e864f842f68df71aa10896298859f082a24ec7c9906d1e823bf46e283291d2905b611284c1064e05b400981a7033616442ca90ac82db004c07a832d01aa0aec016816d0142587489984ee864f08940d3819b0b2216540f042258982004c2fc82252bea1d3400985f90982089407a80510c2e017e2b4856700be0c9c35f86df25b1089607a832d01aa0ccc15d8225005a1284afc979c8c2f004c07a81dd05f252bc06a950704d612846d1979c8bf3069c0cd85f92d121d322fcc4c10026069c0d68d4d0336077c0d584a9036214c42fc854702ea0bcc6e787a30f021da40f980150bfe0a3c19682d3080e11441fa84f1069a184c6b3936d1ba5184e69296411d4d17fe22680b308d213c46b38d75063a35622fcc1a7033607822efc519264d1516327875a85df0bbc17d86488983004c244945a885f193c9a489908027004c31a86c50c864aa426087290e9a10bc2778593264d10be0cd80130d8a1b1c0d5811b085d13bebce8590885f1224322850d085e59da260c013034e066c008853118d6321c62784a78366129a009c1a7002512f61a98fa2896b3f4416d82df1c2511467498fb718823bda1f4d0a515850ede7f08ed11bc639da1ccc46910450dde23492a6867f0cfc1bb81c1038637921bbcdf9038a3a9a19fce2f1dce06fc79642f39b9e1dd43c693b9026622040878e58839310642338454817311a48bb40159e66555c6de40138336005400986f90392141429881b1035a087405c41c980261bfc0d58e49035a00540d886f90bf6154c29884a9282a163c17985990392139c6c38be303be0cfc0ba83f7063e07cc4b290b30c9e2eac4908bb6863f1e8c3d2878d236a0c7c0ae8a211bc90c7e6b388811ae9072672481b103910bce2548013002a06b40d581b10dfe1be429881e11b0e39240e4cd55017205d40f887a30f4a1e348da81c91ca628846b341c991023a9c89d8d74802b066c00a40c782c2377200ac0150a0a005400986f9018e041610e8e54818f06b429893770173355477b8f8f094e3cea00ac01501720414009848d0b16066c0d593bb09521bfc724856904362f8c37c80c70f820ddc15e40c78df21bfc5f58e4917c6123430c86f30a6205d40e4854721de167c8ca868507120c7a05cd3ad0029006e4a892171ab5005600980150b16066c08280b9091a1be400d85470a86186437980c6817306b46aa819b035612a437c8531017205d67348d911e1e05d475e40b9891a18642c5819b035a06ac37986ff0df202e42a18547018f167c34285f8817312a46448d61017100560d5801304d21cac1318247035a066c25486ff0df2392400a8dd90662355453680c709de114200ac01304c609a40d68d55033606ac08286ff0df215a417980150036151c1cc8e691ede3c3c7a8920726e90e66134872b04c6091c040848d07325764ab943999d2e0af472483991b523ccc79784f10a89005600986f90dfe09a40d580151cd23dbc75e93e51ea100560098263076e151c74b81ab0df21bfc0d68d5503360bcc7248613048e00521dbc0130df206b46aa826303361bfc17981ab1c9209a4395810519120edc7548cd2876f004c37c81ad03561bfc134819b0e5612a405c436782c20eda082c0130ad21be437f86f30c2e06b40cd8105097a198c26285df0436162c5f583e90f82240c6fb85430b3e43bc1b387411161) (ReplayFast.packedGroup 6 0x34ce034846f08e234ca3f9c6c100a6204c65a47718fe61dc2006c04d00d200f43ae875f236a1f0c11a8bef001a3274aac8bce801706b40348d4708e201a46a38d3d185e002c5f44e0b80d210a4a3e4e098e5213ba700cc6d18ee2f3491a8c848977133425d4dfd829e05346394dfb99c632fa61bc04d009630da645c2510496322a6fac07500de143a6f1ca37187728cc2858a30924f5fd44938a3a943f287ca768c72943f04fc0a58c3a85e30bc450f4bb7976e3c124ccc999037a06dc6fc4ddf9df6281a116cead058e18e4891822c98d331a41c64dcf820243526c5cd8b1b9e3c0c7574a25944a3cf26e7c1bb036e3a6a6c5cf711dae06cc78f4d2b88ce11c46954a1fa6ee287a009c01300092ac66c58ab09b8b093c0654dbd81da04a23bfc77f200512d625a8ff31f8a0b9470d477f9ffa386c7fc877f1e3112f61db84bd1ced36e62f797e29b571e4403e499da0723eac811899d1fa9362e16d8d8a9b533f2c7f182dd1c4535ee6bd90349793377c5e44509828214226d0c0f721a92f267228bc90286391a6cecda11b3a41a42399052939b04244e64da7853208526d0c4751b4104162f6810509ae020c9064da3807200ec7354105820a135a6d0c46f08ee416a6cec47108f2415a6c8c61125f9362e16f8e0e9b0f0f746c34d898b464ab2564c27d1a292abe564821d16b92ab65568aae9b0f09fc3348ead0c7219226c2d0350a723b72558d4431c292ab65568ab09b0705247254d7f82b615aa5c1cb8309d62e5a153c2110cb20a9a5c9d0af24451f5637587d496ff447430f92cc96ef2dfc5bb84f917252dfe2788b7e9af740bc2d18f749aeb0fec1939714971b13ac5c64d6fa2fa488c5954d6ba22a2d4a6b3c3fb1cd912f625e8fe09ab70c5c52d4d578b5e19f44144d558066117a515c6dd1455325e64b889e9a4306146908eb09aa30c5c52e4d4d8936125c57645f98b5e17e269cc4ed257d34be2d6979087230e541c84cf78dba1c02669d6c910f5326636886d31535325e43196672235322624d91172e8531a6af3839298a31a1c3f7c6510fdd179e22785e6989f144c9cd4c4d8da64a0a624c6dd281131069878b5c82ff1b14363817f2cdd25965708b6107f629822e3c5c72061237e46f89651ef52fae63381b318912f8e06e830e9793377c7228e64976f093412b8fc4975735e406e8e0693af00dc12b829b13ad254604b80e312a227bc27594fe959308745644b89865a4c7c1fa4ac9965a13ac58d4ac180d210a47e44a8d84ce08a24c7d5dd2fee09b438340b7931e02da536cb4b15ba0f5c54e46cb8d962cfa506c9e914120f6c4f942f1941a0bc2350ca451e7e1a82515cd8b24a9289693c8f0e94274ad413d946a93af03bc4eb84f9232128468388f9280bb017466449d781de095c86749c78202432246fc96511bd26e64eb838c935326a40db8e2c93533ca40de8df492cb2594a068ea2934f193c96849999e1e381c0e18f7e931f263c0db81b31dc1263e79381bb1d4125960db81b31dc5159e0da856692a303744f7942d2a1124ee4f98a0907ae27d2498cd8f2652355a223c449088e0224a7847258da60ce4392490384b64eaa474c3512ee1237e78581c11d71232e076854a916f04fc0f848b1829a45da444d30b0459127e24f8504887f10fc282484991d25df21c8c2430721025604a809310d5208e36f93928fcb1b4436786d315811f4e5ac8b3708622c523e0ca33147610c451747a9953e48a454b475ba972545a395c33b07425bb497746f38eae498a365ca3307b22b6a1d3c3a9074d1af635e87008cdb0954909462b84fa00d230bc25922e9159e06f90748aa34524a15445d96be2b841eb8aa0880f101c78343c786a60a6451543c3881a0e421dcc5150c550d8607b850c86531224ac6430380d211cc2338d2e83f70fe40fd4301934e271c218898e82eb0c042c68174839b2cf45b28431163505d618081ab034e1ca40cd858f035a0ca40e680690b6a004c0ba8ba5177210c45c44175839a1b1418083dd0b6a1b0435d83f121360fac034803d0ace51e436385b70b72004c1b0823d02ea0c0c22e8d5518860ee437f8c8d194a352c12a92130b8207b451243b98b6a1aec38185fb078d0d861b08b3c86530c0439481cd0c7a36ac2c783eb06510c0ea8f8d8700de33da180c30106050c9e8c6952e863f1d2c8ab43018026154c2c58326839b07341f581cd063e004c1dc830116790ee628c85932d421bbc1e141cd839a004c59e41cd839a163418f81cd0e2a1b6c3a580130aa20ee4877833715ce2d4c1e98a0706ce0fdc1fc85df8e8a1a2453243b98e960f4c91d874707ee2b9c5a98a07165a29940b083b88aa31d2c96f41cd8026073430b8b3c839b0c7c28c85930bbe18fcb4d86ef2c5a066c0e685508c2f185c00983d315ce281c5b88b5302c214548af461780262cf430b83008cc705c41a04617863e14640b8976c8603004c1e9830116e1184e1fe8ae88bff1c8c90787208bf31c34373888922f917d683e8852874f0e9c0454587881a4fd22b4d14922961c82263d17d16a113061fb93f488a31844985431f8026154c18f845107d60c9a228c5f1063e004c2a983270b1a0ca21b0cae716a6281c58d833187fa4422194c013167a004c1f883f316e61b6c00983d315ce2d4c90a8a3f154e2cb458d851521e2197c13a83390db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132006c9a300160034a5194690952042ca9c9357036a2fca001c00b18be1aec38280690d8e1ca40018c11182a12ec123826923460ae400c8c811826314c705946308e2013648a8db68033317c2db85b50eb612a43228635182209a460a82cb0d8e468c35d87050236191436383f52d2e1d32001c6bb00161c143948c5f00d210a432186c50d8e18d4277856d2cde06b426b8d4706fa000caf1874d051e1cfc70c830118f2006463f94631559006604d94a328d2042c8cb400380161b1c1be8cb900d2191431a89a30596323c00c8301009a31fc7058002809b01a4214800d294651a4066948d095e53e466687870ede461200cc9a300d210a4321863509ae34cc2da8839134a239c4e789c5131a255c48e400d991e34cc03494a328d20334219852719d253e49ec81ca8017002c0ca800d0032163c28240198742002c00681a9295606ac8ed80190df616d4bfb8bd307be191436383cf26b50066005800d035252ac0d591db0c8a1b1c1e781530c6a1aec38081830e5a305400c82b919ae02ac65e8c8b009a05ac095935a809b0134034803d00a201546fe8c651a5645dc6298bcd052e403a1b5cae114720f645af416b91da03dc67240ab80d200f46808c5d1c222f646498cc3195a11c414c804d201d003600581950156002ca5580690b6a003437d816b060206ac4c391db06d652a491a80cc86d7476c03485b51c0105ae055801180d210a4321863509ae0042006c0ab28e205ac31a86bb0e5a0034005416b8356002a066cc9f0b463272055c1a90015012603484290d8a1b042da86bb04ce0dac6c6400b8156012400581990d76263c0cd80cc815705ac37d80ab0092066403484290c8a16d431a819b059a38ac64640ab8092002c0cc80690d8e16d42db816b0df602ac1ee87291c565fdc1bf8bd30b1e37d47ed83df039a526c97a8fad07aa1f021efc0690b6a2f6464993151a1102ae024800b03321aec0cd80ab131e03361ef91da8157002c024816b03361bec0cc86450c6a0b3471581990b6a2f4c3228635059a026c2db8541095203343558e0f1f3e02ac4b5897100a6305a2a0c5bb0b7216446fa8d44819b01a46808c1f17b2324c68485271b9102ae363837f0b6e383c0bd816f1f3e256c506823312a6251c2a08970809301a436385b50c6a1aec02483dd01561cb437d8e2b06fe03346408c13190a31dc46b8c6c819b01241ee86350d7602ac39686fb1c561b04005898f0d8a18f42c781af26ae4eec0448a6b23d211f46218069085252d43b8809b00d200f46329176815701242c785b70b6a002c35d87290eb61c02024c00b009206bc266850500150126005877100d210a42da85b70d7606b40248c152faa1fcc8f4898f051e141425486ab0156382c9ef97fd175102ae04d8069007a10a46218d2b0eba433c3c197f9178e54545e54049835a002c3b8806902d61bec15c80490952162c0558c8118a6382c6428bcd08e2555c0669810815712a4055811b80d230ac6a18c6702362f92024c1ad0d8a1b1c35d8591009259ba15cc09b18e2039c5e64049857237d4024416b8b6a1aec38085b70016060c92c411b8a4e1742055c6450d8e387439f854d0b35012632286c707a21cfc360854d196a07742d040118b6a1f4a005c00b00d210a432186350022529ca38857d0df60124135819909ae0da41ee874b066a01bc0b5859e809351c4a53857d0092261c03484290c8619142da86350332135c16683011c562f4c14d87c0809301a421486430c6a3822008c00b00d210a432185b50c6a066426b87d28017002c13585b50b7602ac00881af26720124363837f130e19141e7935b2fbe1b1c1bf8645079e37ec3ef4011815651c40058729035a0c04bea86fb0fe647a4699877100d200f40088c370eba46d408d8763051e46923b1c069299a539c6314301a9622f3208dc3e307ce2e22055c00b04d6191436385b50b7626c41e78ce3035e4ce41bf845d00930f74ba2400b87be0c0436286c70236002c71681af01562fcc63289870c8a0f3ca5386fb134634cc3b88e0f0b1a1d2c71781df009201a401e840d194645d43c9859b0a6204dc6078c31188e042c293876297e72fcc60285a3180d38be2cf94a69c5b529c32286c7035a1ca43a6873f1c3b0f4415cc3a105710c0600586fb0c8a1b1c4d883cf19c606bc1808e1d1c5701a421486350b76099c969430180d219142da9163016a0c043ef4e1d9c1e163c70cc5b50fa601a24d8c0690852190c2da86352f3a1f4a4d1c09b18fe03bc638400ba8e21914363863500160f3c6718d5d07421172005d47100150ae63228635291e0ae24c5c0690b6a262c4d18431136134ae69580689c2b0664619c4d7293500361d086bb0e0252ac0a98d33025e37f4014810700190346034803d0eba470c8da8c7f18a6560c5e6400d8c8a1b1c1e791db001a0e1c9ad8d8b01a1003670a800c81a301a42148c7719fa2f643768c5c801b30dc0088c3303623194bbf80d105a6003465e4c3380d200f400891750f26511c0988c329c2b32941248cbc9c2331dc0a68d009c1f1b1c1bf86450c6a0b249ad4dfb9256242c1eb898099c701a46808c1f2942317241cc77100d200f48ba91c31072320470591c894d70e1c5354c8f9bf6338c1288c8e9bfb486492e4cb99bfa32e46404c01809e01246004d478b6a16eca4083ed2f59) (ReplayFast.packedGroup 6 0x126560859f155e34da020cd4917ca48d4650400d8d761c0400197ef0106001c31a872d0d8a1b1c0c881a1034a2b042c8966f2192002e36081d31969001e0d38003800e522c006800300161bf437f94ab0352476c00c400d87420034020800704d601a421486430c6a50ec19a4041800e0034a65800b017a476a00cc0690b6a34346a58be9246a3292006c0070006532c00586fd00d216d4a4d8d0d185e0d546524007801a002c00186450c6a006426682b9059a012402086f9000e0d34a098ca70d560c0c659804d19660c0c65382b900d200f42db80cd264632fc6768bd5195202aa066c5b718e22f34bfe80ab853628f2026c069007a31dc9918cde800f000c02086f90016191431a800d0032133416686c70b6a16ec1178bd307be01340ca83cf000d0136006858f001a0064266800b0092000c02086f90b76191431a82cd0b6a08bc60d8bd307be4d6c4858f9e8083002c02486450c6a003400c84cd059a1b1c2da85bb0d761cb438197ad06f201340ca8040809b1b1c1bc86350c8a0b3460d828d1451012600586450c6a003400c84cd059a000c37e86ff00910066006800b00d210a43638019009a0bfc873404d8032003456080030dfe013405e8e2a809b002c03484290d8e0bfc1bf4019801a2b042da85bb003202f41174019809a18d4005800d0c8a0b240558c1b0b1e0062055c06908520bfa00cc00300321be4005800d158219143638199079e16d42db8aa726b64fdc6844019801601340068ac100d210a435d870329020bfc60d890903320062026c6450c6a002ca4782c900061bf435d872d001a2b04363819900830f3c00ad35b1a1900362828003001a002c37e86f900d200f421485b50b76268ca5d804107ba026c0ca81cd03521fd40558015045e43a41a68ca7009a4c8c4a68969086224f200ac5b5191e2f4c1ef8c9b0d2a0052055c0690b6a1f0204dc3dd00d21b1c2da85bb21ce08bc20e40418006003437c8069085252ec4d1800b0dfa00f432186c50c8a1b1c2da86350b761aec020819503521644166966f28ea026c11790e925a60d340958ca7196601cc040901319ca44cc50f801501ae45d416987e3073a339c5e28cbe81371b1c3228635059a0f3c2da837917a64d6c1ef404180161b1c001800d0dfa439c2da85bb0b721644020822f1d16490405a8d450fbd0106001800d00161bf403486c721ce00462da841c801b004435d80410e0652ac0d4800c8083004400586350d761cb400186ff00d2191436385b50c6a16ec0ca83cf03520b34bd6837926b6324c6618bd905321f02008c01100061aec3818041091218d4005864528ce0b34024ce2b001901060088c7b01550046005800300d21b1c2da86ff21ce012420e400b8356000c066848928b616dc2dc8003019a05d4b098489001601a401e80d10df20c0c0cd81ad0572004400285050952404c212856b0082046c09d850118861f7c301808d0eda02bc04d411b80d210a436286c10b6a16ec35d8d271b19034600180cd02ea18f406887430e8a066c0d6804106520774bbd40d18d76002c3818003019a05d46a381ad033601040688ca1190633ac6158be517d6075a068c3290b16166a066c0690852190c31a8003002205d4002979d015701a42da81cc81372f3c3368be68023004435d800b0be21c0a026cce7197e1a5467640498b6a16dc13496ce80831b042128cb4803301a46438d3d194a30bc6358cef04a64c34a7c401180061234a2f81750ad5002e0cd800a801b191431a82cb00d210a42da89268017000c005848902ea35fa005c0030dfe012437e85b70b7205d4b098c43035a002c3f991e900d200f46438d3d185e31ac5f481452395002e00186ff0dfa01a42da8c7b194a352c2e08b648007002c0ca80028017002c0068c5f0d8e439ca408c1b0b6a16dc0088c11182a12ec039875b1f3e163c32286350592383cbed8a288023002c0068c5f0d8e439ca408c1b000601a421486430b6a18d470a400d8336000e0058c5f0c8a1b1c2da86350b6e00341e780031822305425d826304d21d6c16680ab06f2001e2c7935a80070034001800b18be17ec003826d1a3e51b42408011009a578c00c830100d210a4321863509ae34cc65c828f07ba476c1068041190231fc6298c7d01d212bca7380910832433c3b693bf226a1fe42e28555171a554a020c90f051e0c0465c809b28d21d8c8da87a5025633940f881b7295e31e200ccc01102632ca008c00303520042003cd330c8a1b1c006800b1972317c2da86350b7600644c3804d059a0c04bd68379191e001c63f8c732fba31b4bf58c7111b6275a003cd3328d20104003404d8352000a00cc00b001a268c69980031972317c03484290c8a1b1c2da86350b760bfc0d482cd2f5a0de464780d111ce263448e97d72fda0d3c67e400d8356000a003cc450b46311a001c00b18be000c00384bb035d001e0058c5f0d8e439ca408c1b00d210a432185b50c6a001c0068c32800f002c62f95e30016317c18986c721ce520460d85fb19720a3c1ee8019000e304c7058c73024e31b2003cd3300d200f404d94a328d2033408581210f0e1e0c3db800704a64f52003c0070eb900662da85b715962b3455f8acf15a21b5468b400d9a66002c62f86c721ce520460d86450c6a268c1648c8f0032003448e8838803332046098c531c16)) (q (ReplayFast.packedGroup 6 0x1d3421f434b87ce0bbc9ee816f04fe21b42c5821f0b1e0d2a21fd16507ce0bbc9ee816f005645ec6fb434b940628244fc89ff184627ea177c2ef02e70d2c0b9925685df1aec05e83e704fe4d8c678886d22ca0994335871902ee1c0c01a82ef087a493c26b86bf087d1c0e0b98cf126420ccc09780ff287606bc21e93e68d8f306454d46c58dbe0f9468e83f70c8516de5a085b716ad1b0632d87e50e3d17b61d7904c8a771a1c2f641c5838a2e1ca8845338a7614cc77c4535a0c214d4778440ba21e1b742ee94512cb20bac4f642e9966e0ba4500874b2aca1c542c7840b0b32165c36090c10cc20fc41f98a2b08521044b4c91950cde28e43628a5515ea2bbc5828b0116122b94139870f21851b16620832d0a0a1c4413a8b27155e2c542198ccb21751b062058b370e961b6c2c78597169a2c548788b5888171d2cbac42e98db61d2c17483eb0b1a163c8608a1b141e43c450e42e988160ba235dc34324ad1aae271881f2f0919b6334956a8c63150c00244c187aa1eaa1bec1ab06f90e4633696f90b2a166435586bb164e2d745ac839122722d7a1c8c5ad093618c451c9705072222b455084c110a518c61f98669166e163c6e38b1487231b5c19c864d0b5a25844ae82752f720f54b8282110c62214c8be87dd06b60fdc1c88b5a8d7716545a646ab969a1aac26096f90d761b045ce8ba52d5e1ce2360d6f90b1e1ce445688a9228e1b045c8910b16f11b0624d91f10d891aee5ae8b2716be23cc59b46ab96ba2a8435596f90d761b02362cb910b1e34e45be46c18b1e2cdc25d8b148d770eac4b295430b1e2d6c59b89d316291aaeb7c83ab08ba1aac4b28b5f2a861b4c32797a916b51aae19c805f2efa22a41da8a8f174e145436c85f92a862ef2318c3ab14c225943d58883231a18c2351c6512c4919b62cc8b608c93037c07684e28c8b2c443228b1b161e2b5c374864907f6295c58a916f0aaa22ac41790b9089641e458687d51631192658a86e92efa22bc2d3858d1625191658886e90b1a5a1cb568b1314ae27dc58a83ff1cda2c3c2d3c5550b4d190e0af8ddc81434a5405080d88c7b0cec97c91ef23fa250a31ac27506720f54925462f8b5e1bac62788948b4f21143ac883128f6169c2d288cb22e118ae27889208c4b193ca144623a31e2e0a1aec3390da60f5c1ae93ce8c07348c56145e78dd244c428b91588ba319d443745c5850218aa2ddd3a512da4bba2dcc44f0a7916de58f8bf716d10aee1ea82ba8b6b0fec52f45a18bf658922a6c0c51c6d1506b1c819b2c7514061ff8a5e89ab5bf43688b34897712ec885404582c21b4419c83d70e3e011444b862f2d81130e1ff8a5689772114457977c8603345418040a181420732251c7130cc228aa219c6510cbe28fa20ec88713cd0f7e2d7867d0ec90f76a4a8a64879f361481443c78dd6179a001c0031f850ab600182ac874f000c411439d800650e21bfc0032f850bbe00182ee86df000c26a42b180060ac2157c003055d0d9600191f485ef000c17b43218006434a154c00305510c1e00183208607000cb1643018006277a17fc003272d0bae001836e8593000ca9942b980060d9214bc0032a8909b600182ea84c7000c4e0425f80064fa211ec00321ed08ce00190d683af000c86f41cd800619220e5d477167d070e890977c836b106422a418380064c020bfc49312ce13b4408881909c505b635196fc82d700b401984a31135054e261966e828b58c4ba1413b912a2a12095c33b071d049e5b58a652a862d92090c00301ea05b208dc25924a1035e6a88a3481a344acb1240cd819a26a478581c31c0903364d48f7a81570c1c20a409b87ee2662034c3d70e49017e3408d7480b31b24261404d81522eaa024c03d00b1010636a8dd4803319447f34015829a23da008c0392395003601d866c801718943114007820612247284003801a002c00186fd2845000e0059423000e1b1c00181a5001a002c03880750d8a1bfc00892872f82431c8de40118c6a002c03986450b6a16ec166822b0031003600181a7002a163c00886450d8e06441e781a50342002c03a800d28b6490200ac0111bea002a008c00b00aa000c11981a51582262ca3086c7125207548de400d8d8e002c03985bb0b6a08ac1bf800300d224a49ad81b11a02307c4068c3e8017000c00681012a3e002c001800d02024a3c62f400b8006003408080070c8a18d435d81570016122437e808b074e21d439682671f3e0042005c003001a001c0f580690c7a271c7cf8191034206946f9800b0d561d24695823d1a86341468c8c2b1a5a319c1d781490a4e042c9c28afd15e62e4c9eb401185920052006c0071f3e000c00681590c7a1b1436385b9032206840d28ac1002200fc02090e7121e464c00597630112097c02f90128083000c00386350d761bf49af872d001605fc2c840118006069456081a10c8a1b1c2da86350b760b3400890e7045e010404d935a8023191431a82cd0dfa1bfc7158018801b001c363800d0006068487381a5158201a462f94810021010636390e7121e2b0403484291986307c6498bd919fa0f1c66f400d8006055c35d819103420694560800d04d6464c005817f0b220f74bb1400d800600340d280071f3e06840c886fb0c8a1b1c2da8635059a38ac5e9837f07be4d6c213858d0092002c03485b50081) (q (ReplayFast.packedGroup 6 0x43c0e98e1b009601240d8803303fe08147d1803b0482584c7fe81f9012e122424290031ff2543c20c9244810b3ff48018ff908320dda040d007039e3c64768810f0362050c08b80630a623b4429c8ffd010240240a19007039e3c6408781d503a6386c02481b1010a11f480188c929de3e8c1028138810b043c0ea81b1010a04e6630813101931e3c3cd859b0ada27ba042c0330482117a040c4811b7217bc6aa4063a00e073c78c81b11da2043c031900500fa1e3c0409003255a074c70d87930ef6025c46480c909d6021205cc04903f102060d88ed1200e073c78c810f00c6401403e879310121dec0e98e1b012e012c024808108ca122c241847d1ff23ff401e8419036a005c2f08b8b03fe09141698ac304610206803810103623b440e78f19021e018c802807d0f1e141c254808480c73b4480381cf1e32043c0ea8ff303a6386c0f580490362336c2a981590172020427381010116372c7e2830905ca240447e8063027216ac2ca85430f02494c1c9817d074e1e5442788ff11f60e5419b892b11ea1f0c3ed8921075e3fbc5f78358810306c480381cf03a602e4024808100aa07e2040d00703a6400c4648ed1039e3c640878e1b0362336c7fe877f06ea11a4040831d0f2639dc62a88611fc102e6244848508fe1dfa040c77b101254fca878bf10f563692024c0491cee1f541ca824703623b4425e810904d2552c80440498d221f540d8808100923d9476881a1029d012602484a90faa06c40a5815d017236920aec0810faa06c476881a9029f39dc809853102ea1d6c692408181023b4205cd595114502063ea9005029e01242548247009605747b280b9236a228c6d281a301021e4a0d1c7d5021e097205cc7d5021e06c405c415d821e06c404280b98f1e3152042d1b50f3606946d2815d1c3607440fb4081899a134c8018dbd1ff1012680380810346369405c8f650092091c10990031da21d8ca94408181723d940d18da501ca00dc3ea814b048e06c487f91771c363d94040808921f2159c3d291b50a0e021445141a38faa0e5412381b1035206b473b8ff106a20eda05cc7d50362060476880b91c36074462a878f0f061e6c0fb8da5034606747f88bf51ced07de7f98ed1012207da05cc7d51da205040c08247010202240d881a51b4a31545f1878f0f2646d45ef850702ba02162749002809302e47b28231010a3c6404880370faa3ff405c8f651da2043c28187930f1e1e6c0a080490a1e037470d81d11fe607de2f681f68a1f013c1238081011245d4234850f2005140e768825d8362315205ccffd009e1f5412381b1029609746d2803701ca140c05c90028a07022404080490a1d09767688ffd0faa06c40d681a91fe239dc1a885031a4902167fe8199010a09747b240859b4a3b4407280850a0714c429c90132009021676881b1280d01267fe804f0faa091c0d880491b4a00dc0428f651da2050428190030a4611a48ba825d0f263c640878c548a0702147b28089181909760e79006810b01246d2803709523ff402787d5048e06c40a580e5010a400c2628ff908ce140c78c81951d2239da042cffd009e06c4234850327a23c643ba80852a7e08d63b88e1a810b1dc46cc404989523ff402787d5048e133426990031ff211bc01e82351eca052c076808500921d547d18d990f5e09a412e8cbb1f8a2e2c169823a846b3ff43ea8ed102820dd4024823511910dd66cc823583a6401a042cffd083200f4237804f0faa091c04280810112052c07688c30eaa1eec3d79737201249247e282010092366465d82d304690126027846f007a091c3aa880712de021404483752bde0124bba4235848e08d23eacfe1010201cc0448cc88fa7064c78c47c1a01211dc23987aba0060b447fc47859e321dc60ec90068ec303740e241819da2043c08481811e311d6e1a88ff08e4b122c92446a184b6032a116cf1902163fc46d286a10f0a59045fa834d06aa3f8449d8fa304ce4f7411646a18eda1e74a66890722f11a460ca8f188d1b154c73b810901da02bc8e794d90a6214e4ba482bda4e63ff2118c1a51b4907de0d38ff08303063473b40af83d60af43ad8ed103d60af49e09007032a39dc0848d9303363fc42be86a103621dc4acf90030ec602743a181b300961cb466c8cd50302402439291c30ec245d4b9a876d0f0e003c1a683551f46099c0578a470452519414782fd0952433a057c34d038e13e43468691219e02bc04a828f07b6210c11892e521822d520c0ced103d60af49e09007032a39dc084819b1fe21a84acf900303ee1bfc802974903020d341aa8fa3273200ccacd422d9fe20d341aa822d151a3e8a0fbc6a103d64f0415e8ed1200e567c80181b1013a1d0c3968fef0f061e940fb85a30dfe4012392c24f070e3f12350cfe1036207ac15e93c10ee23b44803959f20061d8c04e874300a2012c39687251b4a06542be819b1cee1a847f891430f0e1dbc9d191751f462edc12d8205288a4024acd828f29ce3fe23b8c039006e39dc0c98da48ec711d4234846f200a3ff47fc854724e51d6e0cc8da48e87036c069472d827e3b42392c1b126d11c0e0cc8f18824b04249d18353024909be1378cae889b4d3c226934f21c510fe70f901709b240521a5ce8f06a2405a177c3e705de4f741a581910b1e0f9c17793dd02de0f242c584050b3e) (ReplayFast.packedGroup 6 0x4e46e9404d82b6053c0298e13049a37940a0804d033a064c7038df9072e028a026cd59006e053c02a8e35004e01d40d0804d02ba11b42338e431c6211049cc9573095238342de814a82bb056c0298e13049a37940a090ff2201056e0128073069a056c706822902ba0afc714835102d35bec6e9415d80e60d34012815b1c1a08a40a780531c2609346f2814100aa38d487f8d59006e05746e9813506a21e4c71482b30092039c89e80cb08ce390cacd8e3082bb0d34b7d415b86a60d3c6e981ab1c5105460ea8928829f015471a8de50a7238fc03a80712715052e0298e130402379403780730296374cb7d834d29b61ec43da87af0eda60746f582d3066601220a5c35302734ccc09a41318496517402440c98a4e1bfc71f40af86aa003a043c4871c75021614f83550431013e1b69444801b106401e804f04aa01b43fb973709f20032024c0c9009202147b28087015e4f4c079815103f9021e0428f65034e39dc0428f65015e03249e98ed11e3207047f98c031fc23fc48a187810f1a04d429880851eca3b4405780c91e32401c9e980f30092553c0fe9005010e56b494d8ffc819302140c88f64815f02147b281a51b4a064478c80911da202bc80281310a723ff42989007019239dc0c0814300921674939856d2e9205949ca81228263032473b80851eca060476888811a4a1e3c0c891b50f061e6c0d381a51e323fc46d2809117ea17b48bc8fe11fe60f5460191411c35032604281a11ec902be0428f65034239dc0d38ff10dee02147b281a5034e06447688049034239dc09e815921924fec06d9003045a163c17840859da2002c78c81951cee02146d280e5015e02668db95c8810b1c0c005c0c902723b44087804b001640140ad813101321cb405786ff20121f040a58d7f0a62473c09987930ef60b5c7d1826726fe386cb88935d0ada24840429006829704c4024814b26d2386a0a5c00b200a11fc7fe848920063b4404c872d09b20c3a09cc131035239dc0d68fe1013202bc4748ff082633b440878da50e5a02bc09c81308193002c80280c901da03948018da5022f12249dd40c9819206a4768810f0e5a02bc6d2813902d2002c80280c902aa02bc08b9489200614c465841398f1a475a08bc0af00922cdc27c8a16819302bc7ac8e76810b002c80280492582563c7fe400b819239dc08b8f19001607ac04294a1035e3fe416890030d1a3b42042c1170192002c0f585a32006021416881ae810b045c78c80c91cee042c2a980491ff25d2423893850a62021404680972b0e386a08bd0070afa032473b800b1fe2053c801811702962b5409c414f815e01242d18a008297401c2be80c91cee154c057811702720d347688dff2e92131417e84468273032473b80af1a4a3b4208bc0492f4903263488049015e28042a981a901921b7c3828da5001602bc024836d1da20b1c146810f299e27ac3b685551b5503260d48da50132002c7f880490e5a02bc0af81f10f4a46d4a67828d051e27cc50683d5218227d49ee822e813303946d2804901be386c04c8742801706b40054085a00e02bc024810b2a2a1e043cc81650ada1672005cda503363c640489007015e01240d58e770216002c2d19003010a54543c0878d0f3205942b697a50e5a02bc0998ed0810b154cba48063898a1412005ce770216024407285530e5a02bc66c8cd529b2512c0f986ed292e018c29485250f461e9c32f8ffd0f3220dc235816302ca158c13a8339092e14dc0059410810317ac9da40639cee042c39680af01ca1bb4a6c84a92aba5d22024c0811c361e140408e1b022e400c0318f65019236940728085236a01248028ed1027e06c408788a30952084c7fe8bdd29f5045e0648085236a01248028ed100c63d940d881391e323d7c6c485310a720af2064c049200a018c7b280c92006168c08b40c98102386c0648049200a3b4429c8ffd099a084a08bc0811c3601248028ed1200e076478c80631eca06a434640c9809240140318f651da204fc0d881170f1a1e8c5bd80c88273020411a41179da2018c7b281b11102028c3e98e76810b1e3c04240c9a00603b40fa408580c63d9476880811c3606c403287848093018c7b280811c360124801900703b23c64076854b1da101260318f651da2020470d80490362086c0aa815b1cee3f8408494e10f1e1e343c187a329c659c47f881ad1b49020676880631eca06c409f80df03e21e8c3c680811e320654a708e768103018c7b280811da2057c06081e1010a02e60d8841101920192042c0631da23d9409f80df036214c41e0408180c6057c06081de80cb04fc9a8406383623b4480381cf03a6075478c8e1b1fe6025c03187790eee1e443cd94e11cee17b40cf8ff080c706c4768900703a6073c78c81d51fe6018c0408fc500ca401470d82e5298a036c464951f2005019670d82e50a62050c29c93511ffa1e543c987c30ef6531403288c90476400c2f095ae8103014c02481f901020b4c0318ed1200e073c78c810f03a6386c0d88085200a050c29c8ffd08fa400c464957e810b401c0e98081110e018c29881cf1e32386c04b8ed1021e06c4244847f20063ff4a87859b0eee15b41bd408180a6401c0ea8ff303a6386c0e78f19009202048028117048a178405c8489090a11fc04241178102401402980630a623b4480381cf1e32)))) (q (q (ReplayFast.packedGroup 6 0x275211ac9bd0b6a421a116c67500de01cc18983332e163adc43d885920fa04448be89bc845319d40378073127e194411483f30b1a08c4116831306665c2cb2d8859022224ca118c493015206640d284b72dee20441fb85f4845b1c4c6c3892a845301bc03983350cea014c028822911ba0fac2c6965b11ca4dcc46c80191c2e0b847e042298cea24ac1f5858d2cb6256c9b988f904e6006210dc4f90b1e24fa10cc1f513c227443a697c50e7e277410c89c30436052c46a8599134226dc13085551355052e038806f00a206c40fe814a843713c44d0421993a201c403780510b2e07f446a89a109e2052a100c58d0b3d07febe2897083ef0ff442941f5928e01540fa85530a9e258c4a7855512a507d6028805512c625e4161894f124238f44ad97c7084904ae1d0812a83e348ac39141ed8cb65cac9f541df8cea5c320eec74b25fd07563a5931683570cb4c01804882ff19ac0e68281159105a61be837882bb01540b58462817311742c58505017205745b88b2f0cea2b1c58e935b0e2e2cfc0ea893b02d206ac5f681dd085205fcb0b97a283bb2cfc554905508622d9c36e930b06421bfc1a541ab800a4984536416982ba05a45b88ac70a0a02e459f8b2f0cea2c7432887110b2615f40028a6d0aaa49b46988f3516ce0ec40d58429217507560ae8169167e141405c8b71165e19d458e8651158e1c442cb978f14ce09dc6978b6703aa06ae9ad866502ba2cbc0b48b71163a194456387110356168498541d582ba05a458e8711085234d485d41ab8926194443e887b10165554ab08b6d0852364205cc15d02d2162c59781ab03e205c43a68f3b20da0ebc2ca904703ba075477b8e3b01723e3a0d5c1df12760574b9c858b165e06ac2a9861310a622bc3ac908e83bf05742c58b2f03e2077c0f641f189d606aa0f6c74d20d5077e49d815d2e72184c597867f26b6162c1478b8d0e9a214c823909d12f625fc58e8b71115a10540f781ed0ca2212442c82d30d3a11e408d41ab82ba2c720b4cae902bb05741eb8ae702d205741eb8ad90c9e057436983d726b60f4c22e9237113e205442c90b112ce58948b680a908520c4c75687ef0bf64c2c7d641a38cea124c27684e2833f19fc06286aa8303196c33f870b246e227c44b88a1102a207c83e87592162480c429929d0e6617a417186ad2db905a62c5904e82bb11745538aa90c9e056c54f935b15364fac44f881510b22a642c58de7209e17ec8978967154610a4985415b95322aa4553864f0d8d053e42188ad136a15ba0a5ce031e2a24b208ad5c507c61cac1d083e320fe1c641d3811525de0d0c2c2863b05161b941c7841f1b2225b20a0cf7f11a63cb209ccaaf055504c613a83fd07aa15da088c843115a428a064cb4d15c25b5c5b040b3a30e41e414384591e8a4c42057c8891519021e23f939e8007174c4af8002809b0134714819b009a38a40d38df9010e35646f291451c0d021e02681ad1c5101360438e07034a0132042d21b009101360438e070342356402a8e3500a6384c6f280251ba602bc7068085009a566c72185e50bee25c2026c02700ea11146e98de5069a003c3c380531c2602bc706804d1c420d8c09e80871c0e0f4c02a8e3500e643fc97085d31c86093c236913d2ec60122042cd59010e381c0378073010a0d34059828f05360cd402440859bca014c70980af1c1a021474540b380aa38d471884671bca04f46ac800f0f021e1c3c588070ede20ec22680b31c7e14e429385608167015471a8de5027a042405985cf27ad02ce02a8e3508ce013471080531c2603242128e430a6217940da40af853e2072042ce311bca04f4084804d1c42015471a802500e616f40428e0d045204e46f78122810f015471a80531c2637940128073027e02cc0578e0d04523a2c14785bd026235646bc96fb1ba6044471884190282093c12593bf1c86012425484af010d050602a8e351c62119c6f2804d1c424f3409cc0c92615044602a8e3500a6384c87f85d31c86093c23690cf09520442098c0b3015e383403980250452014c70980bd056a012412580eb0272379409f81eb00aa38d487f8039022238c42338d7322ed04460138075088102be6f2813f00aa38d40298e1300e201cc01d8249026238c40a081a91ba62074057828f0f0e3f940888e3a8283014c70980b31bca356414f881d02d104c60298e13049200ec6f2813f00aa38d487f8467026235646bc829f0eba20748da8dd3299e06546fc4131826204e60d48dd28263014c70982490076379409f80551c6a01c4037807300ea2074057828f0f0e39f408884cd1c7502ce0298e131bca01c4037807300ea02cc6e981311af203ac74e80490272383440e828f099a39f209cc021099a3ef2098c34d1bca02cc6e9800f0f0e20043b78783007204fc0268e2100aa38d40298e13004e43fc6e28e43027238340a0875d273238c409885bd0192233a098c0531c26092c024802500e608ac99c828f1ab204c4226414180aa38d40138467273238c209cc34d1bca02cc6e9800f0f0e1edc01c813f00aa38d40298e1300e201cc87f82490402607c10b811122ea35642de8e3b08ce42fc71840b3869a379409f804d1c42015471a80531c26009c03a836d1c1a04e40d48d59053e607c61287b508ce1db47189575016504e60d48d78809b37940a7815b009a) (ReplayFast.packedGroup 6 0x1aec8498177043e00d4038841f0153075c228868a80f701ec1808335060201ec5a0830100f6163c58f8b6101522da445a8b3081530fcc5b082f5163e19a41868a6901522cc2186cb6105ea2c7c33b82e110865e62180c3f3060108f62d6843123761d92054c4f9092e19d48f880a91085044611e82ff035d01ee186858d00f604442c782f5242a0c945878a570a2a0fec1bb4325864a19cc59b8a5b029e0b84b838b38864b19cc1929109029e0b848f183fb14c50c96397896509750c362c6807b02220fcc33483c50b1e0bd4339830d242a0c94054814e864b2c3c54b85150db20ce497185f913ee0d6458c40a990b2205432884b70d3a02a4189832486ef444c736430d8b1e087417a41118b1e2c4c088827b166a0fcc33483c505ea19cc3288b4d09f207dc456881510b20c34a00970b0bf60c4c19280a9216212cc214930b17290dd61fe977c83ef2c948be81f716a227fc1acc243099e1bec1e141118b1e0bd4589811109f22d32088c5b505ea19cc3868b2514be5df42498277115a4afc9e48b4e80f7163456f8adb0b1e0bd4339872f0a2a0ddc6a6807b06ea15bc2858111108a1b9c40f88af15ca1374429844b20f20d621bbc58f05ea06c428a86731a9a01ec2b78845228e0dd442188851036142c27186ad15ae194484f916d05b220a21bac07b1a9a19cc5768af5029e478c95f8af686c7163c56b435d80e60e9a1acc87723ba282a1a7c1990d750d2e872896d059d0cfe6dd8dc31aca24c44068d7084470e7c1118bf8866b16345ab43338b1a2c9218ec58f161d0c3e3228b1e861b10c48f08815264a42ac25942f5a6620c3459e83f30cd20c042c78b1b0a2a125c5b99109240a0bd4421884505a609ec457960322fa049a186cb3d2b6e163c58d8b7322120fdcae143018e960f1217ece3b266a493472a42ef82e2224a171d2e30d6e0ff496142e1892e13e495f42d784f6062a161c74b2ac90afe1968048857b015413642b384ee01a20bfc23d2ce9002e005817e822b002c08a42ab80161b12059c00b01650a7e00582ee8537002c2e2428d80160c020a9c00b02a505ae005816a800f002c003426180164ada12ec00b1a410926005840680b3002c02c424580163d9a120c00b21b908ee0058936846b002c62c42318016540a01fc00b007d08b60058ce083f3002c0fc422b80163d1a0ffc00b1e8907d600583e4830f002c0c341db80163ba20c5c00b1d8105460058e7a8297002c6b140a58016029205fc00b1a51022e0058d1c80eb002c68d407380163452038c00b19a101be0058cc880bb002c663405b801621d202ac00b196d014e005889a806b002c01a40518016022a026d0490b46410a023d47b0ae6125c5884027a45213e441e40258ce60c32011c64d2eed008629985348017002c03780750a19002e0058989004625e401080251302198402e4025801626244bc864f008e0094013895a808f1b444a740278046002c4bc864f12c62624339870d00a20134037805500a601cc013833511c201249b98309128e0b0c1fb8d3b20ba214c63784db115a0a44435402780162624147858b127e06044a3402192c6009c03a896b0c9a00844c0802512b6162c49f844309f24164218894e804b45344a3402192d601bc010802500e6016c19a88e10456011c48583f10b1e02fc146405b87e60f12023c8e104220b0c7dd400b928e008c023800b00aa0144026807120c605440c5400b8046011c02a8051009a062c4bc805100aa418c0a8926703ea052c4b184f11172015482e8051009a01bc03981db0b32104c79d80050666002c8e6906a808f016c1fb804680b725e402d88f912560fe445c822d125609dc33b864f07ee5a7c9ce895312b607fc2d789470e163222116c97913020fdcbe2807300ea1d143198d5d00ba004c30c81d484330c5c024405b87ee1c54037805300a201cc184805b24621a2420d81cc83fb064419f41f580a2013402a97611de1062e82384d92081052e028804d00aa014c7e984d91fb101c6028805524ce01346bb81b909b23bc202ed6e1004a009c86086e107e6163caf9402384321c6c011874c808f0d0c8de402383ea008c038806f0b2e07f4028873f117215f43f3402383ea1cfc10c807100de011c0fe802300ba01c403781fd0c9e014445e87e702be265cb63899280bb01c403781fd0046193c02e814b118a3064460405d8c9e08b42788c19166d008e011802100a223443f381c70315011e0fa82190e7e166492986f12f8a01bc03a8047133e265c4cd89950c9e4fd402e81830b5e1bac28b8911189a24ba023c1f504321cfc2cc92530de20e540d897c500de015403a8047137626fc4de89af045a23ac9fa805d0306113c48d89331dda4cfc1ae4047af8a011c4ed89b30c4a4fd43698922808f254c2d7806f00ea1bac28b80471396193c9fa805d0306247c6268934808f113c375867b0936011c8e997430a7a210c42285590aae207c43188a109ba225494b84f109e6093c459860e845b26ec27889be843716342cd42198432086c4bc42298672017a10dc9630e96086c4a3858f03ea080403780730cea2624114822d066a24fc328849311c209d4118937311f25c2c6658cd28463014c0288eb7061225c41fb9086845b24fc2c683f30cd21c3433a8651092608c411682cd1d5a0c941389653046a053c95f962f2792)) (q (ReplayFast.packedGroup 6 0x6763fd803d031b30f402585b30b6206740c68bd718b60244087874e839f30f402585b30b62073c0e98c5b17f6043c04b874e863b182c683431188e20c4210bc5b30b5a0d4c10b400380062fe2188c5b10b5a149c21b430d99ba08c637f8d06840f121401f959b24be09a4019820704622f6ca8943058496093c660803f1a0d08e611c8c75027e30f217cc5b30b5a0d341b682f8847330f409e8238860306745eb42fb831a316a17cc217192108e60d08c1c836b08e4655418b827a00e4025846b2b010486282923309960482060c1c71611011e2828071060a011c3a680c1163601c45b881b1165a062c44f881f102a196c169828f09d6124c85885e916e619fc271418b8cb64fac59e40c180e20c4c060818b113e216458e864f03be2c320c5c0c100e22c74bb58b0e81835d1c0da887d10f620640c58ad9101613e432881b105a60a3c0608e3b0bd242c2060c0c10345062e03881b510fa1d5c15684f91a7634fc328818b208e0be42499085075a0ecc819819b1e750be659793cf27ea2a62156c6730cea2cc20dac3130369062e27c8d4103620b4c147831305f20bec71d83010bd20ab4248818b10fa06d68b6970b0ce62cc20c5c4f90ca2202c25b4047860a01c40d8828f0626011c58e8b2f05a60c4c5b886510619011ebc795f52e8e06c4169828f008e193c0c581b5061b077c43e887b1016206485885e9034506d659292a51641062eafa8b11161a23ac587404796361a2438a80a9165a196c13d828f008e48dc9f9818a808f196c169889f112e228440a881f22c21d6485885e916a6196cb9490b1092613ac96d8873008e562427185a909be533c33d87730369062e186818b154d0c363678b64860b0c4c182807116bd0c165ae8b15164e45b459b86f310f90c066e085e91c750bd613b87ce82db227c456816d22dd034632880d124c50b6624986750ca2205440f885910d612dc90182d903bd033e343824320f258cc1888459019e07fa155c33d055509f61fc849b02c24bec35986a50d5a1ad4bc4403b8076163c13e427f80e2290a13ecb412f364a5c5ba411f823e157429642238e1e176a107c70f09361742056c74d035500ee5a082f50446145458f80710076083c056960102be1aea056c431108602b440a89671781083e17a803b00e22c7c28a82230686495c0af9601015a2e8201dc03b15d502b621886d70b7a210c420884523c2209c45093250a5e0d54360403b85ea09fc11186d7060216fc1868897007601c49f88b8e80770c3444b8825102209fc18085c10446083c2df803b06720bd414786d70b7a125c1828b410a2a4c745fe827d0a5612c4074835508f20c743ae91b5299a02b404995b4863b01c44f2430d96822c7c8b0910a860b0f5c3604301963e5d945a042f585ea2c7a020c211060a2fdc42e815f102e20ac02042f59682088c52182cf84225d9213fcb4112322c7a13ec51508622ff40a4852a84472acc5628ad3116a2af206ac1e903c603cc06a407380e60baa066cb3d00e22cd411180cd08122cdc0eb8a3314b609cc2048a5b0cee163c00c8b0e819b0fac11180cd04fa2ce42c785410cc21b8439f83c92bae4544949818284fb455c0fa4223819a2ce459a8b41166e0c7410fc673092e0b840a7421987ee44320fac32d0092075e6ad8a32819b03345a08a330e960c7c196821914b5033659b80cd14665ab42fe8b3b166a19cc32685ad03ea22b440a885903ae2c3c27c849710525c2c14984b683eb27ec95991b114b5075e33385fb0ce61c4c40f885903ae0c5c34a8a5b050a1a1c93f81cd08964b5459041d783be2c82066c64d2f1a21fc43d880520fa5df4b7883f7019a07d459940cd94664bac54d40bfadd60ff419340a9910e1d2c57480a915ba5ae456f92a515b502a65708ae715b623ac56c40a78bf60752038c58f0602075c58f80710e260bd43348301074e0e840eb83f301524bc419d80bf035205cc0ca95c5034216342c7864500e60a0405a91a9014e124418983a106761b7c4dc821f082a167c06689f6843f14441c681e107ee150cbbe8707115a22a42fd8859228e192c2b7832483af01c418083f325e2087c05f811d0e262d040eb8b68843f0bd4339870d0ca219a41f98071017e06a40b9858d0e26087c59a8b37092e13e4932814f10b21a74189866d016a09c49e4835d1745087e038833b0b1a087c1d08b4f22120fdc1c6421f80e202fc08e83f30e26075e21886d525de0e9c1068511247105ce13e9606817f01c41f9907e816b00b401480b5017d02a603883f3044501ee02d81ae80e301ecadb8071069e01ea038c30d00f60a7c13f817307e619a43898d87059e4e9c9908265025e014407f81af03ae087c1bf8071252602a20ebc3f3078a01ec0b982f5061a1c4c6c39321025e4e9c13f8669059e099402880ff035e05bc0af810301b63fd418981d7053e16341c0844727224a7c1fb837f0a22167c1ac833f066a1bf41c743598ca20c946ee8b0e867f19cc325887b20fa1ce219ac3f7051e17ec6ce833f0ca20cd219fcbc91bb25df419f88a9219e451c304857117010cd613f86732efa0cfc45688a923c2205442c91470d3a5c2c2b884ab244e2cda192c6510c9a2e02186d68700f5075e03d83f30cd20d0c0eb820d2125075e03d86bb02be075c14f858d0b6d075e03d817307e619a41bf96870686) (q (ReplayFast.packedGroup 6 0x33d408b8483187a012c11c85b10b5e065c40387af033a3304073875f0ffa06d468380fb020231d40328cf908aa14c486d41b5832616bc2d6860a833b013c0aa800719ea045c24185af020608d499682650649065e0c9804f01f230f402582390b5e16b4433875501ca039c63a8cc1007e0c720c9c00719ea013c0aa8117048e08d4660825704b2094466e8d071922174c463404f822e001c67a8c3d19fe04dc9c38cf908d6013c0d0880f18ea1e5c051819c831b03f424181551896014208bc11701f300e401b80f91839045e681818d036a07640cb81950afa30742ce811719fe33ec61e85310a8e064c67c41979a1630f40cb8c751a0606d42be81bb19e606c4ac2418d836a065c63a8cfb187a2fec0dc8195183a04240c6808f03322f5a0dacc5b032e31d461e88cb19f5065e0038cf5022e33fc2428cfb187a012c11c85b30b6205640c88c5b021e06945eb803701d202443a8874f0ed2065c5fd80f300a2091c3ae84692aae5d3c67c4197987a043c0df818c832716c42d78398822f30f408b8c750326042408782fb1839064e08b8c75026e064c0d08c1d032e30f402585b30b6206945eb80910ea21e3c09a4197807200dc1808c1c8327064462d418d81c6001c67a8c3d009608e42d985b10ea206343c784d9026633e42989272831b16cc2d897be822f33ec23a80ed0b46045c60e8039032604dc0c6419384721eb419381f2831b08e441d8562822f30f408b81b3033904de0038cf5187a14c429c927319f1045e67d85a301da11d40038cf5187a08e40f987a3100e013c67c955d095249cc29891cf1442064c62d404f8b6216bc29c8454800f16c42d6804f000e33fc2388311086a30740cb800719fe013c1888c1d187a16bc0ca8c5b021e068463a806d026e045c67c4137a9f64f1c1824117809e001c67f8311183a16c42d68471086a12a40d08c7500da30f40ca8c5b021e00f402582390b66084c23e8c2717f6141c5eb87cb012e040c3a8874f19821ddc3ae876906560c545614007809e16c42d6813719f6045c63a8101000e10d42549500800f04dc67d8489022e31d40ac810100a2091c0038c1d08e6119c19a8d0719f21ef413095310f66337410b8c90822f04dc67d811700db01b461e4117822e337437e8d0a822f16c42d6804f022e2f5c0c684a9086a119c67c813719f6001c60e8c3d021259c43d2951b1b422fea0c6c0e5026e33ec61e8007183a042401e818d08ce33e41098bfb2a36079a08bc137022e33ea0c6cc3d009608e442a88bb198104de027803d187a012c11c85b10b5e16b42378435095e2f5c09b8cdd034a31d40768d0b0df2341c12d95ec826f16c42d6804f08de10d42578bd7026e069463a4137846203b42d885ad009e11bc21a84af17ae00f461e804b047216bcaf6825904aa3304ad88c90800f013c01e85b10b5a04dc6838473086a068463a818d19ba065c61e804b047216bc2d68007198209640758f5a831b068463a85b10b5a013c09b8d0708e610d4254803d039e33040c688bb19f504de0aa804f007a16c42d6848d026e10d425481b519f6029466086ff19ba073ca918c74839f095c61e80eb26de06720dac5ad0b62013c09b818d0869065e67d818d895e03e209bc1550b6616b4035846f08ce33ec67c80a51982019463a833502021ef4a9887b31922085414c830080cb30f4032806d836606e462d8bfb2b3e340a032c06517f603dc947406582aa0294660848d187a0194116924919ba065c65540658b6616bc07e8bd700ca32ac16e8603046d019607e8bd7187a08e42f795a1058200cc2988db905a60fa409b404f807a30f440187fb0f761f0c3ba87a5009e31d4032846500d6019c238846f08e6119c67f8cfb1a0e33e40368cc1031a307407d80f701fa2fec5eb81b915860b4c16e8cab2b4200cc6dc418d987a012c2d985b1021257243a781b103720234ac38bfa81f716cc2d78155249206d2036c06508e6341c237945d19f501960278c750ff61e343fb803d187a0c9c1a78c1d00da073c032406d807a1fdc0c68cff187a012c11c806d01f6330412b8259061903ee61e804b04721fdc01e806d048e063467f834f183a05540278c75064e1fec3c6823519f603ec5fd80f51a065674032c06518b503ee0c68cff069e30740aa87ff0eda1fec403803d067e33e419e80fb11de2f5a19fc5b10b5e0cfa1a7c03d0fee013c63a83270ff61e34a708c3c867f13642294327987a012c11c81b3037206ec62d8bfb19e62adc66080eb00da095c1258cdd070e32aa0c6c04f18ea1fdc3c58c3d031a307408485272b750c1629c81c8839f03940c9c19317ad06363fd804f18ea06340cec19518b506363c68c3d047206cc9a840f983522f5a027c7fb007a06740278cff0a4e063460e404f90061f0c19a87ff0eda1fdc3fd803d187a012c11c85b30b620c9c67d81cf01b603fc07980f900da33045fd8bd7060a095c1289505011e32ac66e8c91051e1d3c02781091839073e3fd803d1a06073caa6433d8fee200c61e804b047216bc23f8f9d048e01b40778cc1265a09946558c3519210c9e0ac88030f860cd43fd88070ffa16bc2d681010912014494382470a62182c0e48d0719f2492419343358b5e11c4237847308ce33fc67d8d0719f205640808725064f54c4192ccab1bc232420cec7f70f1630f40ce8fef1839) (ReplayFast.packedGroup 6 0x11ac0068e850062011cb548edf021200248198483032220cc0368f248013002400a902b000e40dc0068e850062011cb548edf255a062c0df81c1007e38a46019020802b00c476f800d1d0a001c81b8015008e5aa4aae84c5206611d42698db5095204f42b18191106a3fac7924015801a001c02396a9206e5574262903309a6343c7bb858b035e00549399081036222fc81d81110b3e02742a48db31b7d011e76f800d1d0a042409e855e8063001c81b8edf001a3a14084813d009614c429c902b008e048c3c3806b29aa00c2035cedf001a3a14084813d008e048c3c5883b000e40dc035856480cf3b7c240929b1c52018e0df8008808f001c81b8edf0a7240ac298800d0161004612582571f9e0e1c808400f917e54ea003c04720663b7c003800f1eee22fc0d981bb1e4a408455b804900c642f400880672075004612c8257002240f2033c547205611a42988f7701da3b7c0068e8500cb04f401c89cc80c73b7c7bb88bf03663c94ace903a80231bfc808400f82b2001c02390331dbe0034742813d0072012c0c881a51e4a36d40df81c101d240ec71490212afa431c601902b00924044234825722ea00443c985310269001e0238edf001a3a140038089090a11fc246902b29c240f48198edf001a3a1409e80390f1e1e4c3c180631b8a238c3508fcf1f5e4044102800f069a02ba000c1a50001018e07680e9014a3dda003c04720663b7c0068e85021204f403192870a6204cc3c98065000e3492032cedf001a3a1409e80390096016c37f8049207a03bc23b8616800f0d3476f800d1d0a04f401c804b202247cc003804901de095c8ba812908ee409c103903c80c7011c8198f7701da018a023c00d0912011c03281eb0de9019624480471e4a01b476f800d1d0a042409e8f77034a36d4434853102661e3c8da808700ce40840e880651c51021e9fe8f7680db3b7c0df806c80cf1224080815900a201bc1238edf001a3a1409e90112a923b0a023d03b008e040444640479eee011cacf88bf00c73b7c00680991d0900360d0800c807b063c7924031a4e6409a006cf77001a065479281a91b6a00f481b921100c6039401b8edf036604fc0258d0f00ce14c429c902b08fa116c018842305724044384885528ba3fc2033c0e5094e3b7a01ec0e529d63b7a006c1551dbe3ddc09f800d032a06a47928db5036603945ff81f30a621e9486d8cb1236a409c4a59032801b3ddc023815520763b7c09f8d0f032a021c792902b012215ac86d8cb108ca12348139033207a00f40068faf01f6404412d806681233ddc76f81951e4a06cc087903b02aa021c8158553027e14c4051878f0f2606a48da879b101236d404888a3299e4dc40b184a90cbe15b413a859121825a048138bf10392252c6f4974081f70a5c9e540f99eee011e07280471b6900560768475002903ae98f81aa81bf5aa4065c48302250046008925b204d02c693996a8814b06946da408fa04e5aa4850403fa022094c01f8fae80db0d84714406388e2018c8134067821e012c0d980ed1b3d0186813944d009640f48138539028611b4a2a80611fe211b401b81c90bc217943008fcf2632535c06e8e2880c311b401b80e704b24c62023c0eb01be3fc4714806126ae4da40238cba80c303b42669032807f4044687824d04ae096c7e78ff1207a4e3c17b4001a06636d40ab80ff1002000481e826f048200fc8159027206e12bc9e281a11d09000640090331b6a03a402d800100ce3eba000c5fb1b6a40cc02d826b00c211ec000836d015e00bc9e540618ede40cc6da80e900b601842429027095e01b2030d02b0bf6343c02d848f00c23a1435e836f0baa231a030d037206636d407480370292032c6e28fcf070e4084004876f0ef636d403084bf051e5aec714406daaae00260c88f24800320043b780e91d0a119423f847b206e409cb548149095e000421c83ef016216f4004828f29aa43a41278fce80cf019c81b94ef1dbd019e232847f090a40ac8138419095e598202ec2b70b9a5eb2027c4ff2711001e132805c8007045c0038cf50906000c0368c75098a548a001cc3d00063074084804f19fe04dc03e878f0b6216cc61e8003183a042407c804b0ea2001c67a811709060b445eb808f17f61314ac6404f822e013c5fd800719ea1314194404f8b6216cc61e8003183a042407c804b009e2f5c04787510f1e538408b8c3d01f2000c60e8109009e2f5c02585b10b66023c3a9876d00da31d4032c69f2a49013e0038cf505a2045a001c00719ea045c24185b30b5a013c0aa819300062f5c26480fd031a376c2248051192200c4a8595eb051e4b2410a938101f5000e0038cf5009e055408b8483187a08e42d680650006330408180a5046a4cb4132819d1a0e32ac64887bd0f8611b43d9879519f2536cade834d0a620464097400380ca001c67a81170006341c236938719f1000e0c9804f02aa001c67a8117090616cc2d680030efa041c02880fb04d21ef464887b31b4d000e03280670326001c67a804f022e120c61e87c301f6040463a806d00061e8c45b4107809e045c0808c7500da03dc5fd800719ea2f0c56182df05ba340c6798cab21b6150c1c4825e8007045c0038cf50906064c02787c301f603dc5fd808f0f7203e461e804b178616cc2d8874f020e57ac17c800280cb064c02780f9000e))))) (q (q (q (ReplayFast.packedGroup 6 0x9d419c86e70b5e45f44558c2d167a2c8432980f8824b04942c6971e82b3163c187412f8c2217dca229124824b01c4096834d0402006419c83d526621b6c038858d0ce6197c13a86610e1a2d3427c805f14be049420686e316a22c9421485af217500660388a4316c208042c68b57025e2bac1f5816f2cba163c5349803163e2dcc1398018825f16345ab812f02af2cc40388a4307aa2d0424d91f110861f240ab8b6f0b5e19ecb828b7282af290c308954316e644941108a6882ab2d8458f8b572216210c170866f0ce248bc5b741498b5e19e441441418b1a2b7a09fc6852d4504de0388a32826b1c3483e92af0ecd04ce0b791ea825f16345ab834d007504b62c68a36823319fc08c403b80762da207dcb57169e2a7c56f8a3716a62c4cb7580fb0fd904a61968d6b009104960238dd680a72d8c6288b28805f46c459d4029805e00a417f805282431bac2dc411f8c9e1c744508759113e216427881df2e4e5d6c2d4825908f21564b81411984ea126c38693ff0c5a46344549094822f1c2c249914f0e4d044e15a832e822309cc13b8a2c803f1a2496e801e80ef1c8439186a70d52188403b83ba821f012c02441098152294a083cb33164630645a14105956236a2081c64106ae535c165410183ae2cf207ec6fb0be5006633b801881f71f248f085ad04ea0f5484892eb24120a9c34784ad2e0903e66f488ad22f903ce28586ad0445021624b808481df424425682a681db25f40c040e596b22c54bb28b4c81bf37c450040dd851600d206dc3a9025a2912067c1f51679026e04d8140808f011cb19907905060a1c1a38ed481971b9c84640b59402032c50480b513ee27ec503976b113e205406780db1405033e06789fb140203742aa89fd0aa6032c5048a072ed6225c8b080b50dba1844380874d13f21c54b4191f12aba115c4ff919b081503764fd80cb14122804503976b11421d6405a970113ed033e50389f9140202d44fb89fb01962824bb5889f10b22814338970b23423da42fd88150cb61c2c0f68493216258bc2148293261627a2065ca01019e282c06e80b513ee01c44f4865f13f61d2c8608a070b1a0fac00989ff13ea33dc13a8611140a16bc33880ca819f281c067858d13fd03765008a03016a27dc4fd858d140e478c4ff40dbae6627e2067c0b513ee27ec10f91e3140502d605a8a068197088c4fc40b593f6163c504976b112e45842c589ff0a2a47044fc40b18cea088a057c89d11564a2a052c2570a11028e1e780090a9e27c204fcb77175902760bd822a809b01347bd409988c65b0a048cb6916ae2d048d78b1e811f025c0a6980a810f21ec34d4085a3061fc4976408184ea0f640b090c512ee0eec42286a91142302203ed0c5112e45844bb406d8e6e22a43f48e6d108a0b8a035c5550dd242e42f3882d0c4e5cba033c32d0109018e1fa935b000101862fd97e080bb124c388827725761a0c43840518db2047a027c7112389012e06b8b48805b2f840164047881a033a01fc33b2c6500f61f680b480171b0c0054031858e2672016ccbb020900561548a1280231c3c1dc400f8dde0c82006c27707f61cd2004cedd1e46070480f400782ea1c12000c00101f2001c81b8edf001240ec29c902b001a0054714400d80020374052400980023b7c004800d1c5203740df803d1b69003600481b1034a00046878db501d2039c81981211fe1002600080db000e3b7c0068e851bfe5aa40d28db501d2032c8194001800e40dc76f800d1d0a042400480111c52003c8199211000215540c881a51e4a36d40df807d0f1e1e4c8da877b227613aca9f40019dbe00347428109027a048c00390371dbe00b429c902b0a62003c8198475001a3a1409e80390096343c3c3917500024044092824d04ae096c7d78fcf1fe240f410285ef1b72020402e907705da0732000cedf009600347428039027a001c81b800f206611d43c391750f021e340168539205614c4004903b242200040248259207a019ca70402d800e40dc004800f242200447148edf001a3a14084802d0f021e34031807c805b3b7c0069712801f40ec0088edf001a3a14084813d005a00c40078f76806300c46e7902a806340ec0168007206e3b7c29c846b001a3a140849384805b139c0039037001a3a14b54852709060b442628507248604048608369035d004681d8007206e0044232847506c240ca008c009000e00448158031206648440e980f3000e40dc76f800d1d0a55bc9b4802d011a36d40478047009e091c01f815700a1013e01c95ab2af5011e07997868063001c81b8edf0a720034acf80f71e4a00c40e9936906c236d4241848b2d520182018c007001a3a1476f8f770366037c6ff40118012001c0068e851dbe004400a8f772422567c07b847d0a0e3c9426281b32d5237fa00ac0f326fa074cc1d956f241636d499a8f25013e36846879033002a14ec0e684d12ab900560038edf001a3a1409e90272d5212bc0274011800e40dc76f800d1d0a042409e85310aaa49cc81381230f0e1dbc4008011206648449be81d32ade36d40469558802303dc23e931b0a0e105c25483ee8013001c81b8edf001a3a1400a902b00121e449d04009800e40dc00a902b08d6003474280311dbe04f401c87a700123ddc8e781f31e4a22fc0dd9021156e012400889cc8013001c81b80152056) (ReplayFast.packedGroup 6 0x8c13a8017161e2c4c58d8b190ca616bc33882231619005e13a8339001a1d2c86083d3069a01c42c780230032021405a82c3019e00342c783d3067209d404280b50a0a2abc16184970cbe1b6400b8b6b14ca2cb42d7867d0445005e1e9800d0e96004c6cb81dd03aa0e542fd8d3b002d0066006874b21820f4c2c6834d00e2163c011801116a22cd45a985af0ce21b6427c801303ba07541ca85fb0076005e32f827506721c44b8290850eca1f7443e881706b61a6c14c84b6802300343a5858f00e20d341748a39162a2cdc32f858d169a00445ac802321822d745ad83eb0b5e19c457082752c1900462c68b4d001a163c58a80711472109c108804117ee0fac0b08ae0801b16342c78053003203940068b1516b20844bb28b36801b003405a801101ca03843398053003202fc02f801101c2003405a80e50ce6014c3298019002e0d3407d88ad1152205442c91470216125c27c92052e1612dc35982931051042e1a68017001a02d4008801900a6038407280fb1152451cb9880cc81f70fac038916f2efa1abc35683f7079208bc07d9687098503ee33986530e1a125c27c909f029e0a8442c88291f560a44b8540e581c20064008800d016a01c41a68b1301f60394456977d2d0e1402072c019169e01c4c0c91e1264a2cd2070cb5300a600645b28b1b04225d9459e405f95b603845714053803201c42c68a37147e01c451d8a3300e228e48f18052803300440388019147e04b40388a39043e014e2c78a2e8033163c00c96df00320d3400893310ce601c42c68b1309f2008c5a8917d115a4afc01dc4931649008e33080228033003405a80110ada0d34330807100322c5459b85150262058c5ad8023825e55746c84019801a02d4008856d0b7a006459e8b1b0c6a44240b183ff024d006600680b500221b6c339821f017e19145878ad707d65a1c1a184c30c86022a008c071069a16345ab8b4100762dcc2c78154801b0034038812d00320f5400b800d2dbe16342c78b1316a613e4282902f0e5241b2006c05300320ce4038800d146228cc8f886d9004621146b38a26801b014c00c833907aa003407286d901ca09d40088b651652194c33980f28023039428a82750bf2017c00886ad021619fc0c5822282172964aa18b2a81cb09d459c8b3d1642194c07c805f1676550c52d400d84ea16b432c800d0b1e2c3c58d8b0d0ce6088a006c2cf166e00345904053869a00ec0ab801980325ab4575401981ca5ab400c810b00a62b9c10f836280330064085d6ad02810396b568ae080330064b568adb01c30844bb28362803315b40388a39145a163c085401780e2080400c812501ca005c02980e1145a16342c78a370217033451780efa3c628fa070c201024a005c02982112d5a163456f858f15b65d9456b4053ad5a2b8a00bc58f002d008e00886e70dd228f40238a34802f080400c812501ca01c400b8a3b145e28fc32b85ad00e213e40298a3d22fa44a4011405389f219cc0388053115a205442c970b28020964070827904ee1f3cb25812c81c301c4414812c80a75bc4bc98a35008e289a00bc33904020064092827507aa005c58b8b6500be298c0708b63008e2ca402996c5168d038632f917d115a052401cc58d169d005e1ea82750672006436b8211002e1b9c2608039282e1f143ec88cd06be051c07740398dce47648c0916e802f19642d683d504ea080400c812501ca1c3400b830f163216345898b0d1636485408c820f0cfe172c1fb887b0166449a00bc2110dae16b41ea827506721c3400b86730d02038439880390fba1ae4466835f021a051c07787c7100a4bac992825b0f12048a077c2110cb24824b68876a8073084432c91e10f9200e497540e1842219641ea82752dc64ffc3f691e10f9200e684892092da210b412c83230fae183200bc6590b5a0f5413a870d002e4ffc3f691e10f9203bc43540178cb216b41ea827506721c340d883fb01c242d443783bb0932125c24a8039021605943ce87e1002e108442d82570265005e19c83d504ea42d41dd81b1021605943ce87e10422005c605825b0267051c1cd40398422196436b835f20ce1f742568224802f06c401c810b02ca1e743cf87bf268a080c00b858d12b10386108865910ae1f143ec884b25d6424415392092da2233412c84af201616a2006c2110cb21b5c2d683d504ea0ce4386867f2f625c8c275960909260aec00688210fba172ca4f886f09ba23341af80e11496215c01c81470ef2240c97540e580e225844ae8a3916b208440728ae12f720e445ae96f1168903962c6858f01ca0332092c01900e20d34092821b0b1a05d40998b4d16b6163c0b18b1482670d34038821b02ea163400c813316a22dac2c7821f163104ce1a68071043605d4100858d024a198400c870d0db61c4c2d786e70cf206341f5816f026659742c780cd0116575cae7868b2be21b6419b81cd1bc645f40088271115a2c94a0c8b12831b2b6456f86e70a162b6a0accb4516862d2410f815882c7058c570821f15cd058e33c86e7227e0332092c1250ada166c092801900e20d340b18175147a1b9c0388c3a82eb1b6c3898611025e4494119854704122a346244163824a0ce400c8071069a0f540b182750b7a017c0ba8b2b167619fc079818b8ca6049a0bac275245e550c3378a6514b6296432980f282c7)) (q (ReplayFast.packedGroup 6 0x1624154905f053600d45ed9247040a1414a7e9621192a0f3c58885c7016a2aec5118695013d021e38b857f059101ee38b82b1093e06940788df11af65a245004071800e00543a68267010a02e438b86f10dfa507c9e1874902ba18cc320863f0d120d5c01493cb00e203c40898105014606940f04071859a4e9c03d4015800e1d34133808501721c5c2b686f10df61cfc2bd85790b261cec2cb839d041249f41b8956d051e00541588665248e49cc05082812d06579c0ff8347087a4f2c282813900e22802042c0070de2061c3a6407980f23b6c09e8e8080f3050c6c1407180e201e47908daf1db239fc7e68e25012e1d8203cc0791aa637346f680e9276101e607180791afa35b46af8d9b012e071203cc5e905ca3c444a88ec480e340746d68f1f1c46254476b4031800e0b1c018809d26b501ae003874c80cf001c5af4063800e2d5202fc3452c91014e20880b480875bf444f8859103e193c2789427216e1acc4ba4041800e1b2a01cc00700c500960038b4a8047124c0cf400d800e1d340334007801a008c00380868047014c3a58007026e008c00380710b1a28e451b858f145e28fc038821f23c628ea011c27f000f008c003800d15362d043a580528047001c59e8007004619cc329870d0b1a163c59a8b0f092e087c27c814f102a2164b25970b052602fa011cb37000f163c003858d16a6001c01196df00e216340128d6b001a2c4c56f8a9f09f21c4413a83f100722c943e8849300862d3c5ab90c1257e22b40fb4025800e008cb6f858d0072009458940398b1a19d459240258a0a1634311865300e2017c19683330926003456f8a9f04ea0fc4020802500721d2c860405f8b1a2c942c6805f04ea2b7a02fc4930b1a188c3298043004b163456f8b570e2200940ef86ad2b8d010e24986530b1a02a43a5800d0e2208f454f80390cc25b82020c65f09da333c6974023800e008cb56968700e216340068b1308662d345a98b5713fe297c54f84f9019e4aca011c6db0b1a0102003c58d000e1b6c0118041880a260c03c4023800e008c0218497001a2d845558b732d0e045427c91b914d1008e003851500d6003436d872f068616341f5808b153a056402040078086021406480070a2a4814421865f00e2003454a80a704ea2a8c0a480231549001e064800700bd03260428007008601c40648aeb22120fc41fb92ef274a2b9c10f90e88193021400380430cbe032406685870169033624b91831086205442c8331092e2dcc27c91e309622da4214923f0bf61a8c59840c9892e14542b7916110960fc403883a112e61cac6248aaf23c90216003806b00e216345a2808515c20e845ae80c914025aac1c8832d1882141410e8ffe80a701c4b7083f101b9001e03580710db61d2c44380cd001a014c1d096e1000e0376330872a80a701c402940cd8e96221c038832d021d029e28a92051082209c42188150daa478c21897652c7e0a5449284b88087029c58f804315ae09d458d86530ce603cc58640a7808600343a58a9715ae2c3490a83f123e2430458d8845162e19d4b77404380d62c4400683eb152e2c6c0ed82ab02be05bc58f80b5063e0874586804314ad022e045807502be0862013c555004d024627d86070d2d01ae2c6806b169a163c58a849716ba0244bae8b60812301ac04283f1166e163c58a86db0b1a2d343a590f121822d62035c58f0b1a00340358a9f153615542988a970f5246bc4218aa3102a00340388a29152e197c2c68a9f092e2a9c27c84b10852128a035c0a70b1e14c4048874b061e48a442288af00d62cf4b788b4080d748a48b0884b108a22bc2aa91af0b4a13e45b98b650dd201ac89f8d6f0c22112c33785f281230fc486080a70e1e163c36f80710b1a024459e80cd14662ce45878adb2452125c13a8843279219cc33b8b4114b6103c03c409187e24304053858f0a6216342aa80dd061e02448d7903f16c903761f890c1014e163c29880e101ba2d92070c6df0a6243c458d80dd800a4be2053c58f07e214c42c68b35162615542898b53207e2d5c00280dd21822d3c05385c281bb163481f874b16ad033e45688af10b21d64b8485a50bf659b205fd3c91671021e0388a28810b003455040798e960a7202fc00d1555014e19697190091010603883f10e5500ee1a480dd07a100660b09089112e5bf435386a925ee15c200bcc57249a245a008c5af0cf6088a006c011002e003401c858f00e2163451b8b13166a36c4592400d8032005c006874b0b1e01c401d8a3b16722c5c13a86350cbe02d41618b2914c647c442188471aae46345b182c527fd00ee00c83390e22004436d800d0e96163c03885ad242a010413a83d50cb2084403c90ed07ee50844374019802e00442c780710076006451d8041945e03bc519403b801a16343a5803b009201c456f831f1ad500ee038858d15be0c7c1964019801a1d2c2c7801900762b5a00cc017001a1d2c00c803b87d64c2200ccae3059e2b6a00bc011001a1d2c2c78071069a008c860858d07d6005c5738adf145a2b5c572865309f2004c3878497021219c40ea8273062e17ecaaa8086802f0d34038858f0046004400b8a33147a01c451f86710b5e00343a590c10026163c51784330b1a28dc0cd83eb084e28c42828913044628945088a35022205842cc841c802f16341a680710b1e) (q (ReplayFast.packedGroup 6 0x7600b80ab000a1d1431992b1232a53a42318461276a00cc09787092bce037c2fe801c80f702fc03d8b36817f03244d380170bf602fc22780c1000a17f467b8701170a1b348bf85748183005c05f85fb00621d1c074844f232a154c160812120822ecc2cb8a0107f20302064c017166e01ec2fd80bf019203a42a981210b162eca074ccf70e022ee435f8c97252d032600b8b3700f602fc2fd86d10a26001432785fd19ee509c2c58bb0817f17ec5ce80050bfa33dc5cd407b8e8e1c5459386d10e1622540a2885f0eae4a5c31796fd066e2ecc5dc8579221d00c600b92b1232a177c0028031010e2a2c539864f00f6225442f875727d62cda03dc5fb0bfa33dc5444031802e177c00292b1232a01ec05f80ad0bf617f467b803111d629f205fc0bf11d629fa056c4f1078e2dfc44a407ba56202b452980170bbe00148ca8a7700f64be4528407b8dd616bc03d864f189a144c53740ad802e177c00287450cde1904958919502925b6c05684f100f629c453b864f0276032443e86992cfe3e92064c0e900f502b60a480170bbe00143a2866f0c824ac48ca80ad0c9e03245388a7702761a5c43e80e98eae03a43f583d321ea294209dc5fb0bfa33dc53a40c991d603242fd87010d9a189459a40c98c9e379c43f887d223a049c09d40ad80f6032405680a0829305ec983401782921d1c2cc92b1002e4cd40fe41498e8e166405a41478032293c9168a588287018c042808d04fa02ea0a0d3c3240104fe58d80cf121a2c7a09ec029004a40fc03340f781ee023209ccb49089e2cb209bc3d9147d04ce113829e826301ac83640db8322507a02fc0db07424bbc97c91ef091a017c2b581db02ee0a32097c61508764bf2096c1c32ed5002e28e80550015049e8a387572ea64702092c17b006d042e0858a9e8247194421541198d4a1872087c9ad246d03f61da88a907ae1ac48c490968097001c0708129065a0124025810f2e3103a68a387570bfd01d61fc8ae6803f007c756403ba626150420283431f661c5407492cf073a1bc428e851b00ea066c01d40e99f66046438a8343073a002439d84050246574c8b4863b0c8e0a2463480fd24e6108c98d80e882473ecc08c80090b390466185930681ff03fc9db41178e0e00243804115850a574c8d8411386860f2a088d04f019d043e369942a81c3038415f410d80ce02b62aa862a802b237c0f180b480130e840048015015a100c0a540ad8de2060c0044007800e02b205cc0070171042e003815a8213001c3094105800e072a07dc00706d503de00391be81e7001c9ad40ef800e1172074c00709dd039e0038e5e81cb001c80c40e3800e2b1a070c0072435037e0038bba81bb001c4bd40d3800e2902067c00716390336003897e8193001c54340bf800e2a4a05dc00714cd02de0038afa8157001c5df40a9800e2ed2053c0071605028e0038b068143001c540409f800e2db204ec007177902660038b0a812f001c5d7408d800e2ba2045c007173d021e0038a8e810b001c597407b800e29ea03cc00716e901c60038b7080df001c5cc4057800e0fd2026c007155100de0038590806b001c5264031800e2a42014c007167d006e0038afe80130054004800702e25db43a640098012005400d806b027e00a40038b370b160f4cb51866f14c22d7458a8b5b16be2c9c57082770ca216bc08b4029801200542bc858b00d614140d386fd00521044026402982e20fdc0f1401b800e5e3c3a640158de2005400d823b0305006e38b8009002a006c1df85790739006e00a8009003610142f8401b848a005600a8009016a069c0cd858b0a0a2abc05b40158de21c5c16485790de21c5c1648581000e0e1c1d180090de20e0c18186fb0e2e0b2428f80b507ea1bf40bf80310106116c74b80bb0a420a6c1d2828f0b164a4c6b081a70afe2f2400d869300523fd407b84f71b3a096400a808d006a082c157873d015500c63788717059201bc23281a70af21bf45e486fb051e066c0d6801b0d263f1c27b82590052015c01b8015011a034a014cd8f1ae206cc6c0401581ce471a004c0070de21c5c0bf806b0012021405c858b002a15f42bc873f0b2e14141ce86fd0df60e941c28029034a464c47882c7061204e41788ddf1fd100a603c8da3035e362c9b48a0105e23b647b98fa9206239fc8168d6904aa11e499f855513990056003858b00d6021405c86f10dfa585c00a81530a0a05c40c88d7b249a037a00ac06b07460e9400486f10df600542ee858b0dfa146428f8029034a00c4b5181f90a0a1a1404c40318bba464c01840298b0201ac378871702fe06bc07881e1003602d200ac6fb0de2002403580150e2e05fcb0b802902e210440384029800e1bec378800900d6005438b817f010a02e405a8df129a649340d740158b1606440b595fb198a1764041863721910026003874d001202142be9617000e15f405c817102f2064406c8df1016900260038267010a1c5c37886fd0df61d3400a802924fa51141ce83032c4201ec0048007151a00ac05c8c95079e103c00380b9065a03640258abb0169002600380b9001202d203dca8d00565e3c20880d480e3079407881ae8053001c00a874d010a1bc437e86fb00e21cf4b51800701721d3439e807b04ce1c5c0438c03295e18e401493cb035d021e0038bed02d602e438b80870052) (ReplayFast.packedGroup 6 0x56cc319802c80730f9ca4a400d81c2221c03c8673001a00e498f815f022a05ec04f80630dce1ccc454914725ca00a2006c0e1007e02d4ae6800c807f0384029803f013d014e9fa80e1110e01e41fb805310f217ec8f7405381c2221c03c83f70802023401480c700c60c1c2f080e6807f090c095400d81a6023413a865301c2221c03c80b5010a003403180f9007e027a006c00d060e18f2006c053016a0224206800c811302d4029808901160fdc206812d03ad022e20697d88113014c05a806b0092103419640838c9e077c43e8757024e135203fc64f1f4a075c60c911480ab1b44bb5927b266d00d613680350b3a128424e8055001607fc1ce90fc80f71a2416b40758c9e13c444c4071810a5dac590406d89e2138a02fc063010a5da4014405b87c6017a025c3fd00d900d61418034808b02e40854035805608fa000c0011679007e1a196bd02f603aa008c0af0e1604d444588970231000600880b5003e2d4c01a80710da200045b9942b1691000628a8035000201c43688b730196229c5b588a9008e5e4c5324035803e00040388b53165a47c442288a100662a9c1eb87a0806710449fa40218c824f0c010801521c206941a54021a786069c0d6810303c9007e00f8b7300022d7403886d10b162cb40768b1a803f007c00080712f1e29940b8858b0cc6507c58d8aa707ee5ac200fc07116ba1b445a48555165a49c42c58b1a8003004403886d100020f4c05a8ae700422dcc0198b5304ba16545968b492de6007a019c07100422dcc5738011016a1b44a15817d169100860388ae7002202d45e88b2d16a6306432e967f147d000600880b500420004019801100e21b44bc78bd114a61c8444f881f102a2f4457c86830b2e15b40388b5d0e16059c2c5879f15ae1414578876f0cb6480c24984b71a6a44dc8a040018066057c008806b000200d4573931f016a0f9c01840358066057c57380710da21c8444b907d00d6000498f8011016a012c2ca915d282a127c5578130806701c43688021006a00cc022806b0e42000444b907d15ce06147a0857b2266012e025805b0d0244c45a4405b9506488c53c404b87ce001a022c03300422f442cb81710b1614145788f36806b004405a802100e21b44390889720fa2b9cbc7824916e62d249118b2c8067004405a402180422d4a018c17d0076557c035804a804314541798070802301c40088ae700424bcc5a9402180222b9c0108b4900e200c45b9930501fa0c1c553403180422d240088ae700e2164c2c58b1b0cb60c1cb0b8aa72d7e2992008cb2d006229940388b5d0da200cc58d9237113e225c450881f20fa1d6494e801116e500ce038858b16a6306432e8a3f053e00c41f083dc806301c40188b53254a2c6c5968c2325962d940998a3e80632cb45ae80710da21a0c062858b163647e491b4021804201c45b9803116a64a9458d803b15ce058400e80812d8e2a9c51f865502a22d92018c0310b162d742aa80710da21c844508759155e1692018cb5d004201c45b985550da2162c58d9237254222745b288272f0210a401d8ae70172456c09b402196ba155428980710da21cbc94686e9285602bc5a9882f0a7e06ec96b865b003f162c09f401d82c201141eb83390c42187c1dd87f12bbd00460e39166801f1d243448015003e003c3a486890e8e00840088d7b036214c419686fd1fd240340528ed880231d24344800f004200749e184f1155e01c45b58a65167a28fc32e82730022162c5a94021801e1d24344832d18823fb200ec00f0e921a2400a815f2786007c00e808b14e629241e6865d15ea0acc2dd8ab4803f493400f80b4803b1d1c3a48689001e35ec1968b2d0df23442007c749003a003c00f8020801f1d2400e800f004359e405a400f8e920054010800f01de0a7c09240218d124f0c2dd400fac721d1c0108715278600543a4800f03621bf400e868901723cfc50c81991d5a4ea40858031087e0d446e84031964a2cb456c8147010900863a480150d12066475693a70281007e7ba8e27037a407a00ec0f1003e03d47564017803a005c591801d002e2d2400e80172562297400e80170e8e4ac45a284f10062165c05a8021018a0bf2018c0250c9e041a010c07f256202d491993fb1a9e026a00ec017256200c400e803500b601d40198021089e02b483085fb0bfa155467b8b3880434ac400b80310066016c97c8075006a1bac2d7807b010a2a643278021189901ee9678ad880eb01d401a801702724ac400b80310066410400e855500b600c400b874525624654019807b009203fc9d48f890b46417203dc0c1020100ce8ca94e908c611840198089274e365425a407580b600d4018801725621d1c8ca904b00ea01ec227906129d2118471f808305be4edc024407b972e165c2be8a15260e0fe457c4075806a0484596405b80b64e7400b80050aa600d4596812116a5016e02d80b50e8e005c00281c680b702d40188035002e00148ca82c100ea04e48204035803a465404f8b6b165623ac59d401da32a2d6c01880170e8a19bc31992b1232a01ec055808b000a113c00e9041017e17ec44a885f10ca44748a3882110fe241401a80c100921a6430d861f0c9a13d427280df018a1b742eb80b50e0a016c9ce8f8901523bc4a759430818318cc16d82df1fa638d465d8102817f419467b85fd01bd)))) (q (q (ReplayFast.packedGroup 6 0x498c89780d1113e17ec40a8859130a259c25b916d052610a40c08b59261628e2006cb21001a00140049263112e41f444f88590ce6193c183821d15321a5c2fd801d14b2229495980a515b100769898ad9099e0dd417780b4801b00144868b22800b001403c800d00a6162c031800d004a001403c80672de222bc37485a70051003600e800500d6003200ec00500f200cc05a801d00c600d41fb919901ee011c042809f0dce142c0144035806602d400e8063000a01e4736884502090076002858b0b2a0072019c00500f200cc0318067006a00240718651009600e4014404b87ee422c0844039800a01e4147867301ba0334bbe90b3213a2124456855308f215740f785fb10b2045c34e86bf0dbe046cb5e804d017208a404640358066162c03140338066001403c804b00720232019c00500f202ec1ff80291bba00cc025815f03b60232019c00500f212ec0258009053e0232002c00500ce154c014805d00c618ac042400580ca00d40268005001700cc05a400580ba019c01a804d0052018c01d808d02c24b944218859000a034c32996650bf65c9c042400580ba00ec39780050e2a02f433583ed02a205cc07281430d125a1415e800b05d6272201ac06500ce015c01d808d067200a436c805d00c6021433a849b23e213c4421881f09ba112c01a85990a9d00d602e806300ce021433a84f1093600a48f88843103e13742258847231a2164397803b000a02f428a808d016a017c0b080bb04f600d41b38891077a0f4c3108bdb06261a6c2fd85e32d06027a01ac6890e2a0fdc01a92b080cb0214012802900ba0434031405780520d3402e806300760234069805701e6194c13a80030162021202ec72f0076162c0024053827a0022003c64f0ada001c0298106803b141410e8130800f0ab4327805900e22c84598889f0da204b428a80cb10b20fdc59580b3000e29641fd801c80b3193c8a68c191681014e029855111d62d02029cb2125122cc201fc991113e2164327889722c25c9c013869709f613f42738699216a227441384a9000e15b456c8a59164201fc4bb831706321b4428a80bd0cd602d401f842927c2135cb468049892221cc591403f928a5e04295852f164615740328599219e35c2013c67714b100864c8889722c2227c42c881f0c9e19d403a849b03be47c404484e30c9205342b982591292253423c96e6800f00ec035856d004e0cb400381f500921514944815f01ae076c0188020804f00ec0134021816a00ec01080278d76057c2a280c71681008603581f52eaa01ac00381f5256602bc41f401d94a6010c56c401b8c9e024494b889f23c2172445087590d3a07c42d48319063622c200bc16100fa01da008c1b72545001603c8067011a006c0548017002200240028505003a0b4c0128085092600fc428932f0051007605a8651010a007405d4005815202d400280090ca2103c05d8505010a01740298d3080370024008806700c600940138028802f019c004801101c6141400d859700c6002400880e30a0a006c04280250b2e008432889132452210c00b80aa803710443a496170cde02149e1800500b201bc0538ae50036244c051406f800a009461c85551a6a410c05087110926194413b82d50eca20840d140598926194404c8097010e027438882770b5e113c1ef962b210a208443d885f09c245b416e911a8037165c05b801b0aaa30e2029c0250aaa00a201fc81f0012194405d8085007e1a2404540218926125c03740118042103c28280530b26146425280a9002202d406c80850a9a02ea029c0210012194400880b5081e050a010c011016a002432880e30a0a02340428067003a124c05d86892c3e018c8c1805310861fbc04f401d87f2344c02e401188225a2c31f97bb006d0026067801d016a00440408939127a2c5454b86d300022c3400495f5023e2c42004c011003a02d40008b0d0c9e2c54040803b02222a5c369871f113e21640ef8897216a2b5c19c8a572e365ebc02196cb07ee2c4c0af85972eb218dc02c96a3001200841c54081803a02d400880811622198c01b408180020314587401180222c7a00ec0bf15ae00040608a2f161e007458a976b01022284589875901520c1c06440c18182007654b800100222c7c05f8ad7161e00745898b1501524f3c0fd88a114ae1d64b5c80c9a1522c42062cb0d11d62c52060c6df000202fc06086c9161e0fb456b907f023a03145898161018f193cb6340c5961e004458f83651622015458a40c18022098c58f40bf802200ec58f40118002033c00880c107ee02fc05a84c315722a5c3699495022a0f4c58c86e713b102fe00880c107ee033c3399199258e02fc58786d12f66225c83e817d22622c42060cb0f025a033a008c0c107ee4fd40888b0f15ae03041fe80b507f6033c54b8a5706720044588804705de0312008c6d10dd2144c00840c5819e2c4c2b48b0c8183033c587812d000102fe54b8fdd019d02be52780bb07b6289a056c7150d1209b200bc73b0e82005a055c08b013d02a62c58aae814b05f405a409b84c64fd4318958525f100d601a9616811713c433a881f10b2137494297268113193c09384f11099014e33885af02c2194424b84f9233a210c40a885910525c14b25970b0d2e09dc13c86050f9d01161eb8044807f009404f8085111e033a016d5f52d16) (q (ReplayFast.packedGroup 5 0x209c004803f14b2009c590827700d21454028815f003e2c8c2cc95b30c6e2cac06a81e90bfa00ac0168b292d4e454c88f401f8c9e1c8c4508759113a209c44f87cd2f024a6485484730ace1a5495e824f05cd0076369889722c2227438595f51646145c439962309222cac0569543099e28c40308b28803700141fb84132f5e296200ccb27000a002c00c4003800a002c0018b270033193c61040038032000c00580051322227c42c801d146209d459088a10eb21f2400b80b500220d3432795f51646441c15280552ee2462a00cc003001600144c8889f10b2007451887c914b20a8c106833b074205a2001c011000a002c004864f017a19ac0a883ed0006006400b8991016a227c44b885922c2007400f8a59004e013c248803f001600144c8889f10b200745948945002e004400485fb0bfa2cacb41944f09ae139c00d401f815a57d4024401d800a13c40108de680333084593400b800a0eac02280090c9e002c020815116721b3c00c889f0e3900661d58005008a002c004804102a22ce41e98b21093619d42b6870b279209c48b1831301062cda005c0050c9e14549f5889722c2470444b916100161244841400b800a0f6451883ab008a002400880ad14b200640054011800a001c59380590009003e002800716c1003600893fe801300dc006801f003a0034598801d1642007400480b9000a2c9c32793eb01520c1c0124009803a2b64282801d0012001439380a900460fdc59380250a32164ca0f80db001e160c9934023803a0024002872701522c9c012802302be0dcc1838a98804b22843ac90a91645008e0028727112e42d444f8859102a193c1a08189153212441b98c292b7e4ffc25b8629085e1a5c12c980c803b0034004801d003f00ec035801e803b1c5c011800501a2193c9f5889f10b245b412c881512ce10a42768493096e17ec897802516c22d6457086dd2616007408b80fb0026000a012c00501a2193c9f5889f10b245b412c881512ce10a42768493096e048c40f85fb225e19d44758025130a00741498ae3261628b2012c2590cea16bc3058867100e0724a0d4023892619d4002864f0e162cdc5a0803b15b6008c0878de70d4a1b3c64c887b10de013c59c827514b601ec519402395b6001432785fb004a227c42c802322d9009691b89e30e46326459c92c90081008e12c84ed09260014327881512ce12dc239801d0b5a16bc2d884372cc6200a00ec4930cea193c3859705130a025417a400d80120014327870b0e5e19cc035800d092613b42828d3b003a2cdc0b682d9102a21644c28023096e45b4351809305265c5a00ec4ed09260014339864f0da2) (ReplayFast.packedGroup 4 0x20c6f3975b00da09642ad855d01864942008c003000a57d45a688eb1685003600283d92dfa225c85a8003164a02d4b0b8b4d013601d40068a9e801f0014001800b001e44545a680831649003e001800b14be001459a86d112aa256438a80070012193c05e800f016a2d34592976b023e020c44f889716860c4c42c90b50b32379c2fd80110026011454f96cd2b7e057c1fb968d002a069c75640138cd602f436f83ed007a5c840b980730e0d00462cc8009017a004c7569690801f001c001800b14be001459a86d10c9e5afc54f8b4d001e154cbad8b24801f000c59a8b4d001e13c4592400f800a5dac44f88590006297c33b864f2cd21a5a005c58b0011001e00497a10007001c0018ae1001e0294008800500120a7c00586730c9e005c41f97570a8a0f4c1fb815f0225005e0d88c99153628cc1ed943d2502296c373802e80230014005800f03b6057c2a2400f800a002c0038b4525122cda005c03b001d001e002800b0076001a005c00b00062b62005c0050006193c0038c1900762b6a001c0050c9e002c00c80170e46227c44b881f22c2000c33a849b09e2470403a808909c61a9c2b98043011d000e00580050c9e1c8c00b80b5000600440048a99067200740088019000a002c00b80b500062a6400d86d3128a25043278723113a))) (q (ReplayFast.packedGroup 2 0x1e004858b0016000c0028007001a22a43ab84d4801b000cbbe8b56800f002c0018b57000e001432783f707fa16d405a800d22fa5bc45a8804716850036454875727e64fd454f400b8016001c0078003166a2c9400880b5000a0b4c368895512b200240068a37015a12445a686d12dfa227c42c881f0cea) (q (ReplayFast.packedGroup 1 0x2c003803b000600145ab8a37153e04a484c889720fa46c4263400d8006001c01d80090b160f8c005949500d604a2005c0070076002414f806b00b5) (ReplayFast.packedGroup 0 0x80090b16001c00580032b9a00c2001c007007601ac004858b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35147 : (runProg 6 (evenMask 217) (s35147,get4 s35147 0) p35147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h75 h78 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z7676,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1590 91),Z6074,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2670,Z6938,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z5275 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z6330,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),Z7132,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4228 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1169,(R Z5552 u112 112),Z1169,Z1169⟩,⟨Z2053,Z6550,Z2053,Z2053⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7295,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z639,(R (R Z4464 u32 32) u96 96),Z639,Z639⟩,⟨Z1340,Z5681,Z1340,Z1340⟩,⟨(R u110 Z2328 110),(R Z6776 u47 47),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3412,Z7462,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7740 u64 64),(R u65 Z24 65)⟩,⟨Z899,(R Z5040 u112 112),Z899,Z899⟩,⟨(R u65 Z1698 65),Z6138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z6991 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1095,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1095,Z1095⟩,⟨(R u117 Z1907 117),(R Z6390 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2885 u64 64),(R Z7182 u75 75),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4292,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7356,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4548 u103 103),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5752 u103 103),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6823,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3467,Z7510,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R Z7781 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z5125 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1760 u106 106),(R Z6202 u75 75),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z4084 u106 106),Z281,Z281⟩,⟨Z1120,(R Z5376 u106 106),Z1120,Z1120⟩,⟨(R u110 Z1955 110),Z6453,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2939 121),(R (R Z7212 u47 47) u75 75),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),(R Z6672 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3257,(R (R Z7396 u47 47) u64 64),Z3257,Z3257⟩⟩,⟨⟨Z717,Z4642,Z717,Z717⟩,⟨Z1475,(R Z5871 u120 120),Z1475,Z1475⟩,⟨Z2576,(R Z6873 u64 64),Z2576,Z2576⟩,⟨Z3503,Z7572,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3787,(R Z7826 u64 64),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u103 103),Z6266,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2784 117),Z7072,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4140 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1141,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1141,Z1141⟩,⟨Z2000,Z6502,Z2000,Z2000⟩,⟨(R u121 Z2977 121),(R Z7259 u75 75),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z615,(R (R (R Z4443 u32 32) u96 96) u112 112),Z615,Z615⟩,⟨Z1315,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1315,Z1315⟩,⟨(R Z2266 u60 60),Z6740,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3353,(R Z7431 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z753 u75 75),(R Z4716 u120 120),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨Z1531,Z6006,Z1531,Z1531⟩,⟨Z2613,(R Z6911 u75 75),Z2613,Z2613⟩,⟨Z3583,(R Z7642 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z7687 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R (R Z4989 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z6094,Z1594,Z1594⟩,⟨Z2679,Z6953,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5292 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6348 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),Z7146,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4263 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1176,(R (R Z5568 u112 112) u120 120),Z1176,Z1176⟩,⟨(R (R Z2079 u103 103) u120 120),Z6562,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7301,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z645,(R (R Z4468 u32 32) u96 96),Z645,Z645⟩,⟨(R u91 Z1378 91),(R (R Z5689 u112 112) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2347,Z6781,Z2347,Z2347⟩,⟨Z3418,(R Z7473 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7751 u47 47),(R u65 Z28 65)⟩,⟨Z911,(R (R Z5075 u32 32) u96 96),Z911,Z911⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R Z7000 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1103,(R (R Z5350 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z7189 u75 75),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4370 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1211,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1211,Z1211⟩,⟨Z2152,Z6630,Z2152,Z2152⟩,⟨(R u110 Z3200 110),(R Z7367 u47 47),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4566 u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u124 Z1436 124),(R Z5774 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6833,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3472,Z7525,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R Z7788 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5141 u103 103) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R (R Z6222 u47 47) u75 75),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2752 117),(R Z7042 u75 75),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z303,(R Z4095 u112 112),Z303,Z303⟩,⟨Z1124,Z5395,Z1124,Z1124⟩,⟨Z1963,Z6466,Z1963,Z1963⟩,⟨(R u121 Z2944 121),(R (R Z7224 u47 47) u75 75),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R Z6702 u47 47),Z2226,Z2226⟩,⟨(R Z3263 u123 123),Z7401,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4658 u112 112) u120 120),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1495,(R Z5962 u75 75),Z1495,Z1495⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,⟨Z3531,(R Z7587 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,Z7835,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6286,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R Z7081 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1153,(R (R Z5519 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2031,Z6514,Z2031,Z2031⟩,⟨(R u57 Z3011 57),(R (R Z7269 u47 47) u75 75),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4447 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1322,(R (R Z5642 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u124 Z2278 124),(R Z6749 u75 75),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R Z757 u75 75),(R (R Z4908 u32 32) u96 96),(R Z757 u75 75),(R Z757 u75 75)⟩,⟨Z1535,(R Z6026 u64 64),Z1535,Z1535⟩,⟨Z2639,Z6918,Z2639,Z2639⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R Z7696 u64 64),(R u1 Z15 1)⟩,⟨Z882,(R Z4998 u120 120),Z882,Z882⟩,⟨(R u91 Z1598 91),Z6106,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u124 Z2694 124),Z6965,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1078,Z5301,Z1078,Z1078⟩,⟨Z1871,Z6361,Z1871,Z1871⟩,⟨Z2871,Z7161,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z418 65),(R Z4272 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1181,(R (R Z5589 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7322,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4499 u120 120),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R Z5710 u103 103) u106 106) u112 112),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z6792 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3425,(R Z7486 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7757,(R u65 Z32 65)⟩,⟨Z916,(R (R (R Z5116 u32 32) u96 96) u103 103),Z916,Z916⟩,⟨Z1729,(R Z6170 u75 75),Z1729,Z1729⟩,⟨(R u53 Z2736 53),(R Z7015 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1108,(R Z5359 u120 120),Z1108,Z1108⟩,⟨(R Z1945 u46 46),Z6418,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7193 u75 75),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4382 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5607 u32 32) u96 96) u103 103),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2189,Z6653,Z2189,Z2189⟩,⟨Z3229,Z7377,Z3229,Z3229⟩⟩,⟨⟨Z705,Z4600,Z705,Z705⟩,⟨Z1455,(R Z5817 u112 112),Z1455,Z1455⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6845 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3761,Z7801,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z5197 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R (R Z6232 u64 64) u75 75),Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R (R Z7050 u47 47) u75 75),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z328,(R Z4108 u120 120),Z328,Z328⟩,⟨Z1128,(R Z5401 u112 112),Z1128,Z1128⟩,⟨(R u110 Z1967 110),Z6474,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2952 57),(R (R Z7237 u64 64) u75 75),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4434 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1300,(R (R Z5627 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R Z2241 u75 75) u123 123),Z6719,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3319,(R Z7410 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z739,(R Z4668 u112 112),Z739,Z739⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨Z2601,(R Z6898 u47 47),Z2601,Z2601⟩,⟨Z3547,(R Z7604 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R (R Z7847 u47 47) u64 64),(R u68 Z161 68)⟩,⟨Z1023,(R Z5260 u103 103),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6302,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),Z7093,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4182,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,(R Z5528 u120 120),Z1158,Z1158⟩,⟨Z2038,(R Z6532 u64 64),Z2038,Z2038⟩,⟨(R u124 Z3091 124),(R (R Z7277 u64 64) u75 75),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4452 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1330,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1330,Z1330⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6761 u47 47) u75 75),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4928,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1545 78),Z6038,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩,⟨Z3596,(R Z7651 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7721,(R u65 Z20 65)⟩,⟨Z889,Z5023,Z889,Z889⟩,⟨(R u1 Z1663 1),Z6122,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2715 u120 120),(R Z6979 u47 47),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1088,Z1088⟩,⟨(R u53 Z1881 53),Z6374,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2881 u64 64),(R Z7176 u75 75),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4282,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,(R (R Z5593 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2121 121),(R Z6590 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4526 u103 103) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5730 u103 103),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2446,(R Z6805 u64 64),Z2446,Z2446⟩,⟨Z3441,Z7501,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R Z7766 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z941 u27 27),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1738,(R Z6186 u75 75),Z1738,Z1738⟩,⟨(R u117 Z2740 117),Z7025,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,(R (R Z4072 u32 32) u96 96),Z264,Z264⟩,⟨Z1116,(R (R Z5369 u103 103) u120 120),Z1116,Z1116⟩,⟨(R Z1949 u46 46),(R Z6438 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2929 57),(R (R Z7199 u47 47) u75 75),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4421 u32 32) u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u57 Z1242 57),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R (R Z3235 u47 47) u64 64),Z7386,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z710,(R Z4622 u112 112),Z710,Z710⟩,⟨Z1471,(R (R Z5839 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6857,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3778,(R Z7807 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z6246,Z1805,Z1805⟩,⟨(R u53 Z2760 53),(R Z7067 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u103 103),Z4124,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1132,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1132,Z1132⟩,⟨Z1984,(R Z6491 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2956 57),(R Z7251 u75 75),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4439 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1309,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1309,Z1309⟩,⟨Z2249,(R Z6730 u64 64),Z2249,Z2249⟩,⟨Z3337,Z7423,Z3337,Z3337⟩⟩,⟨⟨Z746,(R Z4695 u120 120),Z746,Z746⟩,⟨Z1509,Z5990,Z1509,Z1509⟩,⟨Z2608,(R Z6904 u75 75),Z2608,Z2608⟩,⟨Z3563,(R Z7622 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R Z5264 u103 103) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z7122,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4204 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,(R (R Z5538 u103 103) u120 120),Z1163,Z1163⟩,⟨Z2044,Z6541,Z2044,Z2044⟩,⟨(R u124 Z3095 124),(R (R Z7286 u64 64) u75 75),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1336,(R (R Z5656 u103 103) u112 112),Z1336,Z1336⟩,⟨(R u110 Z2322 110),Z6766,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4980 u32 32) u96 96) u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1567,Z6054,Z1567,Z1567⟩,⟨(R Z2665 u123 123),(R Z6931 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3620,(R Z7666 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7677 u64 64),(R u1 Z8 1)⟩,⟨Z833,(R (R Z4985 u32 32) u96 96),Z833,Z833⟩,⟨(R u91 Z1591 91),Z6077,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2672,Z6940,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z5281 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z6338 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),Z7135,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1172,Z5557,Z1172,Z1172⟩,⟨Z2056,(R Z6557 u47 47),Z2056,Z2056⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7297,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z640,(R (R Z4465 u32 32) u96 96),Z640,Z640⟩,⟨(R u91 Z1368 91),(R Z5683 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u110 Z2330 110),(R Z6778 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3413,Z7466,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R Z7745 u47 47),(R u65 Z25 65)⟩,⟨Z901,Z5042,Z901,Z901⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),Z6992,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1098,(R (R Z5346 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),(R (R Z7185 u47 47) u75 75),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4296,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1207 u32 32),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2131 u106 106),(R Z6618 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7359 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4556 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5755 u106 106),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2472,(R Z6826 u47 47),Z2472,Z2472⟩,⟨Z3469,(R Z7511 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R Z7784 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),(R (R Z5126 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1761,(R Z6206 u75 75),Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R Z7036 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,⟨Z1121,(R (R Z5378 u106 106) u120 120),Z1121,Z1121⟩,⟨(R u110 Z1959 110),Z6454,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2940 121),(R Z7216 u75 75),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5617 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2216,(R Z6678 u47 47),Z2216,Z2216⟩,⟨(R Z3258 u123 123),(R Z7397 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z719,Z4644,Z719,Z719⟩,⟨Z1476,Z5914,Z1476,Z1476⟩,⟨Z2581,(R Z6875 u47 47),Z2581,Z2581⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R (R Z7831 u47 47) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1817 u103 103),Z6270,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2785 117),Z7076,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4143,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1143,(R (R Z5515 u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z2001 u47 47),Z6506,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z7262 u47 47) u75 75),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1316,(R (R Z5638 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z6742,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3355,Z7432,Z3355,Z3355⟩⟩,⟨⟨(R Z754 u75 75),(R Z4719 u120 120),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u78 Z1532 78),Z6010,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2621,(R (R Z6914 u47 47) u75 75),Z2621,Z2621⟩,⟨Z3585,Z7643,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7691,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4990 u32 32) u96 96),Z859,Z859⟩,⟨Z1595,(R Z6098 u64 64),Z1595,Z1595⟩,⟨(R Z2690 u60 60),Z6957,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z5293 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7155 u47 47),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4264 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R Z5570 u112 112),Z1177,Z1177⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6565 u64 64),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7304 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z651,Z4480,Z651,Z651⟩,⟨(R (R u91 Z1389 91) u123 123),Z5696,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6782,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3420,(R Z7476 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7753 u64 64),(R u65 Z29 65)⟩,⟨Z913,Z5076,Z913,Z913⟩,⟨Z1723,(R Z6158 u47 47),Z1723,Z1723⟩,⟨(R u53 Z2731 53),Z7003,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1104,(R (R Z5351 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1928,Z6409,Z1928,Z1928⟩,⟨(R u57 Z2919 57),(R Z7190 u75 75),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4372 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1229 u96 96),(R (R (R Z5603 u32 32) u96 96) u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2157 u46 46),Z6634,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u110 Z3204 110),Z7368,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4584 u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1447,(R Z5788 u106 106),Z1447,Z1447⟩,⟨(R (R Z2479 u47 47) u64 64),Z6837,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3473,(R Z7528 u47 47),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3758,(R Z7790 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z5148 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R (R Z6224 u47 47) u75 75),Z1765,Z1765⟩,⟨Z2753,(R Z7043 u75 75),Z2753,Z2753⟩⟩,⟨⟨Z304,(R Z4096 u112 112),Z304,Z304⟩,⟨Z1125,(R Z5397 u112 112),Z1125,Z1125⟩,⟨(R u110 Z1964 110),Z6469,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7228 u75 75),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z6710 u64 64),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨(R u124 Z3291 124),Z7403,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z733,(R (R Z4660 u112 112) u120 120),Z733,Z733⟩,⟨Z1496,Z5966,Z1496,Z1496⟩,⟨Z2598,Z6886,Z2598,Z2598⟩,⟨Z3534,Z7588,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R Z7836 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z5247 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z6290 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2789 117),Z7085,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4171,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,(R (R Z5520 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2032,(R Z6522 u47 47),Z2032,Z2032⟩,⟨(R u57 Z3013 57),(R (R Z7271 u64 64) u75 75),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4448 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1325,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6752 u75 75),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3373,(R Z7441 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4911 u106 106),Z758,Z758⟩,⟨(R u78 Z1536 78),(R Z6028 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,⟨Z3593,Z7647,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z7703,(R u1 Z16 1)⟩,⟨Z885,(R (R Z5005 u103 103) u112 112),Z885,Z885⟩,⟨Z1599,Z6110,Z1599,Z1599⟩,⟨(R u124 Z2701 124),(R Z6970 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3866,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R u53 Z1874 53),Z6362,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2875,(R Z7162 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),(R Z4274 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5590 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6577,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7333,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4516 u103 103) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5721 u103 103) u120 120),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3427,(R (R Z7487 u47 47) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7758 u64 64),(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z5117 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨Z1734,(R Z6174 u75 75),Z1734,Z1734⟩,⟨(R u117 Z2737 117),Z7016,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z3958 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1113,Z5362,Z1113,Z1113⟩,⟨(R Z1946 u46 46),Z6422,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2926 57),(R Z7194 u75 75),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2191,Z6654,Z2191,Z2191⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7382 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z706,Z4604,Z706,Z706⟩,⟨Z1461,(R (R Z5819 u112 112) u120 120),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6846,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z7537,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,Z7803,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5222 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,Z6234,Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R (R Z7052 u64 64) u75 75),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z329 u103 103),Z4114,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1129,(R Z5402 u112 112),Z1129,Z1129⟩,⟨(R u110 Z1968 110),Z6486,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2953 57),(R Z7242 u75 75),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4436 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1302,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1302,Z1302⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨Z3321,Z7412,Z3321,Z3321⟩⟩,⟨⟨Z740,Z4674,Z740,Z740⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨Z2602,(R Z6900 u64 64),Z2602,Z2602⟩,⟨Z3548,(R Z7617 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R (R Z5261 u103 103) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z6306,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),Z7108,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4187,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,(R (R Z5532 u103 103) u106 106),Z1160,Z1160⟩,⟨Z2039,Z6533,Z2039,Z2039⟩,⟨(R u124 Z3092 124),(R (R Z7280 u47 47) u75 75),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1331,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6762 u75 75),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3380,Z7447,Z3380,Z3380⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4939 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u78 Z1546 78),Z6042,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2660 u123 123),Z6926,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3601,(R Z7659 u64 64),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨Z890,(R Z5029 u112 112),Z890,Z890⟩,⟨(R u65 Z1689 65),Z6126,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z6981 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1090,Z1090⟩,⟨(R u53 Z1885 53),Z6377,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2882,(R Z7178 u75 75),Z2882,Z2882⟩⟩,⟨⟨(R Z436 u75 75),Z4284,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1192,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1192,Z1192⟩,⟨(R u121 Z2123 121),Z6594,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3158,Z7347,Z3158,Z3158⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4536 u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z5732 u103 103) u112 112),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6808,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3443,Z7502,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R (R Z7767 u47 47) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z5121 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1741,(R Z6190 u75 75),Z1741,Z1741⟩,⟨(R u117 Z2741 117),(R Z7026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4074,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1117,(R Z5371 u103 103),Z1117,Z1117⟩,⟨(R Z1950 u46 46),Z6442,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7200 u75 75),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R (R Z4422 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2204,(R Z6669 u64 64),Z2204,Z2204⟩,⟨Z3245,(R Z7387 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z711,(R Z4624 u112 112),Z711,Z711⟩,⟨Z1472,(R Z5841 u112 112),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6860 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,(R Z7556 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,Z7810,(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u103 103),Z6253,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),Z7068,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,⟨Z1134,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨Z1990,(R Z6492 u64 64),Z1990,Z1990⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7252 u75 75),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4440 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1310,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2253,Z6733,Z2253,Z2253⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩,⟨⟨Z747,(R Z4696 u120 120),Z747,Z747⟩,⟨Z1518,Z5994,Z1518,Z1518⟩,⟨Z2609,(R Z6905 u75 75),Z2609,Z2609⟩,⟨Z3566,(R Z7632 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R Z5266 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),Z6318,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),Z7126,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4212 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,(R Z5540 u103 103),Z1164,Z1164⟩,⟨Z2047,Z6545,Z2047,Z2047⟩,⟨(R u124 Z3096 124),(R (R Z7290 u47 47) u75 75),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4461 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1337,(R Z5657 u103 103),Z1337,Z1337⟩,⟨(R u110 Z2323 110),Z6768,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3386,(R Z7458 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1568,Z6061,Z1568,Z1568⟩,⟨Z2666,Z6933,Z2666,Z2666⟩,⟨Z3632,Z7667,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7681 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4986 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1592 91),Z6078,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2673,(R Z6943 u47 47),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z5287,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z6342,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R Z7136 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,(R (R Z4261 u32 32) u96 96),Z384,Z384⟩,⟨Z1174,(R Z5559 u112 112),Z1174,Z1174⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6558 u47 47),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7298,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z641,(R (R Z4466 u32 32) u96 96),Z641,Z641⟩,⟨(R u91 Z1369 91),(R Z5687 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2334,Z6779,Z2334,Z2334⟩,⟨Z3415,(R Z7467 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,Z7746,(R u65 Z26 65)⟩,⟨Z903,(R Z5043 u120 120),Z903,Z903⟩,⟨(R u65 Z1703 65),Z6145,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2727 53),Z6995,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1100,(R (R Z5347 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R Z6398 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),(R Z7186 u75 75),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,(R Z4299 u120 120),Z464,Z464⟩,⟨(R Z1208 u32 32),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,Z6622,Z2140,Z2140⟩,⟨(R Z3183 u46 46),(R Z7361 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4563 u106 106) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6828 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3470,Z7516,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7785,(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z5134 u120 120),Z966,Z966⟩,⟨(R Z1762 u106 106),(R Z6210 u75 75),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),(R Z7037 u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z301,Z4092,Z301,Z301⟩,⟨Z1122,(R Z5381 u106 106),Z1122,Z1122⟩,⟨(R u110 Z1961 110),Z6456,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2942 121),(R Z7217 u75 75),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2217,Z6682,Z2217,Z2217⟩,⟨(R Z3259 u123 123),Z7399,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z722,(R Z4651 u112 112),Z722,Z722⟩,⟨Z1479,Z5954,Z1479,Z1479⟩,⟨Z2582,(R (R Z6882 u47 47) u64 64),Z2582,Z2582⟩,⟨Z3527,(R Z7577 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3791,(R Z7832 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R u117 Z2786 117),Z7077,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4160,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R (R Z5516 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z6509,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7263 u75 75),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4445 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1317,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1317,Z1317⟩,⟨(R Z2268 u60 60),(R Z6745 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3357,(R Z7433 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z755,Z4731,Z755,Z755⟩,⟨Z1533,(R Z6018 u47 47),Z1533,Z1533⟩,⟨Z2623,(R (R Z6916 u64 64) u75 75),Z2623,Z2623⟩,⟨Z3586,Z7644,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7694 u47 47),(R u1 Z13 1)⟩,⟨Z864,(R Z4991 u103 103),Z864,Z864⟩,⟨(R u91 Z1596 91),(R Z6100 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2691 u60 60),(R Z6958 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z175,Z3839,Z175,Z175⟩,⟨Z1070,(R (R Z5294 u112 112) u120 120),Z1070,Z1070⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2865,(R Z7157 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z396 1),Z4266,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1179,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1179,Z1179⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6566 u64 64),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7305,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4487 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5703 u120 120),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6787,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3422,Z7477,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7754,(R u65 Z30 65)⟩,⟨Z914,(R (R Z5102 u32 32) u96 96),Z914,Z914⟩,⟨Z1724,Z6162,Z1724,Z1724⟩,⟨(R u53 Z2732 53),(R Z7006 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1105,(R Z5352 u103 103),Z1105,Z1105⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,⟨(R u57 Z2920 57),(R Z7191 u75 75),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4374,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2159 u46 46),(R Z6642 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3206,(R Z7369 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4590,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1449,(R (R Z5798 u112 112) u120 120),Z1449,Z1449⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6839,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z7529,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,(R (R Z7795 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z5176 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R Z6226 u75 75),Z1773,Z1773⟩,⟨(R u53 Z2754 53),(R Z7047 u75 75),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z306,Z4098,Z306,Z306⟩,⟨Z1126,(R Z5398 u112 112),Z1126,Z1126⟩,⟨(R u110 Z1965 110),Z6470,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2946,(R Z7229 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1288,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨(R (R Z2239 u75 75) u123 123),Z6716,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7405,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z734,(R Z4666 u112 112),Z734,Z734⟩,⟨Z1497,Z5970,Z1497,Z1497⟩,⟨Z2599,Z6891,Z2599,Z2599⟩,⟨Z3540,Z7591,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R (R Z7841 u47 47) u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z5251 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2805 u120 120),Z7087,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4174 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,(R Z5521 u103 103),Z1156,Z1156⟩,⟨Z2033,Z6526,Z2033,Z2033⟩,⟨(R u124 Z3089 124),(R Z7272 u75 75),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4449 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1328,(R (R Z5645 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2295,(R Z6754 u75 75),Z2295,Z2295⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩,⟨⟨Z765,(R Z4914 u112 112),Z765,Z765⟩,⟨(R u78 Z1543 78),Z6030,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2646,Z6922,Z2646,Z2646⟩,⟨Z3594,(R Z7649 u47 47),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R Z7715 u47 47),(R u1 Z17 1)⟩,⟨Z887,(R (R Z5008 u103 103) u120 120),Z887,Z887⟩,⟨(R Z1603 u96 96),Z6114,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2706 124),Z6972,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3868,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1082,(R (R Z5327 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u53 Z1877 53),Z6366,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2878,(R (R Z7171 u47 47) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R Z4275 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1183,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1183,Z1183⟩,⟨(R u57 Z2089 57),Z6578,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7334,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4520 u103 103),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1394,(R Z5726 u103 103),Z1394,Z1394⟩,⟨Z2440,Z6800,Z2440,Z2440⟩,⟨Z3428,(R Z7488 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7760 u47 47),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),(R (R Z5118 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1735,(R Z6178 u75 75),Z1735,Z1735⟩,⟨(R u117 Z2738 117),(R Z7021 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4058,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1114,(R (R Z5366 u103 103) u112 112),Z1114,Z1114⟩,⟨Z1947,Z6425,Z1947,Z1947⟩,⟨(R u57 Z2927 57),(R Z7196 u75 75),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4396 u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5609 u32 32) u96 96) u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2193,(R Z6661 u47 47),Z2193,Z2193⟩,⟨(R Z3233 u64 64),Z7383,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z707,Z4614,Z707,Z707⟩,⟨Z1469,(R Z5821 u112 112),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z7540,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7805 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z5228 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z6238,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z7053,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4116,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1130,Z5410,Z1130,Z1130⟩,⟨(R u110 Z1970 110),(R Z6489 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2954 57),(R (R Z7245 u47 47) u75 75),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4437 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1305,(R (R Z5630 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2243,Z6725,Z2243,Z2243⟩,⟨Z3323,Z7421,Z3323,Z3323⟩⟩,⟨⟨Z741,Z4676,Z741,Z741⟩,⟨Z1505,Z5986,Z1505,Z1505⟩,⟨Z2606,(R Z6901 u75 75),Z2606,Z2606⟩,⟨Z3550,(R Z7620 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z5262 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6309,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),Z7112,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4192,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,(R (R Z5535 u103 103) u112 112),Z1161,Z1161⟩,⟨Z2040,Z6537,Z2040,Z2040⟩,⟨(R u124 Z3093 124),(R Z7281 u75 75),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1334,(R (R Z5652 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R (R Z6763 u64 64) u75 75),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,(R Z7450 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4966 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1548 u96 96),Z6046,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2661 u123 123),(R Z6929 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3603,Z7661,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7735,(R u65 Z22 65)⟩,⟨Z895,(R Z5036 u112 112),Z895,Z895⟩,⟨(R u65 Z1692 65),Z6129,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z6986,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1091,(R (R Z5343 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u117 Z1903 117),Z6378,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),(R Z7179 u75 75),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R Z4287 u112 112),Z440,Z440⟩,⟨Z1195,(R (R Z5596 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7352 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4539 u103 103) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5734 u103 103) u112 112) u120 120),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6812,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7768 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z948 91),(R (R Z5122 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1744,(R Z6193 u75 75),Z1744,Z1744⟩,⟨(R u117 Z2742 117),(R Z7028 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4080 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1118,(R Z5372 u103 103),Z1118,Z1118⟩,⟨(R u110 Z1952 110),(R Z6446 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2933 121),(R (R Z7201 u64 64) u75 75),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4423 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),(R Z6670 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3246,(R Z7391 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z713,Z4632,Z713,Z713⟩,⟨Z1473,(R Z5845 u112 112),Z1473,Z1473⟩,⟨Z2560,(R Z6868 u64 64),Z2560,Z2560⟩,⟨Z3500,Z7567,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3782,(R Z7822 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R Z5238 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u103 103),Z6254,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2762 53),Z7070,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4136,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R (R Z5512 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z6493,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7254 u47 47) u75 75),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z595 u75 75),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨Z1311,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1311,Z1311⟩,⟨Z2255,Z6734,Z2255,Z2255⟩,⟨Z3351,Z7425,Z3351,Z3351⟩⟩,⟨⟨Z751,Z4704,Z751,Z751⟩,⟨(R Z1525 u14 14),Z5998,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2610,(R Z6908 u75 75),Z2610,Z2610⟩,⟨Z3568,Z7633,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R Z5271 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z6322,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z7127 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4220,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,(R (R Z5544 u106 106) u112 112),Z1165,Z1165⟩,⟨Z2050,Z6546,Z2050,Z2050⟩,⟨(R u124 Z3097 124),(R (R (R Z7291 u47 47) u64 64) u75 75),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z637,(R (R Z4462 u32 32) u96 96),Z637,Z637⟩,⟨Z1338,(R (R Z5665 u106 106) u112 112),Z1338,Z1338⟩,⟨(R u110 Z2325 110),Z6769,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3388,Z7459,Z3388,Z3388⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4982 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1569,Z6066,Z1569,Z1569⟩,⟨Z2667,Z6934,Z2667,Z2667⟩,⟨Z3633,(R Z7672 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R (R Z7686 u47 47) u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1593,Z6082,Z1593,Z1593⟩,⟨Z2678,(R Z6945 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z6346 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z7143,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R (R Z4262 u32 32) u96 96),Z387,Z387⟩,⟨Z1175,Z5564,Z1175,Z1175⟩,⟨(R (R Z2078 u103 103) u112 112),Z6561,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7299,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z644,(R (R Z4467 u32 32) u96 96),Z644,Z644⟩,⟨(R u91 Z1372 91),(R Z5688 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2336,Z6780,Z2336,Z2336⟩,⟨Z3417,Z7472,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7747 u64 64),(R u65 Z27 65)⟩,⟨Z908,(R (R Z5060 u32 32) u96 96),Z908,Z908⟩,⟨Z1706,Z6146,Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z6998 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨Z1101,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1101,Z1101⟩,⟨(R Z1919 u103 103),Z6402,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2917 57),(R (R Z7187 u64 64) u75 75),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4300 u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1209,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1209,Z1209⟩,⟨Z2151,(R Z6626 u64 64),Z2151,Z2151⟩,⟨(R (R Z3184 u46 46) u64 64),Z7364,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4564 u106 106) u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u124 Z1435 124),(R (R Z5772 u106 106) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6831,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3471,Z7520,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7786 u64 64),Z88⟩,⟨Z970,Z5136,Z970,Z970⟩,⟨(R Z1763 u106 106),(R Z6214 u75 75),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2751 117),(R Z7038 u75 75),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,(R Z4094 u112 112),Z302,Z302⟩,⟨Z1123,Z5388,Z1123,Z1123⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨(R u121 Z2943 121),(R Z7220 u75 75),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5619 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2220,(R Z6686 u64 64),Z2220,Z2220⟩,⟨(R Z3260 u123 123),Z7400,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4652 u112 112),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1481,Z5958,Z1481,Z1481⟩,⟨Z2583,(R Z6884 u75 75),Z2583,Z2583⟩,⟨Z3530,Z7586,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3793,(R Z7834 u47 47),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R Z6282 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),Z7080,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4163 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1152,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1152,Z1152⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R (R Z7264 u64 64) u75 75),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4446 u32 32) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1319,(R (R Z5641 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z6747 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,Z7434,Z3359,Z3359⟩⟩,⟨⟨(R Z756 u75 75),Z4904,(R Z756 u75 75),(R Z756 u75 75)⟩,⟨(R u78 Z1534 78),Z6022,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2634,Z6917,Z2634,Z2634⟩,⟨Z3589,Z7645,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7695,(R u1 Z14 1)⟩,⟨Z879,(R Z4995 u112 112),Z879,Z879⟩,⟨(R u91 Z1597 91),(R Z6102 u75 75),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2692 u60 60),Z6961,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,(R Z5296 u112 112),Z1076,Z1076⟩,⟨Z1865,Z6358,Z1865,Z1865⟩,⟨Z2866,(R Z7160 u47 47),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),Z4268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1180,Z1180⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6568 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4488 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5707,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6790 u47 47),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3424,(R Z7478 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7756 u47 47),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5115 u32 32) u96 96),Z915,Z915⟩,⟨Z1726,(R Z6166 u64 64),Z1726,Z1726⟩,⟨(R u53 Z2735 53),(R Z7008 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1107,(R Z5356 u112 112),Z1107,Z1107⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,⟨(R u57 Z2921 57),(R Z7192 u75 75),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4380 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1231 u120 120),(R (R (R Z5606 u32 32) u96 96) u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2161 u46 46),Z6646,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3211,(R Z7376 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z699 78),Z4592,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1450,(R Z5800 u112 112),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6842,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3477,(R Z7530 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3760,(R Z7796 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5195 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R (R Z6230 u64 64) u75 75),Z1782,Z1782⟩,⟨(R u53 Z2755 53),(R Z7048 u75 75),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z321,(R Z4106 u120 120),Z321,Z321⟩,⟨Z1127,(R (R Z5399 u112 112) u120 120),Z1127,Z1127⟩,⟨Z1966,Z6471,Z1966,Z1966⟩,⟨(R u57 Z2951 57),(R (R Z7235 u47 47) u75 75),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1299,(R (R Z5626 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R Z2240 u75 75) u123 123),Z6718,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩,⟨⟨Z735,(R Z4667 u112 112),Z735,Z735⟩,⟨Z1498,Z5974,Z1498,Z1498⟩,⟨Z2600,Z6895,Z2600,Z2600⟩,⟨Z3546,(R Z7596 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R Z7842 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z5258 u103 103) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,Z7089,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4175 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,(R Z5525 u112 112),Z1157,Z1157⟩,⟨Z2036,(R Z6530 u64 64),Z2036,Z2036⟩,⟨(R u124 Z3090 124),(R (R Z7275 u47 47) u75 75),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4450 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1329,(R (R Z5646 u32 32) u96 96),Z1329,Z1329⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6758 u75 75),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3376,(R Z7443 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z767,(R (R Z4924 u32 32) u96 96),Z767,Z767⟩,⟨Z1544,(R Z6034 u75 75),Z1544,Z1544⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,⟨Z3595,Z7650,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7720 u47 47),(R u1 Z18 1)⟩,⟨Z888,(R (R Z5017 u106 106) u120 120),Z888,Z888⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u124 Z2707 124),Z6976,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1087,(R (R Z5340 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6370,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2880 u64 64),(R Z7173 u75 75),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4276 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R (R Z5592 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z6582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7340 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4524 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5728 u103 103) u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2443,(R Z6803 u47 47),Z2443,Z2443⟩,⟨Z3430,Z7495,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7762 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R (R Z5119 u32 32) u96 96),Z940,Z940⟩,⟨Z1736,(R Z6182 u75 75),Z1736,Z1736⟩,⟨(R u117 Z2739 117),(R Z7024 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4070 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1115,(R Z5368 u103 103),Z1115,Z1115⟩,⟨(R Z1948 u46 46),Z6426,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7197 u75 75),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4406 u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1235,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2197,(R Z6662 u47 47),Z2197,Z2197⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7385 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z708,Z4616,Z708,Z708⟩,⟨Z1470,Z5837,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6850,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R Z7554 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3775,Z7806,(R u4 Z143 4)⟩,⟨(R u4 Z987 4),(R (R Z5235 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z6242,Z1799,Z1799⟩,⟨(R u53 Z2759 53),Z7062,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4122,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1131,(R (R Z5509 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1973,(R Z6490 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z7248 u75 75),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4438 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1308,(R (R Z5631 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2247,(R Z6728 u47 47),Z2247,Z2247⟩,⟨Z3331,(R Z7422 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z745,(R Z4679 u120 120),Z745,Z745⟩,⟨Z1507,Z5989,Z1507,Z1507⟩,⟨Z2607,(R Z6902 u75 75),Z2607,Z2607⟩,⟨Z3551,Z7621,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3809,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z5263 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z6310,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2810 53),(R Z7117 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4202 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1162,(R Z5536 u103 103),Z1162,Z1162⟩,⟨Z2042,Z6538,Z2042,Z2042⟩,⟨(R u124 Z3094 124),(R (R Z7282 u64 64) u75 75),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1335,(R Z5654 u103 103),Z1335,Z1335⟩,⟨(R Z2321 u47 47),Z6765,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3384,(R Z7452 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4979 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R Z2663 u123 123),Z6930,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3613,Z7665,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7738 u47 47),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5038 u112 112) u120 120),Z897,Z897⟩,⟨(R u65 Z1694 65),Z6130,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z6989 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1093,(R (R Z5344 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z6382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2884 u64 64),(R Z7180 u75 75),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z456,(R Z4288 u112 112),Z456,Z456⟩,⟨Z1198,(R (R Z5597 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3180 u64 64),Z7353,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4540 u103 103) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1422 91),(R (R Z5736 u103 103) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6819,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3446,(R Z7509 u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,Z7770,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z954 91),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1750,(R Z6194 u75 75),Z1750,Z1750⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,(R Z4082 u106 106),Z277,Z277⟩,⟨Z1119,(R (R Z5375 u106 106) u112 112),Z1119,Z1119⟩,⟨Z1954,Z6450,Z1954,Z1954⟩,⟨(R u121 Z2934 121),(R Z7209 u75 75),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4424 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),(R Z6671 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3247,(R Z7395 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z716,(R Z4636 u120 120),Z716,Z716⟩,⟨Z1474,(R (R Z5848 u112 112) u120 120),Z1474,Z1474⟩,⟨Z2573,Z6872,Z2573,Z2573⟩,⟨Z3501,Z7568,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R Z7824 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z6262,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4138 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,(R (R Z5513 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1999 u47 47),Z6494,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7256 u64 64) u75 75),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z599,(R (R (R Z4442 u32 32) u96 96) u112 112),Z599,Z599⟩,⟨Z1313,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2264,Z6738,Z2264,Z2264⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩,⟨⟨(R Z752 u75 75),(R Z4714 u120 120),(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6002,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2611,(R Z6909 u75 75),Z2611,Z2611⟩,⟨Z3582,Z7641,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R Z5272 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z6326,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z7131,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4224,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1167,(R Z5549 u106 106),Z1167,Z1167⟩,⟨Z2052,Z6549,Z2052,Z2052⟩,⟨(R u124 Z3098 124),(R (R Z7292 u64 64) u75 75),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z638,(R (R Z4463 u32 32) u96 96),Z638,Z638⟩,⟨Z1339,(R Z5676 u120 120),Z1339,Z1339⟩,⟨(R u110 Z2326 110),Z6773,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3390,(R Z7460 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4983 u32 32) u96 96),Z811,Z811⟩,⟨Z1573,Z6070,Z1573,Z1573⟩,⟨Z2669,Z6937,Z2669,Z2669⟩,⟨Z3635,(R Z7675 u47 47),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35147 ok35147)
