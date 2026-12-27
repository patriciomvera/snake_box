import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s38094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 936857584882286662) (lf 155653)) (node (lf 2751782949) (lf 126452897726560) (lf 2751782949) (lf 2751782949)) (node (lf 175925887434800) (lf 1026916380069101614) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731273498697) (lf 140752723329050) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646745) (lf 3359091) (lf 7674701319752812838968) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1116988373152940062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 112156629106742) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 720657313635139596) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 918828890909671468) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 1035953265466703902) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 9298185936127558189114) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775325369) (lf 1153025967741452302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241624085) (lf 7516635143) (lf 6241624085) (lf 6241624085)) (node (lf 4094124077) (lf 8486466138791496826924) (lf 4094124077) (lf 4094124077)) (node (lf 1810635) (lf 9150621006130030886998) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 828750302701617178) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3359055) (lf 7674638258362913259556) (lf 1597575)) (node (lf 15637749925) (lf 1144039658604183652) (lf 15637749925) (lf 15637749925)) (node (lf 15369576645) (lf 1144013269854765108) (lf 15369576645) (lf 15369576645)) (node (lf 1117020816129196200) (lf 1022418281489170468) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 8560145037491505184828) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 112155286749214) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 126450683084854) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312604388730732592) (lf 990879888347725836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147957909) (lf 1144008872278605868) (lf 12147957909) (lf 12147957909)) (node (lf 846776247694688404) (lf 783720896786710572) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912791167120) (lf 9371873843126332932172) (lf 114912791167120) (lf 114912791167120)) (node (lf 14020088513050675216444) (lf 855771900063236116) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805772432) (lf 102263507779642) (lf 10805772432) (lf 10805772432)) (node (lf 8389107757) (lf 9371981911925203976236) (lf 8389107757) (lf 8389107757)) (node (lf 2089167) (lf 138546787516512) (lf 2089167) (lf 2089167)) (node (lf 3375389) (lf 792723705108496420) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3195229) (lf 7010609516003201613862) (lf 1105927)) (node (lf 12550758563) (lf 138547525812336) (lf 12550758563) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 963869283820683316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 936845486160740400) (lf 1958115) (lf 1958115))) (node (node (lf 25840603750411) (lf 98965106622494) (lf 1153035867104346182) (lf 25840603750411)) (node (lf 1450033) (lf 102262098051102) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 139646433361974) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566517) (lf 1153030365653811212) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 95666572230702) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 918828887084285996) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 9298185946023162839116) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529086) (lf 846764700942696470) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 112159246647372) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 1035923578652377134) (lf 4228309039) (lf 4228309039)) (node (lf 64328477483045) (lf 1144040757645934694) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162407) (lf 936845490254381104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3457383) (lf 7674692308155511570480) (lf 598033)) (node (lf 103915460059301) (lf 1026915279751708702) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 1135006070466281524) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 140752723607612) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 136348368306206) (lf 3288473613) (lf 3288473613)) (node (lf 97318323159184) (lf 1035941170838618142) (lf 97318323159184) (lf 97318323159184)) (node (lf 12322920481182758518798) (lf 9150512904345811009594) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114783975) (lf 855771899660582926) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 9150422824656682041388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348809) (lf 1035941171509903438) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 6936768487716607623190) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1135020364721520718) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 918829987938271278) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 936826794463068174) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 972880884343177276) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 140750777221190) (lf 548875)) (node (lf 3288670245) (lf 9060614240) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 1116988373153480750) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 124806919094328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812045835) (lf 3375481) (lf 8560172056890246201400) (lf 1812045835)) (node (lf 26941189349415) (lf 837768490630152222) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 1135019264605519926) (lf 1663115) (lf 1663115)) (node (lf 16040911055) (lf 7010438364923710062604) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 927836090298646572) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1144039658134208542) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 9298194943326812946490) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835801273) (lf 1153035863346249742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279072875734843412) (lf 138547525812278) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 68723570860085) (lf 1026915279752134700) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 1144031961552912470) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 972865490777735194) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1153024869706203172) (lf 1335443)) (node (lf 8560118009301034123428) (lf 126451354222599) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56630687899719) (lf 9297996781644673400884) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007725) (lf 1022413883576811558) (lf 1007725) (lf 1007725))) (node (node (lf 5167751181) (lf 3383707) (lf 1153030369009254462) (lf 5167751181)) (node (lf 131404458762415) (lf 125351036895262) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 139646433230902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958515) (lf 7674584201973245181964) (lf 958515) (lf 958515))) (node (node (lf 47830836371475) (lf 837765197262700590) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 783720899605282860) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 963882477960216652) (lf 14832836757) (lf 14832836757)) (node (lf 141304224653501) (lf 140748226986004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805772432) (lf 1135009369739460666) (lf 10805772432) (lf 10805772432)) (node (lf 139100905971885) (lf 9372062976718496792620) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401323098192) (lf 1144052852273938528) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 990882088713158692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3440993) (lf 1153030367398641702) (lf 581639)) (node (lf 24741897609229) (lf 1135043454599921784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1035926877187604532) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 1044959919931719728) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 112159112134686) (lf 8117540284307098763344) (lf 81605370723237347941498886)) (node (lf 3288703017) (lf 927853678659469342) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 7600977394952135344186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 720657313769357326) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155865) (lf 1144009971924451374) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280857) (lf 1026915279751790636) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384967) (lf 1135019264605814860) (lf 14564384967) (lf 14564384967)) (node (lf 17249067199) (lf 972865490509299734) (lf 17249067199) (lf 17249067199))) (node (node (lf 88255274414894044227608580) (lf 1135019265344110668) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 1144009971319881774) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 1135043453861691504) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 140749300826160) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3309929) (lf 7674728336952530599984) (lf 1187975)) (node (lf 97318390243469) (lf 1135001672419213342) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 9372080995515052818484) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 140752723673156) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 138546786844679) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 1144027563506122782) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 963872582355566650) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 1044923084010487822) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 1144013270325116980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399648939) (lf 7896125292435443646508) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438467608) (lf 9372062995410194464846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 7674674279463350894614) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 117656804655190) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796044462) (lf 7896134300734210031662) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288199) (lf 1022413882368851988) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 882809991307231294) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 140751448309840) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 139647037456480) (lf 7046832169) (lf 7046832169)) (node (lf 55530236715075) (lf 9372062977818008420398) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 124807858618438) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403029131) (lf 3473785) (lf 1153035866164822072) (lf 10403029131)) (node (lf 26941189316623) (lf 98962489376798) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 113257214492726) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 747685508469276684) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 1026915282100977708) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1144040757645852702) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 1144016568390123578) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1121531562716496056) (lf 720658413683654676) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 17044242358287) (lf 918836587625283642) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094074925) (lf 1135001672419639340) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 125351842578528) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 6936768489915630878746) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3424599) (lf 6789194543922755797030) (lf 106501)) (node (lf 3959808043) (lf 1135033558995271782) (lf 3959808043) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 918833286473154612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 936839988602601510) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 3506559) (lf 1153042463637340222) (lf 774698310208405636)) (node (lf 105015105872015) (lf 138546787041310) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 1135032458745249846) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7231916387398939181068) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 963865986695086126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 810742494550982700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960776175764) (lf 1026932871938179148) (lf 120960776175764) (lf 120960776175764)) (node (lf 140754468831420) (lf 7674728321559367811092) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 11476967587) (lf 927853682484691020) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198956) (lf 810743597954924590) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401323098192) (lf 1117018059967430756) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473695) (lf 828753601639153702) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1630343) (lf 3539297) (lf 1153042462026727462) (lf 1630343)) (node (lf 33538124849165) (lf 783720896249823262) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 8486529193584326639668) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1022421581366280248) (lf 7584194661) (lf 7584194661))) (node (node (lf 927820697673220230) (lf 8926265374) (lf 1153049061915164752) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 1035940071326973982) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898083468) (lf 918836586081779770) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 6936651389728249266190) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 918833289090400308) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 1135001672419295276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 119311441649815) (lf 963883577471844430) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061708850118846) (lf 6494001593950499291158) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 125905692598437) (lf 113258623926350) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 837765194645454894) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497435301) (lf 1022413881831981068) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 936849888300892216) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187973) (lf 3285391) (lf 8117504237917893689392) (lf 1187973)) (node (lf 130304007577741) (lf 837765192095219742) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 102261024309302) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 140752723771472) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 139647037456414) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 117655261069342) (lf 12550824099) (lf 12550824099)) (node (lf 14027448463) (lf 1035930175722487866) (lf 14027448463) (lf 14027448463)) (node (lf 13872496543863466164280) (lf 7674593210272011567118) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111373) (lf 113258757996598) (lf 1812111373) (lf 1812111373)) (node (lf 105015911211163) (lf 918828889500385324) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 1117010363385905238) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 1153025968278323222) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 117656804786262) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228358193) (lf 963865985285799982) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394310) (lf 1022413882503069718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 990896382364319806) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 140753058922600) (lf 1597573)) (node (lf 12416524455) (lf 125353386180708) (lf 12416524455) (lf 12416524455)) (node (lf 13758931139) (lf 1026919677798301748) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129425608) (lf 127558583844968) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3375485) (lf 7231979464182001549372) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1116991671687872542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 117655261069366) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992432) (lf 855771899526365196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 94567060602924) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1135043453861691422) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912791199944) (lf 927853679867445324) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007675) (lf 738678309751390228) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580369010710) (lf 102263641866298) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8389107757) (lf 9150611975841031946284) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 126451354222688) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 1153035864151556122) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3227993) (lf 6936804525309719674918) (lf 1155205)) (node (lf 11611234443) (lf 136348502524016) (lf 11611234443) (lf 11611234443)) (node (lf 127007486173379) (lf 9371864822732938641460) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 846773493613166640) (lf 1958125) (lf 1958125))) (node (node (lf 918828891648401540) (lf 94567060045854) (lf 8560226106682844512324) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 963872580610506782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1135033558256894006) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389599349) (lf 7674674273965792755724) (lf 8389599349) (lf 8389599349))) (node (node (lf 117657945956486) (lf 1035923578652311557) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136309) (lf 810742498443296812) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 1144026463994642508) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141422) (lf 1153006177068728342) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013887651) (lf 1026932874152804428) (lf 12013887651) (lf 12013887651)) (node (lf 4228341815) (lf 918829986595913774) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 9372063007504822370404) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 828759099197292592) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598023) (lf 3457381) (lf 8560118009296671146032) (lf 598023)) (node (lf 90673421238057828838834188) (lf 918828887084204062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 1035926877858742324) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1044959920468590648) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 126452763508766) (lf 1187857) (lf 1187857)) (node (lf 97318457409704) (lf 1144026463994478622) (lf 97318457409704) (lf 97318457409704)) (node (lf 43435743043599) (lf 7896134307331279798330) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 1153006176531857422) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 1026919680013271092) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 837764095133827116) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577650839) (lf 1117005965339394126) (lf 16577650839) (lf 16577650839)) (node (lf 141304291885304) (lf 7305658333195195957270) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8412490009117514285188) (lf 1035941170838618117) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 9297996778346138517550) (lf 34638307647519) (lf 34638307647519)) (node (lf 1044961022799544484) (lf 124805308334094) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457327) (lf 140749837697080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3457393) (lf 1153042462697816112) (lf 1253521)) (node (lf 130304812884109) (lf 95663954444318) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 1135009369000722486) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 140752723869788) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 94566925910060) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 7516979230) (lf 33538930286629) (lf 33538930286629)) (node (lf 13893165199) (lf 1144016568389992506) (lf 13893165199) (lf 13893165199)) (node (lf 141303956299993) (lf 7674638246268285353998) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6241345549) (lf 125353251864630) (lf 6241345549) (lf 6241345549)) (node (lf 846779546229620890) (lf 927836087681400876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762043033) (lf 1026938370301657174) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293449) (lf 1153040261929697302) (lf 3293449) (lf 3293449))) (node (node (lf 1035920284480454790) (lf 125353251864672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441185969646010416) (lf 95665028595758) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870067985174806694) (lf 140752723296278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 972885282389688388) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 972886381901316166) (lf 548869)) (node (lf 3288670247) (lf 7516979205) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 9371972905825460846638) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 124805576917028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646761) (lf 3391859) (lf 8560145035292481929272) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1135002771930857502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695947) (lf 1026932871938015286) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 7231790286609372577804) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 918828887084204039) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 125351842578462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434573) (lf 9371972912422530613306) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956185305) (lf 7674728318260832927758) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6241624077) (lf 9060614198) (lf 6241624077) (lf 6241624077)) (node (lf 499771) (lf 963864885774172204) (lf 499771) (lf 499771)) (node (lf 1810587) (lf 9298194958719975735382) (lf 1810587) (lf 1810587)) (node (lf 3326221) (lf 846764701211131930) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3408207) (lf 1153018272636338212) (lf 1204363)) (node (lf 12416589993) (lf 1144039658738401380) (lf 12416589993) (lf 12416589993)) (node (lf 15369609413) (lf 837768493180338228) (lf 15369609413) (lf 15369609413)) (node (lf 1117020815994978472) (lf 1022420480512458788) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1155085) (lf 3506557) (lf 1153025970828460092) (lf 1155085)) (node (lf 105015240155303) (lf 113254932594718) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 7516979254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974965) (lf 1044923083876270092) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 810743599364210734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163456660) (lf 6862972516317008347180) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 114912656949392) (lf 963882476886474828) (lf 114912656949392) (lf 114912656949392)) (node (lf 14020088513050138345532) (lf 936836693356052500) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319064) (lf 102263641997370) (lf 1319064) (lf 1319064)) (node (lf 103916399665325) (lf 1116987273641852972) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114521807) (lf 139646433362016) (lf 17114521807) (lf 17114521807)) (node (lf 3391773) (lf 828752502127525924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 122887) (lf 3318163) (lf 7674701309857208188966) (lf 122887)) (node (lf 12550758539) (lf 139646903238768) (lf 12550758539) (lf 12550758539)) (node (lf 8486466154191170060422) (lf 9150548929844295155764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091))) (node (node (lf 43433863667727) (lf 3624124421) (lf 1153040265150922822) (lf 43433863667727)) (node (lf 3288719405) (lf 1116994970222805022) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1135043453861691446) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852564533) (lf 1153035863212032012) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1116988374025961518) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 927836086473244716) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419557713788998) (lf 1035940071998275660) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249067255) (lf 855771900197453846) (lf 17249067255) (lf 17249067255))) (node (node (lf 88253503491431971867082756) (lf 1117004866700378188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 95665028251694) (lf 4228309023) (lf 4228309023)) (node (lf 57731139018789) (lf 9298276032309361573990) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 972874287273410608) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598041) (lf 3506535) (lf 1153024870511509552) (lf 598041)) (node (lf 95119232770189) (lf 1035922479140667422) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 1144013269855240244) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 1022431477373730878) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 136348502523934) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 113257214492702) (lf 1466419) (lf 1466419)) (node (lf 12322920480632667160590) (lf 9298086856935755857978) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114783959) (lf 936836692953399310) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080595987) (lf 1116991671687872519) (lf 2080595987) (lf 2080595987)) (node (lf 105016045559987) (lf 9297996777246626889772) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769431) (lf 1117005965339525198) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 8560081966206000955414) (lf 3195139) (lf 3195139))) (node (node (lf 56628003282983) (lf 1135020364855738446) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819316910) (lf 918829989012013102) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 990895282852692028) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 972891879459455056) (lf 286739)) (node (lf 3825541157) (lf 138547391594592) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1135002771931398190) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 124807187529788) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812062219) (lf 3408249) (lf 1153030368606601272) (lf 1812062219)) (node (lf 34637904994347) (lf 918833285130780702) (lf 34637904994347) (lf 34637904994347)) (node (lf 1679437) (lf 1144026463994478646) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 720660612170072076) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 94566926254124) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 126451354222622) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 9371981919621785370682) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153058410315186392) (lf 1153040261392826382) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1279072875734843404) (lf 139646903238710) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 4094124077) (lf 1035922479141093420) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057741) (lf 9298276023513268551766) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260687) (lf 990879889287249946) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3211601) (lf 7674728330355460833316) (lf 1597587)) (node (lf 1400875) (lf 1117019159478976517) (lf 1400875) (lf 1400875)) (node (lf 56630687883331) (lf 9371783757939645825076) (lf 56630687883331) (lf 56630687883331)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 8560226103384309628990) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 126450682740766) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 1035953265466703926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 1153011673955860492) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 918829990421299246) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 8412499018511429255212) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564237461) (lf 9150548943038434689100) (lf 14564237461) (lf 14564237461)) (node (lf 141304224522429) (lf 7674638249566820237332) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 1335331) (lf 1335331)) (node (lf 103916332548268) (lf 9372080991117006307372) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556802136) (lf 1035953266137808996) (lf 193520556802136) (lf 193520556802136)) (node (lf 3359007) (lf 1044925284241702948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3473761) (lf 8117504232420335550502) (lf 1171591)) (node (lf 33538393350181) (lf 1144050653720461432) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 98963563479092) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 140749300326448) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 112159246352414) (lf 1153040265822011472) (lf 96216999387275)) (node (lf 7583703085) (lf 963882476215304222) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 7896125300132025040954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 7674512145478718750734) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1035922479140749356) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577667287) (lf 1144026463994773580) (lf 16577667287) (lf 16577667287)) (node (lf 17114783983) (lf 990879889018814486) (lf 17114783983) (lf 17114783983))) (node (node (lf 99517413499043) (lf 1144026464464650316) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 7527109347266800336942) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 1144050653250650224) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 846777895753318456) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253511) (lf 3359083) (lf 8117450194722365145136) (lf 1253511)) (node (lf 130304007577765) (lf 1144008871808172062) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 918836583665713206) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 1044943973456347206) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 138547525812254) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 117654187327518) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967751) (lf 9150548933142830039098) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528305946681) (lf 140748226936846) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 918828888426643500) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 9372081009808703979598) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3514795) (lf 1153022669743390742) (lf 3514795) (lf 3514795))) (node (node (lf 88858040197222780681601030) (lf 1026938371845161046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17047216302) (lf 927837187193028654) (lf 17047216302) (lf 17047216302)) (node (lf 128108608413863) (lf 1044959918052671508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 891817190561988670) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 140751985180760) (lf 1138821)) (node (lf 7046897705) (lf 1035953265466703877) (lf 7046897705) (lf 7046897705)) (node (lf 11953832472922519257092) (lf 837768490630168628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835915945) (lf 124808529707088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3506553) (lf 8560280143281303289912) (lf 11476770955)) (node (lf 34637904994319) (lf 1026919677798285342) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458688581) (lf 1135020364117164086) (lf 51132458688581) (lf 51132458688581)) (node (lf 1144045712428351662) (lf 792721504743063564) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 801725406134829203) (lf 1035922479140667397) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103916265447589) (lf 136347495825438) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298454544) (lf 9372062984415078187066) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153058409375531192) (lf 7010438369321756573716) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696870935) (lf 927843786880041018) (lf 34636696870935) (lf 34636696870935)) (node (lf 499765) (lf 1144008871808598060) (lf 499765) (lf 499765)) (node (lf 1567320846489067596) (lf 1117018059967332448) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3293461) (lf 1153018271965249562) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3473751) (lf 6936768496512700645414) (lf 172037)) (node (lf 11745468587) (lf 1144040757645852677) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 8412634130898297126964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 1044959919260631078) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 3539327) (lf 1153049060707205182) (lf 918813498284261508)) (node (lf 131404458745999) (lf 139646432886814) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849485) (lf 1144039658134208566) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 95666437881902) (lf 83573018345606) (lf 83573018345606)) (node (lf 93696104730988573316399126) (lf 6862999537914772619308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14765719700) (lf 112157703012428) (lf 14765719700) (lf 14765719700)) (node (lf 140754468700348) (lf 1153035863748902932) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 12013838499) (lf 963882479503720524) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 9297969756748374245422) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 1135032458745348196) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 855775199403425830) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139271) (lf 3375461) (lf 1153049059096592422) (lf 139271)) (node (lf 90673421238059478307651620) (lf 810742494416699422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 1026919678603984948) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1022424879901212728) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 9060483102) (lf 1153042465382170712) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 112157702848542) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695823) (lf 9150503897146556252218) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7010438366023221690382) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 927840488345157684) (lf 10805780629) (lf 10805780629)) (node (lf 136351858360472) (lf 1144008871808253996) (lf 136351858360472) (lf 136351858360472)) (node (lf 135804250415255) (lf 1026933971449806926) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304359002361) (lf 6789149499130388987926) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229469349) (lf 113258758144078) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576082975) (lf 8412553062806469427246) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062977070778040516) (lf 1022418279878557708) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457325) (lf 972878685319921720) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3375473) (lf 8560226095687728234544) (lf 1253509)) (node (lf 103915460010125) (lf 918829986595848222) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1026922976333217846) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 140752723837016) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 783720902088310828) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1135024762163740702) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 102262098362426) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543863466033208) (lf 1153012773601722382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093861909) (lf 117656670355510) (lf 4093861909) (lf 4093861909)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885015) (lf 1135024762163822678) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 1153030366324899862) (lf 3211529) (lf 3211529))) (node (node (lf 127005338427555) (lf 1135024762902249558) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228325425) (lf 9298122879135705120814) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 1022418280549646358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 1044939577892864062) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7674593222366639472676) (lf 1138823)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 98963563135028) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129425576) (lf 17181728928) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3391869) (lf 7305766440476973973564) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1135006070465789982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1117010363385823286) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225344864161882050265136) (lf 882793497290637324) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 99516071190675) (lf 1116987274514333740) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163571364) (lf 1144050653250650142) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 941365585509941392) (lf 8412643151291691417676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072701) (lf 792721505279934484) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580369010702) (lf 1026922978548154426) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1024061) (lf 9298185928430976794668) (lf 1024061) (lf 1024061)) (node (lf 16980353229) (lf 1117019159478976608) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 1153040262198132762) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3277145) (lf 7674674288259443916838) (lf 1220741)) (node (lf 11745452195) (lf 138546787516421) (lf 11745452195) (lf 11745452195)) (node (lf 127008023044291) (lf 927840485727911988) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 1022420481317765168) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 95666437472286) (lf 1153035866970128452) (lf 1171471)) (node (lf 8781505959783715651726) (lf 102261024309278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 1144040757645852726) (lf 130306960662733) (lf 130306960662733)) (node (lf 8121131109) (lf 8560117989505461846028) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657878806662) (lf 1035923580733145134) (lf 117657878806662) (lf 117657878806662)) (node (lf 3825655849) (lf 9297969755648862617644) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 8486529206778466173004) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902529086) (lf 747685509140365334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1035940071326973957) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 927837185984872494) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 9372081021903331885156) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 846773497706807344) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598021) (lf 3359079) (lf 1153022671488221232) (lf 598021)) (node (lf 97318390292645) (lf 927836086473162782) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 9150620987438333214772) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 140752723574840) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 126452897726494) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 963883575726948382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12322920481182758551622) (lf 927843784262795322) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114800375) (lf 747685508603494414) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 1035926877187244037) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 8412553061706957799468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 1135020364117311566) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059068) (lf 7674593214670058078230) (lf 17249059068) (lf 17249059068))) (node (node (lf 8412526037914533249156) (lf 113258624057422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062975421309026468) (lf 1022413881966198798) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522863) (lf 855787294031331388) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1153049059767681072) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1026916379263352862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 1144016568389681206) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 140753059471464) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 837764097616855084) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 136347495694366) (lf 33538930286613) (lf 33538930286613)) (node (lf 16040714383) (lf 8486529196882861523002) (lf 16040714383) (lf 16040714383)) (node (lf 141303956299961) (lf 1153018271159943182) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6241624091) (lf 126450682740741) (lf 6241624091) (lf 6241624091)) (node (lf 855786745484361882) (lf 8412643133699505373228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 9150611998930776129622) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 1153042460952985622) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583082487942) (lf 125353386082400) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 175926021685304) (lf 1116988373153349678) (lf 175926021685304) (lf 175926021685304)) (node (lf 1908841) (lf 124805308432410) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 990899680899203140) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 990900780410830918) (lf 155659)) (node (lf 3825541159) (lf 8926396512) (lf 3825541159) (lf 3825541159)) (node (lf 5570601027) (lf 1035923579323858990) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755017) (lf 124805711134758) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 1153025970560024632) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1144009971319816222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 1035940071326974006) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 7674512144379207122956) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570224147) (lf 918828891043889196) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 1117018059967332382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192783) (lf 1035930176393625658) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303956185273) (lf 1153030365788028942) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1279055281267048460) (lf 136348368306230) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 8389107771) (lf 9298122878036193493036) (lf 8389107771) (lf 8389107771)) (node (lf 1663131) (lf 1117010363386036310) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 855771900465889306) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3440975) (lf 8560118002699601379364) (lf 1335435)) (node (lf 15637815465) (lf 126451354222597) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 8486340042399976734772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 1044959919126413348) (lf 909421) (lf 909421))) (node (node (lf 3020038157) (lf 3539325) (lf 1153035866433257532) (lf 3020038157)) (node (lf 97318524477583) (lf 117653515976734) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 136347495694390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958563) (lf 140748226920460) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 95666437537838) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 7527055302971760164908) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 8412679180088710447180) (lf 5839151171) (lf 5839151171)) (node (lf 114852565098911132447113276) (lf 990879888884596756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319056) (lf 1116994971229945914) (lf 1319056) (lf 1319056)) (node (lf 139100906021045) (lf 1135001672419770412) (lf 139100906021045) (lf 139100906021045)) (node (lf 17047404750) (lf 1135043453861691488) (lf 17047404750) (lf 17047404750)) (node (lf 3473693) (lf 846766900637040676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3375457) (lf 1153025969352065062) (lf 188423)) (node (lf 6862972516324592599178) (lf 139647037456496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489772093574) (lf 9298122882434240004148) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 936845487771353136) (lf 1958059) (lf 1958059))) (node (node (lf 81604190059559036492267526) (lf 9060139038) (lf 1153042464174211142) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 1135009369000722462) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 1144050653250650166) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 1153042460281896972) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 963864884029079596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12618104419557713690646) (lf 9150621000632472748108) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304358953151) (lf 891800697216483350) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274378863047984037892) (lf 1117004866834595916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 1116988373153005614) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 9372063008604333998182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 990888685782925360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598057) (lf 3539303) (lf 7231979457584931782704) (lf 598057)) (node (lf 103915460059277) (lf 94565516541982) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 9298276004821570879540) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 1044959920871243838) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 138546786844677) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1117005965339246622) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 963872581281824826) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 972865489972428814) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595979) (lf 1116991672695062580) (lf 2080595979) (lf 2080595979)) (node (lf 105016045559979) (lf 9371783753541599313964) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348761) (lf 1135020364117442638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 1153018271696814102) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 1144027564110495822) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796044462) (lf 9298077843139431333934) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 140752723230734) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 1044938478381236284) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 990906277968969808) (lf 548883)) (node (lf 7046766629) (lf 138547525812320) (lf 7046766629) (lf 7046766629)) (node (lf 1017924579749298371) (lf 1144009971320356910) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108807751456828358694338600) (lf 124807321747518) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033287691) (lf 3424633) (lf 8117504242315940200504) (lf 5033287691)) (node (lf 26941189349391) (lf 927840484519739422) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921925) (lf 113256140750902) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 7010456379322219577356) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 94567060471852) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 1117019159478976542) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192721) (lf 1116994970223247418) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153058410315186360) (lf 1153042460416114702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478164998019837231116) (lf 139647037456438) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 68723570860077) (lf 94565516967980) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321741) (lf 9372081014206750490710) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 1044923084815794202) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3244369) (lf 1153030367264423972) (lf 1597603)) (node (lf 3154485291) (lf 1135033558256893957) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 7600977391653600460852) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 1022420480646676518) (lf 892971) (lf 892971))) (node (node (lf 112709673787531) (lf 3441023) (lf 1153035866567475262) (lf 112709673787531)) (node (lf 105015105904807) (lf 7516635166) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082885) (lf 125351842578486) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7674593209172499939340) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 918829990555516974) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 9297942734051098345516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832672917) (lf 9298122895628379537484) (lf 14832672917) (lf 14832672917)) (node (lf 139104127525053) (lf 1153018271562596372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2617548835) (lf 1144016568994218042) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 810743594062610478) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556802128) (lf 9298194966416557129828) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408159) (lf 140748495519780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3490145) (lf 1153035864956862502) (lf 1237127)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 1116991671688233012) (lf 5436416071) (lf 5436416071)) (node (lf 1071986468854513834) (lf 140752723509296) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 113811198697611) (lf 113258757996574) (lf 8560280156475442823248) (lf 113811198697611)) (node (lf 7583703081) (lf 112156629106718) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 918836585008037946) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1153002877996924942) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780631) (lf 837768495797583924) (lf 10805780631) (lf 10805780631)) (node (lf 136351858458792) (lf 94565516623916) (lf 136351858458792) (lf 136351858458792)) (node (lf 14564384919) (lf 9372081008709192351820) (lf 14564384919) (lf 14564384919)) (node (lf 17114783935) (lf 1044923084547358742) (lf 17114783935) (lf 17114783935))) (node (node (lf 125906229436579) (lf 1144026464598868044) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 7600896323561772761134) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132901) (lf 1144052852273938544) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 855785095008075832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3391851) (lf 1153029268558086192) (lf 1384583)) (node (lf 103915728511117) (lf 810743593928343582) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 927843783054671926) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 140752723689542) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 139646903238686) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 1026938369496236062) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 9298122885732774887482) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500640313) (lf 7674584203072756809742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 102263641554998) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 8412634126500250615852) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 1026938369496318038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3547567) (lf 7010609507207108591638) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044462) (lf 9298086850338686091310) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 140752723279892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 936853186835775550) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1044956070567280732) (lf 1204357)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512800755716) (lf 963869282075590708) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835899593) (lf 124809066578008) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3187075) (lf 1153042463234687032) (lf 13624254603)) (node (lf 25841409253391) (lf 1035926877187244062) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1144027563506122806) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 828750301762093068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 94566926385196) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 138546787516446) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461164236816) (lf 9372080998813587701818) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1024123) (lf 720660612706942996) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870927) (lf 963872583764852794) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107765) (lf 8486529189186280128556) (lf 8389107765) (lf 8389107765)) (node (lf 1810637) (lf 1135032458745249888) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 7010609509406131847194) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3178841) (lf 8560081975002093977638) (lf 303109)) (node (lf 11611234467) (lf 1144040758250029158) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821735768226848774) (lf 8486421107193269551156) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 140752723427366) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 136348368306183) (lf 7674737355146901635140) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 918836583665713182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 126451354222646) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 8117360102938608271372) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 95666572099630) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 14497120404) (lf 1117004865827766348) (lf 14497120404) (lf 14497120404)) (node (lf 139104060407996) (lf 1153049057888632852) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11476983971) (lf 112159112298572) (lf 11476983971) (lf 11476983971)) (node (lf 138551150149804) (lf 9371756733043346669614) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 1144039658134306916) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 990883188224786470) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204807) (lf 3391845) (lf 7010591507102250238000) (lf 204807)) (node (lf 90673421184014633310388236) (lf 94561624227870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286981) (lf 9150611980239078457396) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 1022425979412856888) (lf 7584194637) (lf 7584194637))) (node (node (lf 927837190414786694) (lf 125351036698629) (lf 1153049062452035672) (lf 927837190414786694)) (node (lf 97318524526737) (lf 1117004865827602462) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523139599) (lf 9298077849736501100602) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986798679) (lf 1153003977508569102) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 98964972765236) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424494424216) (lf 7527109346167288709164) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16577650887) (lf 1035941170838765646) (lf 16577650887) (lf 16577650887)) (node (lf 141304291885304) (lf 6936723451720333836310) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125906229502117) (lf 1026933973664432206) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705583) (lf 837765195719196718) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062977070778040484) (lf 1044959917515800588) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522861) (lf 990893083829436472) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3408241) (lf 1153035865627951152) (lf 1384581)) (node (lf 130304812884133) (lf 927837185984806942) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1035930175722176566) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 1044956066809143388) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 783720902222528556) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 1144031961552699422) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 13893197967) (lf 1116994970223116346) (lf 13893197967) (lf 13893197967)) (node (lf 113643491687329514818043960) (lf 6936768483318561112078) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241345557) (lf 8926265398) (lf 6241345557) (lf 6241345557)) (node (lf 855787295844221082) (lf 9298077842039919706156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 1144031961552781398) (lf 14564384921) (lf 14564384921)) (node (lf 3227913) (lf 8117504223624242528278) (lf 3227913) (lf 3227913))) (node (node (lf 783718705347707014) (lf 1144031962022789206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4094107697) (lf 1026916379263762478) (lf 4094107697) (lf 4094107697)) (node (lf 8781695141208057757862) (lf 1022420479572934678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 140750240350270) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 6936768495413189017636) (lf 1204359)) (node (lf 11879653541) (lf 1135032459349426276) (lf 11879653541) (lf 11879653541)) (node (lf 15369543875) (lf 1116991671687888948) (lf 15369543875) (lf 15369543875)) (node (lf 1049465172316979368) (lf 1022408385884373028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476885643) (lf 3416479) (lf 7674701321951836094524) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1144013269854748702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 1135024762163740726) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510795824) (lf 891800696545394700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 1116987274648551468) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571348) (lf 1144052852273938462) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 941365585509941392) (lf 9150512914241415659596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347548) (lf 828750302298963988) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1288063580368977934) (lf 1026922978682372154) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 68723570810925) (lf 9371972904725949218860) (lf 68723570810925) (lf 68723570810925)) (node (lf 1761487) (lf 1144040757645852768) (lf 1761487) (lf 1761487)) (node (lf 3326231) (lf 1153049058291286042) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3293529) (lf 8560118003799113007142) (lf 1351813)) (node (lf 12550791339) (lf 138547391594608) (lf 12550791339) (lf 12550791339)) (node (lf 127008023109831) (lf 927840486801653812) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 1022421580829409328) (lf 1941707) (lf 1941707))) (node (node (lf 25840603766799) (lf 95666571690014) (lf 1153042464039993412) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1026922976333217822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 136347495825462) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131061) (lf 1153024868095590412) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1035923580867362862) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 9371756731943835041836) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 1026932872743518284) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884832141374) (lf 792721505414152214) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 1035940073541779532) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 963865983540707374) (lf 4228341791) (lf 4228341791)) (node (lf 1859747) (lf 1117019159479058534) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 855780696961564720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204817) (lf 3408231) (lf 7010609521500759752752) (lf 204817)) (node (lf 103915728511147) (lf 963864884028997662) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 1022421581634715708) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 8926396446) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409680) (lf 113256140750878) (lf 97318457409680) (lf 97318457409680)) (node (lf 100949364581849158054887438) (lf 8486430117691059191866) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16712130791) (lf 792721504877281294) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 98964972896308) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 8486340038001930223660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270018969750) (lf 1144027563506270286) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249059064) (lf 8560036930209727168534) (lf 17249059064) (lf 17249059064))) (node (node (lf 8412526040113556504708) (lf 113258758275150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672799) (lf 7600977388355065577518) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 1022421578547707918) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 891816091050360892) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646737) (lf 3506545) (lf 7010609525898806263864) (lf 1646737)) (node (lf 8707709976289488486564) (lf 1035923578652311582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 927853678659469366) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 720654015100207116) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 837764097751072812) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 138546787385374) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 1026922977138868282) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775456473) (lf 7674674275065304383502) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093812749) (lf 7516635141) (lf 4093812749) (lf 4093812749)) (node (lf 1548349) (lf 963864884700430380) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 9298185951520720978006) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 1153049058022850582) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583015338118) (lf 126450683084805) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926021685296) (lf 1135002771931267118) (lf 175926021685296) (lf 175926021685296)) (node (lf 62129454243941) (lf 1022413882771505178) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 1044942876427747396) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286731) (lf 3522881) (lf 1044943975939375174) (lf 286731)) (node (lf 7046766631) (lf 7516979207) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 9298194936729743179822) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 124806382223408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3252619) (lf 7674728341350577111096) (lf 1006739467)) (node (lf 1433647) (lf 98959670804510) (lf 1433647) (lf 1433647)) (node (lf 1663171) (lf 112157702848566) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 720658413146783756) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 927836090164428844) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 1135032458745249822) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412305) (lf 9150620990736868098106) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303956054201) (lf 8117504219226196017166) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1279072873453092876) (lf 138547391594550) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4094124085) (lf 9371909854331165917228) (lf 4094124085) (lf 4094124085)) (node (lf 14765605018) (lf 1135024762163953750) (lf 14765605018) (lf 14765605018)) (node (lf 3211535) (lf 936836693758705690) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3457359) (lf 7010609514903689986084) (lf 1597579)) (node (lf 15637881001) (lf 126452763590758) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 837768494254080052) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 140752723410980) (lf 893027) (lf 893027))) (node (node (lf 5167521805) (lf 3359103) (lf 8117540273311982485564) (lf 5167521805)) (node (lf 105015240155279) (lf 6442893342) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 138546787385398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958547) (lf 7231862344203410636812) (lf 958547) (lf 958547))) (node (node (lf 47830836387863) (lf 837765197128482862) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638441930775) (lf 7895990184446622285868) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 8486466156383682871372) (lf 14832836805) (lf 14832836805)) (node (lf 141304224653533) (lf 1044923084413141012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805772432) (lf 1135009369605242938) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021037) (lf 1144008871808729132) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800657) (lf 1144050653250650208) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490077) (lf 855774099891798052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3408225) (lf 7674728331454972461094) (lf 319495)) (node (lf 1417261) (lf 1135043454465704056) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 1026919677798645812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 1022435874480783408) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 102263641554974) (lf 1153049061244076102) (lf 81605370651179753903570950)) (node (lf 7583703087) (lf 1144016568389681182) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 1144052852273938486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 1153049057351761932) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 94564442882092) (lf 136901614280873) (lf 136901614280873)) (node (lf 12618104419007622332438) (lf 1117004865827897420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249067247) (lf 936836693490270230) (lf 17249067247) (lf 17249067247))) (node (node (lf 88255274414891845003001860) (lf 1135019265209892940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 1135002771930923054) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 9372081023002843512934) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 1044931881311469616) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 1153025970023153712) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1116987273641295902) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 9372062981116543303732) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 1044959921273897028) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 138547391594526) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1135020364117164062) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 8486466146488078221370) (lf 14027448523) (lf 14027448523)) (node (lf 1144050661371723990) (lf 990879888481943566) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3959676955) (lf 1135006071070359604) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559963) (lf 7600977387255553949740) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 1144027563506401358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326211) (lf 6936804516513626652694) (lf 3326211) (lf 3326211))) (node (node (lf 56628003266595) (lf 117656670437462) (lf 56628003266595) (lf 56628003266595)) (node (lf 17047216314) (lf 9371864819434403758126) (lf 17047216314) (lf 17047216314)) (node (lf 131407277777095) (lf 124805308383252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 140750106132540) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 1044949473497514064) (lf 548899)) (node (lf 3825606697) (lf 139646903238752) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 124807724400708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9597722763) (lf 3449251) (lf 8560226100085774745656) (lf 9597722763)) (node (lf 34637904994343) (lf 963869282075574302) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140427) (lf 1026933971449659446) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114718383) (lf 738678309214519308) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 1026915281966759980) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 1135033558256893982) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553310987325458780586000) (lf 1135009369001164858) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315055288) (lf 1153049057485979662) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1279072875734794252) (lf 918836587491065914) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107771) (lf 1116987273641721900) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 1035953265466703968) (lf 8389402717) (lf 8389402717)) (node (lf 3227925) (lf 140748227035162) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 1153035864822644772) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1135033558861054054) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1022421580158320678) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 3473791) (lf 1153040264614051902) (lf 112711552835723)) (node (lf 96218744414351) (lf 136347495350302) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301387) (lf 1117018059967332406) (lf 121510062301387) (lf 121510062301387)) (node (lf 111830139851395718072385586) (lf 6936768482219049484300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 927837189676056622) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 9371729710346070769708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765719748) (lf 9371909871923351961676) (lf 14765719748) (lf 14765719748)) (node (lf 140754468831452) (lf 8560117993903508357140) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198964) (lf 6862999539014284247086) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 9371981942711529554020) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440927) (lf 792724804620124198) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1153040263003439142) (lf 1368199)) (node (lf 33538393350157) (lf 1144052852877934716) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 1144013269855109172) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1022420481854636088) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 117656804573214) (lf 1153042464845299792) (lf 783705509597364358)) (node (lf 7583703057) (lf 1026932871938015262) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 8486421110491804434490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 720658413281001486) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 918833288956182580) (lf 12416393367) (lf 12416393367)) (node (lf 136351858458776) (lf 1116987273641377836) (lf 136351858458776) (lf 136351858458776)) (node (lf 135804250415303) (lf 963883576398102606) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114718399) (lf 140748227002390) (lf 17114718399) (lf 17114718399))) (node (node (lf 99517413531813) (lf 963883579015348302) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 7896044228741662457902) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 124805308317708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 882806692772347960) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646727) (lf 3457387) (lf 1153030368069730352) (lf 1646727)) (node (lf 130304812916909) (lf 95661135872030) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 963872580610506806) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413527748780) (lf 140751447810128) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805715085) (lf 139646432690183) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1035945568885194782) (lf 12148170899) (lf 12148170899)) (node (lf 16040730831) (lf 1026922976333529146) (lf 16040730831) (lf 16040730831)) (node (lf 13872496543863466164312) (lf 1153011674090078222) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102264984453258) (lf 112159112134710) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 8486421102795223040044) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987383320) (lf 117655261151318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 7674701301061115166742) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120682653817520134) (lf 1035945571099918422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358201) (lf 963865984212058158) (lf 4228358201) (lf 4228358201)) (node (lf 135805189808295) (lf 124805308399638) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309881) (lf 972881983854805054) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 140752253616220) (lf 1335429)) (node (lf 11879653543) (lf 125353251962980) (lf 11879653543) (lf 11879653543)) (node (lf 125907571876035) (lf 98962489393204) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835899561) (lf 124809335013468) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3219847) (lf 1153049060304551992) (lf 10403045515)) (node (lf 34637770711055) (lf 98963563118622) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458688525) (lf 1026938369496236086) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992464) (lf 846764700271607820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556974613) (lf 94565516541959) (lf 3556974613) (lf 3556974613)) (node (lf 101716973625493) (lf 139646433361950) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 7896134317226884448332) (lf 114912858316945) (lf 114912858316945)) (node (lf 1040507) (lf 7010456383720266088468) (lf 1040507) (lf 1040507))) (node (node (lf 34636696838159) (lf 963872583899070522) (lf 34636696838159) (lf 34636696838159)) (node (lf 499757) (lf 1026915280557473836) (lf 499757) (lf 499757)) (node (lf 2072797) (lf 1144039658134208608) (lf 2072797) (lf 2072797)) (node (lf 3227927) (lf 1153025968546758682) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3211609) (lf 1153018272770555942) (lf 565253)) (node (lf 12550774955) (lf 136348368306288) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 918833287546896436) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 1022418282294476848) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 139647037456389) (lf 1153030369411907652) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 927843783054671902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 1117019159478976566) (lf 130306155323589) (lf 130306155323589)) (node (lf 16510632114) (lf 1153018271025725452) (lf 16510632114) (lf 16510632114))) (node (node (lf 963853893275631750) (lf 1026916381478387758) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 8412526040109193527340) (lf 3825655861) (lf 3825655861)) (node (lf 14765555860) (lf 1135019264605683788) (lf 14765555860) (lf 14765555860)) (node (lf 2089087) (lf 720660612841160726) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 112159246516300) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 837765192095285294) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 9298276031209849946212) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 140748629737510) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3424613) (lf 7674674293757002055728) (lf 335879)) (node (lf 90673421238059478307651596) (lf 837764092583575582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1022431476971077688) (lf 7584194605) (lf 7584194605))) (node (node (lf 927837190347636870) (lf 125353386082334) (lf 1153049062720471132) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 1135019264605519902) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523106831) (lf 9371864826031473524794) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798647) (lf 720660612304289806) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 98965106982964) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 7896044227642150830124) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 113257214640206) (lf 14430036119) (lf 14430036119)) (node (lf 141304291885304) (lf 7010510428015306260502) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6641602578041397330052) (lf 1026933973798649934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705567) (lf 9150422825756193669166) (lf 69823216705567) (lf 69823216705567)) (node (lf 8707908163813707907236) (lf 140752723214348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440943) (lf 1044936279357980728) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3441009) (lf 1153040263674527792) (lf 1646725)) (node (lf 130303739076749) (lf 963865983540641822) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175202411205714526218) (lf 102262098051126) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584211023) (lf 1044959922884509788) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 810742499852582956) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 125351037239326) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 1135009369001033786) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 7305703364793423233038) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 4093861901) (lf 9060483126) (lf 4093861901) (lf 4093861901)) (node (lf 855787295844155546) (lf 9371864818334892130348) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136903762043081) (lf 8486529212276024311894) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260681) (lf 1153035863883120662) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 1144031962157006934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441185969646010416) (lf 1035923578652721198) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076843046387410583718) (lf 1022421579084578838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 936856485370658884) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 7010555471708161441828) (lf 1335431)) (node (lf 12416524453) (lf 1135032459483644004) (lf 12416524453) (lf 12416524453)) (node (lf 13758963909) (lf 1135006070465806388) (lf 13758963909) (lf 13758963909)) (node (lf 9150634525732254580904) (lf 1022413883442593828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3441021) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 105015240155307) (lf 102258474139678) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 125351037239350) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488242360368) (lf 936836692819181580) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 1135001673023848492) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 6641611587432091074604) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912791199888) (lf 9298086866831360507980) (lf 114912791199888) (lf 114912791199888)) (node (lf 14020088513050675347516) (lf 846764700808478740) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 1035930177802911802) (lf 10805772432) (lf 10805772432)) (node (lf 8389107765) (lf 1035922479812231212) (lf 8389107765) (lf 8389107765)) (node (lf 2089175) (lf 136347495825504) (lf 2089175) (lf 2089175)) (node (lf 3162395) (lf 747687708834709540) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1153022670817132582) (lf 1613957)) (node (lf 11745452171) (lf 138546787516423) (lf 11745452171) (lf 11745452171)) (node (lf 7896134315035445444742) (lf 963869282746941492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 1022425978875985968) (lf 1941675) (lf 1941675))) (node (node (lf 43433863553039) (lf 98964972404766) (lf 8117504250012521594950) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 1035930175722176542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 138546787516470) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566565) (lf 1153029266142167052) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 95666438012974) (lf 1677910037) (lf 1677910037)) (node (lf 8120639543) (lf 837764092583657516) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 9150611993433217990732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832075838) (lf 828750302433181718) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528894308389) (lf 112159112429644) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 95663954509870) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1135033558256975974) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 891809493980594224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335889) (lf 3424615) (lf 7231970450385677025328) (lf 335889)) (node (lf 97318390292621) (lf 94564442800158) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 1116991671688364084) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1044959920737026108) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 9060614174) (lf 5435957263) (lf 5435957263)) (node (lf 97318457376912) (lf 1026933971449659422) (lf 97318457376912) (lf 97318457376912)) (node (lf 12322920481182758551566) (lf 927843785336537146) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130775) (lf 846764700405825550) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969822190145161576596) (lf 98965107114036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 837764096207568940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1026933972255146062) (lf 1777753) (lf 1777753)) (node (lf 17249042680) (lf 1153012774138593302) (lf 17249042680) (lf 17249042680))) (node (node (lf 8412526040113757855876) (lf 1117005966346223694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216607263) (lf 7896125293534955274286) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 891790799799894030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326257) (lf 936852087324147772) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1384601) (lf 3539313) (lf 8560136028093227171896) (lf 1384601)) (node (lf 8707655931444491223180) (lf 95665028186142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 963882476215304246) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 7674485122781442850828) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 918828887084204037) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 139646433230878) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 9150611983537613340730) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 1153022669206519822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241296397) (lf 8926396470) (lf 6241296397) (lf 6241296397)) (node (lf 4094124085) (lf 8412679162496524402732) (lf 4094124085) (lf 4094124085)) (node (lf 1117012018962432152) (lf 1035945569556414550) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195149) (lf 792721505682587674) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 126452763508832) (lf 1384489) (lf 1384489)) (node (lf 175926021652528) (lf 1144009971320225838) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 140750643003460) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p38094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec16c4f5782560f640f48f56a3bf1a0c38b86d307b61cea240c485090200ba8eec7170e3a476e3ed91d98e2e1b3c33d873aa3af16d42f251d588f246ba8e9c7db0e4547461f08750a39f086c10a85d4a353191c10d8215235147362dc85bd03ed21ae3b7886b0c6d472e1798489090e00ba8e4c47f08f600ba8e3c3a70cd609f28e2c2f3005d470e15182dea3830b2c34c51bfa33622b28dec5bb0b7a00ba8ddc505215946e63688738903b21ec40e51b78cae140c23a80a9094d46d634c91b39136227443a51b1a1d221ca8d7c66d22bd46b633a91ab8e2e1cea8d4c63d0ba9469e165869ca34b16dc33185d4a34706dc0fe51a1847a0aea8cfc5b70cce457a3edd18d114d1db63b687daa33b0fd419647d78fae466e447885ea33308c414c5197845a0b1414c434f869e18da8cac42d0bc9464e07882dea3230ba41ad47398e2e1ce28c7c231058e0a628c6c8a91131462e43d87d8826b035c06a802300f204d28c4c1f50d1607e28c3c04f03ea1a2c896477790e21dda8c2c4070881460e01e8215035e076a8c0c0f5035145fe0278217054607d2058c03904da02c28bec10b0d6d45ee1758372a2f3152c35b5003a2e6400c226900aa2ef45dc7dc82131f8d45de10782111fad45d622e8459201d45ce2278459200145c601d8155010945be2f58465229917b62dc85ed0c9945b60d781d8a2d701442058479087d45a62db85bb0849459e7f584511fe5458e10b821504f93ff68b18ffd08a6403a8b2c6650c3913ce708844d1c250ab6279840b087d09161568371036a09128b1c45b08ae3fda86dd0db22c2111422184e9080e131a8b0c45f08c2131a86dc4f321b5457e11b864ca2bb05742389158a28f08cc8a34f9f840e08347cf514d809e45328adc211041a3e828acc04f043202128abc109024545560b7837122a71614326515182120554091514f846619b423e864ca29b07e401684428aab155435b514b88c245262748520a28f1a2c15c514580a211940425143a0321a54808514184da0b8289fc7491f9144f62dc86e10d6d44ee1399132a273042418b8122a26f0d9c0b7513581de067a899c039016144c644b87b8a25b0854896512f82b2069a896c04f035e07e2895c04f042e07ea3f9c7f3113a1eb2894c3d30186066a893c6630e61449638b86d307ba1d02440c46f010918ce44c876f0fe222041ad86330d5d189e313862d0d5e0d6c442888f0fe9448638b83d7224221a20d2c1a51615448e45487f0a243442439d451f8c1e16a228cc51900fa147a88fc50108ea129a88ec58d223714042d651198b12161a88ac2c321c9444e38b83d50d0608c439f910906bd440e19b83faa1bb0bac1904dab8b6e174a6b0c63f0e69350e3cb88870f1128a623e858690d31c5c1eb8167071608bc1af480791660ff43b2c76d100d06966e090dd1ac236fc0d28735222644520d2d0dd034a0e0c68283971b562e7a307d0e9108906966e090dd1ac236fc6a187310346069468281670b063e0a0d2d0dd1b8206941e585892206229c3b787ff108a16b42d584591c1636f45128a2907f60ff40a4820f01ca019c3bc876510d2183c7f286f7196a0cdc62c911785d61ada6a1ca270cd219ac3938d43173e3f9c0548ebd01de02e288ac7350cd2350c0d1858d1fc5444e3358397173d43e609581989b5708dc1c98c5905d6160c1bc4d618e2e43e46d588990ede229c6b04dab8e2e163c8738b9f07361c8439186c10d7e193c32e8c591b56350c888c1d5221f16dc21185daa21b1b0432f839d0e3d43766e090f91b821c5c86e8d05221a1dbc3ff8899221e36fc2c7837d0e421c8c360865f18b20e8c5cf510f86fa0e9462c83fb066e32d2886c8a72206370286ec37d21ba442c6df50fd8e2e443287dc71721fa1dbc44c90fb0fe61da4455910d8e7a1cfc35186250e3d43ee1ae86a921f5442e38b81670b1e43f43b788990e421a8c354873d06ba44264559107913a1fca87ec7170fe2229c1ae86ab0e79437638b90fd0fe61da486e51038e2e358287bc2e706b5069637490f71b7e069435d8dab0cc644063ae90e18b2e1cba0d2cdc121f20694682910121ee36fc6e086c70e2e1cf4453876f0f42440c62c82eb220e18fc334866b06f2350c8708b9ea20f440487b8dbf220b165c39a51039b821b1c38b873d114e1dbc44481a51a0a440487b8dbf22061bcc19c8cb4a207229c3b788530abe165c39a852f0c9e198c335840f1b562e7c2d981c10b91440687b8dbf0dd20e943ae81a318b20d0c1a68fd8834b43dc6df8dc10d8e1c5c1eb873d11561da43f981a521fb059c1be835f06ba08bc1738b9f075231620d2d0fd1b821b1c38b83d70e7a22ac3b487f302ce06941ae50ff8a0216a287ed0f71b7e165c39a866b07162e7a87bc58f21ed43ee1af862d0e3d43de6e086c70e2e43dc44c876f114e1cf487cc3dd196943de35c8dc10e2e0e6c39050f588d61882436c7170d0608b439d863711560d3e44e886c869b0d3c03f834ca1e71ae432e871ea1e30bc40fc50ef8ac61b2c876c6bd06861bca875c7ff21d322a445350e78cbe0e8439150e5872e0ff2871c76b116143860b0858d072e437e054818aa1bb1c5c4558d618e7a1cfc36886811afe16746b041a585d232d20d1c1a300f2069286dc40b088d436623a842d09b5186e03c807f05c1186630c80830c35) (ReplayFast.packedGroup 6 0x7a46bf8b0a8ba730145e285ff0bbe37e460085d31ee535fe0f48d7f02560cfc7b54f5d867e40fa642c13903f618846428dbd197a2c4c6048d8502563d72642c1fb0c4232145e1905305223c3c07490189ec711342894c858c424b725e2cbf1025629fa5dec1fb177a3d8c5e28c85029a450e8a18fc89ec72ef40fd8139190a2f165e28cb7058e41ec2fe8caf0b6e07ec7a9d0370bbe41bc2e9c443080e174a642cc851ea63d8a642d2e51ea6425c1948f7c977b07ec6428bbd25b6056c7e44bbd80f24b7c9728bbd0c061a545e08e7105223c24971c0cf1957026404d864c977b2ef40ad9018977b0b1c5de4c8583f64b7c97192db20f6393430186091956174c293842320f2164464252e3a5be4b8c30182c717814b8e163857f177b2ef486a8563177d4b7e96e8f530272054496d869521221bb48654f539ea6416e81b905b06523d927a9d2e50d2a42441948f76981f07ec3108f53181e36fc6058cbf25c607a40a68fb6981f4b7c6078cc31b8607a481b92e5a0a61a5482652dfa5be4b6c0ad815125ca32e43018fc69ea707ec31081391ea54b967b18603161e360c0958f649ec740d482c83291ec54b8e6df8c0b197e2c546c392e183d204ac7af52d789f211127a9cf5325ae4b8483d905b0c060cfc65c52e19b7e302c65f8b151ea2361a96bcc0f1b162c646618dc31ea304ac0f48f509ea74b5c96f8dbf181632fc58a8d8703d20cfc0958f529ebb07a47ae52df858e301c5e3860325bb0cfc84b52dba0f641dc376905aa5b34b6416382cb16594b6660582c317494b5e60782c71b914b5622185bb0d6d4b4e7438f1102e23cda871c6490d6d20a633d85e28e831c5c34084df0e82438c41452d1846603b407982b9225a09fa967c6b10e154b3604d80d0a597012c02782b8a59316dc2ea870d043e4aca963c65b0382094a962c67f0d9e1d02961c5bd0c92076c13f52c188ea140426f52bf8afa1c3a95ecf010522411295dc6df0ae61c3a95cc15b03514ade0a8814f0e1d4ad635992b38e161c340ae834aa56301b400f81daa55f3a64790817f1fe14ab676b8e7d02e23b22955cf8b1e96064477352a98af61c2a3b7c7150edd48ce2da867f0dae4aa244dd23311354aa60f485e2a1431c5485052a78d7e196438fc7150e3d4a9638a86590d7e1c7c44d889d10020fea951c6db23a11f4e43d87d2a5431f9c44f529f9bce373c94ec1711bf54a6e01d803d21b94a6687583faa52f08c492047218e2a1c8287bc23121ed491612e864ca31b3ca475281711f1d428638f918d2489426684c90a0904f21ec41350998b8642623f8ce9702e23e0a3b7c76f0fe14a56452876507f1476e38a91db0e3d1f460e087d0a52701cc948c071033d4a3e17a86b690b30bac1be82e3134e1c6411883cd06b51f8e42c887b0fc54a362c4853687ef4a041fb528b845e0e0492047d18d8616cc32d82c3045a0e442e3825310ae223c3e8528985ca0cdc1965287a3161fda711c1c11c454a161008e32a5070a84153837aa503448c3ff485f807600fc29a85370abe16242d4482590be223c4125231914e22a4918527f90f62162934c67b0bc11dd6443877500cd144e289926900cd44c60339131038549f635f86590b660c7c18e81bd06fa171c38f927b90ae223c44f4883854607da3cac8950f291abe44e88830d5d273e26b853f139d1e3644b878ca4f303fc097527782a204ca93ac3b9198d1f9e44787e696770e4c1cb8b3a910b223c44286ae9073221c41c4785912a1e12939c3bf078a31e28dfc6cf0cf613f42138741237e17823bfc8970efd49c64fc89fb010944c68988772a4df441c3f247778ade019c3bb883aa4db0c541d75269a4d21dd2935c83924d3221c41647bb910e1eea511ca2114460212933c0ed0109499687583f8a4c705740425261845e0e341af525f8412070a92ec58f0b59496e203852ea4b303dc0d380810a41495e1cd8fe2a4ab0bcc17891c8a3a31a3c8e852538dc21a1c3a852258db24892928c88f1061493e4278828a49b20243fd524b8fd2492643d8860a3231c641e89190a48f1c6417483cf06b5491645387f10e771c5c39d86ab06b5490e8918898a4831c641dc9190a47f03e4291923d81060b8291dc6b50c9948e68de864ca46f068c70d52358cae469a919c89d108d47b68f6889aa46321142d651c587c21a3c32685850912121c8e2837a904322a441051958b6a4652917c3cb23f948b6367867b0e7148ae07580d0a38b0bc48e252298c8e161a913c2c107f948960958332a44710b42f0522185e214bc20c802ea43f068c7f3521d8bfa1a6290dc72b0b0d447e2c686610152447a90cc2cb21c9485e30d822306a94856341873ea4270e64908c2c307f9483e23c84c6a41b11ac042520b88fa16542c351cba40e0de42c382f123951e7e44a879ea4131ddc03352078c96161a902c2210c411fbe42187eea40719d439c520190de18da8ffc12b018606728fec7150da21cf260ec32918391da63b4889aa3f7140c34e476f8ede226438f51f9847a19328fbc6b306f547d621184c6a3e70cd4200473f8e2e1cfa8f8c24302da0de28f7c07d010206828f6c769108e16b28f5c6810e7d47a638a865f07320b0c39191e787fa479644d889d10012136369873c8ed71dac42651e3821a04ea8f0c67523a71b4c39c42dd8cbe474c39c42d985ba)) (q (ReplayFast.packedGroup 6 0x45b2122c09d04891f6601d91508f73086c8b746378076455a302c091227507d602781f483ef013c0fb41f9809e07e20fec04f03f9110e0288442888f0144223444180a2110221fc051087d1116028844483f7013c0fd41d9807a07622fcc04f21e117de2cc8a28816f00e405b40b3807202ca0ddc5bd037510362dd840c824700ec09140d38096034a06bc04b01ad17d62dc85f8826f013409b413b809a04ea09cc04d0271035602580d4819f012c06740d18096034205ac039016902e601c80b88267013409945d58b6e17522ecc5b70bb117ce2dc85f68be316e42fa45e58b7217ca2edc5b90be1075e01e81d683bf00f40ef41db807a076a0eec03d03b9109601f84248baf1c5488645d38b6e175a2b3c5b70bb5123e01e92b08453013c8e641d3807e45a20e8c139197e2ab465a8c991786074c0e882290bf6302465e85a1088a3244845842d00f641bc0fd8c05209108a60e8848f04521684845422980f608a4310907a891f2f0c64c8cb5155a30242d084451922422c061842d00f641bc782861d01ce199c2e68ec1169a0934816422980f632120e8c64f196a326436a85b50e2a2f0c556897f027233041ef8ef7114e22a444c82290bf6159c0f085d3197a1ae42ff871d195a199433381d1190e2d34042886d180a123c83a45d3955a2f0c66083df1b7a3d4a2b3c8af10f621843ec88a711522264327863d0c721b5433f85b50e2a1794213842d192213f405d829d045a2d34333866d195a321c35f871d0b16328a114caad196a2f0c38a8cc11dee22bc43d8861114e22a444486d50cfe16d44c0897d2446178441481e30ba632f435c86ef0ace14fc2b182288ba72f0c5568cc107be3d4c5568cb50daa2f0c33f871519823bdc457887b10c216d42f083df1052078c7ae863d0c72488c64891bf10de229c454889910a6193c14486370ba601ec7b180e722ca187464386670b9a162c5a68723049f093c1258eaa8ba71c544bf8085019e185c0478cad0d7e171438e840f0b12124c2648c8683a732d464c86d5178619fc2da8cbf155a174c0e98bbd19821a4c1ef91d9114e22bc45888a910f6213c42288610f661ee42fd87130abe18142f2883109ee41ba418cca317862ab41488c0e8c0b32d464c81d3177a1ee42ef8bc3155a33041ef883100f61812418cbbd17862ab466083df07d6069c7fa47b997862ab466083df1ea64b7c55646078b2a47d20e9c641196a326436a8bc30cfe16d4556898112fa04e465e86b9177a330434983df23b2134c45388af115221ec444886103a6178437786f11052052429f856303c608a67bb905b1ec9074e65a8bc3155a33041ef91d91162213c3d988ad111e20c445388a9113221140e982290c0b07ec96b4229997a32d42ff8cad0bf6473c0e841d3997a32d42ff8cad0c0e18142fd8c990daa25fc0f085df03ce35fc14881d1010a2f143768545024e1ee47a88ca283a31c5411481d303a24b725decbc3193232d434684451922422c216807b20de07ec3a79049051e42a22e9ccb517862ab465f8bbd0ba632ac66083df1ea62ab464c92df978633041ef85b50daa4764457887b10c220a433f8f5d03c225fc1449077195a185c04283eb257a03a47fa4f6381b22f0c5568cc107be26044be83eb1ee242b40938f62a5bb2d348868c1aa0ef4764457887b10de229c45488530b6a1c5432c86bf0b8a477431b840f0b12124c23984c7190d3d761f590b2995716845e18c99196a2ab42228c91018610b47828e6d1956035a77bc3df2589174e5de8cb519321b545e1867f0b6a32fc4bf8139197a174c35c807b1dee18642db90771eba178c8d4c85b115222243778563194541de65e8c990afe328c2b190769ebb2f0c1488cbd19324b8c2bf8ca30ac63c2a77bc6d50cfe16d473d907b1efa4b8c787829120a6178c0fe885b005a22a42218889218e14fc3774bbd997e25fc5de8f5d25ba40dc72681fb225a07f40da807b204600b43268ef7235211e465684250b8641b296ec5fb25ba01ec0fd903f07e6302496b52dd8bf632d464c86d5178619fc2da8715155a422c6048cc107be4b14457887b10c2179421392d703fa009406792db890613f296bc3eb2089422e5e18c99196a2ab42228c9101aa030c2168f049def2f0c64c8cb5155a111464880d5018610b477b47618ec2004282dc0e51ec53d765de897f197a174c2bf8cb50bfe32b42db8f5d0dda473c8274f5d8b6e473c81f4bbd8bf62f0c5568cbf177a36f46048cc107be3d4e1f590669b7b17ec389855f196a177c5e18715155a0a441478c0919824b1445388b11152213c42287b31946303e6de8c0f1ea303a40cd85ab1e0a05842c482ad0b0d36f60d38c0fa0124b5c7754c098db61c325deccb5178607842fd897f197a174c6bf85ff045232b40e882c316991ee63dc80e52021174e3108c0f177a07ec09c80850ba630247a9907a981336f465e8b1318123d446c24f53827207ec310905b1aff32d42ff8cad0b6e3d4a2e9c13903f6174c6de8cbd162630249708d848ba7321409c81fb0ba62ab45e18c05207e1bb42bf904e980b32d42ff8cad0c0a326410880d90bbe0a440f38bc50dda35fc3dc81271e9d1ee64c0897d00ce1dcc44b87b9180935fe074857f1e1530164be82c30686070c5a68c1b03aa3eb25e2ceff25ae422a2e9cc85027207ec3108f5d0ba6) (q (ReplayFast.packedGroup 6 0x1cba885cca3197a32642bf8563202643de07b81a0a1cf32f45e18cb50a42324403d80ed018607ec3108eff1de63c3c37685df1e163c1486dc5490afd377e3358b4c891b2ab405e848d21ce32fc2ce8ddf21c219a429180f721b543ce3b585a8a1cf2ab405e848d194613fc5e18cb50b4233041ef8895116241ee3b5925c891b2f0c2908c9101ee03b40618eea817b02f42cf848ca0ef193c332871d190e228441392c0a0df08740ef4981844a1872300c10d02651236246918121b512363008cbd17862ab466083df196a22544558769115e49fc38b89810c7218ec31e864f091a32fc35c871f23ba41bc33383a1169941be65e8bc3155a33041ef8cb50c3232b42ff85c50b8e4344859907b0932092c1f68c87235e2d324c0c98121c232fa4c0c601197a2f0c5568cc107be32d444a88af24921ae48379077195a328c4c08c87219b108c6d550778d9e19fc2ff90770bc60a2483d506f997a1ae41ef8cb50c3218841108ca30ace108c64389818cba162c8ee4601a57602f20e8c6590e4902f60e880bd197e438433582d8817b074405e8545197a1ae409c8cb5178619fc4c085ff195a1804837508b871a31da837ccb5197a17fc656912b20de151465e8c99194615fc2b190c321e236aa837ccbd084e177c81f86ed0afe43ca4c0ccbd19323df44c08cb519321b548d485e0a0b7158c37749818a7e15fc86a497d8daa1784377853f1ef915161128620817b074405e85451812089430e86018cce0b622a2c0bd0c9e07448958cb519321b545e18aad19820f7c44a88af115a22ac92492510ed215142fd87130abe41bc2ef85430d4e1c742c78ca28a8b2f0c5568cc107be18f431c86d50cfe16d44c1897f0bc23bdc2138c9109fa03ac04283eb044a42ca05ec1d117862ab405e90cd196a19fc06185450bf630222a2ccb5193210b42da8ef710c6493c271847308ea302464382250c0e1872292c0eb01a902f60e8912b058232d464c86d517862ab466083df112a22b4928905b0bf61c4c2af906f0bbe079c0f185430a8a149487390f1088a17ec5568cc107be2254457918b193219fc4be898109061c3435884f70c9a36ac1158cad0536180406080bd2115439e5e18aad19820f7c1f590a8a0df0f7c96b505b97862ab466083df196a2254457924903a2326436a867f0b6a260c4bf85e30bc23bdc0f381e3085210ac648906f21ce02141128e7b1ea6416a873ccc10b6a03ac82dc48320b541be64c8139178625f44c08aad09f6439c7be90d11e1e049c09480df018241ba873c97f1306089404280f521b72f0c5568cc107be0fac7fa50d9845a2102735c0bd20dd07464c181d121b2377c65e8cb5178619fc873864f0cc619a43358619195a321c5a685ff045a168464c8cb50b6a1114648842d1dee11d473590daa1e7413c2ef90c2a1e3101c22150e7930643840e84ddf8db61c342fd8c99196a2f0c33f85b5155a438432786630cd219ac30e8c87169a01ec11685a1088a324406a842d01863bdc23a8ddf21b70d3c42e50cd8b423242249c5ff0ddd123665e927f196a19fc2da864f0cc619a43358619195a321c5a686bb0bfe08b42e28841092612342cb90cca1b32f0c5568cc107be260c0e890e10c7a19a46438ca30b2e1ccc2c3837d02c2444c63b83670b1a42c2845c127025241be3b08766a0b71c5c8df502d85e648827b2c71524f93d8e1e191fe9ebb08f48e242dd8e2a0b727a9c04b25c53d4616a92d08c5316dc96146278c52189a77bc6d524453b062c792569d5711b42914dbd80a2436a454c38f2215227633e90d8912f1c5c77b48958e2e4b12447c71921ed22360229278910f16d49344883809e220a43dc71924c121e601a925e90e31c5487348678cf2465a09ac04d0269213638b884c90b7055489c4857812244da42ac0f122810d7e38c835e8b8b16cc2e245e18b6a17820e2c0350389071e01a81c6838700d40e14413806e104a055c031015504c60228130825f0114097412d808a04b208cc0330231031602180c48193010c06440c78086031a0f6c04703d907be02381ee83d7011c0f54415806e10520e4c035039110c6024843088670124219442f809210ba21ac04908691cf638b873c8bc716d42f147cf913a1f3a3d1c89d0f45206e44e881a909f227442a48439152216a3d5c8a90f551f1e43887c68f7b21c43de481390e2219a3c5c8710f15202643888128f8b221c3e24797910e1e5a3c7c8870f1d1fae40487ea8fab20243ea47b590121ed23d4c8090f51207e427881e8f67213c3d947a7909e1e9a420c87b240120fe43d8878905f223c44647e1911e1f82407c88f10ad1ff63fe880e90331ff441f48178ffa20ba405c7fd102d1f7642187dc8f93210c3e447bf90861efa23bc89708ed1d8e44b87628f83225c420477b912e202a3b0c8950ec11de644a87c088ef206423b40678ef6019a3b9c77900cd1dc63b980668ecf1dc403340118ece00423b1c76300211fee3fd8809116646aa6bfc71723d50d6e38c835a86bb1c641ae43618e320d8238ec7150e391c9638a87248e471c543914cab8e2a43ca2e3c5b30b8d17262d985c8990b012c9664c0f809a49da602c04b24552f1602791a2977b08548c348a7809e4622058c0f1016121be2db91ce90db01448c24861846e471a429c04d23c520c634091b8855b01441564829842a) (ReplayFast.packedGroup 6 0x328c556920b0b2a044480b91cd0abe1c3c299830b02b2048a8e6c6dd0b56214497487650d7e473465686110e194bae2b185aaa5d3211c422876921d21c743128738a5c7068c7fa52778bf6109c2ed51398c2244e28dcc39f0e3d44e62ed85f30c721a2c43792e303e910ee64891b919821a0421d8cbd0d8e1ce44578827017a2ab465185a50dca44e465f910d190e11d428092c109b6030c2138bc30d16176c2fa821b0c0e188c238846b0b2e14ba89cc6810d8e1ce44558769115a20bc35c910b190e49dc6568659227149de35c8c0922da17ec8fac55f0ddd10ee05e86dd192246e466085b90b4a1adc93b92e9197e47d42b9843aa5d332b455686590d7e0f2c1cd8d7f25cf1f6c38f52778dba184438585490bb617cc31c868b10de49da21dc43b25754b960d981d6a5c706bc2ea52e183c2109c2fa52c38346404a8dccca30b3e326405e8c91258632f42b191b9197e443464385190a02432c96690e10b2e15fc3318157258a14dc96fc407087d46e62cf8c99194632f42b192530d7244f48798c8725be46e4968c59522da302421184710afe055c29b50f38b16442c28090f311454b0e651859f017a494c3708c910b724b0c65692d1197e196435f86b725be321c885850120f741ec45152df85c60edc905816106de31dc1c792dd8e3e4b5e921835ca5a30edc8868c8721c2165c35b866b0e660b8c5a6837d06c631dc117835b0fee207488f52c38dc21844961870b259b1a1c370846308e2176a962c6870dc217d42ed821b0c454b0e34386e10c221c342ed85e5043210fc203913d0bb20c2495a52b1847e032c15d527d884a14ba92bd0112012135c7755221843607d221dd2210876495a93cc155069549de0db81f4a4af4434212853502aa488e8be830b0245488635b855d021e478a8b7c39f0e491ff620987fd00cd41de413889c8843198c39740bd9946108465f80bd010201f48868c870b2e069c2c69016884332d46519221197a1b2435c92571932158c2108cc1245a22b4455882f0ed21bbc885916e884316842104f9b9ea613f2210d221197a328c92b8c990ac602f404081390d7232d436485b5155a324433e842d0842162c64390cd11133bdc377860190862222210c97f24ee32d433e8cbd0d72488c7bc860121a610842c18dab1f36064483b522388c611b48609223218949de041808100fa451423890c2a4af02f42b89221197a1ae465a8ca30b3e330491688ab0ed2442c92f8c86a443328c05e8081196a488464c81390af6495c660922d11561da492f8c870b1649a632e926187361c8a92fc41f0b2a14ba92bc57b0106020403e897f0db64aa48a281a72457404c804853f1e9d488e2808595190d488605e91f592fe1b7c2bb8083010201f4954914508d647d2900c6631b5547fe04b80cea3eb14d42ae8107026547ae3b4888aa3c7053c09951cf8cba164438e51a9844e187205ec0bd066a32d455691a9198248b44598765239a32fc2cb873306fa0f2c1fd51cd866a0f2c8e3c39b07f5471635d85ff0de146fe175823706f146e632c8caca353167c64c8cb50b423244222842d034640228d1c61b232f088c1a5518985760af411d81f8a30f05540915185847a0dca8b4c09701ad45968be812292fb406480986ed1fb115e67b8853f215d02f665a857919321b5465180bd00f201fc8b48cbd0c42158c8c284830b42330433d922d115e22b44559249105e1da48b28cbf0b2e181c2c3885312f9459665186b922ca1bbc8668522a30b32646518cbd196a32442228521085a4304863850122df43346435169994602f403f9169198245bc65f85970e5e198c30e857d0e2545be65a922d11561da403f857d257e1c4c359861d22da321c2c5865d22161c8c360837d1836048418e516d8b2a108c29751698b4215e405e85a50db64afa6dec7950ecd15e665a80bd00fe15e465e86210b3e16746518cc1245a22ac3b488ad105e22bc93f80790a4215d48b28cbf0c0e165c6de90e0a2cb1b2435c910b190e165486690d70dde169c86845798dbe15e4387497d997a32d465686190d7617fc4be51578cca47d28a8c6690e5d450604b8c04a1bf025c0684dbd8a5e193c656840f0d7617fc2e246078cc64382300ccbd196a32b430c85ff21a902f63038601194602f465a8dbd197e1684241910d1982321c91688ab0f46165c399872f0cd62d342c3858d211705841be90de9b7b04e43488ca3196a1684660922d090622ac3b48dbd190e162c32e910b0e461afc65685b72116193433388711699422e119823d21162d326decca3196a48b445587690b2a36f43278665195a1afc89cc58f0e3936f665a922d11621dac64c8dbd0b1e3dec86291378a7e16aa303c59d0c03328c65a8c910cfa181c66085a5257632f43008cbf21c2198c3348cad0c32146464385ff0a024342300ccbd194648b44558769115a20bc457924924fe1b3c35c910b190e433430085950a9614bc2078423195a19642e2510b8b16439e32e871c8c03482c86685e10dde109c2af86010ab943362fd85ff195a302633290cc8c0f32446518cb50b3e3264222842d0c0e32f42bf85632185181e65a8c91193210b42228ca32012496460481a7218201ec280861d190e199423e8606913b140444e448d81da035205ec48d017a2ab488590e6a25719a4398510b8b3a442a886c6690b36)))) (q (q (ReplayFast.packedGroup 6 0x22ac1f583650ed21a4499287229ac716741be8e1b017a0f749ad8ff5115622c41f5836306ca1da43b587230e4216b432786b90c9a1adc2aa82b30dbe402477584d71ac54e160d19344a6cf068c7b185891b9a368c9b3839b270a386c3d9876b0b5a3f9c452876527424e8c2d28d89273a1adc36e80bd02560f0c7a7819d1fea0ff409c813b01760fac1b282c100fe00a434881f905714e8e2ce8d670a0216546a553a186c602f41e18ff4a73f22648749360a73b368c9758dcaa73703bc05c5399829a04e29cbc0e901a94e56344864ca723039c05c53778d0646aa7b1c5971ec54d260c88ee0a3d30f0c9bb4f638b3e16842c085830b12068c7b187430e8e1d2405e83c3269236846b791e9025608dc7a1837b05e604ea9a4c1a3017a0f0c706939123d24d246c353919c1a02f411b91af06f614641798fed02764e449c9c12b1e8547a605e83c31c1a47a49a4c12b27263d0a8f4cb83073647a47ed8bf1076a08f4175837a9ec7068c2cf85a10b1202f41e193951b42355c6b785951a66197423a8ff50736355c1e1874d0e9e0f845fc8f6301861a143d887af0f5a209c3f3876909c61c9421386a9269248929cac0bd0786068c2cf85a11c363fd43a685950a3240449c8812b1e9e4e4e09d82f30d6d4e466a8938f8a0234a29c6d1e526994e2e4298f42a71322c49b39387a6c237329b3c8a30b124d9c9c2c39b03461d6c438931f1fce2e9c1d18c62a3ef0f8411e91f723a13d8e6ab8f6317f14e0e35c8720a7030dd41bb86b30c8a1d429bfc2e706fe0d729bec07905bd4dee11e837aa6e748249b953798d8e1cf29bbc12b0db24da29bac3371f994dce41d856aa6e319ac1d38730a6cf0f2c9b3536f8cba1c8a9b6c10d026d4dae1e391e8a6d30cdc172832ea6330f1c1169318a6cf22c4451873f0e7a1894351871ca6cb337c2808cd0a6c71b1c99e5361a6b602f221ec6890dca10f42ed535f88e2188a9aec1c10d86171a9adc3dd109948561ef9214a6b30e24447535784660aea9aac2330c994cae32e932aa6a7196432f8b96a6a330dc2808c3ca69f1da4392534d872a440a9a4d1d126922fe29a5c33f0de54d260f081e90bea36629a3c36b0d6d4d069a08ff4a68b0e6c7f353439fea3e3c1b38fe6a6830d9c7c7533f83d2489299ec71d0fb61cf299dc5b90dca1ada99cc65d1a654cde047802ea66b197c38e53338dba17d28b7c6c122dd221617286c111094cc60a58132a65f07542ea532d83d20a62995c65f16e1492e36b81e92466492c19648858b6a1b5c442532985d60dd2993c3cf1a21436634290d8a64b193c326532384860dda990c5fb0bc94c7e1cf931d8d821c82923c22f071a491a98dc82f0de54c66061868505354c5e09d8853021e0dd2960c0c30d0a4b0298ac6b922154c4e3258280a6230ba41ae530f82a204e2986c3d9079e2f52985c21903f54c2603d930780fe0682982c5fb0ba948e60b6816b06e248e2980c07d034d4bde3b487aca4bf05641a950cd883214ba65ac76b1125326603c85229923059c1ae4c8785d60c7263bc2750c99306e0a6813297871e343b84aad83aa04963338566817b02f465a875d196a330455692f7197e0f2c6518c1b0b12068c2c68c8708fa19a4905873502c20df40928c990b4a1b4439e88ab1166441c3b28c9118ee0f9c889835f1c1a2f0c1158ddf8d221932648c98312fe05b40b5836d074e46f45a6864d222a1a445e14125a416058423e8aad0b3a1b7c2b98c910a5e497c6bf841911621ecc0cd8199018604945e1855d088216e43458dde996b02f497b8cbf18361d0c3a387530b3e328c65e858903461634643847d0cd2482c96887351bbe16e465a8619219a38626efc6b70c9a0dac088809d02dd306e97b8cbf0b2e306c6608ca3155a0f2c9808c990b4a1b44241873d0b0e22ac45881610f461dac2d5855f0a6604540c4837d072e377c39a530198364bdc65f8ca303464c02981c73d0c1e16aa980ccc1155a0f2c2ce8c911afe22c43b585ad0a02321c23e85990cd2161c7f8873525f30d9c1f34c1ba5ee32fc65180bd0e861d243a9859f197a326436585630b562124417859725f243b460d52f9955a068c97c52ff88d215fa97ccff11c2e0ef497c52f78e3602f497b875a91530f5c45452fda41616540b6902ca5f708dc1b952f9a22e31da97bcca30b4232442c78ca307364bdc45188710e421c8c5a686c10d7e193c32e8c1b195a444464352f78f4e1dac2d685ab0a02157c643920b0b2a0584299811503114bd644d85aaa5e708f41f552f18cb21afc38e52ef8132035a976c23722f54ba60499132a39b1b1c97651398dba44e2851c8a30f4e062a845c611181110ee32f83990e3d02f621d8ca30b3a120c64c80bd197a158c8518cbf221a43842cb8c870cd61ccc2c38b4d0b1a422c3d488510b55428e21d859d1932158c35c858f25d102f621d85a11982167464c86d1090602f42dc8aad0dba1adc8518cbf21c2165c33587330b0e2d341be836b02c231dc1eb822f06be442439e50a39946163c21d85a1017a16e436e86b7214633042ce8c990da2328c55691cd190e442c44c90e925db0f2c39e50a3817a1b746608aad0d821afc60d8cad05d6184463b870d07ae0c1c1f3839b21454ba621d85a11982167464c86d125d216aa8e6c0bd0b721b7435b843b0b4233042ce8c990da2) (q (ReplayFast.packedGroup 6 0xc40718766a7f31c141aa479d90161e729fbc7730fba0b429fac62127e701fc2bf53f187623f9a9f7c46f08da020c040870b06a54fb607c8522a7d701e42bf53e9897a148a9f3c0f30a414df603f937ca7cb04b400581eaa7c70b7c11182250e254f862328444a7bb056c98093d2a7b718e432184cca7b319b49aa53d382b615fa6c0c5fd1b014f3689193cb8ffe0fea9dfc08300f61482983c10d181d46e607a930705bd459e07792b8a297194c9df445188a21dd243cc0f90a42179e04182de8a9f4d348f284eb8ca61b048dc44e5907e2012224c63d0c9609f20e4c66b0e69071e1058035008a050490441ab8afe1b7435b406388fa133202dc05b1f7a018c07c8fed08a63fa407885e680c7018c7f4844b08a63fac8a58fec80c7016c7de81c7007e018c7f6844d08b63fac7f982252289018e0d580631fde14ac0e441ab80c6149c7f7405b83563fac2268fed00b63a642258fe9097203cc0318eab1fdd07267908ff127b24f4a0d5c0631fde016c74c81ab038e11242a493cc835711247068ff322ce116c22b8fed1fd203cc25c8407084a146c27584e527aa02e2032c1110d6d016e03280a300c63fbc02d8ff308ae06ac7f4405b80b63e9c11080631fde071c2248e0d03923fac2258fe90b9e153c35b81b310f2076a2a7c6fd0c3e1b942bf41c980c63fbc0e3844903921bf42a7857e8393072470686b700b63e9c43cc30d06123f6c1fa8fcc8393016c7d382211c1a07247f485cf0d6e1dfe0d981da83934f6c032c0631fde0724032477d8622048a3b0c21503e910462e786228393016c7d381c7007a216c31b8fcd06320fd47ed405b80c63fbc03084491c1a09349ee93cb1e421dfc7f4844b08a63fac7f6805b039214a47f8849f030602ac7ed8087061e3b8435b84ed0bd2153c22241c980c63fbc0e3863700cb14a47c281791fe1016e3bf8fe927ba09340e493cb1e424f8410d8fb3035a01943c0877d0f7621e40e282f70822071c02d8059024618dc07e876101123e129f0c03b00c63fbc0e391451fd6112c2958fe8a797028c0318fef022a4abc9e585271fd14f2e051811527954f7e2a88136839307249eecff308ae1dfc7f441c983921dfc7f493db81464f2e9e592ae839301ec3bf8fe908a63fb40768ee1049a021c2258feb00c63fbc0e3806100ca112470685291fe2060c24f81791fb602ac7c287810c6e1eec17b830f03921adc2df86fd0bd2187a9e8c70906a145267ed872b1fe91dfe05185e780c63fbc29581ab8a4e4aba031c459089e3fb47f5877f01da3b8403184e927a1018e22c8fed0efe03cc74c80ed1dc2021c07c8fbd00f645247a184551fd200fc2278feb080e014422e8ff300c601842248e0d091612b425b8517087e110429c86e50bba179c2f5864d1f664f749ed80ab0356002c0d687811f4e1e5c2e781d9025e08e40c8802f0d6e04447c253dd848e09347d385cf036207623bfd1491e8611547f4844f1fd6101c02884591fda11747f981c708923834906821b0442089c1128fb31f4e3f347de81ad06524f7424584b9095a12dc74c824d0efe3b8427684410bce193404c80d08eff01840328291010e1dfc0f553dd89d214729e8c45d1fe611547f4844f1fd6101c22484250b9e3e9c2df84591fda0194220851d0bba17ac07980f91f663a647de81ad05224f428a4c44908b23fb42278feb08aa3fa42039148a7a309340f693d103894f6e03080650522021c0f6877f81561dfc3e1514989d2155c21f41c78892071c7f7844f1fd611647f6807922914f6695784b927af024405953d18ef21eda0e3c57527a23fb42298fe9089a3fac878845b1fe617ac7d981511e86055c79080ff02ba3f3403f806300ca11242be86230b7e173c7d382fd035a04640e387bf0f254f4e0ba8f84a7a34f449e984e922cd4f56333864d04c617529e9c57d27a201e403f84490a46188c2118fe9089613a47f553d18aea01e422493d10a423fb29e8c449089a114c7f592df1fd14f3e04380c8a79b15fc3818ff4a797114c7f6844b1fd613a42ca8518a793023c07380d08e7743a4891873aa78f20043ff910721d21cea9e2d1ab278744241ad53c1843a076a9dfd1b50e394ef62409394a7770b9419b8302a77303d4897520d807e4832006d20900ce1e644058131001a10ba9dbc82f0de14ed65ac839919ed4ece31291aaa76349ec2e246ab8d560d6a9d7c0dd1f814eb60aa831506a94eae04580c6a753037c76e53a782aa0c829d2c08101060d4a9d1c07b00f20d4a9d0c08106a543c622f90f0a38b1b3c8ec91c5273f20bc456539d835a070a9c4c26903b14e1e15380eb05ad44a61e9823122521fcc1af5367a4621cfa51dc59714754c961c983faa5e70bac7b1c37925e60dd251dca3b1ec61d6a8dfc65f0e45438e17590e306f128ee2cb8a3a9ac708dc1bb4a3f8fb61c8a51dc5831ec616240d193671ac628fc51d8da107964e1c9c48ff5115e22cc3d9876b1c363e3c92487650b5a16ac0b284590abe46fc1be836307fa0fec0728335041e05243b38785264a16946c384d30ac6372435b87130dba17ec05e8dbf246604ac064819ca64b16242d6859d1aca14042ca8d48a37f3f9c1cb8393174a46fc6304d63834616246b1839b1fce4e7c438931f171a0e8c6254d63834616047b18589270a358c2d2837d1c3602f41ee935b1fea) (ReplayFast.packedGroup 6 0x52e609181090b0d52de35887111c2a169c709852f0a661f64733ccef1bf605e46e74cef88ce03cc25c8522916b386467787031c2a169c709846f01e6148c25c852e8f9722ac883835c8b830e9c1d4866b0f9622d491b872b1cce1702766d21b1d99399e2db85b900ee01d401c861d1ccd3b363588c4f1d9933be70b8e191b9e37940bc817f1bf618dc6f348138c9209fc314807b00fe08840d48e188b8317044098cee9d9b4dfc0d48de50e2133be91481a31d99204e35885fb19de1c441df881326fe4a44139826d1c06381c2e18e0f08d2074c29584b927be384c34a8c4aa6ff313c95c52919c2e373c0bc817f1bf652546f345c186fa1c142e0921b1c3233bc1df937e9ccf191c2db85b9007e27fc4fc8a05099e17f44da8e771baa127c733521ba43605649484cef8b6e16e46788cef0bfa33ca9bfc3350b72385c6e783fb10021ffc88390e923b233c4624817926fd170619a837d0b7200e4139921b296e38644098e171c060fec2e0880310021ffc3f0910721d247646788c4905ce4dfc0ba83049027191c2db85b919de311c6c7881323b152de2db85b9077e33c46778cf30bfa38629f4c0f327d1529e11194a6a9671ac490d92b90e1d529e10f827ea817087c0ed53df9c12380c17e8de6a437313c89748b58f960e9c33588b519f23c2e3a990e0916b191c33588b502c2486c8704eff82123bbe04891bc9d9b38643818de50c6e14ca6f2c5b70b72365e040807f0c39313e03d80f501de18a24b1c66b21c122d61d4837d0b6e19ac0d188b5189e365c57f86c305ce0ef41ae87f724fe20fc2cb85b71b2e16e46ce86471c2e368c32886730bfa171434b840f09fe12642638d38916b1f2c33587530e5e160c70047cb8f96367a409c8ab220e4dfc0b085868f9716e42db86191b36364c2fe81a31c31183623785eb81f214822adc3b9251610de94083fc80b319d436391aa80ab011402a8ed480af18e431f82ba80ab379402480471e0a3bcc2ad85eb0bde0154385870d0aa2502a02acde5008e3bcc0248f050ab617bca03805527be3c2a02ac9630b7e10dc0238ef30f963bfc6f280491e0a156c2f794070bd63c3c2ee805900ae1bb430688131076015445a813692c710dc0238ef30f963bfc6f280491e0a156c2f794070bd63c3c8c18eef29663c2c3768963294e0bf40918ecca96b06dc17a54b3808e3bcc6f280491e0a156c2f7940727bd52c68c194a5229b199c6d5455b808e3bcc0248f051bca52c40fc8029036e156c8a68136a7bf05449ef54b1808e3bcc8968eef00923c14041807f29623c2c2a88443005604daa58c0471de6086477f821b1e1e01fc21b855f0dda1c4c4b182fd1d9a52be0838122886f01247828557116a10dc0238ef300923c146f294ae916b0534775405580923c1402a80590a7215442b58f0a886f10dc0248f0508c6117c29a4437810201247828de5020e10dc77f830b116910de0248f0508c6020c040807d086d52be09b802b280e17bc2214437808e3bcc0248f051bca10dc0fc8029036e22d62ad8136886f3c2c0238ef300923c140268de50bd617bca548f0f280e1bb409b88b5086e02122adc55b0d6d4536040807f229952b610c81f8a957041c0a58136a95317ac2f7870aa94f052c0a78ecd05fa3bfaa52c1af03ad528e0789132a943076c8c182210bc9527e178824106e548862fa92210bb552762b382211b552f76284850517b9525e9058595292d526e3368282a93305b4991549780320bac97e84190a6e52560ab8636a8531aeca14549381e203e426554918df61adaa47c0e923fd523607a92b8a6370f14426833f263622b2a45c6d32355077e10f81dea91314d42608532a90f0e943985485a5ce1ce277bc5b51ded520e7a08fdb2903065c76f547f907e4702a3ec43b23664702a3dc71d23d61bbaa3cc02903e951de3a9910ca8eb3f047f683f31fa1222633b85b50c062222a39c14f0271210e4218898a8e3228441f8696a8df1824377546d8cd2166c39a546b81220ddaa34d0e92459519e1e291aaa8cb17f433991c0a8c70fac1b95461a1d25112a2fc6ef0c021782a2ed1ab0c620d6aa2dc6f128b320bc43b54578596094a8e0c657238151563048698892f125c12b5453a30e1c3aa28c46b0849513e2168831115e209c26d544d8b42146243ec33f07720fdc945481f903e21f2a25c2cb07f1512633a86550a121a5aa23c5fb1811511633a94438d8e1ce2a20c22706a544463369110a87f11f4a1ec487084950ee1ee90f8a8731acc18d54378bf646ac165941b115d50d61e58807235550ce3d98198a863194c930542f83aa199c13e54178ca6505aa16c84f10e94ede9db88aca85711bc29054298c12171287bc15b21ed509e87491aaa84b1f5443f54238cca131c2678dab01e6185c30a8084a8430a1414081cb047200baa0fc58f282150762fe85c4a83720fc34c54198d820e2438f54178b1e4982a0ac47d098d504e2118536a8230e14391532f8cce4cbaa07c1a51b31503637e86b6a72b110c21f916b2729502e0a78701281304dca03c10f0d6d501604780e7226602cc9e480cf280711e434893d8a6671de43b344d18c3a4ccc31144c989a218f42645401898a12cc32653ff85e209041bc480d8f7e20329fec6670ba91f2e0a7821906a110d62ef81ed086a202c3e547798ef207ac14380cea7f7))) (q (ReplayFast.packedGroup 6 0x54be901860f0b5d54b607490deaa574db42c35529a6b650ec3d988b0aa4f009c015952582de161aa91c0912265548635c9484aa3f19b489984c8aa3b070480e40b5897202d221ac0d1019e134c1438434a9af1e24a6b479b868a1e6c096551b8c32443e332910eaa3306b40f5551788c60212a8ac4b90165544e0d18fbaa98703cca6142858df2501a13dc27b0c7e0a123cec1310f3a10caa88c5830a654f460ae93d0aa1f05741a9550d88e215faa85c1d7229a076aa84c4c101651e6e3f7879aaa0f023c07380b2a28b08848a253ab9a864eaaa82c8f111da0212228c04908a1540e0d982f4aa03004c00d8084a9ff0c2435b54fda80e303aa7dc04908061ff2a7cc46f0a4553de18481daa9eb089c30f54f3862a461aa78c3150fb153be04980950c99529610a94a4a75706449d548118806177c21840ab810e126c055477b81ce44ca209c44b080610bc209877b102153b61bf83bb111d53ae35c871e8e770efc117873aa4cb1b4c1e2833724ca46aaa74c3a903910a8615082ab0c991efe12680aa882311ac20841c3835a1f243df81c3058607aaa73c7c903dd539627a8c84a9c71114223807d004e034aa70c4f9087d537e2d284830b0d53762b98534800720249048003085d536e04c82a101a5220607c8880a9b30a940fb802501a5535e04580c4a9ab09f414180f10165534e04b91bc9ddf4a4c7774d458c923512a5cc04b00d20afc16f4d4585064f041404c558d2a384a629c5fd1a8931462db85b918a231543018c52a50b52e49428e24a9a30bfc9ce54cf81ce023c06753c18b6e16f49e054cd82ee37eaa65c1a91c1136062cd84249af716dc2dc8d851b0235ea2e0c66b0b824412a64c0f518b7054c0d44c47988e316aa63c153226953167048e0b07ea381a9d0c5b90b6e089c9d0861ea98712f405953a7869a4e9c1a954b9841a081c70e5131835a44c2a59d39f23b152be0be8dcea527006c03480b2a4370c5ca05516384460d4a719d16303f138a67148e49040638ca714c211040e38a22a4c4630a91394e03d807906a9313e040808306a931260918532988f17f462f4c338c6e01ac40948b5829652ba2e0c66b075217046198e53188e22d470c86e9298d22d637485b70b7216f49498c4f0352020403f815303b6187c45a8e59182f0cfc60b4c479ca630cc2e083a90cd617ec6238e092526313c95c81a91ce6054ca614c478b6e16e462485ff0686311a624c3431891394e61985c10dd20ea42db85b90cd6486ca598e191ca6363c3048d989ca719ac1d4921b0b821ba4a598e19186616dc72954b38b6e16e4113861f01020d52a05c5b70b7a502a729c5ff0c0636426e9ce571ca6126c6e953ad804602ca276c4ed08813b362e18e0e986752cc61993ad08da3b341d494b903a612e494854b9a9664eb41d486470a6e055ca5c54b39d9a529e3958e1aa75b30cc2e093ad010611bc23394c8a75b3b3433583a9186652cc2e086e9298e531470c86ed275a529c297859b0a45529e324866b03a612e4a538e08a75b386437686e92992074c2cd8533275a3822a64c6e90a5e14d439593ad1ce5531e2db85b90c31531670a8ecd8cd60ea461994b30b821ba42db85b924363b32a61c72b0a6552fe35885b90b76157427484409867170437483a90b6e16e43358c3324364a4c6278ecda57206a4040807f02a6187c299872b1ce739ec73986ed1cb530ce70d8ecd0b820e9c1d4866b0e561ba42db85b90c3252fc2a48e11009213cc70986e90c8e091c70c834d1c1230cc10981d30a5613346f3827304da00cc0a293df1c0e1d7434a80e527ee1d2461383bb1c1930ce7098e170c8e131c7078499068630ca61ac7490eb930ce2db85b9186a17fc61954bf9c26385c37486470b6e16f4040808308e211a41aa81db1c32131c7078e091c06170c24c834318653b3670d872b1c2e3b3470a54bd8b6e16f411081daa977088413f4c1da21a074a2e0c5c10e560ea43358c1d00e2313c70d54b380e201ec07980f90c51307633583a90b821caca598c1c8a9316e42dd8549088552ce70d9293296552de0d48e1aa6ff12d46fcc467084930762e0872b075216dc2dc85bd0cd6386c90d9293189e396c0d4807f029a054c0ed8df91bda389c0fc82fd183a38d277fc3291bdd3b362d38e129bd7191c67fc587102700ec77f45c18cd61cbc1d383a90b82204c9498c4f26fe06a40a98532916b38946f582fd1cb1204e3ae85b710263b34a5b85fd19fe1d2445a8b04a96f34343a488b516253b362dc8d070e922c3445ac3bd1c19204e2dc85b70c3238622e0c66b0c8e170401f803900e201cc26781a9007e01dc2dc85b700ea187401c803d1c2e383c7018dcf093e26e42e18e188b8319ac2e083a91d9a385c33583a9074e1cbc3a98ecd06fa16dc2dc88b5297e52f470994bb0a5e119c67794b71c32260440954b78bf652daa5dd4bd1c26191c2be929119de52eaa5ec5a71c2a1c0c70c8695297a381aa5fcecd0b7216eca0794c11c1a52fc27f85a71c2a1c0c2bd85731c32110c70885df1c0a190432385a507d20ac427e54c1877e0f2c56054bf9d9a384c8ec88b111661dac3b283fb07fa0cd416094bf0abe16baa5fc6b10a5e1c4467785fb102552f61369290916b22d42fd94b70afa1c1c948827304da381ca5e852b19de4f7c709869518c552f632394bb8a6e) (q (ReplayFast.packedGroup 6 0x58b602780510be958ae325827e8ba7174c49b562983d61f1e3e38798a38f0b1c1fe4bb18786471a532ca65058629fa59ccbb105862ce22f1c6730c061b242f15627858e57c2a25c43b23ca512a2e9c6670ba518be31784a6ac4b180c36486f0ac4719942e9562185960b1c590544b8732512a9d6c07927591f8e3f193baa51f00ac016928eac3f140c251561d8912121c937802f2c37072c18d5619877608c41af42578cb649fc3e9961904ae103c05184c8ac33196c2e2561787724c423f1c7e30b91582e33b960aac2b1a44241864cac27509434e5611810201fc311560f8fa6095ab06c6510c121a5ab05c5030d2d50b6a14942d0d2d458e30d9162a64319e48c5883f10ce4c848e047d785321f5c2f15609a31620fc14c86992643078499043f784620b1c1fb835aac0f1a1c37085e4ac0b18f43258282ac070b2c2ad487d859621f2b00c2cb07f957fe9e6931083e708ec0f981baabfb00f401c827aabf707842f2449189221a72afcc027005605ba6a0c6550ca23502a2ac65128a957d6afa8ac507762a0aafbcac5070229a2afac3bd078e2f62af9c3f11fe157c61e383fcabdf02a43308256abdb0f041fe55eb80fe01e416b55e988ea12a2af3c3c72bcb3e1479081711d31578e3308840abc305f40bf8fe2abbf2c541638a82abbb0e4c54d55db82e63e02976c23705d60e8c1bc51fb87464bb2632c67723f518060f48600983f307c63283371985307e19f8c1ea4bf44bc03d925eabb30e5c53455d787c2575611e8376aba736cc2ff8dbe9b8718246e155d18962130c326537b87c24deaae7d4ef01655736a6a80910505572e07880b8ab93103c26355c7872e0e4c59e55a9ab523f12ae2c6790d31570e30895c18dba1792adfcf7f02ee3a4aad4cf1b02ea3dfa606c5fb037a1752597cc0d165e2e9a633d5a918ce0cdc662551d87225472adec21903ed56ee0799522ab730874acb55b78bfa371aadac6510bfa5194a16935cab670adc15a869121bd3e6e32286490c963e6aad8c151026d56be11282e0981b0b2c1618c0cab5b3f4c1f98fc2ab57180c6d7409f813e024426655a986860cfc61055a781f20b82597c2c7165d56961b58586980b0adc60282beab472a141e08ab290df21bc0fb55a1ab420f041e18a828c031b2433986030bc6180437855a195620f1c5e3559f8cae095a60fc343183d43d62ea90f50acd567633382670baa159cacdc46b0a8956661a9831eab2f03ac17055958ace52740eb51d7a492475aac9c091016d56468e0958f90d621caac6c32d0532562e8c587e8ab1349fc41f85c704961a62ac3c5fb0d31561611e917aab0751cc09c814b0639560636990e9224646ac3189240aaff196435f85c6aafb1824ab1557b85d647c40b591bd222d4ece36386b910021ffc3b490e927661c7aa9ac6792a6955e633684ceaac71b34ab1557788fa46baabad3a7063555ce30493b7a76e0162ab8c67507220b2c93252c787220b0c11692c6aadf0e1411892a724864902ab6c3850e3e226489183bf0da6490431892e6aad7119421f521d858e4872a35c6c30c12559aa2dc683058e201c39f47d5a8b61a62049c0b7012651aa2ebc39d045a0b142eb92c70faa2292973d2e723554d66a0c924326b155a62fe9232870f0b9c1c38c90aacf0ce436686f0835716e40d553bd8b724ef2000c045000155963299564aa930894aa441c38416070aa7dc44b29f51e6e0a0879aa97301b4a5c531b8d8e4c6a444c6d511114f562db93d4a5ab014496a47fb8da61feaa9cc6532a7154d632995348e770e0439d55218d8e5482a45c1072661513e340944ea7eb11c49fa46298c7618a2408c67529151efe07087be88af115c40840ab81be02aaa93c4872a4d534610094d09ddf00e477754d981d65362134c0f104d135861d28d60a9ef087ca7b4411844210429e8c22727a14e76100939ca8531944a144d458c76351277bc67d1ded4f3e06d93cea71308749c453af81be4eba9d4c0e527514cae329932aa6a7194c9a9488d827e2232443c6cf110d220e10b888290b700ec42d485584462152006c0e700191dee047877aa9b703aca6d40558086015296fc45f25bd2ef60d78bbc90db117c4364829807a20a23fdc3d10ff64642a76c37f058e53b294ac395058e4a54275526f85de49baab2d2e72915558e19f86f0a9db0eec1fb94ecaac349344528720aabf0ea4398555d8c4a18b49e252638446498a134c21d04d20b82aadc46f044a188a406c45901ca1d9a20ac0f30171071622b85c3016644cc2458247082a20340e2555988c213a42224131820604c2006c08f27921a4406740038dca17ca000c00d000600043cc8130aaaf01140a18774aaab36ac0ec41c5840e170c0d681c4aaa70024064555181da13c486f554f8d2213f2aa6c0f12a45552e07591feaa934fb48878622aa8f03cc25e93d6aa8b4b1430c55438c72191413e40b581e602d2440c2251101550604f809d0c9954fe07b8522aa2b03cca8a526f85da00ba2e8c5d108491d860d7876086670ba4199926f06b521f61c0887caa7b0bb41778480aa7703ac7a944a388ea128aa9cc2cb087654de8d9869caa6b0b1c34c53eb88c2110215ec07d27d50ad615e864505690a6e33c829aaa67198c39a4d619ac245ea3dad43b0f6a22cc892551faa3e131aa98c8a124fe1722a0ec6512839) (ReplayFast.packedGroup 6 0x2afc66e44a399e231d46848d050ca6163c28284a30b5a333c4258847107e1da4b7e92f10bf6567a683d54100ca05ba251ccf10a0231d4684865d24ba128c4234cfb8212339e04b816e996b1da49304c7599e23414ba3974d199e5d2427f8c750b3e1d4c6738d0725a21b2c2b18cfb0b5e32d4a374c7598ea5d2427f974d199e5d1c682859719e2342c2d297510a66157c2b9952f0d8e341aba8c5a5277e51b4334847d2416165c08494f102de0244267841f084614ac30e875d2e9f1b7c3884c75ae9a333c55fd20b02c2341463a8abeae935d1cba68ccf0346482c0b086691a0a165c55f809f02de0424299974f18eb1674ba485a119ce22c468587b3287631d2ba7c11119e233742828e1300ca45e43a185a4ae9b34142cb8cf10916163428485ad108a43a4ba4974b8a32068c80657498b3a339c2d097371a155d1e682859719e24434667858d0a12405c8679745a3de54fa9bcc34326f15d0e277864cae83103c297537987964a649bc573f81ea0b82b9ec67505960e5ca1a573b8cba164439157398d7e10ea632c2cb18c95cde3689202ae6b0f24a2d559f981233ea9f2c5050ca616a4612c89b0e392d76163822d2b3d206e3b487228947162c40d87690946447c98f92f1081e2d7467d8aad184944c641384e28403080489847978f2e1f149f25733810e0312b98c26d2a995cbe13394a4ae5b04e409986df280d5cae234803f009603ac9315729874e0722b93c3c307f55c960a98636ae470f0c54e4101828e04045e157218f220462b8fc66b22095c7607882e0ae370f0c7e651eba3d65a02b8cc5b725a245e48b65717804601e409157158ac643ca6efc23d1bbd18be3178696addb55fc93d92f0a79b1ba41ab833f279a0ee4b7653cdae2a5b341c1833f07725a0c9e64be78b1a2f9ab8ac6e9220319ac88057138b2e53a29e6d3cd251629aab85c3852e1558c6b18928aae23158c9a5570fa34a52942f2570d8d724d2c445970ba20e1da4920862d0e3d5abe2db96aead3b1ad4b4e5647872e591aa4bc021292d5b062db91169a83194c6a0535d8cb64d72a7bc1b329ed4cce0239332886b081c21a4c0d8bfe36d2603d6c12c791bd65f98c07085a2fb2181c7e1105e0c0c60686f4ae1318e4398565f8dc2597ab83c3cd14fd5c163319654ae0714042515701907e5bf2b7fc65128b31824a3794592dfb19dc2828696adf719cc34b56f9a80e04cab7bcb0f0c062c52b76c75907ce5bb2b7ad1072de708c41ad4c658caa3192b06c6770a0a583296bc38525ae1c82b66c3832d995bc611a81f4addf101c21256eda10a497c7fa56eb8a0a1a72b74c5090caa1a728a7c5b90d16453ab73c5051a9147d660484230bf647d429756e583aa5352b71c16124155b8632184ceaacf1af4ab356df8a125b762c685acadb73fc40c18e98a8df1aeca374d1b8a0a142468d4c2d8a1230b2b6cc5970e655b5e2348536adab075413d56d3881e14daaafc66b2abd5b462b185a8865f0cfc19756cf8c960ae25e1cbc302315b361e8833f2b024f2a61ec68118795a1617483d12d095b2e12d826b0c995b260bb8ea4ad8f2adc21e8abead8b161491c56c38d224d5212ac22d058a0952087c10f02755b069218724a85b1824a1655658cea5592afdc6870dc257eab5ec6392d795afe329871cad7b4f6c26784670a415aee179816b06e95ae611787faad6f00a40b7527788ea1a5c93b84daa3af501c09d4833a3ae20ca28dc46f0a355ad6119942ea90f0e948bd863f290d5ace38c822f2bc711d4af156b1843607eab57c5b90c3239ea9e2c3d50d0608c49e256adaa8205bab55c16707ae1f2c8d556a9858a1a62b53c64b057521ae342847510d55a963228280a8bb43a4891945cad471a0439c4d19899a34626c7c6091b1d5a863288840a9b3085ca6c569f842e0b6ab4ec5b710520c6ab4dcd371ab6140c6d05695ad2a30c2b4cc1b30d6d43ee1df90faad2f059cb0c56959896140c61d5693816e564c04a8586ad230b2c39d87cd2bdd5a3e37186b6ad1b0c3435b532d845a0b0c996564d867e5932b45c33f2d05353e2818d4ead13167c672537787924dda98cc2c3263159ee3ae8732acd759ac5c682c317f14ed6b3d93b481df03bc8975687a212585ab42d55d2ad95a0e1c183b902ce57fa973c6750ca64b9a992c34326495a061cd8720acff19d4a90567d8cbe0e64973567b870a0e045c851f98d1e47e2af8c7652be159e60b6816b2379179e03e85e6acef1a3c8a7512982ce44a2b3ac1671f1d590eb21837aace70db43265561846255849205671877a0d6ab37c2c3177d59b61de835eacd70b2c1638b289b7b059c7c1412f9b7a04bab28c3a52ca159a60be8e8aaccf0e9c97d5665972e17fc5cf566387c24612b30c2c12ca5597e34385daa6ab19ac2e09354acbb0b1cae2565b907e212a8e3c3bb10fe1d948e356598cc6159ab2bc2c70cf21a72b2ac03f007a159ab29c3c307fd59461f09584ac9f03a47a94c178686305a9a5c6cd269559361e1964b8e923f32b24c65f08760b0c116960f1141591e11682c32bdd5916a7780b68c67059c0c54627870a1c541dc82e90db2189c319871eac8708dc1da5641a4de1adab1fc38502ce4b72b1ec1672c2d58ee1bd837705d60ed2b1cc1711d4158de5ce85fd174158d636e85daac671acc3885631a48610eab17c3370609))))) (q (q (q (ReplayFast.packedGroup 6 0x664686886906661eb45d180a90b1a06646868b13034628ec7504869ab2602dc2448d930b0d1eb60cc8d0d0f5a47ec65e8c5f069a0cdc58981a32e351eb60cc8d0d0f5a30d49b847ad876e372465e81991a1a1d7c1cd975518be0ccc2c6938d171d06663d68dc90332372c19988a916251eb63d68597033222ac8838afb174606646e5886916252bee335875d0e5d1eb60cc8dcb15f60f5c589429da44a562c14e41999626059c589859f1b0a32f409583cf03321eb488383832621366e280858b219d364e51d8b129ae3019c3ba880b0f12554c2184d598cfe4a1a69ac68321412e3e3918b8f0e4133d63a48f4e989b033c8ff9322971f1b0462f86bf1b62197c32e8ba32222351a57dc84d1979258e32a8679058a584caf74333af0a0cca1afd21319ea5d44199c3331b4a484c67a8afb1b4e258c2cc946d06fa482c0b097891156441c1af835d045e0b9c5c794e91899258e6cf8afb1b4e19d469a921319ea0e0c4b18b8f045e5a424b1cafb0eba0ccc4b18da4994b11842214afb8b3e35c4652921319ea5c7c3d98afb02ce43e25fdc6d1235521ee16082b48667484c67a838f0ff6409c5c7865f06662fec57d81672ea60f4c926887b114a364c39185910b3e4f0a199d027242633d41c7871b06661c661d8921e8667484c67a9027171e08bc32f8afb0e3249241994719871e1fdc45096710b6b1aa438f43338ff6167c6b8921319ea2bec0b39027171e08bc1c787190e8616846ac8333232a366c2da867d1dee578c2fd8d351812364cbc2887aa32b1fec2cf8afb0d1e409c5c7865f242633d41c785e50bea119421f95270b121c8c44c9123248e3292199d21319ea078465283cf0db204ac19950998daa4652813d21319ea0e3cbc690991a6a16448138722a1335e349098cf5071e5e1484c8bfb26b23134bc5954aa1331fec9098cf5071e59dc2db90991b255e2e44c91232f155e3632e8d350cb2364c3fd96a18b3e4b42b20c64709125902a7cc5b32d4112ae07994f8894b12ac31584a4aeff16e42db861ea3230e04b0047fba42633d48c8862d0c4a369c1c287fb194946469098cf5071e369c9098cf52ea246429e1d2d11a6946466d3921319ea4f0c3188ca52322493445288b321f955b635f956ca787369c9098cf521424f0c44c90e92efe46aa9e1d21319ea08bc5c794192f1a3132850d0a12f1e1aa49e1578fa3561a8c850578da42633d41c7954a90230f44408578ba52e3292bb9c3bd070d5c7e65287f9242633d457d83832c79583e329871eaa974a9c3918d930b22444469a43618d520d829bac3bf0d554a1e1e6929703d24a1c14c536b84420762120c2f104820dea909d36b26ea552c90995d72e3e2e3c5fd82c305b2544a9b5d71f072e2e3a909cca52426313419b834d2a96068cbc2971f171e3f341f08bfb05860b647dc521386fa552c0d18afb26ea5c7c5c782eb074a4dec6d28bfb0586484c16c8f7ea4275c7c5c79785058608b432f936b242605e4b078804aa97329457d971f2a962e3aa13c68324265dcc3ff86a3284d4dd6652971f171e2bec9ba954b9b4e1b4cb9e8d9ea6eb5c7c5c7839703464dd41b3816b07c2552a9bad78d1b4e5e14b8f8b8f194a068c1cb8fdb2f1636941d28c4d069a4dd2bc6cafb2f0a167c6b88ca510a604acaf5c1a31e85552e5c78bfb0586329457d8fbb2bd6552c0998edf1e82030c0958d590b4635c2bc4c84d19495e1665283c315f5465633e9194a60b1ca49828698a90b1b44a42571faf0a5c7c626833719495e16b8f834d2f1236941d3971f2f0a3132bc5c71b0e6e1d647fa55f1858e57c44525789ae3e31346528afb1b3e153e1e1854ea2df164432e916eaf0f0f0c9a657858726068c7e5529587824a52b8fd78507465c7abc2cda50ebe0e6cbaa5783812200babc0c5972cf55dfe3698ca48edf1ab435386310c4a1dbc1ad577d87060e6c68a577b807a00ec18f559980ea00f401d80732b3129461658a50aef3142432a965689cb13941fe5777808e0802bbac6c92dfd5c361c2970c90f70e3443d9243254d517e365842d0cfa517a952c39b25494c0e98188a4aee710ec8f29212aee33fc4bb7c749202d416e365905aaedb19fc2f050d98b664362ba9c22d02ce0e2cba9576b8c96131abb4d06d0b86408a8e3c8a50eca471c63f54b38bfe52caa2fc5ff28bd52ce1e294b32ac51bc633a86c71142227c44c883f105e43a434c86f107e60162bb3c59125e15d961f792a6aec7082cabf5761913243a4bac575f9a1e5b3465f50d98cb64362a3fc6810d062f32a22d47f115d4e7e3639445273e51babaec8ab0ed25d6e2c792f0aeb30f1442657578fb61cfabaac3a3243d5d4e1e9835eab9308b41a746ab8e7e1cf431886aaa1334a9c813c89922462becb1e8ca49067426481347ed8b1257223d2c81d0f491ef63de87ec8a8f20cc2a3575187a23292ba6c5fd16195d268f08aaea5c34b842a357478cea1cfab42c2c50535567e2fe96faa8f71414b2b54698bfa5bf29d9c6d32d094c0e3b291c7867e2ec26dbd1c72a69342e1cd833f1a134ecc1fd4d05a8d22262421c6c90ca6180ca3d45e38ca6178c421871c99e3228441f953499bb180c2fe8db6999f0f2c981451f8a12147a63ac51920212afe2318442894733c463a8d090b1e34142518ccf0a1247b46788c751a12505c68244a38946) (ReplayFast.packedGroup 6 0x4b3c606ceb90b6e16e40cc8c0d1b8139b62db85bb26fd398670285df1c3139369d08e7a9c6b1ac435a84ed282a11a42dc821f02ba0d4c2b992d528d216f42db81d90b82502c18993ef235239ec7308e351cda177c7265415a8d2087c8d486b10e1650541a95469843e16f42db81d90b821d6aa2dc3eb1c5d513e32c86bf2a624bc2a21c5890a65150e0aa8542a84f05743838352a7df16e42de94aca74338d42ef8e6ca2b30e6c5274f51931a28d40f4894889db16f42db84ed043e07642e08ead8eb648da726c39b1b8d36ee2db85b91b7513b6276863b1c9a44143ad84ec9c9b3934734c72b0eb5393629b852f062a1c1c1a644eda35216dc2768db51c4f39ec73485c31c4d13b627685b90b7a088c0fc91a90b6e39ec7348e271c6a3ae42e192cf1b5e177c2a48e6c98073b3470c44eda3521ac432086490b6e18ec2dc85bb1cf639a47138e4d0b8628846da8daf1d5a1a5416582c7259e39c45ce8c0302ba4fbc7a891591c6a0ae42ef84ed1cd92e9e6da8ba718c5426684c8698a3534e8438291a91c35506e5e483c3150950560ac8e1aa35316dc2dc91a900fa44ba9f2d5012265369e2db85bd1b4d4f0e703824b1c154ede3b492a6a6b316dc2dc822726b14e36a448424a6b311ac30f53239b9e381c1268e02a50f0a440ce52679c06382417c8e0aa48f4a746f342d780ea01c416b52138416083c70f4e559c56177c72a51ab897210928cec3992c9115462dc85bb0aa2110a8ccc65d0b161c8a1cec39d1c4546562af85349d9b3b34701514589f221b26ddd5b71b752e8e1108ba3214311c4268509990ea1da443b880f0d7e4bc42e285892e81375e7138e4d049a375a6f6ce271cb60bf46f6508f843608a2813c1a91c0d403e2db85b91ea701f403d861c8f7b0d143de939c9d7316e475c4f0b8b6e16e4b1b4eb99d5a18242fe8dc49d5b16dc2dc95ab1b71372e34a8e4c9b931ac43ad870c9b6316dc2de82671b4f08740ec4c559c3231547034ba783822e9a6d2c5ff2d5d361638784711301351e08694d2935b16dc6da86b51c06170c707852b063e4f7c63149a98d6216dc2dc86190436267638784710c39265e23685209323180c588494d9f1e05e475247398e723ca2494c46d24cd210e7d68ea5049a3f2239cc17f1d491b261e482c720cd1a9eb2183748c0f199c30885d48be70b0c165893e8be33fc43958fda8b5315cc3854543862a0d2a28fc89d104a3bda26cc6b910850a562a189a9052a264c2af859d090616844cb89ad0da2147c2ca89a30ca6480c33a88af115620fc2d486390d1213bc26384a3084626742fe84d88b53268c028804f009613f427f86970bf630242f88d471339147e4cc806900a2012c03789910b16147c29184fc8a3f19c439c851f1345150e14a8993003a006c24185972a490a5614a84d31332157c30385f3135224a435386a30ae636944cb86c90b522124422925121d2150c418842d1b091b264cc858b0d9226422f9c2950c0e2664028804f0abe198c2b989971b4a25342c4872f0e061be43a98c090be626b44c884a308ea513a4a6c94d0b51369628289a2929b211487488311e1626b2494c29509a626642af90f313221b249f289a28d931994034806f0b1211f42118521098d181e14a89990abe2694494860713521ae487989911812108c2fd86c90dde222c3b4858f263e4cd44a68aad11f91b2636386c91b0b26b468684a292db3b0c7cc81711e6524a603589a500d201b44b6875d118e069c1a9964c8927163487f429589a601a40378521133a26642af8d8513521afc14a89a51252227c44c882f21d2364c4d68d0d09461b242494d938d02510a494d75b1339136632c86bf109e1da42e292f1081e1624a0a4295933a36144d486590e2a16cc4cc8051009e012c4d186770a0a364c4d68d9f09461b742f985f50bf61c0c34596fd1e124304826892910ea136414a834e9b3f196491685fd2e0222ba6c9c999134614146c289a9133a1964036806f1a1a128c30e85fd2dfa434443a87490e0e1da48559765211d36164ce899900da01bc2af8d85135a34342518d931346187428285fd21a1364e68684a30ea6268cbba89a49b0b26742af8d931b3e36946c289a49b4b2664035806900a2013c38180031346069c25185050bfa403a6cfc99900d60144027806f132e15fc41887030df222bc2f989a3107e128c32894689b2726746cf8d931349367e4cc8051009e01b40378573221a265c4c890e10a0211d431c84d10be2513c2514d938abe36169cf89a29a8f17f42514d0d8d0e1b84b1647d5a00a135c80646f18d72194c33a86c70de234341f783f10fa9343637886b90ca619d43638059276e22bc1fa941a8de3194c35c86f129d5139616384e52cad32f61c9945a98bf197cae44ba3807a4512589cead1d7208640fa4afb8da60f149444a398792509a51bc6df0d6d21a6395875e90cb0a847a947eb80a2545a3b6c68505d20ee436c81e92132217443291070eda1fac94b919d233106663d68d4703323434199886902c22c4c0d18afb146e372c3ae83cb202e4d042c7912b1b9128de4348a3714720664686816d02d646f43d68d4718be2e8c57d81a30ebe405a62fc869146e28e40cc8d0d02da05ac8de87ad1a8e0ccc2c78dc917474434a368b8f8e864d1a57dc1991b263432434c7ad2416351a3d6c7ad0916)) (q (ReplayFast.packedGroup 6 0x16e465d85fb131a18643818cc10ce642624c6cc1d1359156e4d685c123522e844d685c11b4e2d4c1ce83b70c8219246c0855b17920afc4c685b7196613b435a8e591c4a0fbc0e08e7b1cbe3084395831f1cee1dec34d8dd502f237fa5d0c5b9197616dc6ce8cb2935b19042dc839d0b7a0edc324855b17920adc0fc807f00f6409c276839d0b7219041db86490ab62f2415b85bd03f201fc03d83f32995156e1ce83c715650e762ad839d135a331259ec0f718b526b61ce89ad09da386c358870f02b6403c0cf439d8b72156c65d85b719662e842fd839d06fa2cf46638659254e228441f8c0d058245646604c0d981a16dc2ad8cb3167a331c5d085fb073a0df495388a124fe55fc0de88a30f4e263432386490c7609fc0518d69022a204c88c818e9ad3156c2db8cb3167a331c5d085fb073a0df495388a124fe1afc32c85c5081e22943b284ed0d6a3d941fd8c670e0614d2606c55b131a16dc6598b3d198e2e842fd839d06fa4a9c450927f2afe06f427686b516a64d74610831f0c9219048d48e791ad20b0c5e482b90d3630345594d698b6e156c6598b3d198e0e74634c37d1ad12cf61ce8ba10ab616dc65985bd0b822d4c9b591a918d238f459e8e1e98d317042ad8b53059633021cecba10ab616dc65984ed0d6a16f46d2839d198e17045a9936b063630846348e22873b17ec2dc8cbb0b6e32cc35f96ed037a0e741608cc10ce6452a6d2c55b0c76162439a8cc713162634320864707363974914923907cd2e862dc855b197616dc6598ba11b3b17f46604ba18ab616dc6598e651b4a331c2e08b531b3a2e847128b3d83822cf46104ba18b8216dc2de8db103ba0e945d083e49b3b13b472c86b51cbe31a41fa8d9d0635369638d875a873b16dc65984ed0c921ad431d827d06362d4c1ce8c20998b16e465d85b7196636946624c1d89da16dc2dc8d850c3230726c2c6b10b6e16e46c2870c9b0316e42de821703f135a68f392a69a271d5c2768dc898c71d6491b455b8ab63ab262ec0330201303618c948b181a1dec9918c1181d2316a606c6410c9216e42de82b903f201ec03f819f175337ec5d3cdef032237625d0c6490c8216e48968f0a935b13b4358870d1839220e19b8e088d3700ec2de85bb012e0424017465b8ca619646da455b9b82170444183a50ab60f945978e348ab7196c6e08883074a170427686b10d6a16dc2dc85bd0ab62e9c0fc912d1cf201ec18f87110a564ae470c8e07180626b41658b9c8ab70e942e0837d09da1ad46d8831f23520b042e084ed0d6216dc388852b291a1a6c2ad8c0317391a6e2db8c031a05196e5d08dc111060e942e08d810c82191c2db85b90c32303419f8e65182236e46898ba91b8a066432d928b0dae19cc16587f71c92492441f82a70bc21a6c6f1842709ae13fc27e8d68974f19043248f0a9743370444184ed1ca22cf61d283e69107371c44185c10b6e2e742dc8ba109da16f40ee8e21174e17f472c8de5201e13b4a6548838b6e170427685bd03ba371c59e8e2d1105315ea918586910716dc2e084ed0b7a07747108ba7059638dc8d484ed1ca216e42de82cb1c6e220c2db8daf0d62396472a8eb90a921c4259ecdc70b8216dc2768c57167a16e462e8c630bfa0b2c72c8e372353403cad74dc79b8e068c7064dc79b8216e48d48dc7066e31726e3c5c10c8e16dc19b8dc706ce161a8d4cdc10e5648da73cc5b90b7a393e10d81f89b8f30ac59e8c5725161fdc631883f28c9370673c8e5d09da393c1f3833709da371c35a864906f2393c6e086410c8e18ec4b492389b8f1ad472785b91b8d3706026804f1b8139e673c8c6998d21704ae34c6987360e4c63451598ce61a6273cc4ed0d6a0c6c2db85bd1cf201b40ec85c122b139e635a8d810c9239e41bc91a90e365df28d4c6b50c92360473c83790b7213b418d912d0c820e0c5ed8d150b82369c785c3e7056d3bfe7288e2f065237da73cc3830d6a192473c946317b539e627686b52ef60c7408491bd012e16e418d912d0c82192415c8da705aa522c62d8df59c123bfc7024dc786360c74896948b1b8136062dc85bd050e07f46fa83e51c5e07a46c08dc70b822e841618e3585b238f26c0c5b90b7a0a1c0fe8df507ca38bc2db81e91b5e55bc6c04e2d866e07047104df58b7216f414381fd28b637d414384ed07d639441948e0d1bee05348c04df5850e37d471683eb1c1a38f4a4782911bb938b614386490d6a0fac1bd4df58b7216f414381fd28b537066fa83291c5936766d38e489b03128c0f48bda983b303473d47e38102020c1a544ed9c6a13b48d485b70b7636742e087e308be30742128d8128da37041a68e610e0e380c70c8533174e150c78582cb0446381a6e0c5b70b76117c212946d1b020c542a485328fc7367427693ef235216dc2dd8dc1183a10946c0946d0fc636ec730912f062a01eca1385329cc305641a5807b225d1f8e27685b70b761094a36837d0b82103c2dc8cbb1b5e2e8432d8e6118ba1b0c0e087e29cc316e465d84ed0b6e16ec212946d1b02307418a83a50a66128c38393cd1b8937066ce85c109da4fbc8d485b900fa020c23382e1225e36ec62a8dc09b7739847084d9da35236746e6875b1b7639ea6cec4ed259e11a429393ef23521ac435a85b90eb639ec73c8c0d0ae64b54726858f1b394b3e8d4875b1cf6) (q (ReplayFast.packedGroup 6 0x373c0718917173e05140a38e092e5638525cfc1011c06340c70281ad1c32083401a803f253a340c70280eb0096025c6a38def26660cac6628e0c922f384c1898dcf01c6379c70c845b0202380c1068035009600fc35886490b6e18ec2dc85bd1c0e3154991827f172e245c5cf84ed253e351c6f7813f27ee0a1c0bf817d1c2e382c293872b0e220ed417b8347040207dc70243139bce012c01f80e7011e0c4c09f8dc51bdd0c4e02585bb0b7a00fc047802f01ce379c7098e190202380c106831301ca381ca6782a71b7237166a38dfb02ea542470b4db99c1a380c6818e05035a023c0738de70c921ad46f7811306565cc43bc8e0b06420dcc3db82ff29a20e2c6094771ae6206047054313aa0e38640808e03041a00d4709845b06261dd441687710f1a012c2dd85bd007e023c01780fd1bce16dc2dc848b0982385c299811927be1dec383972b0b8236e462a95d30b1e1452189c5b70b7601240228e111bde117c2a8938c8203191c31d8daf1b8a385c1898de7020213340c0877b04e6382a6e3ce091c321ac42af86ed0e2236e2189cdc51c2e0c4c7048e191b5e1ac42db85bd0a56385438886ed1b724e246d88dcf0306382a6e2ce19062638246d786b10b6e16f42938e150e221bb46dc8c0d271236c434d8dc19b9e53347054db998aa0662189d40b24360c4c6f38e0b1b72370426095069b8352bc7054db99bce060470b4daf9b5e16dc2dd8467084a39b4299869b241536d618c94bc9b5f14ac043c0871bcd350e2db85bd048e4dac9914c478b72311c62849cf8ca250b240cc5b70b722602080c5b70b7610942348532800330743238001034637ec40c81010b0d053632c86bf23b504060a68e1301be010c05d86410c8e16dc2dd85270a5a130470a80671bce10948ba81471c32386c019817300fa117c70580b909fa3844395824704e609b426b8e031c0e456c62a81011abe35949fb82fd05264a9240ccdfb1b9e491c3c7c1790a5a385a306ce7b1b9639c225ccd43111905362db85bb08ce46aa0a5c14d26d9027e026810d1a25021e2db85bb08ce39b42128e170972027a000c001183a16dc2dd808708ce39b42128533097243dc058cde71c2e027e0bf8dce810f000460e809f0b6e16ec8f784252a22191c31d852702b6021a04fc0010086307432385b70c7616e42dd8de71c26037c0a584690a4e152498384251c2e13cc7088def0916133404f818109ae04fc07f8e0b0162381c306882d0a22315470d87030c31183601985b70b7a1e3c3ba811903fe082417b81db1c05052e000951080cf16dc2dd846b2719000605d8c1d007e1ac432086470b6e18ec2dd852b021214b400080671c2a385c709814b237a204c04f8dcf084a060c24e846b08be382c70c84fd1c2253c426b8e090e221bb468e414b9c26385405d86410c8e01340288daf1bde13f44e78e1080cf14b432385b70c7616ec0a98067084a021e89a84cc80cf054c98040018a5a14ac2db85b90b76119c21284b9000221b424580430d622cf40a58e151b9e385c70885390aba00c404380db0306113c45a8e0b063253c47018e09041605243ba80670f0220643df856b1c0e1bb43068e188297010c59e8e151b9e385c708808701b6060c705814b1af701e4290414b967a53c47048149089e00c431b936d063237bc701853f0416071c3ba883b0f0215ac3df86e90dda381caa48e18800316dc2dd8467084a12e4296852b09a6145c2748db518b61ac470a8dcf1c2e3844018808701b6060c70594f11c1200040a58de51bde3864388853f0dda35ea000d4f11c12052422780430b7216f431b936d063237bc701853f04161dd4000878906520324702828703f936d608486b1266215726d7c6b1009a01442ae4da780964cda6d2c15708da15fa6cec2f7116935a625e84148d37012c34d4ca58b7216ec6524d138b7a16ec01c97829a07085c152822888a308442284cc5854e47fa65dc223054e0d2c9c383e323fe4bb260ec1a31c1d303635a8db1063a4f025d0c08f016107ae102832903d526a615f8d81057526361e28bb691071b0c3608b9a9103201c8ec455b8d6226a438644ed8bfe17f40cc439d9102156c1ce84ed0b7216f44c681f900f601fc0d383c311062a724c6c39d076e1904324898d28360afc5d088810ab613b435a83c3135a23b454e837b066e351c6f9832b1c552e86320864916cb012c02782be931b156c1e0839c9103156c1ce83c11102506c1ce488189da1ad4bbd898d073a0edc32086490b6e16e42de8b65225a0adc15f8da705a60b549c4804b23f630746898de511024834323863b0996156c1ce84ed07722e8466b83ef1ba52d962ad839d076e2d948fd89ac974316dc681898d1a2a1afc32c85b909460b0468885fd0ce61a648d9960e96cb13b435a831f063626341ce83b70c8219245b2804f1b020aec34d837b07612d9627686b5063e0c6c4c6839d076e190432482b7057e012c5d049ad87860ee4563498d8b82156c1ce898d135a2d941d283c3158d2d962ad839d2e4616f42e085b703ba0e742ad84ed07862d947168a6a96cb16dc58449ad8ab60e741db84ed0c921ad42db85bd06e6340c5b283c117b626b40ee8e2d185526b632086490d6a5a7418d8da7056d26361ce83b90ab726344d6855b1a252e8634d9283076126b62db8cb30ab6331c32c89ad0582) (ReplayFast.packedGroup 6 0x1cc01f803b29ba04dc47689f500e200e429b81a10b064b4c095898a8f27197440d478f807600fc2cb85368ef3162c40d47718c9e19643299655142d054e0a9803b007e14d429b88d10abe16242cb859511ce23241cd865d0ec74bd439145158ca61c8a0a9c1530a29176e7d182ff1f95154601d803f0a6d1456039803b007e01dc2cf84618afe14d20a9c03b007e537436d846102a64742276c3c31fd91186230803f0076537436d81538a6a1c0c0a944659f0a4d247a141538d1e01c40098017003201d403b874902a6168421f85db03f24624602823305c111860398071034e00fc01d94dd0a6e160cb3a807300e2069c00a8137007600e44ca896b02564b4a22fcf252c723e2a22bc66d04fd10d623c852088670e04b014313874a4a6a100c3b7289507b64cd9705134d07164bc9705130d056e32c865f121d054e0388013023b1684068411b87464a6a05fca4b131656649e682eb1355029e027804b0c96190c15f408b81d65a7a02fc45f2ddd0176453935703e9014e1e583bd17b5004612f92e88017002c0d18dee8017002c00880d90002103c95c853480170044a63800a8023002c06c8001081e1ac432386490d6a16dc31d85bd00ba029c6fd80111c26037c0728dd91c0e012c0478d0300c2541c3bd93891742381408984c7048e380c7058379023614a470a8053044645c40e28e19086a11947068e110aba0d64195853f18dd014e70592671bea0e3c6094011814e37ec081800b0c8e056c6fd800b0b6e16f40308dd901ba022c7039389023a380c6c08201000238442018e1900a6017c01b8e051b7606b4008876310161f0c22b80bf03d9029e0058001081e16dc2dc85bd014e384c0a98d1300c2013c0288dd901ba381c9c4811d180636ec50a4153814e384c00581090626376406e81531c0d0c4e05395511c25054eaa38e170ee2379a053c00b00be03642db85bd02a50176005805f01b216dc2de805d014e384c0a9c0df01ca376470380610d364e246628db8814f002c06c805d2a461704000840f2a8e029c0848536814f16e4689806100de013c0288a311bb236ec06e88191c0d0176005805d00be0364000840f0b6e18ec2de8dfb0206054c18980611bb22e9c06e8e07271204747018c03014e170420a84bd0e6a215416c82e1050e085c7028df5025a1f1ca8c431382a6002c323815b80460c4a0a9cdfb0016036432486b51c26037c0728dd91c0e340c3bd8ba11c0a17047058379086a3834195835918f1046e7018d031c0a06b406c86b505ee0c6c08d939d0f6e13b465d8e0c814f37ec5d385b7160d018601c85bd0b76369a005c15b01c214542a88461194a002c71f8df101c2391c29f8e0701b2316c07080db1bb603640008de902e2029c6fe841309a6437a005c5510a2a1184652815b01b60364000840f0b6e16e408e8153001636048978def1bb2385470c8e051b763844195853f1c1a35dc1538ecd23fe486c923400b82a6056c06d80d90016340c8978dd88017054c2a8811d0a2a1184652805d00c2017c06c80010ef244bc70a8e051b763844201853f08661e7440a800b29cd1de60a980d9225e37ba0a9c551023a14542308ca51b02054c3c786b10e221de4704478f967a15a23bcc5b91c2a38646dd86ed196d054e6c08df502a64602230c6b108c215720a9c001081e054a2b4c001081e14d22a8c51502b6038c06c8001081e384c0d3815382a614d228ac15b0a2a038c70980e1291a390a28ac0d9257211b40ad80db01b23764278852089e75d04000446188c252fa0adc5151b9e13cc000840f02b614d2279c4f31b9d14566e7815309e703640d34435811e10d2276c05f01b20cac3bc4435854e033a100c4e904010c4ea618586840316e42dd93ea823b11bc40c4107ac5204b2080c59d0afd03f62db85bd1c524e2494240e78a7e15a2043c4590a1e49ac2b440678b72314462384ed0c123162000c1a3246e000460e8dd9020211ac073881901fa021c03340fd8e0a4d62033cc1d246e00046ec80e70b6e040423585b90c3a3824703820f1c2603946f38145006616ec2db846b084a012c01f86470c7616f410d82211c0a380c9ef804700ce385429384cd011e00bc07e81190f221e4c90481c309e60ca42a88dee80cf011c70380e51bce00cc2af845900ce350c10040e78b6e16ec080846b084a012c01f86470c7616f4295852d1c2a0c4c70984cd08b2039c047802f020e047408f8def241a52f40a181ff044e086c1128e031c1238147038035065206b40729332862714b470b869b1ccd08360bc8dfa820336bc70c81011c06083401a804b007e16e42de8e1308b60c4c2958e15086a381c62a8dc701ca14543dd95571bde041c8de808f264652b47028d9d27391456072882d0a5a385c2958e150b4e1454245849d2a0e373a21ac3130a5638547098e19009600fc35885b90b7a16ec6818e050f1e038c6e7808f005e041c6f784351c121c443768329196e45146dd44358626012c2dd85bd007e384c3c780e31b9e023c01781071bde14ac70a81011c06340c70281ad01d6386422d822322e2117c708853f08691e3e0808e031a0638140d680eb062614ac70a869b1c32384c22d820d006a012c01f85bd0b761e3c6e7808f005e041c6f7814326660cac1948e0d1c120a9c11182de8f1f1e3c6fd43139c32384c22d8de70626)))) (q (q (ReplayFast.packedGroup 6 0x287441f86512ed20492470c039002a01c403a82df1d6e00ec79687c700b228f43648737007a0f9486e88d986ce05c47c9434f9192016451e87c70d061c5c00a8071007200fc03a8247045a195c0e082db143a41b475b8e4b11a20d4443a89c7092a0d3a468c03d007e59542ec864f2b0d232639b875a90bf1274834481b85ce4f1240cc2c30792201c9bb4815a4ca25aa3fdc01500e201d41d482df2bf91f1e00a80590f1e25123e1c03d007e588a3dbc66d0ca600e401e803f04f6581416084cf0996162427f95372d7d1eb600a87c711e50f5600a8071007200f403a866d046e0b7c13f428b87aa1eda02cc01500b20a2c44c90e90f8624ac8ef896e851701642a885890492194c33a807300e200f403a80772d7e4bc439186c106fa0a2c457883f0f5a443c93889592536507c4cd47ad802a00f401f892b1372253c2ec8aad0bf65aa4480428b849215442c496bf0d46480a02cc5510b120924329871b0e6e01c401c803d007e01dc24585230ff6142440a8755205e3b0c02c88a1262a442c31787230f5a286c1288aad1235016603880770492122c29180390ff6142438d8737102a1d54761803f2176125401e902f1cde19d42a885891032194c38b8015107e210434b869d0bf6170c2ec8a1b126e0a2c02c48158ff6092433a85510b122064b9b8015007600fca6e8814903314243298015007a00fc45788ab107e1da434b869d0c5e1c8c2fd82c106fa1764afe8937058a243a3fdc5510b1209243298737007600fc40c87fb29ba206c455876922de4bc4391895513f20e84556890a9037279c36892030491206600a89330aa2162412486b92d7e226487491df12e9205649891df12e5092600a893f007600fc4bf91df11621dac29b8535049228123e3d1df11f11c862c787208f8700fc01d85950a6d1ede1188d348f5b1ae436089608ddf480c230c7db2d7d0d7e89190e907ae1aaa1a8c03d007e19942b341258cea1a6208dc07300e21cac0d483971f75040633a91c0817f00f401f8124802b040400a878f0235005605f803f0076537400a803d12f207144b985d9221e17ec4b7897f0ee219d4b9b88af107e1a5c28489748237040408d8351147a285c00a86d3017e00fc01d803d0b6e17643088a27078a0e6433d967d2d721b044d0895d05d6503429a411b807a00fc230811b143a049448f411b802a00ec01f865306be243c8f088ab0ed213ac4ac811b13364a34a084461802a11848f0801511661d941e283992c01118632b86750da600f401f8a1d0bb20f14a1b435f817e00fc01e85d9221e159c30886671202118448588b10a121dac42f4351807a00fc50b85670cce2452080c101007600fc29b83510b124bc43c7898686a30d442a8858925e21e3c505435186be22c43b5803b007e0d42317c6bf22150d7ebac8014820304041af4461802a4d6c91688d886bf00fc01d88a30ed625d41a8c5370a6a09262c4855f0b550406bb08014817f02fc08089b506a2092400a896f2d9a263c317894f0f1e271c2c786590d761c7444f882f28d626fa080c78f020209241a8846106be4c5444c90e90c1200549b088dc86bf09241a881010c1228f2080c461002a0d44363824906be04046c9878f0f8e2782317c2eb2b310406039803b007e01dc080853488c309241a886bb002a1b1c01d803f0f1e282c3d687b70b12439c44f882f0dde09241a887ad00e600ec01f80770c5e11823d6c78f141627444ba87ad11561da4bb347ad802a1a0436394668c5f17ec2ff843d13fd183e87f860f1b250d7e456882f0d7620621a8c0bf138600541af82490f1e291c2c592f1113243a4470935b130909261a880bf002a1cdc38b8071007200f401f80770c5e0d7c50d89c32e0a159c3aa864f0cce1eb42918249123518be00a803d007e18bc4fc97050ace282c2a88667140a1ae42c48815121518be00a8351017e1cdc038803d007e01dc31797050ace1d542a8864f0cce148c2c487c3138e24044df86b9102b4cd4a3088988f871c5c01c803d007e1f0c3e38a3d049319d42848ec3205e42ec7378697092a0924ac747c78d8e00ec01f86b9262a227c41786ee8f87247c48a93150cea1eee28494708c5f0d4405f801513721cdc038807500ee188c50b85230a1243443c7875486a302fc00a873700e200f401f80770bf617644dc89f9142e148c2848979143601cc03a875d06a60cfc8484153867e0fe205fc07700e601c401d8039007e165429884c90afe1674290401582a6005405f89cb0f76292c1a8803d221e288435d8a431496293440a85510b125afc44f882f10310d4601d803f0b3614da05fc153148601d400a80770c5e5c143118a4b102a02fc17b8a4b00e600ec01c803d007e01d44c58351067242248128f2f1d76425c17f849f20fe1cac84940bf802a054c05f89688f77054c00a881b149518be0a98a430caa00545258815007e293435c87c712d21eec3e196bf155a22844908a0f103a20fc28480a90c5d206e366898a903300ec01f86efa32a1bba40ac07300e200f401f807500ee17ec30485d914451f1e0a98a43002a292c52686b9007a00fc3dd96bf113e20bc3e185d90bf6559c4c547c39496290c245807100ea01dc51086230c12283c29187550a1243423ddc58b141d1ede039803b007e01dc0808530886b10d4267479d878643e200ac153002a) (q (ReplayFast.packedGroup 6 0x581c0a98a470c22056a0a9c78f134e261c1468015128a08c492091230ffe0f340a9428d8f1e00544a282c714790a26144801505ad0a263c78013007e2ab40ad41ed8f1e0d440adca3d0f1e00544a282c7002a01c403a82df0f1e2874328815b0bf61e3c4c38015128a597443a887f220e1d940f683352ca6239a0f6c78f002a2514009803b007a0c8c42c977a82b71e3c4c38075002a005c0fa894500b22934b038a2f0bfa07a481a40138f1e005400b8075102a004c14485fb02b628f44e387c3143a17f40f68a2e82b7004c0ad88bf135e26fc00a892b0ca61eb427588a1107e595c28289b482b70a242fd8015117e1eb43e182ff02b60a3448a88f3120e13ac450883f28f6242a146c7ad0d82005445f828d127e24bc33b95390a0a24ca146c2890bf61f0c3d6828d0cf21b0445f95390bae275428289f8851b0bfc14485fb0f860054038807505be1eb43c7803d142e17cc1da951c8513004c3d6803d05120a344df82ff122a1f448878a16851b0a2400987ad0f1e00f414689c705fe247c3e8910f14390bfe00a807100ea0b7c3c783d509290a3667884ea8513005400988bf0f5a1e3c4a2893f125e24ac360867728fa23cc1ea83af0f6d02fe05f8f0e81a718e43a840bfa1660a5c8294019933e17f44cd4013917e0054009892f13b619e43c789e10cba1eb427582c7114220fc34e850913a1004e0098015127e19dc3d6878f128a1b0428180192a7223ca00cc015002624fc28186770f1e251432e847500e201dc45f848b0a3a20543d68017007a01d400c82891142209c41f84db0d2e109c2fd80d32cbe07dc49d85df2035006640a87ad007600f401f807500ee40ac79882fd210e0a3400c82ff24a602fc30e42ff80e601d49fc4019902a005401f88bf002e01d485c81ed002a005c00c803f00ea01dc0fb84411276411c2ef90b4851b00fc3a490ba85131974360871f0e3a127c26e40d3802a00f401f85fb0b86174a009c071002a01d41aa82db0d0a01dc45f848b0a3a1eb401d803d007e0c0400980c301a60a2411682c31c8a41a479590211c820bfcaf188a105190a261aa878f122a0a2448f43018a062372146c03d00e201dc45f848b0a3a40843d6803b1e560c043c784a1093e1c9447340d3802a00ec01c8017007a3a147548eb305fa0a44589401380e2005403a835505b61a1423a8077117e122c28e801301a61eb43c7803b007200f401f8f031cfe3bb4765828d1df2137c250824d05fe0c04411934f123d0d561aa886b11bb1404502486b86aa1eb40388077117e122c28e8013002a034c039803b00ea23744358ecb05fa0d2c77e486b86aa21aa46ec07100ee22fc245851d00260054069803d1dda21ae06188dc86ab01c403b88bf09161474009801501a61e3c01e850305120d5477680c311cd0d561aa801500e200ec03a82df058e3caa1aac7ad002a01c403a82fd06aa0b7c163905686ab21ac3c7801500e601c403a82df06aa0b1c05f9075143a1c142e1907290d70054038803f00ea0b7c16390688513140c32a807100ee22fc245851d0f5a00ec01e803f0e2a1b04144871f0e3a137424f902b05fe3cc226ec03b007200f474282ff1d510a3601c803f1e06127c73f42898a061954342847500e201dc45f848b0a3a2054009801501a6005c03a88a11132209c41f869d0d2e17ec14684dd1bc2109c435965f051207dc778428d8a06195400a801700ea0a34148886b03ea38c246cc6c12d7d22fe2d0881580b2290c3c78a4d002a251c3d684eb114220fca9a86532cae283c2fd805914861e3c00a8947058e01c403a82df007a00fc284875b13965da43e18a208ff7065c79e47c785fa3e823d6c05912d21eb400a807112ba248c163807505be01cc0d3913e8f5b005449188bf078e01c44ae82c700ea0b7c03981a71f791cee282842d218112561d795fc869f592c7ec4313a0c63adc1289022849300542f982c711e507b60fa9606838b1cbc33583aa835308c46ac411b802a08c411788f280b30054038807505be1f1c34183c904920b1c08d823100b257f41be93c707f9016608d83570f8e092416383c9002a01c403a82df069e5c1434180590e6e00f401f83e5203e41940d4887303da243c47681c483db19442e1965c8353046c3e3868321d21cec3d6411b8f8e092416383c9002a01c403a82df069e1a0c02c8737007a00fc08d83130ff607b447d83e512d6407c83291df0b86511208dc7c704920b1c00a807100ea0b7c1a78683007a046cafe886106fa205446c411b82361f1c12482c70d0623dc1c9926511f1046e1cb82490cae1f1c11682c7002a01c403a82df069e1a0c38b8039007a00fc0d4901d20c63abc82f8e39122e07042e1959108e612544a786690236133a48bc34f04925c1402c89592ae207120d4c7c704920b1c1e4801500e201d416f834f00b200ec01c88d9122e06a40f648d98f8e092416383c9002a01c403a82df069e00ec01c894b035306a47968eb711b21b220d4c07300e200ec01c872b03524abc1b395a8922f09243e383c9258e1f34480d0e92e8d23b61c096b891c319441e48683243a46c48ec434f869e0054038803d00ea238416f88c92045238602c8a3d058e1f1a1a7c059147a1f1c16388c900b228f43e3801500e200ec01e803f00ea0b7c1e48f2d11c2259c1a782ff05fa247c1fc80bf100a) (ReplayFast.packedGroup 6 0xc0c24988cd12a61b0424b88ab0ed2442c25089b0892f4d6c4b84493852a0f542c7849307aa0c0c14a804b085e125c2508950892f14144e0866500c628a40518161073e428c98f449387aa0a54025858b0a0210be783835f80d601a4028849686070f5414a804f009a0c0c249858b06be23344638d9b0a023dd482585a5118a5b3419488e3211a1c1c2174497834e1f52249c303003a006c1af88cb08fa54921afc3d506060a542c7806b00d2007400d804b009a06840b792aa86070f5414a806b00d20144025835f060626c40d0858f0926401426b8ee686070bac1ea82950b6e162c32e8303119a169435b89710d8a1b7c1ee933d0d72277a249c06b00d206848064303852a0f54175871b0b6e366c2d29179085e1d6214ac3d5052a0c0c4f1835f139211d6280806b00d206842c6900c86bf01a400d866500c64444899430380d601a400e801b092e06840b7858706be007400d816f07ce029c181847511c6231cb6688c488eb012c026846486070f241e588bc852b0c0c14a835f11c50a5618182952a66124a217c051009a11d214ac303085e0a54249ca4906bf12542d2429586fa0f54028804d09ba0a541af8493108a25944af85050b5e16942af847489bb198c210806b00d2007400d801f00da0e9c89981d7034e048c03185d50a661c0c4e2891d0a0202a474f429580a2013414a89a508ea1692249c3d71afe22ac8838386885f23344f189532a660df44ee83cb2e8e22ac45991070eca0ff41658909074e5dcc4c9430380d6007421788cd13c6254ca99837d18921af433186c70abe25c49ad833905ca0c0c456442f87aa364c456882f00d600742508493085e3122249cd9311621dac035801d0926157c62444a188fa455a249c49312a110be2af86c721d90f5646989d30d02169421789b707aa27ec2db849506661b1cb5188ad11561da426e855f22f20b8c2508a0d0cc654cc1be855112ae1af4181833912ed154624b94e91332448448644a18d8e5a8c45587690941137624a8333136e14cc4bb96cd133201ac00e8123092e2834250c6b9239d125e1d29532892b0144026857308eb1b7c2ae43d5804201bc2df842507aa14ba217c06b00d20144026806d00de11f48ab9271085e157436f86e512ee0ccc50086bb296510be035806d00d201bc23e915724e20f562af857306664e7c50443cd80d601a40d3438194c6296c2168a5c86c308bc1c683610e3d0d56130827506a313ec27a864c86030ec41da836b063d0bfe2a6930e85af2aec55a858b15890a360a7813302721564a0342898a4a13eca9d40098f1620240638009085d094e32886531961092601880e30ee508fe01880db0ecd07b6175933a835301f403d8620833f178441284da82a748c4ba3411b8df60192066c46d27d902be32886cb0ac6516203bc6cb0ac651ba03ac677107e209c281927680e720bc3f386cd0672559c19685fb2bf501c623a867709b5016636f85a8807f195c11682c504a500f61d1831a80773fd41f98fd8807319b411c80af04fd006611f80cd0141005e284850319b50056009808524c6089438640138076004c00a803d007e005c4938925007224dc2ec8aad0032067c4798943127e4a2c30887f7127620fc33988d0807300ec00a8017124e249401c83850d7e24fcb078899224658f445d40198072006401d8015002e249c1c28013007a00fc2b38aad0c9e067c08d81a929d5006601d8015002e249c1dc8924802f00e4009803f002e0064163819f12fe2ab4ab78a1680330eec01c838504621dc40d48076802f0054038807505be005c01d8039002600fc47d89a112d62ab4afe82c7078231a44cd40178076005c1dd83c112d5005e03980150072016401d801700ea054c4cd86bf03ea268433c947d0bf6581c00c415380e608b416180390732054c0d492a7142d06a60098899114a448c3b2835b07f20b8c19a977a82a708b401c83990cbe004c0a9944b0e3e0cd444c977b22460b8c1ad415380720e6432f86a92de6493445280778aa21624391407380ee0eec0394077807a00fc2ec85fb06a208b416180390732197c01d87151342263c33c88d128fa21d435287690f9e317c24b872280e700e41cc807300ee58c44bf4077807a00fc2ec85fb00721aa435c96f303321fdc308924912fe48cc5134073807a00fc2ec85fb058600e41cc807680b300ec01c8059002a00f401f894713560e141dd807312420b0c0a98a210bb2290c2fd80778cf22344a3e88750d525bd2039c059002601cc038803f00ea01dc5568a2302a700e401d8059135600544a3956f131500ee01c8013007600f486e83a300b2054c490865f002a251c1be81a913961644b2387d311421c8a0d4c0590026054c00a8947007600f486e83a312420b0c16b80390f1e01cc038803f00ea01dc1a88a2314861d6c35f86792ed251f20cfc0150be6092448a4153802600ec01e90dd0746054c00a819f0be623ca0cfc153002600ec01e90dd07460b1c161891482a7054c009807100e600ec01e90dd033e00541d182d71c0e445a0adcedd052e3eba0a9c01305d61b6cacc40398f1e07b44e3801302a600ec01e90dd0746247c0548015128a0b0c144807300e200e40cf8e9282a71e3c4d38289007200f40a9837d070209ec48f4153851a1e3c4d3898700ea005400b81f5128a016452681a9145e))) (q (ReplayFast.packedGroup 6 0xd8439181612231095601b800107b6228412a88951272500c21d8912912b0f6c4578479006e000444a8913235e1a3451991df12f522561ed88a104aa0e84b07425588f2194c01b80010d7e1b04509895b0cca44446ef891312722254a12825487b711e401b8001107e0f6c35f8a130cca22546ef893887b71f4c93f84790ca600dc00080350b92284c3328ddf12720954489915f22221a344ad8a33073e25ec1ed956484ab00c401a8254912b19e432986c112b6302488885fb2d52244a435c3a11225004e009892890c3004cb2047eb80261faa42fc0132d892166009961c908b004cabd4825802654f2411c01324dd206e0099420902b004ca11480980264ef23eac01325f918a600986288fa3004c92a47cf802640b23e1c0131eb91ede00991ca8903004c24047ad802647223c7c01323791e2e009915c805f004c0174085802602123b8c7710f1641c424d906a8f17127c42f47719d6a3acc24c8eb0849b3af412690288ecf5b4c00041d18d7e0742392c1fb2616086c38946af857a3aaa352c5b30d860b9435741f78d1e1a1c0fb46339dd6065c7a7412d828204b2043c1430a7e135c043460f879232f21b0c65f06c117ce01a97768bc71aeca2f432f8d9a0cba249c651092501c628180708bc31964ab645d7878a26b22e3c3832d2d121635c85e288571aec215403d85d600f200cc4850031022e152808a8b8b036cb9945a982aa055c3894551aa824552250c6432d79125e31f8f9a892719cc90e4475870618ca217c65728ad10ae363957288531aecabe43d5878a56021ccc03729f50a5602794b883cf1954b0f41e386325cba0d3d5f7070a0e6452b41298ed2441c17394190c5a0d6a060c38f2c79010600996792451000e025805100060d7c0208129090613f4aa78689034e0304504894113e2503c1ef8895115a22ac45987e7220e1da43b281e3148244141be969713460e9c88a891883c70f7c2c781e30d524cfc05e41e38e3616a488591571381030600180410252014402581a7090613f434486712a9e01ac034806d00de078c06089351402225c45788ab24fe20fc3b481e7141a194cb5f871f06fa0a5493885fd0b8e0494ac481bd0582550c48642958b22455c4db41e793d2225c45792490da2079c4fd85512a66255c1be881b13320e9cb9e890c83cf55a44bb40c183c6000c02080510096120c1af81e7245a22bc455927f0ed20a541ea84c7081e50740609157143d0f56025805100060d7c020848309fa078c0f3922d11561da414a88b10ed61904035801d0036161c0b783d52dbe27221eac73521c20e94ad281230d6e1d7437c853283cf01040f1800302520144025848309fa1a244f7973711561da40f38a31052b163cb5f41e78082000c028804b0252120c27e868913de5cdc457883f2a9e24f4bbc80c11379078e001804100a2012c24184fd0d121a8c0f18a01240622c43b581e714620304b6f89bc83cf1afc14a8a15094226f20f1c6a90006010409480510096069c241954f03c627a449a889707be22b43f3933f12ed078e35180410252480c458876b03c6079cb6f89b283cf04a406089f30d7e12844f541e38d46014402580030082480c458876b0906553c1af806b00d2079c0d081e32dbe24b44e4873506fa5cd20f1c051009a163c0f142958a12162c2d641e78d46000c020920311621dac09481a70906030403580690342161c0b08051009a54a40f1858f1311078e80291371e95069e028804b090613f4344954f06be01a400d88d3119e22f446f88db0da25cdc457927f107e5de446584c7099a103c0d388eb03c61aa4a36837d278a231c1d3913283c7120c025805106be13f4aa788bd11be1a2446d9737115e20fcbbc88cb098e103c93f81e3283a235a0f1c0510096120c46f9737115e553c45e883f2ef2455c46541a78ca6128446b85fd0d7e1712094c59d0005049e2b98532808328440208a4f0b1e000c1ea86910d1201ac034804f03423d447da404180820a52060c3d50c86069c2c3404180060f543448a35148a1a444a488b711e22844284859d13ee1634028804f0082012c0268f75209642fc78381270252079c0f184290856030473543d58096014496d800286bf18e431e84fc834f01a400e801b0cd2124a001c003142227940d38a4f00d601a40d0858f06bd0c0e3ae8420834f000c0d38295892e27320d3c00313ca11d45084003852a0f54010806f0606069c00188cb084a10bc2d2852f092a157c30788e2885f16344654003852a069c46b830307aa125c47588df1b3e236c2d28051009e01b40378003092a188a0d3c30300a210bc0d38497079a16942eb84d70ba640222ebc04b1dd6174e24a875886bf012c1af45a994824bc450c41a7834e0f54181842f0a0a27021afc35f1dcd10be0358069009a06847a3806f052a00842d48425085e0f5418181971afe22c43b585af0abe14ba2dfc1971e8d16a624b806b00d206842d284950eaa4042217c04b00d601a40d08ee2834f0f541818295004201bc24584250a0210bc245806b00d24a4c2d4849f034e3fda2d4c06b00d2069c74f442f809610ba181c29507aa008403788cd13ae0c0c4f18497084a26c4035806903424a4c2c684dd9d42403424d8ffa892f01a400e801b08fa19a42c3849380c651b4b98860502de21848994303aeba125a14ac3d5052a) (q (ReplayFast.packedGroup 6 0x5c66685051991244e7c98f990d2a3e722e2cf090b8a3b0a488c63f0c722d9247cc037006a00c475348dd8dba1844b8748839fe6170c7f4484d9f9a3e9c17e8f208e434dac18d46f387264992270cb890de62e6c44184e111561da4390920b24d22db2390c6f31736220c27088ab11621dac3d181610b56157c2c18533022a0e6c0c444e189c20edc3908b9d109a2d22441c8830de723745ad84e111f216343798b6d06ce482a47cc8dd16b624442cb804109c20edc3908b9d11f20d8c1b386b72416161c3628b6d09061cf45bd88b10ed6446a47cc4e1076e1c845ce946d16da2e5cba3850924612376390835707ce13823abc487091200ba379c58d11f11b2617681d889c313845cb46bd90024d32270cb4909c22d6c1748721173a1b4c33a8a6107065aaa270cb890e422e745a486d3078a46b4455876909c21bcca0b8b9a89c31c845ce8b490da60f148d688ad0fce2cdc57d83370d7a138459582d9058e4152270c1e117121c845ce86d3078a46b44598765115e209c33a823d12262dec2829081277e569c15a84e101da50ac84146bd96921c845ce86d3078a46b445687e7166e2bec0f0833717121af45cc88b30eca22bc41386750d921c143ab823d12262dec46e85052156468c270c1e1056a0adc05d868b09c2177c5ca47578e422e741e286d3235a0cdc459876516560b1c1ff46c996921c845ce86d3078a46b445687e7166e2bec0f0833711661d943ab891316560b643644913847a1a445309661056d1d5e5c48721173a2d241e28b7b11ba46ea35ec721173a2d241e286e92d9a0cfc5ad86bd0eba4214a43834c8d7b2d243908b9d2d9a2d6c35e833f0dd21b4c1e291ad11561da45cd875709d655948428b3706fa458c17591850d922caa35ec6e90e421ae435e8b9b166e1d74a4347218e422e22074c74901d1220e2c78b9a8e431c845958a61078e03a45cb82d903460b1c3a48fbc8e43244c5ad891512262d6c530859f16fe0f845a483c30e4204ac59b82eb26f6068c9c5472197360e5444197870e42200248acb4914c20f0c1f080e90ea659445cc834d067e068c7e6491392262d2419f968314c1244e0748b990ea62e6c5cb93530b422dec282858f23da5042074c59f16922dfc2d08b8914c22dec0958b970a0a03a45cc833f121e49647a794731fb103a65bf85a116f62e245cb85051692298409580e916564a8c5ad890f0a324964a3b8b9b070a4fc2487cf7727324042074c5a114c22dec0618287172e0b641638efb01aa03a47e447218ed21c82486d68723c1242e1c190fa92131cd4483c63d0b0d23ee1d2967a91f351b45b648f785ce0dfc1ad48f3890e2182478c58b117523b62d6889b0e45239e27986b69023204445591072dc64c4246ec7e3277e1484468c07906951bce2cb8d608d9b322c2848ca886730ce436686f2917f08b44b148bb878a1b4c1c282e9116f0f54aae8899282107be36d9253133a1c32007c00f03dd225e0408c98911f0884113831e90d7195428496fa8cc319848d3446188c25cda428d6d70a65210611996f0901f088c10f827a8f9b0c6c17681f481cf050c22780e68923195441f849110811e5e1e292992eb104a61c48128820f0b2c1618be2818b16dc35b400784265d8a002c2030f2e1e240628005000e041a3d4c6b32e32302437e916c8f4b0e0c94b47a1847a0ae238fc6a92c1d1aee1fe9281111d172687884fc88f70b14ae243f788f610321edc653147e5cda1b0c6db0e1d0966048816e84ab087c1a541d187760fda0c7c65906c207420c6d6cf2a9d061e4fe8255145a00c401981870b1a26ec905946d02c20df40c287a121d2063c45d4187830e27640c687a910a2289428285ac831b09644dd8255145a00c4019920b28da05841be818c830f061c0c78a330b3a27b436887a121d2480c51241878906095451680310066165c2c38161030d09660c78a3304b222bc51291e112f509660188037103a12942848a24831f09545168031006e00cc4fe83db06fa09645159477031d09661ed837d13fa00c401b803304b2063e4dd858d0b4228944ec81e70f4a063a12cc25914261ba4b50425984b228921edc5c914560f6c51245c984aa28b43a996d887b7095451682591426198c882425993fa00dc35d94290c12203c93f88771122583482d83db13b109563e689130cbe0e840188035116e1c7c45087d304b208b449c822f09462264874881d10d6284c12a89d9006e000444b85c91376199423e91f9117725ec51291e1146522de3e689130742197c0188035116e128c11782590fa62284a0f89fc916f1b044ad86b914561f3448983a10cbe09544ec803700020bac51b89ed0d6e1b6c519883111561da439188978b1e27f23e6c897137627f401880330736163c435818f14261ea4452931f0f99225e4fe825513b219742c585c9103a228493048958cce08dc1d192ed03aa4444ae6486b8cb24a9c1b0d27b06c11f36888895a8b9300c401b95e887b716744f6425584aa28921b0c035006e1afc2e4425584aa0d84435425584aa26ec3298031006e164439188a1103a129428489fc86c309544dd8035006e0df41c784a3046e0e7c2c8895b289e0bac50991f10cce5b9212ac25509460e3c01b800104aa128c329847906c2244ca018939051616845194361806200d41c6822f04b21f343e991231142) (ReplayFast.packedGroup 6 0x3a040c18f24945b0604af08ea094573a5caf08f1e944b18243018d3a90a31d0c4288157144a048c8be8a278b821d7a512d4e90ebd214615e87470ece214413c826529de193450fc47d01652786966840a90a31d1c3a18851259a15fc4b2807f2cbe4b142fa89e10a6e104450f49e190a21d0c3a3875f259a25942fa92c50ece5ca43358d07144a0af495c89970e92099c50982a5221e0a449578a211333005c1dc899890a31d0c3a387670ebe5ca43358d07144a0af495c874927ea214490091a52b3a11a42bf815d13c24d5c8968a1c90a31d0c3a387670ebe5ca43358d0729d2214429b84690d6e15fc03f877f13ee161a428c7430e8e1d9c3af97290cd6341c12e864d24162142512c7670e860544a044a239e4e3a8c0b88f8c944328647914a1f8cce210413f4a1d85224b4cad492af255a271c1498a6e88c7118c2224a1b84c231da50ccf8702e23a7a50bc15722c9284e9be85e70afd284611992ee815700046dd8dd91c2638440558dce941f0994ae889b08817581cb2f840b0bd9133633684cc941b08e4505c823075d282634a95a8940b05fc74949ff844a565a4fec5d7153e0efc55949fb8d1e0ae24fcc2cb058e2c7a4dbcca70a0a324a4ccc985154d1dc67b3907d065640e2010c021133210943b889b693ef18f4b15495592aa0cca35dc2c70d7527d6206802e93e7596c34e49b98e06543217dc70313710be617d8f191e3a0be478f49ef82a24db23e3cf1b0f8e3ee24f5c65328e227aa4f6ccdd1b8636b24f5c6c12c1d27a69e0821d04ce4b9435b49b988e2481201bd20108e226e2019c033006e00c47414783aa161dfc4d3423b881e00043c18267043a03aca5281d705b24b9411d868f0d6e1d1415f42519fb63e9c74c82511fd1279e10c893693cb1abc2d18518931f263c78881411e39278e4c28acc93c353942c349dfad2a141461649dd88e2188caa2807f1395276e9df95a693af186c4eb49d99f9e3f2c7eb8fa304a23a524c4c98901ca038474f49d7857a48f42bf49d586de1ada428c851287a14da4e9cc03264613824e8c00104f6374471d8e4904a2387a4e6cc17066527164e28b050c062c024e5c46321b527264e490811ede0ca482149c993923da41928f5a93930c9c195903a938f0c9c1958fb0938b1824ba6478f8c7e5daa089c1130f1d270e2dd928e86b3186423380171fca3e341ac8ff29383064c7c149bf8596297a4ded4a5229a460a4ddc2c714a126e6310861904425962232cfc11fa20fd47ef4047808a011a148c46505223b5c0cb8f369343268479149b585420b624bdc3251e7525be4b7897a9363103c000827304f209942ea943d0c9926be1b186b6935b08241078fa292df03944b749ab9e4614a480641b3836607744d3c5bd0d6d26960ff94b1040d268678d86951e4d267e7dc86951fad267634a8faa8817102c21f423f847e1e149e7440780be101c9ca40478092011c7ac499ba7820874b4c950a9107220c7d345db809e085c04242fb8bb60bec17e8fa49333142428289b0932b18cc7fa4993814e208a233c4670d431a84199498f828a04fc79f49278096249a0f5c2051f5d06b60d681ea93171c0c3af479b9e423c5478e8f1102061e6a4c4ce9301c63f024c3cedd01b63a4a4c2c5090a0a2b222dfc5bf1dc525fe7c78eeb03223d3a2dfc5bf1fd925ee9d793a91df11a863018d8e88cf25543048d1a816b119c05a469f907e189635086250d3d02d607980b488d711ac203805f0c22110221ac4350a4525e62c3840910c125de95386bf276125d61638b2492e73f9c1fa8fd892e3172c337491797ba245c5f0496f81ba3b8a4b5c937225a0c824b4c0dd01c239f24b3c7070ebd259696f853681d30b2c07448f585960b1c47a40b5aa0202d2142c285026d258e9f48cef08da14d23fec0370ff91e6e193879a92c337ec6f381731c15257e3a4875892bb18ec32384ca92b70c3c35b495987ea3f0a109c3110d6d081e10982070422080c81e4207842640c4103905884270814109820f2069135e02184d7089a35c24abc0a914cd25560cc85090a0a34723f8c6e50ab91ef60b981771d01127e3f88f1e852311940ca81931d9d0016148800489373a447408e871d2a3a3c09f8329040a0bf43de43138626126c76284991d7d126e24d849d21790c4e85d8ec3093e433a127c20b041e408a126c313049e09324a9cd51058e2fa24a8c419005d0a760f4842d0539253e2828f6e92975c243a8494990ee5bf24a3c30b0fb1251680b81831d49250e80b81751e5116d61c6822f0cbe16d41ad493f8f5a46ba49ec2330d0b16dc333864c853b030c3429225053a1fa431a91308027012c009493b8e0253dc35b49398a4a169415582a70ea1202e0a080ff05f604623c1c21d04ce0b82225c46727d910c6323864109f9100e22d85108157112c20184d7015610c440587828d770eec1bf86ba84371d8410d87cc870f0e1c8848bfa85eb009417a4937836e07e249ac7d90e0214ca499cb4702562df2498cc9f025635b2497cff7093e3a7a496c63b0e5d24ae040812310a1241e2cb890721c124a601481228adf11642b7492781d60212492c6751879248e23c89218d1213f217ac02305e9247e027821b010924762949452836706cc0ee491b9d323f6c0be8f20922f2fe42818bea84a309442e184e0922b005c9b28cf2802f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da131c26301ef0c8c07b41ff8ea61c1c04e8529006609cc13c82650e921d1c0ff86b50b0610220ffc5810c9900ce0ff809d0066073a142c59b0ebd081e24f87bd2cd23c520ffc09d10d200ce019913d259a1c0c2be9607036e07fc2ed821705aa07d20ffc1ff013a00cc89e87032c0e06dc293914d0afa1c1c34386e10b7214a4517827b29420a143b093d9040d08a61c1839b158907fe04e8033227a1c0cb0381b72cbe1d4c3438d0d259a16e4293822903fe09bc12e821708162024b0a9478845316e4336916b0bda132c8af8239075e208c21c93bf108107fe04e80330b7215f414287030a4e4534383852903fe081e17b85830b42068c28c881a83ff581c8c185830b42068c28c87c6839f1d7c393910483970e0c1cd84a317b234042fe82c71f8d00ce01980398e064fd2019c033291a1d1c3a18749007202742938529039e166c3af89670dd215ec2be81ff06460c7460696cb04b6072c17782950f5907fe33682471a8a266cb0291af09964f64a498d070bd60b7c2ed84f103fe53f414882f909361e6c0be849e839f0274293914d006652343a387430e9200e429480cd039e47ec103875f142617043939355014e1adc6838825093e1ef41ac8f86840f1d1c3838323181a1604b6541cf813a0334a4687470e86149c294899b2c0a073c3af93551425073e3a487070b4203de17c89df043900ce3a387430e9200e404e85270a5228f4517827b0d6e0bec8a694f700660af43af92b90e4e166c8af8d0713ca127cadf87bd28ea1a547c6408381064fca019c09d0e8600e451e86b704f6149c17d914d29ee14a42be80f7039e0a144b58595040e160c2d081a308c6146401940f7813a1d0c01c8a3d04f6149c17d914d145e1d1c3a485290f0601ec95c80f70cda46bc683849f12360fc4adf40f7813a00e413d82fb0a4e45343a1878300f64ae451e86b729ee26944de85291d56160c2d094fd08c600ce023898f131200cc4d08ffd2412127c20c92d30f22202c4cf40d98c721914320968d04fd00e604e872b007215ec3af40398b421d1c3a18749013a1cac293852908c61f449df85210a3217ac034807901b203dc07682bd091612bc4dc93570e0e10343148039000208a4714929f260e263c1ccc3991c2100e635b8a1b0072208a314c3af0c5246ba3e8c09d0b2a1d1c04e872b0a5216043e889671066099c137825d24760c7a419c09d0e561d7c2be852712ce262c17b81a30b0614a462a82851037263c4c4803322ee26847fe92d3008a292a3e8c09d0e561d7c04e872b0346160c2c087470e9214a43818707075e08dc35386b51436193413787c7934210644ef899f0f8e0bf44ce45498a921ada3e6c5b90dc244f42a4c30f142d12c61128926891f3a840bb8f8a88633a7c0bf900c883328644d0426b9c2e382c0bd8dfa84d30574627857e813b168404e423b8a9210c2055c28f05263b6a04ec1a30e8e08ec42886f9013a16dc381914d0d6e14ac9978c090ea615ec13480ab1456123c2c293d4815726c41d7836b015509a63a4823b10a21c0c04e8c090a321c1ca3a423b90a21c0c04e914d0a564cbc9fe948d047609a4515421d9fa23fb41f78fde813b068c3a3809d10a21d4c2be86f90af6087420c852b04d5106628c866d0af614840348767036214dc25686b7083246bc506864c84bf3f145028f1a843b027442886f9043a12c4295825f0f9a18ec32384c7252633fa3e6c6f904be15f48b286b722fa1df41758449889209642c344b1843a1d1c3a488510df21c1c2bd8767145614dc258943f0b0e019412c823722f6457c8d7827705f2277a258c8510e0e02743a49474891f2824519421d8e92027442887530afa1be410e852b149218ec35a86490c8e11fc263811f063209fc13aceef0b0d09867218e5707e6398a10ec74710a215ec3818767043a21442bd87670e8e02743a986f90a6e1adc258826104ea5a34326848f0fa112c64fb84cd084a5694a934409863e293a135c51927ce19b412f84cf0c8e292212fc27b147a1df20d8d3bf0a4214649f380690cda09ec5178281099e06c435b841903b60bbc40d421d941e14da055d5a90d2a288a04ec8510afa1be42bd8703048e52342f5840909620274135821d0efa09a412d89e1124e16f42a48e330155027642887030e0e1be4a4687490e8e1024258857d013a097c13882951bd645948be88590c99027642887030e0e1be4a4687490e8e1024258852b0af617ac2be9605149a45948be828523f61f342c3816f2c0e450404e82bf099228dc41989c90b7e2aac2fe8aa88f9b085c2ed82d50f9920ce51f8017122e0eec1c18832896315ec2f5857d048e09b452485491b0248a48a080aa88ff18dc52744098e8e1d24428857b291a1d4c37c8767141612c410e96cb04b60a5429b86b7287a10243bf847f104512c63a38a2b0ece097c13894ef0c9a5354258853694171d9c2bd826f04ba193414a85370fa31adca1e84090fa211fc5054a4f8d4e0eba526c63b0c920a0a525c0ff178529264ad916490a321440e4875e948f16dc295877d0acd290e4f686a108ce163c806443fac0e10fc01681f49483097c138864c947f346c6a98d1b0a0634c251ec63b0c920a023bec15722fa1df435b4a379d463f940c19014946b547c0594a339fca3c9c0c09014945f18f49894a2d8c725a92515ca2b145a) (ReplayFast.packedGroup 6 0x48c085847e81333e3c7a781931fe900e635080990072055c2bf91ef259a5434294852b0d5e004c4eb826f229a1cbc2d08a4320311e2e75b8ec70d2a3b0a350c099002600e435781572a1a0af495c9142813300e415e86a129ca026400985a101aa24e434786b10f362192350c0390f161ef404c8083057a1b242c086a08f7b01bc035857e8133004c48380988f231e4479640998f1600e415e86af002616842c093dd261e0c044bf80d501a247dc34780992286277434283b08f37020c15e826f05c11e4679a86951e65176e2ed87508f1700e400982bd0b0e4f7424480b306b900e601c85290072055c36d922914911e0e078929300291b2613695ca8d430b8416f826f04ba1a3c050930f02261932314c68f26a917e635b870d060e4aca14dc2c7053517b6009930f050a0d749e4897e8bb7190c2c344c39efe3b740c88f3c881303ac00a435d8e72405a01cc5a10072004c1ae86db120e0b648e883b086bb004c4838519007215ec36d80ac861b3d1c77181911f0d02b61da83b12d82445c17585b90bb500e62d0930f0026241c28c81a3061a1d3c1db86db098647441d78039009602ec9e4835d0812162405645db8c1a223c30e440992f214da1aec1a306fa0a1400b929f02ce1adc171835d0ff21ecc0cd4039920e0ebc28c81a30afa15ec20486b7060e1c342ed803904da25b201cc23325960ae401c827929de193424388228bb7068c1429675002d130e28c849b08120354292900f0c19102628c81a31ce21024142449b8db61adc1b183e288132e9c700430d8db6004c3a886430b0e4c3c293830c86472a845518aab154e147c552430d8db61d4434685190d1e191431c81a3061a4f2406a80d70a4a09fc03d802501b2542c38494752792068c14295e7122d0c360d1851905220c06142901085f758ec1d842778812149c4ae86b684a30c3497241d3a22e285a0e7cf4b032e3b9a0a8cfed1e8e064c7c340379f7a064c7bf40339f763a4c0c18fc4802716840094021828209da009c013004200cc15e80b92a46482a010c151006e0c8c01040fb82f6060c7454039923e0ac407d403780421f3400986af034600cc3a1803913ae31542a4402183a600dc0098021039e1a1c37089652cbe17d418093a30f15074e01b80210026343437085b90ebe1cac39483a52a4e094201bc0130106509c24d81d30026020c010803305f600dc3af449b8936004c434449b83a614da128c7471a0e21842c341d3802611a42bf815d0a4e020c01080330ebe074ca9982fa83a7004c3af84690042074c1d2872908d2149c01c87430e8e341c128943f0b0d10461c1839b072e2d8a1d9c6a10b1e27b2191c15700260af404187eb1372597c294852b0d5e00cc9ee875f13ae00dca13846508ce28da180c323082214da134d4ff0ba90946b4691a48043008429481570c6e1d0c9148a16835f56941d94151802605442cd8669057a265c031415180261d7a056cf871d3e05c44d5402180261d7c2cb8013057a4ae451580130ebe1d9c15e87470e8600cc1d587290d6e0da43268c8500660eac3a180130ece1d243a385370d6e0bc41b492df13ae00849fa82bb2441008601983ab00261d9c15e92b904d2275c3a387430e92020c23492df0d6e15fcb2f836b0bf205448c48a1c802700cc2bd86f900420c04295852900264f9c0e586b7142e45f4176857b27ce1e3c2be87030e921d1c056806d00f61eb462b40ad8ef64f94b8e8069015a0aec3d689f5035e11120e5c63b0c8e131a009c03300420c04295852909924efc2be8013132e01a41ac86f9142e45f435b82ed0f5a133c524877d167a276c3818c090ea61c1c3a48057035e0bac4ec8a3704a2072c206c3f31f750d6631d8647099d0bee17d831c86031c0c01087530df21c1c01987490e8e0d64180840d2a4601a424d8595093f1d9c29b84c31a0d126e048949f0b2a10fe3b3896500ca1062206c7030066008438386f90ea60d64180840c88331eb44a889f4881b068c2ca8a2a860330241d8830106d61034a91807b08311036604830107620dac1da840d277e10664d381d8881b1024293895d222d0d66905802085f71b2419142618a52161a010c033004202dc01195cb27361decac985190ea61be4383874905f6303c148828508c907fe1b383b080430d6429585190ea615f437c87070e0600cc3a48747081a008431b84190d36102c16c82610d6a1d243248373034607fc70644198efa445c2ec866f1a0d008601987030e0e1be43a983590e921d1c2068519034608741ac852b0a5200cc38186f90ea61d243a3840d034628dc13586950efa1adc50b85d900420b642c384870912264a010c5290a3215ec01088f30b0d103628c83b10a921924b1d869b0346102c16c8c54881719244d443598ea61be4383803306b2068c2c18a2b076a0c0418684098ece1ada1acc7490ea61be401981a3040e0bee1d882fb0c9258ea17dc3b1222e0ed2089c6b502250be60b98f8a850b26144f1850315b909de194800484c73f147f183f51fa907fe48a83bd133107de2d093e6809301240228f44835f4b3421f965e81ef53bc50f409d835e07da04ac26f248900ce04e80f7050a03dc513803301ee0af4059809504721d1c326866b0ebd03de04e8583013a16543a3874903fe0274294803312c616842c081a312c21c1c131864d04ee)) (q (ReplayFast.packedGroup 6 0xe40d880e9018a15ec30e82210e9e1c240d385290212055c33781ab0bda15420d5c0390362069c0ff404180822752062c0e9034e003429586db0a52055c00985b70c22185c062854905c606ac31f85cd126e16840ef9181055907be28c828506463ddc82683292121077e28c89fb062609345b48b6714b22d045b781af164906c607481a70af6003429586db00724c1c00992530ea218e4320868d0d6e152428c8463035626047a9834b2572092a0d5c6170ace0c4497240e9834e15ec006852b0db600e4294815700261c34a7883090362077c0f7830b0fa24fbc0d592d501d24fb41898e271c9a34ea074c0e913a107be00694950071077e18b81de8363004c00686db0e1a055c3a886410fa1069e00681570072004c0d3870903621d3c0f7843f0c7619248078d850ab62e8c13f443f802600e400681a7036207bc2bd86db02ae1adc1b7834b0a9209ec4c082251a1a021416a83e286970c44110877e83df1d3c01c800d021216dc33385508363069c384857b0db6494c3a886390c8a291c0f789812975069e36d870d29e2069c90d8a4c834f203c0ab86b706160d2a006c1b1001a16849e4400d8072160c0098039001a069c0d88767087e209492986870dc2019424d8091057a44ca24dc66d0aa111a615e93d6834f00e42c181a688cf1d2c35b41a7887e00343b382bd036200e4233874d0e9e069c24f4467801a10fc604801300724c1c929853708d24f4c4ca89c5203110fe0068039057a4f5c0d8429da032119c80842459d4a405c24e90108363003401c93dd0b06004c1ae401583023f9a006c00d08da07dc0d88015001a11b436d803900260a743a7843f0b42160c29b8519277e1d9c4b284b7214209148a9443f801a00e42d085832826146214ed2530ea216842c185190a421fac2118f5283631b6c01c800d08da2164a2685a10e9e14842c180690a6e12dc42f81b081d3389c07441b18b0616843b385370a3212dc6834015802a1c24006846d002606c49f680f9044a202c16f41b1802600e4006846d002a1c2436d85a10b0614dc28c93bf0ece108cb3b81ef093606c200ac00d08da00542d085ea802b00e41d680130db61c3400a827b101e1c34a7f92b2802b004c36d800d0b424efc2fc400d8072160c01c86db053a1d9c03282590db600e43b389d5002a00e414e800d0db6004c3a885a10c82503403282590b060244ac982f1226601a421f40158072160c36d800d00721d9c0328013053a005435b836f04b10eb62c18766802b15f438484710db61d442c186410d1e0054a06853700ca2194aa182210b9d0366322863904fe0364a81429d83460a7401c8013075a11f488684cb03fe10921d6c29d0e9e003436d80390b0614dc3b380650d6e15441b785cb2bf2514214ec00d0e121b6c01c80130ea2210431c86410d1e5034032801300724c1c2c185370b42494c0d1829d075a45a42fd95f902de5144012886f1392265419143ad875a0a12002cfc91dd620cc7a780051f6d101e178802e875b005c48b83d3255d0a762c285832b4a28aa0d7c3d90539069eabb9522801b00e42c186db075a00e40d78767001a1d3c430849e801b1b6c01c876700ca004c386857d075a3024954910d035e02440d193070ea214dc35b86390c8a1a3c006840712760054432827d111e10641788995034d223e47a8fc890cb02441b5816e875b00e42c183ac90c31b6c4ea43ad8db600e43b38065002606bc35b83ad04b1092e4ca824a875b0bac9eb807b256906be00980390db606bc420847d0346443413b84cb0e1a0dbc2c18a2b060e0eb20d7c1a3007206bc212c583145506be00986db0e1a4aa442c874f00720d9c2c195f90b0a1d9c29b86b71a0e109418386630cce06ba42cc1a30072160c51580130db61c3401c85830ea2190435b86390e5e0dac18383ae90a301ec1a548418ea2160c9ed48339fb23d3c1948fb6904b11c431082212a35208e0c081751f0506d60da81f4903719b4132864c90173614b3b82e0901353bc89945cf8b9e07ba0d3c1a71fcd149e6d2852b099100e690580388227250c7c7408f809650140478112899719b4266852709951fae31c96e08f8f0e0c1c9839716651ef6195832921091e0e7b88f5f064a3daa1c0cee91f1a06447a6424b850a429483a90c1205e092c1c0401581e2464c036801489a301b416f42699e123e640c88f76807309a4268852927ba0af435780390026081ca8380b3004656c42d087c6854f0a9c292464b92e63f222f6c6b50ece0c6c09145db9d3e060c7ef44d1802600e413482bd27ba161c914863d0c86573c156c9451fcd09a601c80130db615ec2be81a30bda1e0c1348529040d09a600982690e1217b46c2857d0af61b6c3c181a30072176c3a785870d6e18f41568207044a15f42bd9165148e0bb48bf84d08bdb00e42f685290b4214640d18013040e4f2498787c68bdb09a42be86db0072004c2ed874f0b42161c914864b090e17b48b290e310c24b2c1f145ed8a32068c38485ed08c9123e2478fe284d3004c36d857d0af600e43de878304d214a48c0820686130c2406242698afa004c36d870d04d248a43e8d16506161ada3e6c0f1002909a63b3857b0b0e14dc31e8269287d1f1e4bf8300861345342ec8309043e4b923dec013289a1e6e0d1914284d31c3413492c88d432b543018ad08217) (q (ReplayFast.packedGroup 6 0x158c2d7479b8efa3f8a04bc4e90e6a19a4a9994df0a5e14cc2d2810900be549c0b78df9012e0d7a274c75b09d21e6c3db8161268a35cc6d48afd2a52329a3cdc4e90eb64d1467b83831fcd1e5e25f8da289d31d6c3c887970f6e169427484ef0f3655dc28b952305591e6e3c8889726da405c760922b0f33163469647978eb63f9c2088ec10eb616943cc95270f2216942748fe7112e537c297936d19de37e422596d50f2d1e66a0183e92bea3fd23cbd22b19da0dfc62247918f22405a2dad1070ed216d2020d0170f6e098c7e286fb008257ca3c9cf8302f23a5a11ac235005d0fd608496ac87e30fd41f883ef1f710fd67e683f51f791e4680985a720211e2ead68fee8eff4df48cb477d9fc2169c7ef4757833234449e68cc08d5f0f2494c93768d4334e40548b928c3b368c67996cd1945185e6a585011acd17e607685208bb73dcc7be85df1ebd17161de812910025e1a2bac583253d15c63a992a28aa70ef41dd8a7e8a9719742c5850111d910261df83c914e10c063c988aa85570eecb7941ab866e1e5a0d3c0252d6d02b6569850115c5018e05680630b7216dc000840f0aa652342b981a705560b54180872b03961b2470c80e903550c062e082d91b621ac435a892d23a214a41d59163063d0b563af8e1a85571d7470d42a18652320a031c59d0b3e018c2a980ad0abe0a842b9948d0eba1084886901112aa12fc9cf8a3e8543018c2a585490e561cb4056948d0a9a154c29c85990b06160436482a1074e025415582d505220a1451042d585520fa2150c2d9136a0a1c14f8291050a0c0213bcc850541077e025840880c7167405685710aea0b542a5854d015a52342b9875f0aa6176c4ca85c52e621524031858303bd018e2a49731291a09dc1b58063076117163af85c48bb7176c1b3859f07cd176e2a5854d015a52342b9875f0aa625fc2e2d20b0d920a142a4896c85ab012c15394db22820b52031c26d04de018c2adc58323190aae155852485ab149416a82fa897f12fc2ad85051a41077e14281de8aef194c8da8514853f0a7c154864c8aa702b4236859d0bd50d6632995370a2905c633a8673162102b6056835902e2154c30690f71c35154e0b88de5201e52da25fc5090ab512e695e828f05263bca180cf330b8a12e47bb4171834605c20c8c1910602064c0ca8ed486033b640cb8f3883233c047b881911f2d05c605685830ae602b443485530aea15dca8384bf02e2154c2bb8471015a4fa42ce8300897f12fc4bf4553815a14a48c641b9837200ba24fd68d2a050946110827304a105c60b88577093d12fe2a996f882e302b425f886902e2459c8a14171815a12fc43485290f2205c43c545778b2a02b22a2d6f7163112fe2a290f70a8a12fc2bb91670f15002644680090f3115de25f80ad0a521e440b8c1710b06244a2a2c5450b0602b22a2c0ad097e14a42bb914327d2463225fc0ad06b31cac25f40ad8bb602b42dc85b706b218342b9861886b302b4000840f0bb611b470d916706b254fa265d48b06b902b630b85f9034615cc2ed80ad0f36044c1ae93d70b924cec0d440ad8bf2176c8868571145211f42a580ad0a8a132a2fcc5f90c2f152c2a445f98bb611b40d1859d27ce0d722f6d0b11ef6065c78642b3856619322edc5730b3e1d720a9c3cb02a50c4698583108b9f085c8e145cd8cb225da23dc65708f5172e32996fc8b930444432440b8c82102a04ec215013915fe33c9608833f19f40cf455b9aba140c69c45519f7a1fec76e45458d6e019443244dd87820eec54f4053878e014a234d4ef08d112fe2cf875a893f167428c4413a012104c7ff449d87521dea01dc03b1f91126e743817f1e21126673e817f1d9100167e48eeb01ba0012234c81b2265117e35a854888931a44b53954e887f42c484a83f320f110c64d68fa104163ee20d5ca25035504968d691b1024903a626e80e9125d0e2e16382cb164d0b5616a82d301090be61c582f91e4a05ec78a42f98716208c17c438b9e3e208c7f1434b8ca659fa191c30900661a5451b43118ec207f4176831a8613176c806429d86de0f9a0e2c92303890936aa68a2a849712fc40441f78eae161a0f7c45f03de3a2c0bf8f1483df05e40ba8e8083bf10c479141c588f24f6c2e484c88363253480b41ab98a634fa0d3c4710a8903161d883af04e60c7a00ac0151e5100f60e283ae807329641c58ab4802725a44c3400d807200340ab81090a5200f400981230a56031429580910a520af46d285851469031636d857b03ee072c88b8258802700f400685290a4e16840068529007a14ac264857b0bd61b6c00983590a922cf40ab87d112e600ca01ec039007a11a42d0803d0072031415e90de818b003401e86af02ae004c2bf950d259a4f7406285b705390316006803d27ba055c2bf92cd2a1a14ac357801303561d3406281a68357003401e93dd02ae15fc966950d0a561abc009877d034f176414e40c5801a055c01e857f259a00e429586af0a524c1c009912d0c6e0c5c9ee8313132a1a840f7403d80720034294810902ae004c36d80c502464a4c77795930af61f342a487d10efa00f422440e9893a126474d40c58b4200e400680c5012e004c0849169254605ba062c1a7002600e400686db0356031433781b10e9e042407485b90aa106ae294872f0e6618ec2a440e9801a) (ReplayFast.packedGroup 6 0x27b43af8fe696c3160c00a4b57875e17043358b5716b71d743a187471a0d2d5e1d7858312d9202e2908523101655e2521cfe714863ca25a4c425040d2ceeb0a80ac967303cc49084ef2b9d2cde9eb82bd0a65248625e85189053035cb8b80d48fe31fc449085a48c3b0664274861d105242ba599c75506b92cae3aa918c8827495c20942c990120b247e948d580f245920c7c8d5031e2392593c28515f12c7e90589ca961b042412c495780c60032225c95708962c32526ca4d1fcd255e4ab8ad488834584220488d9f1e3d3c77593ab11192c4e4e28199017a2c5cb668ac08013400c7948eeb1e9e495c0049008956b386c35b4a618102187a507ca0f1f9529461a189de949f0cac81f4a4dad923e3a525c3ab0f8e3f9a524c23725d11dc6aa38928864b0c943b88f6d06524102033d6af1bda019a521c1731f1d24a67f38ea502fa3ca2446cf4f111a3ca23c9c0570f2507ee0fd81fd00fe24a251cd10d0a3128ce25c9067206e0a5c77d444f889e115485b4a27a21a272a511c0f1144528962ae805f0a5d0c963b88327064a3d52511c0112b9d017610c805c943f090c4fa43f787ee3a52507d5db1e390fde0bb8f80837301342ac855707ee06e435b49138726277a42ac26504f219323c9c233141e09fa247c26d10aa244cb8e40fb891e03ec3c941759f0a05d47904a1d8cd619a4ac94a1994123f7a509ca13201611547fb4a1388b2114c7fc4a0fa6ae2ef415a4a0d9942328c4708c9e94170e6c59d498d92f63cfa0ebc22103ad1e5e1df898c897f12fc3cb4a099f0e05cc79149ed872627b24fcc9f91671277e4ef9694940f305419f8c4293bf277c9a8401181e20044a0048d180f62342502c3370686326a501c2c72bd927ee1cd854a93e7448c9ba49ed87060e6c61447998b1e1e624d6c6d70cfe26b24f1c2cb0cae278a4f2c59712d9278e4f985ac9293466c315894893c30ee419b95fe93bb141463e49d993b2345c2848d5093b314149c749d7a17e14fc7ba43398ac60ce24ead59306112746162835893371404b7346ef8d8e1ae437746839336332a16ec68305b9272e05b9717017127267ea8f8102f23a524dec10716e126e61618b82936b0d3401d46018c060cfc1e0860087f30cfc1fc49b187364ddc51c88ab276e13821fcc3c107f110e621c802e935b07a41e082e5066e56324d5c39b270526a61e0867f2659269e8fd82d920cd26961cd973a93430f24908499f815246724b9c35d292a06c22e7c973238108962e782252c0d184e939927485371b54bb641f183e2184cae0423184620eec14d49978772265a0a7c14f281126361e4898c933b1a2425149978d720ba44cb970c86030e6c2c8830092d318444b49138933734acb668c7e9333075430349978c4e5c2c29e87e5065d264e8868c808c03492c3548600931f21dcb2e41d185d20cfc0e8407385ca01ca4c5c3372529261e359870e92f3319440f91b692ef32042818c8c92e721fc3b2919080eb195403a419f885a067a4b6c03d0e65079e20781e692d713fc3124969a5be45320abc1571395259e0ae92fe92cb1fac0d847cb83de1cac103473f877e1f2c39f4815884620524aec7690a29256692688a50a2903de07b81ee87ab0f5419b93ca847f010c11f402181ba00824a8c8a72561120624089f49213165c484494381ee161a31ec5911a6503de31e864301ed0fce79f8f3d07e63d0a48fc91f0a31223e4478f2089bb13744a1494586860cdc557494394e20ee4537493b878e0ef41e18bb68143090c05049399faa3c9417e8fa8842728f4109827a925f0ef41e180bd0a1231aa428c7e3112e21442914927843e075a491cb610ac62d5a48fc9db2cee21e248dc0811af5244e1128710911f3b240ca8f1490df575462648659fc23fbc1f78fd2815b261405648619f123fbc0c98f4890bf1ac438848599fde3e240ca8ee49083014c4fe4829a15a169c85848258e521d6a14fc29f07d1105622784149047194c99c46ff8dfe1ada0c3c0310896061a206cf8f1dd606547fa43f187e23f6c2068fca825b0c9c096481ba19a00ba0e7c1cf1fe1203e3048a36901712dcba148098286202220ac45d200d092e079824b082920260a48f3e8ff7434c7bd853f2189112e748844b1d451fae9059692802b005480b45139f8a144c7e044e9a98213a23bec47d0906146230bc6911279144e2d38fc2897f12fc30b44e9817a4c9c58b44659fde3fc42d38fec8897177c74e42c982823d220dac2190369025e35c9362808313cc02084e9012e0b243db432387264de2164c16b02c254cc39a873328da072429786390c7e1d74299969300be169426982c91ac2445c1db83eb0d8a1beca1c86f71052112c1af80bb2b7211941918da288cb1cf445887b30646066c57c42c982c218dc8c3813d112e186c23282c91b462e4c1658032859326243be8033072e0b2c1648fe11406281c8b985128efb2df452f9529168d098ea948b408083025c3db816b09d254cc39a873328da072429786390c7e1d74299805f0b4a01043be8d61222e0fac37d94391052112c1af95b904c51df631b9187112e186c131c4650b4e098a020d53300be1d7431f86390efa358488b83eb0df650e4414844b06be56e4020444b89e2112c15c477d8f6e05ac31b9187112e186c020c77d0082429a3bec77d12b23f4a3e8c5010f9b)))) (q (q (ReplayFast.packedGroup 6 0xd74187831501272db435b40578346024c02b825d04de099c03383a9074603e4936830f0372522c189948b1fb21604294852d053e404c04c88091f1e3a947a78fad1fea284c80880450206082c9fd879502590c4e0338313095e12d414f864d155a0264277955b0b4a406499d8b1286274fb428c96150bcd06e62c1809281f3024c2c18a988127068c02b825d04de019c1d483a306fa06c45998cfb03622ccc084816109961614b56829f132a1f1c04984cd20222cec0dc409381f213bc250851880af068c03383a900ae0e8c595926d16c5015e2c1806703460ea4599831913ee0c4c26683a319f605841be809309960f9c3e3805703710c4e03381a307522ccc1d195f90126199c33685191bf216746d2852e856717cc7db41b986ba1e442958313202e163c66a8d4d22262f92049c3a30b060d7418c810904fe1914b56406781ee024c35a864900ce0dcc61a81b880cf019c0dc872b01260acc2e084c1a45212ce000840f2b2656ec0e541b98346386c0494067876a024c35a80f718c6019c3a486a70b06024c15980f70d6a1a9c619876680cf0acc04980f704e6318c0d186b10c821d448e88367069a533c03388b51752251472d406781260d340334093856603dca0287cf082612cc43781a3069a253446a82f9141e251444b87470e921c9c1ba809306ee0a44a7782f3098206e498b48978566104c25980f70f9e21bc44b894d9ac61d249b8486f8966104c3e782b310de1d7444b48d5a8da272a44bca2714a121be07b84130eba4dc2259c0f708260e9c3e782b310de289c259486f874e155e39587ea8967104c2cb81a30f9e044a209c7cf056612cc58f82b30966282c20987cf0aae0d340d19405141e3b7c4a28f83032a21a67f387491fb512ce2ab81a308261f3c15980f7280a358c11b874906f2167c08784b28aaf068c20987cf056650143ac849f116a12ce4bf834d1501104e15983b504da068c20988690b0221543a3874f1369104e15981a3076a1d6413689b50eb2068c43482b310de131425e84b30982122c3e780f7280a0d341f58fd91bbe25142d2853912fe155c209486f8eb21f3c1599405034621bc1a68fd9034610344a2486f869a068c07b886905660ed413c8b39202208dc7ec89552c2a0faa434c75f0566068c3e79405069a044c45a897f1501117e359845e8f9f160c15987cf143a03dc39a81a306ce5cc41d395932a4619a4729886914724432434c75d00751f3e2c187ce905359bc5a347cf83460acc04880f710d21d7c00a8637292a1614035807927ae548c33687cf22be4bec3a7882890d31d7c159973101ee0d9c44b434b86960cca414c2b301ee0d9c1b78b610c6e1f64a4a8583010201fc035807900824f5c2ce97190a42188c279c79107ef25f419942b389e60acc35a80f70c920de41bd83f712be1cac91443f7a46e0ace27982b303460d344a289c907ee21a40d18fd886530ca4193897a86530ca47a142b389e603dc5ab88b503460acc148882906ea21bc35988d4905313cc5ab88b503460acc148804b01ee0904414875f0eba1d0c395917d03ed20a62798b57116a068c04c82b3834613cc61a8a4d129a03dc1b281a316ae22d427981b112fe1cb41a888290b020aca4a6c0f7135e13cc0d181b101ee28ec4a6837d076e0d347ec8c672e8e22ac3b48515183d2d5e27981a3040e07bc434918c95331d748c64a2f945a09ec517919f03b52a064a28fd894972a9c1e08a78935f1d344d74945928a2a1c19f8a9887ef0fdc7e54a37828205247a44037806e3cf24e6caf50ac62bfa44bc1a313690b765408b1b14ce0b7458c480b89e21232279c1a31016160c279480b8b06068c07b880b145622d431b87d9292a020403f89cd2a661ccca3697292c221d743a488970c3628dca4f8309006614bc34a805f033202f4962966503f20e5c19249cd8ebe0ab2405c0f706d60d9c405966716ae2e3c4e64a398e8e292a4e6c36706d6599c5ab81a324a60d743ec86370c3601e403f94950b4228e4870879121be273431c91892cd63ee25abc1a30eba0d7431b87d912e7186c01d480b81ee0d9c1b681a3076a1d7c265835d12e618dc3ec808100fe01e42c2880b16ae1e4492983330c4225f25abc07901021d7c1da837d0346202c3c887c723fe437c34880950075292e2c2967289e74a44279449b893616342c78ad68f8f0ccc4ca834b95f22bf41a58afe89372b342c88afc8933126495781970936073a24cc4991dcd03de0d180f70f8e0eac70580f707562dfca368b7f16f603dc1d58b570346272c17c8a4b0eba1c9c3a3964496ff2dec07b83ab16ae068c58f920b0172572c7298a4312be0fc25bdc1a316ae03dc1d589090ebe29324e0cfdb13823d025b7cfcd06530ca47d94a518346290a07bc0f716ae24243af80f716ae24244f6921e893f1d6452140f7875e2944395866b0b822d5c0d185870c86120c3ae859f0e861adc07b85330a5e45948be92df010201fca5a849f287e17d487a40f7857a117c07b417582ea3fc25b6c74d00752d962c080948f7b41143de8f70801348ac0044b6387ce00ea528c3af0b2e00f24aaca5112a92d5eafc858316ae0eac5b2875f0eba54cc2cf8b630c6e5254040946d24f92d965ab83ab0f8e487a5b1cb5707561f1c2c181a31692548cadd8e53057a1e6c4e68fca96af160c0d18b570392) (q (ReplayFast.packedGroup 6 0x438209bc59d295504b60508005025a522c94f412d800a02842c186b10d6a48a498388e68143001416a86b10d6a02843958ab48143019c0968315000a0b542e080a0825b001416a94a7000a04b42dc8d8100ce36c416a85c105b216dc30c8001081e190432386490c7624b461a82bf093a133c91f80ca825b001416a94a700ce001416a83a50b8216dc2dc86190c8219244968c35025a127425982bb175238644e2805c825b0014000840f00ce16dc2dc861905aa1704058831913a503a6037806d2efd00863248641056e0ec4074812d299e192432082b70b060082096c583025903a61d88001081e191c35a863b098e03a49498deb018900865d484dd1ca237dc7178e3d00423772096c6490c7609fc18c929e81d3192431d827f063202c2065c63b0c8e000420784c70b6e38246f78c0301d20a8470240a1898202c2045ce09028237ba02fc7971c19017605e85b90b7a07f402e8efe80af000420785830a5d0156a45831e800b068c02a800500ce015c17583a52d1e1d6202bc05f000a015c1d8872b0fd6001402b83b100ce015402f87cb061e5a3c3ae4055800a019c04583a500a9022e002805707621cac02f806729be1d0c4ad87eb03dd017e033805f074a00143948b5a80bf001402b8067076201563ac8743222d0066a45918c800b006402a8067062a001402f805707620bac9bd82d916da445a02ac0050b3e001402f80570762019c175937b01160154146813902760c7c03c802322764632045c77b231901564bf82d91f92011e4dd8a64800b001400cc05f120d00262ac9116800b001402f920a800b019c02b83b105d600642aa91790a72022c02f82f70d6e4cec2c0859d0ab2002418a8319023e14b409680470ef602dc36480b91fb2009403d8a3703f20012023c12d026e0154023901280ab0ec417d8241143d011e227880911f23f6409b83b106ca0fac02a82a705623f2412781bb008e27d406580a10a3626243b98fad1066070c7db40a1a0321bb4225405587d6113c47c80a100aa27d40dd82a30026093c9b9833f10862952096c97f0132404c9c882a707d620242278ea51f5a210c7e482b101c20aca004d18d0ef635a4364897f12de002200cc05f2416019c02b83b105d6022c096852929161adc2c085a500be00643bd8d69016e1b24121837b0dce0fac34487f10bde0ae200cc08b025a14b4033805707620bac294948b06320c5435b86c50b12017c1be8fd900320bec04c90130c7e08f416e89cd0dd6159c0ab856314ba2bcc53b899f1595055e57e89b114f10066033812d0632022c296805f062a047c02b83b105d6522c35b85a50032019c17586b70b021694050897f0dce0fac0f981370872120209bc04f1066231200cc04b09f21b9c1f581f3003104b602f920b0116015c02f918d1ad21dec03383b105d61adc2c0837d016e1b2405c802312de3f2403c82bd026e04cc096821112fe450c86a80930695022e02b896500bf017c2cf826d2916019c187805f22f2022c1d2858319f644342ce83e70a32265480882850c39022e2c1805f00ce09b4187933b00ae07fca459179062a0df4297808b083e16740ab87910bd600ea0abc7c7228200ea045c1570f22554404541578076566c1fb405f80ce09b4090936d02120c3c02b837d00be1dec58695932a4656ec2c18857074a0db415e86b70a5e1e44ae8874b0f8d017e033826d02424db4187805f02ae0e948868cfb0b421adc28c874d132a40440d3c0ad164d055e2c1805f00ae07fc92983b104da1614033812106320c3c18a85a10d6e1d2cb3981570a4e443c12e861909e5055e28c81568117265424d901680bf019c136830f062a015c2d2858325f2022c1d2872f0842454467d803b034e017c1af408b84da16942c18067061e1adc97c81090b0a048418c831500ae0ec41b6816d00760b643488ddf052a069c0ab85270372206c04581ba82af19bc0ab852f0f2225c41fb41a7a47e069c12e41578a5654342ec405f80be055c297426d8b0609b214fc2b50bde1122136c26d00ae0d74b989523274600ea136c05703fe4434b49835c8033006424041a989e21462096c12d035109963c18327149d097625b852e838b0f641e98c70837313240e2879121e217a43aa83f6801315548bc8008826f015403c806705ee169415e813709a625fc1a58f8f20263ca4446856118b9017602e930d0179069e8bc8da4825b17a43f840f98c8a18fc1fa40938332158c578405d817a5c1c560405780ce0ea43af81a300ae09e4132805d0126019c1d194050b061604326874f0d1e3fd420684dc8127019c02b826d04f2099402e83a301260c541878b0d0b3e069c5b688e68127044c2e4812d00ca1d2c8a9405d834601740338057074650141f38ff5081a27f202ec58300b9020e0ae808306a501760d180670752015c13683a300ba0c5404980f8834f0af44a140f99452522ca0283e712fe126c21f409380ce017402b83a31619017602b80670752044c048826d04ca09e41d1837d034e05bca0285c9021a16148a980c507ce1f1c049933b0b3a1a4c9d1805d2b65024e2d284ef0f222cdc4b384c680af068c04980f900ae019c0dc830f0d6e1d2c5b240938346015c03383a3075206e4936830f012506e62ad80f9834603e4137805700ce0e8c1ae830f03620424096c4672d5903e60d1806700ae) (ReplayFast.packedGroup 6 0x4b2740f9800203e2240c0012ce50046000801088db00045114469800221520a7c001029d074e00081d288cf000437f444f8002247a225c00123ad11260008a4084970004125443f8002152221cc001292110d600096ac88430004234441f80024d1a205c00128110256000809487ef000450d43f58002341a1f9c001142d0eb60009152873b000449f428d80020a321aac00106a90a2600082888237000408d4399800257421a8c00106a10e1e0008dde86f30004b65436580025a3a1afc0012e590d2e00091d4866300048fc432f800259da190c00128050c76000961486270004abb42fb8002445a16ec00129dd0b56000916480cb000403242bf8002501a15ec00128090ae60009394856700049ec42b180025032153c0010f850a86000917c852b00048d742778002193213ac0010d6d09c65b891e1168109b61c78c0684d70e6caf894308307060c05e426187364e0ca18819884bb2254111424fa39a1f6c4d5424d800247eca0183ea847719d433d8dbe844b28ec58a40c5aa0e031202fc6ad00bd088e1cd95d88423214c4ca420da3fe2652062c0c50521080e365833f02564b8419841f987860cba0f9c6752eae14520f8c00102aa488c37f41dd8002445c8b241d9800203ac13b41cb85b24bb43bf4183867e0662085c991163503be05c95cb00f603ba07ec3c3272503bea8380b701720ad4012895081d30f2cba340cd87365772065c2712b95031609c93ad027502c65028a06814301ec112409f86fe2782047c10f2b05008633c802081171a2c0f84043808635c2043ccf507e5018606f84d680bf1b542a3405d81be021a02bc24d05f100861dd918e80170f5c1c34001834600840058001081e16dc2dc85bd00ae01b4027805101d2385c6dd8e191402285476681d90b82163c51840578042015c3b3800b00ba373c0c180051c1501760108dea80af385c010c00b00ce008435a808f00ae4ee4a64831c80af002c033808f00421ad42db85bd0b0637049c4808b063500860d1802100ae023c058805c80af002c2db85b90142008402f808f001618ec39885b90b6e027c062806100ae298431b409f8042017c047809f1b81031600581552881027e31d87310b82002c2db85b911aa0184a7a807d0b3602e202fc0c50042027c59e80cb0042027c294800b0c1a0664739921b01de017a065c09f001616dc2dc80a1a61247bc30f405d8c9218ec13e8001081e16dc02e409f8016386c047802112be531435a864906e618ec90d827d04b9008604f808f0b82002c2db85b90c320084050409f811e15a404f800b0b6e16e430c80a10042459c51e40218d6a16dc2de802103b90316005875e8143002c35a832100cd027e00582d4811f002c002402180420c72045c223274d017e324863b04fe000420785b70141015e35a807f00ad01767018c0327861382010c001081e18ec2de821f2aa9002e0d180210002103c35886470d6a18ec2de805d08da023c02f800b039614a4267808b0e0e1c0c066831b0426555403d843481170084047805f001614a4156400b80be023c010852904d6204c24a808f00be008402e852904d603cc9eb848b013e002c409804f000216e42dd8abf1c361c1c381808b01fa0e62058d21b2989017e0008021011e0174294805f03960c6420786470c76133c32485b71c361c0c066827f13a5017e010808f00ba15cc2dc85bb157e000407980b11026027ca78973127ae1814027800b0116122c02f83988163023c01085292451023e3b385750042017423693e880bb00842b980211c361c1c0478649295602c40e580c51b821a6c11d85a5001a1d248bd840b00b90316010808f0162072ca558e1b0e0e07e42dc85bd063214a40f9869b047616943a4840b03fa032a058c10b011f02c43b38583011e258406285c10aad03164b08021011e1c1c062875a811f00842b980b10d6207e43868021075a384c047823b28e6482c5d481a6811f51cc04741f980421c0c70d41cb8a524a42085c10b0042000420786470a52047c0e58274821700843238c3304c1018635a85b70b7a0182010c1a3004101862e0872b0e41015e110831b0c6d008602b85692916008202fc1f90405008602f80210d621c3c42f856903e6370439580010116002c6da8e1508aa19246f2875b0e92042c17d82f7048e39e470185f31c090086914805f10be1ac438785690d6a16dc2de80210b821cac9b5831b11a9008602f80210c921ad41bc85b70b7a093c18d93892989008602f885f004212f4255402180be217c358870f0ad2190432486b5041a047c03082110e92123c1bd82bb211e522c010421180be1ac43ad870e841b1ac402f870f0c921ad41d7820d06f5017e2b486490c76055490d8e1b2452017c6e083150e560ed48cb827e80bf386c2b486410c921ad42dc85bd0422170439587530ef60de446a839d068e52b4b8e82b907d6017a12ec4111c15084670d86490d6a15a41088379049e047ca458061175208a4705424f93da382a108c1550d6a0c5423f820d8e9239a2104c5a10eb5031632486b50e920dec0624203a42638da058c575016107e610482031c3907ce6e7820d1c2d0636348818c83d701bc03485228387287439a41bb821a09620dcc20f03d5055e0188e8e825b5b6c7ed40a19c4e375c27040058346001431d80a105aa04b404f92290e56))) (q (ReplayFast.packedGroup 6 0x2bf41d7909f0d82189c29e8f6c8bd32a4457c8aa7066e53b453c806707060ee42f085a115ba19dc2f485cf8b9e297a2f4c5e10d1e2be42d08add0cee0cbc0d389eb15fa1d4c2fc45e1954e2bfc2f48abb070617840d58a908bc32bfc55385e915765b3419985e10b4a1b7c57c867523a622ac8838383078a4c449458a5f02c2234c47985870b1222ecb898afc8bc317a45538af915fe19d48e988ab220e2aec1c1924104561e9453c928b14be0c7424186170cd62bdc2f08afc8bd32a9c57c8aff0cea474c4598765078a17a452f89bf21c917a65538af915fe19d48e988ab0ed217a454884eb0bdd17a62f48a79154e2be457f867523a622ac3b488ad105e0bac976889515ee10a419985570b0a1694b61824d15fa126ca1845e995f22bfc33a8aa7050e0b1c2f983eb0de617a2300c59f001917e633593550b021cba2f9caf90596091c16c85b70eb62bfc53c83c9072e55c41f58a91074a41722f8c39b29d517be57e85eb8b2e5ca22f4ca5f23f62a422e4d187043e00a4a8545c7a5b216da2e0c06900de148c00145bb85be16da2dcc2bd149916de0d18fc88aff0c3c13a42fd89e217e2086c10d183503fe07f81c705fa5c82162c22d058a15fa2bac04d12fd151e72794ad0e2114ee347875088db19fc0f487d6802311b400880ca8a170a8448e44c1a56e102a23ac5410a763de2217d0c30a7a3dca166c383192109c6002966284c715cc250423f8cae0b2c3e9883f085d061632a960a81930b2c0648b770b3e0b2c52c8b4101ae04ac0648b77030a2d5411f968b16e61d4c36d8b75070a0ec40d1844b1e8108fe1658a591682035c09580c916ee16845b5851916ce14144874185859629645a083c3058e2c940648b770d1e0b041f091a1030a0f8452c8b4101ae04ac9bd85a105e62dac28c8b670276253a0c2ca591682035c09583c310a63d0c2d0952c81930b2c0648b550cea0e0c5a086d305d25aac52c40c98192035c165818516ea08fc59a8a590a9e2d0211fcb7507360bac5a083c50392155c5b9418585962d0413888b30eca06141d282cb168209c44598765030a22b441780c901ae1cdc2608b73085213843ae9126830b2cd452c8393066e5c9a064c2cb16d60b2cb9b88b10ed611d406485ab0b12120c52c858702c2098a064c2cb14b20b2c47f818512060b342b2880d0f0a5cdc163847509a622c43d982cf07962d04095943b033a0594064418588ea134cb9b88b10f661dac45587a30da214e439b82cb120a0b3416385ad2a5e16242af85650ac2120c2998a590346161c08a83cb008205841be819b047e061223ac5390e6e16920e4c6b90d8e4b9a06bcd2301ae34ac0e48d2f0b6e2f7c5658475185e16e44d985a10a16332c2b882a71a5a1e6432789d911d9142e617868f0db60d5cbb9924d114a151c3a9896d0ea2162428545479a5a1e6498f447595961a3c23a83b707c2332c63f83832c7a448c3ff850b0b121e64a748b692c0234a2285c3e1199631fc2d083832c7a1fe43b589d90b5911d636d87510aea34a43a98d2d0f32194c2dd88ec83932b2c1e581c916d20e5c694824fae8e43acb0041c9834607242c48acb0796348c39b8d292e8e054c45589d90ed250c4696866b028a332c11b824f072630bc8fd831d07d5093eb9a8bdf0b020e1a0a2c3cb2e8e22cc3b288b10f6622ac3d1910702a61414285838302ce171c23a854707f6066c0c482cd028a08fa0e4cacb0796093c6949747115622cc883876524322da4a7481c9185e0e9cbb98cca849f2b2c1e58d230e6e34b43cc88a91d823fc4665836729bd035e69186e901ae34bc2e08acb0796473445588b30ed21d949928c2f049e23ec69687991355093e6978acb0b12093c2cb8d2c81af17242f485891596068c06b85b717be31fc19f83c32d063fd41f08cca81af035c69686b9238e5a0206bc5b70e562f7c06b83e119965a2c63f45e99a4616844ec974a8b93348c37485890f32168468b8d2913b2003433b852f081e273c69280052a65170637486828b7b17c47fa45b78b8216dc2de8d2c8b8334a41638d2b15960f1c63f833f0c021704b298d27185e01ce03988028b831704665838303a117063008d270d0e1b8419f83c1058e0ffc4028803264220bc5b48429112a34922dbc2870b6d16f66948d2315961c6c3cc826a8b6f34a45ef82c718fe0f043a981a31fea3f241f185698b6e0b622b3d1070ed21c7c15540d78ad230bc06b85b90ace348c7ed9745213a16ee2d089d88b730e441ca837f16d234b466585b78ea64dc22b4c5750ad1166e3a9955e8aeb0e5c1c18b6923f6332a2b4c56703463f6a06bc567185e0e4c06b4567878631fa06bcd2b185e0d0c1a6907c81374bbc04d80d68ab348b4a0745578dbe09d22aad16d148e504a2a4c6df0ae6049c13a855d061e22d22a3c3fd10021ffc88390e90d55149e2c189d48a370bb4b0d44f38b06293226bc58f10e112de1e28a54885f10bc0de9304847322b49ad423585d22eb20adc239046902ae055815a895b12dc25682768997197432c8d3c898f19e44e844c18dbe0bea04dc09b04ed041e0838975137912f61c18dbc894f195425344b587ce3fd2259c1611ec5129e0548661103e129a257ce972b963eea255c7711485036606c8a2c833f1b540cf44a18dbe12763878009860e09d2000c0010011104e0008412891f) (q (ReplayFast.packedGroup 6 0x1bc2908479006619a400e8387117a237c035806d014e54140c68d610c1e230200ec03303d6007400d816f0bed029e034806f014d012ea3894ea806700cc00f88de806701a40378521006616840c684ff003e01ac027801d0036012c036816f11d65414463868b0ca619d41c7828b06b221ec45e403380d201bc29085a100d20634027804b00da1d6c01991fb05c20ad4161403380d201bc29082950eb607ac00f83b511be0c840194295831a01ac034804f003a012c03683cd0eb60a5409191fb2b0a0b6c161c5b7097223d44a04295895600520c6c01f11be01ac036806900de14840c685a12a0a007400d816f06e207ac1db84ef2e8e0eb41c688ab0cd2199445c876911d65ce446b418da41607aa019c5bb1179007e034806f0066007c053c5a10a41007e1988033014e01ac03481a100960134036801f05b606341618550831b01a400d801f226600cc198806b034200743a6818d06ce0bec0918b48831b00cc3a48574803f00cc03580690342012c026818d052a1d244bf80330e9a1d3c19880690036007c036836706260bec0598a2e852b0cc411b803300d601a40d0801d0036012c026829123f616142c18123093228d494983990e8e26520c6c3310066029c03484d080670cc403580690342006c025804d00da01bc0c685830006170429084ef062644cc170829505be23d42a8836700650b7e027804b0f410a56034806f031a160c00185210b3a058452289f12a52260a0c6c33106ae01ac03481a100960134037897f0eb60b7c261818d1476000c2e097290a42139c3348648831b01ac03481a10096013414883eb009601ac03481a1009a25fc3ae875b05be130c14a830d0d2a0e0438180031cd20cc4028804f031a3d8c32385a485bf01ac03481a1009601341488331003a01b417082df2e524bb4154812300221f2a14ac33100d201bc29084ef09ce07ac14a8669070e23d2198c06b00d2068400e801b009601340b7897f0ba601ac03481a10096013400e801b02de0a443a483310b2e1d52198c06b003a01a40d0801b02de012c02682910e921a6c037852300a212542d2833107d91a6e00e801b02de482a2e9c01d003605bc025806b00d20684026897f00d601a40d0804b009a0a443a494df036e174a2bac3cd0ae9126600e801b03de05bc025804d03de28ac1b384988d27014402689d72191073e2c181ce8d17164490588ca8d0722e497688c08cf7168446646619ebe412429f904e8ab31cdcb9b85588c9b1944acf4475836e537a217c475085d1926161838713460b2c47e42c391ea24641618940814f0f840534575809615d2198c4832a9d029e053891106610d4e035806d06a5191e028804d0d6615722ddc06900da0a1c16385ba8c83575c16c463b8cee5baa203c6db0ea61c2a088c111080e05ba1fcc2d9165e16da039c07307f1187e4dc8bf0883b1074556423585ce08d21c6c4790719129e3d292811405028605082de871b19b413b435b845e0e344ac835a857319b415c446d8b1e0e6c8f39430887b1b5c163923308da466c316898e88031b6c21e800d0e210d0e4138075113a128a11fc46327c21c2a0e0c5050cee278a0d9c42d215105fe5358a9d07260b2c1a1823f161207040d195b516221b74200817f03663e820bfc6dd05b2186c837808b05aa3e9478c971d0e563a3c0bf8fa8880316dc8378fac86872c5c53582cb153a2c6c1a181a30eba3f2490b8fd8847f2c5c11f867111ba05c211fca9d07262c5c53582cb0346079c253946d0cae08fc57485050d3a21fc3b28401066e2aca11fcb1714d60b2c0f381a3094e11e43318a9d07260eac1c38a8505b208b42db823f100a568cb0044a78cc629ac1658a9d07262b64284858d015222fc4bc84af150a2ba41d58691070e23742398171094d18761e58c7a8c1b3fb43a490108c0b0f9c7ed45f98a12054a20ec41d02b517ce1de89148bdf0f0c1dc8ac081a7034c39741b78b2e161c4848643000a482c2ce86df0aae15cc24a81270a5e522c150855d03ee21b423581b72b8117a61c181672c7a1fcc3ce45e185b216da2e7c3a525e50afe37182be8a4f149c2cdd71300cd149e0f38527000a2424a3696d92b262e3469980a90ad21d2405e81a307863a62293c5970666019c002890928da5b64a9995930ad21d0c2cf85a105f6003428c81a32a4e14bc2939451101e28fa2b4c0052f0114f62b9800c83cf17845538af911a6167c2d0800d15ba14f455d859b0db6173c548839305ca0cdc2b4875315fa13ac36088a1113e20743f08275060a1f5408a8acd0936079c29a45698bc22be429e8abb0b36173c54886db154e474453c82c7131616dc2b48afc8b9f1b6c17d459b8a7a2aec2f08af900ce001417582fb2cc61d0c3a68a7914960b1c4d3453d8bc2167c5758aa715f214f42cd8333132e21f457e971314bd166e29e8aa707722be42f085a115ba19dc2f485fb0bde166c2e745ef8bd214f42f0859f0db6112c1c18aa707720d5c57c800d15d6068c469827505de23cc2f7870f06160c1c5a48259148517be2cf87490e8e1c142f783b108d20c3c95785832bc917be7b6909f064a14fc3dc909a8bd3178436d853d07062a9c1dc8af90b3e00340d1870b0e221d2413a83071fb514f62f0859f0bd217ec2f080670db62a441c18aa707720d5c57c800d15d6112c38587530e92) (ReplayFast.packedGroup 6 0x8c89d847d098a108418f864506f621346114147a916531c148408f83ce019c00281472652023c0b1816719ca31c40958f6d02ee05cc7448f13298e3d0a0b1c0051f2a058c15e8e8d02fa3e146088f1682c700140338147011e079c0d18290828f079c2cf81b7028e522c0d187550131051e2cf81a3083104660f3859f07f2167c0d184190dd2104c0f382910a9a216429c83991fb6223c02d8f85028e15b40b188370f1a155c08c828d2e9e09444264419800a06dc24f4413834657942cf83f903cd0f7e1ef83dd07b22ffa1efcbbf07be32a21fcc3cb07db0f0c654439f82ce24521cec6df024e0bec45a43958cea19dc6b5437f85f60f9a0d7c2a1230d017e0d7812b085a017a1a7c28d0ab90d061a083fa849f0f2c127434b920221ca1a1c68d069508d63ad83f884074c3ca45853283f30bcc13a41c1834e286207bc59f0b4203dc66f834f040603dc0e08743046a1a3c280834319da158c56285af1096212441387e724a222740fc84a2868708d4280834f040603dc0e08ce9068620741bf8849105e43bc6139713223e2d7a1bfc34f040603dc0e087d104690d0e1a7820301ee070411a8563109616ba0e0c1990ea6343a07bc34f0e8608d4101868f0a12167c2d080f719da070467140f78b420d3c3a1859f01ee08d4284868f0ea633ac67081c18686212cb6e40f78dd208d4284848b01ee167c2d0800d0a32068c8058563124633642c681c081ef1ba41a7875f0c5203dc2c094e8846b0d3c1018cf70ea6149a101c23504065a2211ac5a10b3e080c4fd8cd88407197424582030b160e6c47685a11229080e101833303ce08d4638420399e61644a1888a50eca0e6c0d181e70db614e42258c71078604ac5d883fd066a0b0404341f998f20f0c09581f90d5a080a1a7c5a10916068c48a8c74846b1ae411a43038d725c5211ad303239d014e5e88235179e0d3c5ed80530ac60dfc5ec86b906050dfe1a780530dd215a21a7cbd114e208d45e780530ac6068c1a790130e9224ec7f7434f94e208d402986e927ba0e5449d8083069d08d611a839c86074c6c5db4235846a2f54029873706fe2f645e88d93115e20fcb068bd30b2e0dfc5ec80530dd20c0a1bfcbd106fe0e762cf8bda872b014c19f8bb686ff014c36386b9072a22b4455882f0ed24c545e5859523ea0dfa1cac0531b2608d62ce8bcc82b70b2c2f0405397ae056c5ed8395046a2f34a3f80531afe22bc458883f0ed62f445ea85050b5a48d42c48b230cd653a4397809f0b1a2f2a029c235179a056c5ed839514e20fa45e88bd50eb61414029925921590dfebad8bd2846b29c40ad8bdb0b3a2f3c1ca815b17b61b445e8873d11621ecc241823517b2165c1bf8586846b056c5ed82351796482c1bfc16128762eda11ac15b17b6162c2fc8bd482b70f8c5e885a1179a167c11a86db17aa003428281a30c1a3fd428c844f0e8e3ef4165859524162c8c29790cd00ca056c2564235927629c204fc1a3073e0f9c11a83ed013e31ec610837f077a1aec7ed8bc90e560e7204fc235073e027c1c983831855027e1cf85d7220208d41f381a31fb61cac04f8c2b066e3f34383920b08131f64299409f873e0f9c0d182350bae3f6c39583ed02ce129c04f839d17690fb61f381a315662a7456389fd079a027c7ed81610e5628a211ac675073e51b41be83ed2e6a1664905839d02c22edc11a873e87db0fb41e591e1115622cc8838765073e1664a36837d2c7a0fecb138337073a2eba1f6c39f07ce068c4fe83cd1fb61cac1f68409153e0e7436983370d5e29c2204c9fd0d760f54537839d864219ac23e9527229e11041ce43ed9512204454343cd87260e0c544439f874e51b21cec59928da44343ae85490b49014e1f480531fe90e667c281731e410e560298408870b019412c438182ce59b41de843686e304ac7b543538ea60cc60d19010861b1d74aaf42e18ea61cca16fc38507760b1c16f880107f90b7e1c2856685b71f9c3d742c3872a47a49508caa82231b7c0888058856b482c0b6949700050ace03682b2854f0b1c2db429583e214ca088d2bb03e2049a001c00302210a2e001841c82b7000c0ad41f780062052020c003008107ae00181f68343000c20c418d80060e720b7c00311e5029e0018844810b000c153406f80061eda036c0030f5900be001802e80d7000c042406985ee1ba4209405180a2271c5b74051931a3d0a027cda50a6d01361758364806715942d5401f87760ee45dd401d8a0a23b200dc58f202d000e00d801f03ce01ac03488df119e0684019804d000600343a9874911c600141a9856310c9000e019801d00050136019801d009a000e2cb8002809b007c0f38d0d11b6168402788cc8067007c475804d0065013e00f801b119e237c00e80510e7500ce019801b003e079c2c788cf11be01ac034806d00de54141ed8583071e0e7c1d08683118d013600d801f03ce237c03580690342233c00e80511a1a236c2d088cd0a0a10b480040338036007c0f3858f11be233c00e8003001a1a4c282867a803712542cf875d000a0f3400d8033003e23ac463838f1fcd00ce00d8413003e01ac0348051009e0134036806f05d64cec310836511be23ac0f388e311b62314a8286530b1e1ae42ed84850656477200dc01b00d244ac0598733079a13ca00ec03303d6166400f81eb00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae4329871d113e20bc38d95632696042c0f380690ac62a740f68af4862b098435c865303921c7444f882f1566558c21485fb18122c220e4c58f03cd03a618a82610de218242c486b907361644b0781c911320f14074828915410c563778261862a2c6419984071636163c1ef8260880f0c5458c83330b1e0ccc2d08ae50a0a0c5458c8653073623b218ac59b14ce0b2c18a8ad5072e02a40d18005095d0fe633480050e6906a63ae81a887bf2264874974883eb0e3c894407fa2d23b841b38ede805304e409d807f005600a40fa81e287a3104438c43a982f216da1ccc18112d90e0692d844286571684551432981ee014a025c65300950276322809d29b209fa191c68f234101561758054863f0574384950c86371be413a43178c761144b7e430d9582030c66f4091854a02448ab424d8b1e4bac44d89aa828b32b464f824d195e0c5c64b81451966003418685630ebe4b0a18bc14506350c36554824d028a0c34659424d828a32cc2d08c9f191e14141268753221a14641a9424d828a32cc64f8cb104a6163c1cd88ed0a0a16846474145993e0514074d0e901d22aa20a2c7370ffe05142c7858d1962320c554910d28da0f2c90c84e10752027a0a2c8990ffe1cdca188cb115520f2c2fc814502a648646418c730a0a13846479371049a027a186c1a3193e32b4657830d192e00342b1831719061684284851920150c6e2cf8cb2861b167c6578cb3064630646578cb30d8e32b4186973d09c10c5ea3b8315800a51b2166c58325d90b262c181a30081085610c821506350afe2dc897e80b31b7c02c857308d607c429a42bb9b2e1b7495f42b9857a25fa089d48b02250ac61b18274819b033417d8228855f165c23a425d84ba033212ad05d1ec20cac819415982b20952152cc09084619948ab84cf08de4f9a092c5fd02490a263d486650aa9099e2ab830f024d09961e882e90da622da012d08b0049094615a827483ef11f40fb857d22d909167f78f430a7e3faa109c6db0e15081616c85c683c717d4ab585e4838f071c335872e83b31e440f341c78346241c0c081c70fb218dc399803d06ce25ca0e3c48b120e564c1ae41ad845e0e020c0c1ad038e060439983a522a2068c1f380bd202e16342cf8cd101ae17a456941ad838e1ccc1d281ad194633cc0f385e91add071e0d481810e660e941f3895706c2101c1838466835b06a413187328353001439941818e664544a7481ad0c3648fc3649181048a53a40d6861b23021ccc8a886c9036205840c0837d074a06a44c98d331a72243466641a9a9d206b430d91810e664544364923f03020e943c881a91fea0bfc31985d7154106b60c08733074a4544a7485b7035a2104b3590b10b1a041a0d6c72f0c7e18e48a894e901de0aec0d4c733074a068c0d88cfb06b9060639786390e661d440bec6db000900c60f383df006105e61c5861e82ef0f0421e414187964d9a07fc14101fd05d61cc8fda80bb01747f8417386ae184a0b2c3bd0599058e32984ca82b74aeca55414384ca1ef2096c10d06ea0bcc60d40fb82660afc09c40f38e921c3a073d2bb0009038e123815a81c30bdc03340c5862e49e2048c46f0a2e01aa012c5950cca108ca4e8c0908f2133c90780f3226611bc9f280250c4215f4aca81210a61017679081811fb500c6374808f03ce522c0d180311e86016c74c82bd0b062c340488ff101b601748fd82fb2b265534add89330db6122c4b785bf0b4a134c287882d105620e43e0859307423f6ca7880c5059215bc7f7405d9dc202447a18109292a048c7f7852f010201e4a8a8a49016644cc2df848b219a0ae402e8fea81b71b7c17d94950aae157492d80028063023ca4581a31e86011401886e903ce160c05294f100b63f340a080c51fde036c3bb820b02fa3e9a06dc0db01c63b84aa88fec818b5254295857308be0ac418c88830bb224c2052c0a30259023e0d18f85011e1ba40f380c503465794a45829102e627047a18e99008a00c40bc8ff102ee016c07080a51f9a055429483150a5a0b54430918708ce172436e81430eee00a47f994ad1f3d02960f381a3018a5794a4582911d3205e47f880e100b6023c3748173138205dc0188f43008a03ec0b28167066a05040528fa7041605d43b9877510761f243c0882d02c63ef43df80e7050e06b47d9803b055e1cac1bd80f70eb5039e7a181e70522035427c8feb0a52039c430416383ce0a440d4815102c6149414484d309f2125c137850f06f602a45ac4163a5060a940b140e181c2038c7de8fed035306a440584f109760762052cf4302823a6401895e50a5221840be81c701c202947de81e304ce0ca45a341c780b601143bb417d841e08147de81e31f6505de74c80311e8601140f382912bca1acc08c830f010204f40aa82fd1f9a117c0a8886108b215bc41d80e3241205d410789e91f7905d67a181c71f4d05ce0bb8e9881f7079c0d180c52bca522c148807901d605cc359811905aa084c0ee80fb1382165c9da417383ce068c06295e529160a440758fbd011e01ec0b3817302fa0dec11e817482fb079c0b385571e8604ac6724175abca09041ba81f50a860ca47e6417398e20dec11e82371051058e1948c70828f28ec67941198d660c3c16a40c583ce059c0d181e7057a051c1488175073204640879473027204ec7ed80c500f2) (ReplayFast.packedGroup 6 0x5e408383010ab1032e001875b0409032616c83a8814f20fc4b58256814b201c39e409f8a0a137c26d831729ad00f61c184a680731a341c6400b860e261a001c0390016019c00185a50ea62794005803900ce000c2d286db0ea61062001c03900ce068c0538557013e00f4001836b036d00f6005946d0079000e01c80670dbe155c4e182f5000606da04fc59f07ce00e4033855706de06da01ec5191fb6244c7f64039814e00f401c809f0eba015e0d184b48073002c01e85a50dbe05bc1bf855705de0bac01c80a70346015c2c382591d3202942bf92ae80af002c2cc85830a323e141cf8fec807b068c01e80a71fea1d1c3a1859702de0bec2c383f5143a015a01ec7490b2e060201cc03d007251dc00580c88073019c0d1803d03ce029c2cb94e903021d2400283f92ee23f6c6b0858d007100f600580cb15d200f40d181e728da2c5c56c8519034e16347ef900d12f20e0c1c98a6b158e0b3454e40cb807a068c053800b0ad251b428c81a71fbe3fb41c9800b034e079c05385a50dbe0dfc4928a8b0b1a4d9a04fc59711f500f6005803d013e166423e95a50195027e0f3809f007a0e941be80d30b1a2a2c0d58aa081a70df40d180a7001616f41b180cb8b4a02ae2ab8004813f00f41d383a502fe2c5a01ec09f06fa068c053803d001616240c0875d04ce169204fc37d014e0eac055809f152e2c5c1ea80bc813f002c05380ab013e2ba454683d51545027e0d181e7014e002c28283e71fea3fb404f851881572a2456381ab153d029e055805b0b3e02ac1db800b014e1d4c36d81a328ee13040698583019214641db85f302a1032628c81a706a5029e00280a68157029c00280a7074a068c1db83a7015615c43a986db28ee0b64069850b0076234405c855a8157029c00585a50dbe107c15740a7876e002c06480ab0196169402d85cf0dbe029a065c7530db6252a055c0c928da0edc00581a30a4e24242c18d610386146405583088193242400585832a66019c0d182e128da070c2d28b490dbe522c1f98a24815724bc05640438bde02f2005c5970015004e2c182908017168415785a10026002ca74804300b7175c4fe83bd0c39010e2ce88530b42004c1f381610732068c2418f4300861a4402b8a1d01de1dec12c824b05ba528c18e84fd00ca1e3c14f90f080af068c9578e9902120294394843480870b647de8047165e05e4a9496210825002e009800b0b4206a41cc81a30b3a120c074804307561ca4b6183e900ae13dc27d84ef1dc23fb406f805b116a52541228465187d016e0d1805b07324abc79081bb04b209cc7a1811b1f4e03fc7e6405784ee11a407c92ae802716842ce81a300ae5ca400940578302015c47d40138906168415781a30b3a002c0338013040602ac39492f9083e0db41c384810df20d4416c89f909de154428981e68157070c0208a2b0df20fca02bc3a505d60c6c0204013834616842ce800b03024544397873306fa02ac2038c38801716840058013162e16746c482af02c202f48f482db0f3900f61f385bc8027002c1c981ab0179002e2d082f70906068c1c9801300ae5b0c1f488411fb603247f8803d0b3a027c065867501b61aec1ea8bb90b1a079c0058bee81b73f6c02982c71f7a22044ce80948197032c35d8cf90b1a335a065cbe717fd03261c9914880af004c07081a30b420bdc1d58597008716741cc873500821be41f98a2b143a0be2009c3930346168417b84830bd6004c1c3866900ae010c06480ab0e5a1c9c90f40ab890616740e387290082161ca4a8a1d1455015e334866303460bdc30d80cb232e41bc2cb82f70b0e18dc02b8939104a1ce2021cfbb0e5216da009c5eb072603840d185a105ee134c16c82af0b2e036c0b5892b07d608b47dd8fbd083e1b74127893503f6048ca4a878b00763ee47d781b900f204f41c086f723fe548c7df8fc7082a3b7400980ab030e177c021424f8b2e14cc12f8a1d0df24382116c2cb058e2cbc0d58b2081d303a454e83bd1855007e00f8053078231b20fbc7f90256059ca1941278b2a07da092c99522d20262080c58f0e45031e3678124801f049c21080c706fa093c1a588e10792195c33a841d23a61394b0085090a1a201441f800f0c160402063c421018e0df440c86d31419031e093842106fa108c14380e308561cac39480c710321b141a5822d0792195c33a87170fa620fca7c82c516ba48d42398689014613fc68c442b850e2324071442388420df409385b3059619d438b808d018f20144d0408d845a1f4c2488b5c801f08b433a8717231653e44339685011a031c3c487870f8a003c23b441d87921072210c2870e6e091c16c83c905960fac1cb905c86970f2432b84210696595a210c3c90e2e10844579746884308b48c590d909aa5a12093c397024d107645987652431049e0a282cb23c20f1440340db836e0e74093816d01b5106613a890706d65b62209c0bd0256011a15dc155057616a2203ca8b186e19d406480d70da250d20d6c383059606b21efc33f078a10aa074c3bf01d10c561e584b683930e5cb93410b867e4712074c3cb151101a613086b90ca61c6c0748ab303921c7445088a30ed60c5456c8069158e079c3aa850902161674b688af482172b640f38509107e207457485190cee5bf4b0697031cde17ec584840f2d664534535406984c2)) (q (ReplayFast.packedGroup 6 0x68c06493a50392041c44a91fb01a653d43a285ff2031072636d86e3016209cc16d82b7067e1b840e186b3039220148c589a904e20ad20bec6db069a1b8c05882db04e60cfc15b83c3034603267ec87451f9902c637186db019202c41a681a3062e3f62064c6b302fa598c1cd83f90db61b8c18b80c8880f1b6c18b921e87f347ec1d18745243d0fd62fe886b236618ba1f9c05b0c090d262fd8346849b047463541e991561da4080411d849a335c08e8cd1199a47842c788ab12ba0e6c08e405f83d219fc02f424d823a0d24669859f01ae0934666434999a20d2408e40f581ea4f8a1a4c6db0a7a0d1c2fd8ccd0b1e50c4450883f0b96168466443478e22011c385431b81be487a146c2e52c5d03be18d921e816b0d7c2f040b381ee3342023c6fb004e068c059828d016a160c976843900120c2c07787490e8e168410393c900220a449ab804681df4bb41f3805b02e902d638386fb07d2009a059c7070df6009c1f4859504ea0c2c17d80810012068c05a80b30df6009c38383e90b0609d4185859505f600240d183f316920f9c07740b58e0e009c37d8275061614d400481a3068e0d2405a8b4887e70f94420817487d309d4185853284bb1c54442400380060972066c0030199088e0018222872b000c1ca4235800608d21eac0032ebd08ee001823a844b000c1124229800608a20c7c003031d0f46001849a8793000c50543c18006266a1dac00313d905ce00181728767000cb4d43b1800615121d7c00307650eae00189b68753000c23f41ff800607fa1d3c0030d4d094e001825285af000c16b43a580065df21cfc0030de90e66001963a870f000c6a043858006577a1b4c0032b410d7e00192d886a7000c939434b800623a21a2c00311c90c6e0018758862f000c3af43018006365217ac00307610b860018cb885bb000c63c42db80063272162c00317650ade0018af2856b000c5f942af80062b9a14fc003150509de0018ab084e7000c6c5426780062c6212fc0031b41095e0018cec84ab000c630424f8006329a125c003163909260018bc6848b000c64942418006331a116c00319ed08660018ac4841f000c58742098006330a102c0031ab507ee0018bfc83b7000c58a41c780062fb20e1c0031b0507060018d8c8373000c68a41b78006361a0dac003197d06be0018db28353000c6b241878006302a0c0c0031b9905fe0018baa82f3000c687416b800636fa0b4c003153505660018d1e8283000c6a4413d80062f9209bc00315ad048e0018c88823b000c66a411b80062cb2083c0031709040e0018a6881ff000c5c840e980062e92070c0030cdd036e0018b0681a7000c6be40d180063402013c0130df6038420f828d01c2034c009870501a202a42cf87490e8e00bc21c858111a21f8c1b480db225e0a4408e80d5004e0adca7082192cbe24da070c003075e004a06fc003075d034e0018013075e004c37d841f01a5036e04a91a281a7000c00986fb04ea0ad40fc82f103d623442c0912f076a461c054944d0b421d1c0d38469144100be90382410b0e0dec243848905e600ba068c0030411032e0d180b985f20e14515404789ba05d2009c0030152004c4f68707008e14cc2ca88511cc202ce2c187490b420a344e081c0808f1bec0d740138006004c3ad804727fe1d246b18926808f160c009806f10b61bec032821f01721c144688159016e527c01781db2a16106c0598a2a80271c1c009840900dd004e001801311a202e437d875b225e160caeb8749051a04740e583771ac60a440da8047019a0952009c00311a202e438380cb016e5aec8f1843901a61d6c89785a101a2004a069d6bb293e00bc2438587128e14ca065c7070e0a10e405b80cb0c7e08dc11e85d505b200cc0a28a87008e5472065c377128e544205bc003016d02e60019499016f1d243ad40a58b061e6a040c0030821015600183b480672d1c012c03314aa00945a2859d168602045a640258a720092019cb4d0b4200ca012c00316a62d445a2858f004a2d0c41888ab0ed20e6c052402580062d445a98a5511522cfc05b86bf0d721b042708b4f1662009417d8b410dba01545a540b780062d445a9858f168a11845a640a5a37e14545a6408196a6141433b8081028102262ca82888103000c2c78b508067000c5a1850516a241ec001941716a100ae00183d080330bac2ab92ed241609d436e80cb00321dec6b480b70172009c244807d0886553c2d2401980060bac2c480cb25da08f4b1d83b725e60df40d182750aae00ac2d2831d0102034c01980a900323d3a019c0030c9e4bcc1be86c505ee1ba41ab80330eb63e3a019c0450112040c07080db0e7a029445888b30ed61d942d685ab0066037c1fd40e182060224022872311da228c452876b0eca16ac01983fb07fa037e2b0820f27f609243cf87ef02d204ac1a240db80062c740958cc68153000c3ad408185d6155c13a86dd24164bb406b80810152034e001875b1d4902060018b85170e2e0402acd05134900ae90592ed00060bac2ab81e704ea1b1404080551ae634dc5c88ca7015200aa040c2eb0aae079c3508d75195200ae095802a80ab1cf4455876926de46fc5b5402b847a0bac2ab8e870b4a04dc17f828d06be04ec02a831d0a6a020401585d081970bac13a86dd2416155c00192ed0eb608d416c80cb0b6e) (q (ReplayFast.packedGroup 6 0x59743168317016a099c1c28093112a000c13b836901de01cc0b4409380ea076c14f8267043208a40e8827680ef079c0ed80770a0a068203bc0770432009442585ad04a20f4203bc84b0b5a1fdc03a829f00ee1b6c13a82e302f901de133889103b6163409b859f056e01dc96880da80eb1a3c0e482770d1e1684025859f056e1b640ed800d076e070c09b81310a060864174868f03ce14640a6820f0dc201d43f48093068e17ec0c28873104201c421385f503c20cb419a80f28127024c18b90ca83c7168c02541c38d1e070c0e4c3e10b42012a0e1c32f0432040c0ed843304ed06862d08130829b140428f889d0bf6209c42587cd04ce1b6c1a341498dba0942098c1310b4a02be057802505f6052454641318b3e0abc5718ae90cea01a41578ae30ca604c405781e70dbe15cc128834703862b220a4cae3015e0abc551898b14ea0f84094413195c602bc15786b915ca1b0454682eb0aae2b6c35f8adf112a296c0f3858f07420f6c574802504e904a6347804a815f05240578ab7055e04a453a82df15c504a60988ae9055e2adc55183b9029a2b840d08a8d02521af20d0c2e907720abc1cd81e703422b7c32c86bf25ba05849058ac907ea2b8a0d0c68f0db62b8c2198a5b033705bc49e414d956e04c4574814915460ba41dc868f0db6079c157814d151a066c35f8adf1332422c57180131592162c1ad419b95460ee436d8adb055e0e6c0f386272c621dbc52d832f12d22b240b18ae3034214f41a4414d95b62a8c36c8ab707720abc17b81290fca4a244e181e103c50526098859f15d104c655b82af03ce242c0b0920b159223c455140fd8cba1de202bc0a900ad03be14f8169041e26b413b40e58d0e012a06ec00501dd001e00980fd0796009c1cd814d01ba0fec003828881bb004c07e83cb073620043ff876921d243f2003c6e9002603f41e5839b066a072427092a711422264452927f21d21eac3b280071afe48bc1fe82652e8e4d6c90a80e5029209cc2b5883d106a1f743ca82d101ba066c098819c84e7117422a85cc81cb4a9c451876b04e616bc07282d10fbe205c288840308a617320e4c14d004e0ac42af81c8856302a438741c9802603f41cd81c9024e15cc13980d70da2163c667414d8d66009c1cd82b1034603bc36f814d09660fca0a6c01301fa0f2c1cd86dd006654a45c0814d23b2138445581270ed2269406b42b185ea004c07e83cb004e068c158816101524d02158c05505ea009c00282718dbe0c0a07ec013004e0e6c13881a305620bd402a82c90dbe03f4181c01929bd03f61b380fc85930e6c01382710346001415840fd8dbe2e1c019885301f90ac635980ef243e1b7c37c83f305923d8a144c05f01dd09c6013839b015209c2139c65d0b161d8a138c05f243d09965be859d16f1017e02f82f48393004c0138b9307960e6c0548b8d243e07cc2c481a325c607fc0e4408f8736023a121d5d707c20c8ca9690df11a20fc2047c08f2639017e17d80548027009c0f3839b0066017c5298337034601547e5921f002603ba02fca6b062a00cc1cd858f04ca295c1758d0b14ce09d41cd85570dba297453191fd029a22ac2708769024e269452c4027804e017c1cd81a300560bd4760859f0b421d1c3a487430b06112c4e0804a811f4794bc3402780be068c1cd807f00aa487c76080670e92160c013864107e101fe01282fa80bf090c1cd805f05ea0f8c138405f84860e6c2d081e716520f1c2cf8b7d1266068c012803316f2017c0618b8b00fe1a1c014808f05623d02138cb2903ce068c1e38fda84870e6c0f381a30066167c1e18243004a0f8417d80551fb5090e5be812b16b20bd425e88531e81084602a921e8413185420b8daa81ef03dc12641fd854253ca046c6790119055e01a8156839306c4089877b12fd070e2fd81a18f76442a0c8c12911560e24355924321f9060e1ec812b250e489200ec653003905f606682aa815f2b941578aa315b6265c55b404b815e1b6c0258ae303b6079c1cd858f0a962b4c2ca81a31fe20944021404b815e1b6c025853d008e09d40d180cd02fa060c299830f01be0dac01741838a7a1b6c1a385fb008e079c2c48595289a069ca3a85ad05821a7c425417d83ce0fc4227879b1fbe165414240af862e012e0f392530ea21acc36286e30db600940be804b03b60ec415b820f055e02bc28f80db2e3204da0bec2610331012e0be8aef15e22b6c55c867d0a0a180c1c7804a82fb158c0be8ae315c2163c26c417d8ac61ae4181817d16162b44b7f859505122c020bec8890bc62b4c0448b0282f7405c0bd8f8e82133dfc7de81951db9032606481b6820f0d3405e818306e1032605e81db030e06a402f816a816308442064083881a4e640c84025804a1b6c1cd81a0804b009412786db066602c437181e70256068c19f83c3019251cc7a787451e8500960838109010605f401280b10db6158c10483a103430014203417d810602c436d817d0ac608241cd83f900cd05f6083810983461d0c809410781061b8c00680bc81a7163c8f597108107020c3a6858301a5020e36d80050e861d3437086db0dc61accb318373293e0dd442981fd0486050c04193a3274a14cc1c081a302120684291879081a71b6c359800506e9024e2b18261012502c637086db0dc602c413982db03860cfc0be82b70786) (ReplayFast.packedGroup 6 0x76c0bc83d701060f9c0548f968107076c0b38178805b167c014c1b503b606dc0168083030206dc095802907c201c41e195ea80e3043c429937a805300a404980c88053061c1ec8083030201c40db812b0b421a1c0c38025035200a4061874914763b4c8b4802e80e306dc041818104be04ac0388077030e0f6404981a90192030c343819d0f62462c4139319258203a418981408127020c2d081808107024c0418737036e027417d86dd04761ed40b08270813b00b40db4093836e09548f487e70471020e0cc83d5036e04ac18b833f1476080c7b5925f1e9d01de01291d080e3076c0db80bd005b17a40bc401f8e6e0e6c01c40098012167c36d87510d1a19c429d802d0b6e4df443c807101ea007c03b8083024a4db4206408383ce0adc09881d90a0a0e6c2c4835880ef14ec5f88ff5078e2bc2038c6db0a7600b42db937d0012167c3a8868d001a13045789181024900b6004859f0db61d44346853b12a600242cf86db0a761d44346802d17e22bc41e380c31fea4e5c780402d8012167c36d853b058e2fbc282859f00121b6c29d82b50736194c5f7858f11d9007e07593e280130024929859f0db61d443468463001a00b400f853b00e2487c04183b500ee024c26083111eae02f2041c071243e167c36d800d005a007c3a886450a76494c1b984c1178a02f47ab80cc80e3167c36d87510d1a00342af807101060bec04e813100422a5c36090f304a22b4a04ec59f0db600343a886431476569413a4083a4a6167c36d87510d1a118c006802d003e01dc041809382620eec0d94083803e0f1c971407799be2b0421683c7215100b636d87510d1a494c2cf8009001a14ec0d1857d081604945854009805a1b6c387801f0b3e1d4432286390a76494c392814f014200242db828f0cc10026385870f044e179c8c982d90efe26040ea8009050500b600f859f0db61d44346853b24a6538c223844527c200b438995bd0bce28ca038c59f0db61d443469253047e494c038801f03ce020c03b90a88107167c92980711b32003436d87510d1a355400f853b03ce030c03b90af1e0214fc09a8f7080ef0f646504071803e167c36d87510d1a19c429d925300e2097c102800d085a01dc85482130bf63bdc431919b249e21dc23d80ff01261a6431584e3052e020a049c68d0c720a3c14990491e0a533c04e40778b3e097c00686db0ea21a3431c853b24a6538c223844527c200b410487132b7a0c042fe80be80e3167c36d87510d1a494c11f80710b1201dc1b086db052a1c2a03bc077003e167c36d87510d1a14ec929800d1aae10b485490c7063e11c495f80cf01075ac48244077803e167c36d87510d1a494c2fd8077085a024c85480830e1a1b6c34685fb0126057495480cf2092279c13a40cf851e0a5c2db81df1e09024e954844480e3007c2cf86db0ea21a3433886450a76494c04990b100e217ec03b842d218a538c22384631e1a00b438982972b7a4142038d0d727c243142168d570ca601c2049c01f0db61d4434686710c8a16544118093019e355c038c07110ba466c3b4887725e21c8c46c869908f6354c1be8c3b058250bc5bc40cf9dee32d442e40938b3e1b6c2fd8093001a1c2a049c6db0ea21a342cf80770bf6007c385842d24a6118c85481e707a6051a03bc5fb1aae00341094071a466323200fc59f0db61d44346853b24a6024c006801f17ee2fac21680831dee218c927807117c2084c9f080770b2a431203bc59f0126003436d801f0a761d4431c864303f6494c5fb868d17d6020c77b885d109e1da42168863249e01c45f086710ca6466c43b869709fe01dc5fa8589054901de97886bf0fda507200fc01f0db614ec03b80530b3e024c00692530e1617ec0628bc107724b8a062c505033e252477b401f8db614ec03b859f012600343a8868d24a608fc387801f029e02862bc90a8810717ec10940778126167c36d87510d1a191429d9253010600841cf81c70a0a01dc2c180a10b1a094409e407786f6043c03b408381261b6c3a8868d0a76163c0418251122d020e04986530db60bec2cf800d0ea21a3432186450a76494c041858306ee0dec1be810f0e4608fc2178077113e29b453e825d14dd020e867891b2ab254ac3fd407781064e5c03b40a1a18a556486740938b3e1b6c3a8868d0a762fe40c3809314fe014c51d802f22d2163c80b814b0bd9024e36d853b0aa64b8a03bc48d22d20542011c023019d01d60e7829080e7069458b922d11561da49538b03024e4664569403f843e031201cc24b0043024c03a838500ee20fc0ed829f0cf2079cb748137004204c428294470c49008601f8075070a01dc41f81db053e19e4b748137012601cc924918b0d1a11e41a180390432008411881e10176570c10780a10bf6189427f84fd0b46109c14d82b6814319942ea932f04b60fdc1e69512807f024c03a838500ee20fc0ed829f0cf25ba409b86650fa6040c23d85fb0baa06f4111803e812701d41c28077107e462c0ed829f0cf2036c32884930d321a7410785fb2c0e0784010821903ce5ba4282813702620d0c081836910cd01ce03a838500ee20fc0ed829f0cf2099c039945501b501ce03a8385062e16dc05a80772316076c14f86790cce01cc2fd83b12c0e494c05081e1076e03c414c822b0ec20014141407383b601d414f8077107e)))) (q (q (ReplayFast.packedGroup 6 0x1c00f81a3004a16848fd80730ea2008c2cf8317289a214c023821d07e2277c8a08393290500d60cb8f40800f01cca4f8011004a0004003868f00ee561411e8317008e05b42d086010b3e0d1c0d183c9180a090c4ed91411fc2151c42981d70f723e947e58fdf1dbe20242ee8fdd006a082c030400785b201cc00f8007012241747dd812d291e3d840cb8ef4812300441cd8397023501ce00f80112bae358c16c9329000e01cc1cd811b07220b12003c00106be0b2c003407386ee191431f8f9120ba3eec0c98195025a123c7684023a93e4bec179818c803f0094128802505f6007c01180732702011c18b407380460d34468885100121c1c0f3912f0149008e00880010b42146401180732bae358c16c891701224182039c51900020434142821c8047168403983250046085c98483f08123575c6b189ba80e7004401bc12914dd008ea4f88a70095004601182870bce4df416c8011062e00048dc803725da1dfc039809303cd01ce143802305b200dc976877f002246e42f3937d062e0b040008679004a1cdc04b8d630122255c01c858f00e5025e3a4801081271d24048d2ed1ac60e9c0488957096258ca048c3a705220bcc099403780221d24011828700220b6401b823704de1d1c1d6403780460a1c9be8011004a0b648fd82d523721d1c2c284490849008e00082c700220a1c04880230e92068c2a880370b4245a2011c0110e9202440d18287004604242cf88528047008c2d180d500f203ea011c139027601e40114091804200440008679004a079c2c78001062e007c0d1807312ae3eea039c39b286215dc45285fb0eca47cc388401180e600041438011058e16dc2cf81cb000200341b04011804a0bec039828700020a9c00483670e9e00949be918105aa24a4008801480e701fc033406f87360842017c651018d00b608c83a8804f0e6c8ed40138026040a000c07303ce00bc0398d6f00de482c0138853005a0c5c083807f000100b605e802f00de482c0398d6f02c254a46d1400180e600b4000802703321ae405e809719e501ce0168001004e066435c802f017a01cc048809319d2025e17483cf2c7d024e05e802f00de482c0398853004e00042ca812b062e163c7bd409180e601bc0488089804a0942039c0270002066435c802f012602f2037c001004e066435c802f017a02240498073005e01bc000802d004e066435c80890e3a228c3b58899224602f406092eb19d10226039806f005a000401381990d7202f40f3826d19e501ce000802703321ae401780bd00e60224048809381a62bc2048c027000200b40cc86b90b1e1c74451876b113243a401780bd26b64bac6c44089804e0004039802d033200bc2d086b90b1e30942c792eb13b24972039c027033200bc05e800103ce35bc69980731b46009417d82c3189501ce0f3802d004e066405e800107ba01bc04b402d800219740448ad30002022432e802f01ae02f40168083023900b6000865d011200b401780d702c64cac01381990d7202f444a8c37067201cc4494089805a000432c802703321ae401780bd011235e42b180912636196a048c02f000219640448d79017a2c0c095920b10a64d4c2d0832f22d2357c60083d901863b4c3a48ed481070f3c04140738b1e1dac975402780e6009c05e80910db607e413a81a30126107c1b7800107360f0c7ed409385e228ec0f5409180e6009c017809102c228eca6f409180e6068c0548027017a00041cd83c3268501ce05e80010736009c0398091162e5d644558769254e2c0c04489a515a501ce000839b03ce168458b80732eb2052445580fd15a50246000839b0db6094456981a703ce1974021c58b11d9009e01780bd0122009c14383e30b4202740218af101ca02bc3b68b0a8087027404880270b42010c05e82e9005e00041cd82ab0fea1fe489187e70f661ffc1fe81830125027604880bd004e0a1c1f185a100861b6c0178ce915820c34095844b1e864e5c7694027817a010c048802f0002009c6748ac100a60e6c059920b0112058467e90f925ee4a9a013c0bd0086024436d802f000209d404e8d6f15e21714620816f0736059c2c781a3004e1654bb8409d8122000404e8a7f03ce0e6c34781a30b1e1684000804b015e152cbb7859515a502762f480bc812707d46a8409189d2015a041c1f70181009e177858f0772585c3fc924d22461e9c45287ff0316135c08083fd0146009c0b182c101b20a2c342402f817a167c01740598dbe15cc3878251069e167402c402f815200041cd802f1b4600b4bac88ab0ed21c8ca75858902220662017c0a900020e6c90f802f01be098c0cc8757067e0f14684402f815200041cd921f01061674905802f076e0d8c2ab81990a3202a40d18d0b097e4042041c0a900020e6c90f836b015500be054859d241600bc28c8a3b034602b4808406f8002163c31e406d88a6116c2e6402d8002196441180891b2100a6a09910f039a3024110811f024201b40484001805a00040c081db017a0f7402b4001805a0604014859d03521a040ed80bd224a22c43b583dd0002160c037814101524b8c14e825102225c643728199035e042c0b5406fa23a097a000c0290b3a06a412f802d0302076c0418225005e161c0378a29076e11cc3be837d078202f43698741017602a40d5826900020952041c02d0302) (q (ReplayFast.packedGroup 6 0xc0088a8909d6228441f81e7058e194c0134011801e008c01b8ac70002000c1cd8029157a4a9c450883f002209341948679058e5ba40f3401180060e6c007802300522af495388a1107e00dc56380010ca6004400980392cba009201cc00f004600dc563803915861b6c2fd83470002003c01180370c022b1a008c003001e008c0148abd0002004402185fb03ce003c0118037158e00a455e800100060e6c95388a1107e5194251868700722b0cae096350596194c31d81312d8e100400680472951010e165839b254e228435f80a70c6251f2014c00f00462a7c00880430bf64cbc009802903ce003c0118037158e0004001839b05ae09341948509098d010e007802300722b0c01b8ac700020044001839b0e2a010c25186111332004c165804505ae093428a8e75065202344504045802200a2021c00f004600dc5638001002205dc1948029049900e60078023006e2b1c00180010ca61ba435c85f1062e227c4178a9f067e558c21496250bf62af4251932f24a6080400940378e6e0084011c0110006001c0f381a30152006a008c0030736004401182eb009a155c06e4023804602a40088589001e000c1cd836505da0bbc54f80010a2a22943b28a030652014c126868f0566078c00983b72431008e00880030736487c0118365060e039a011c3e700b64b8a008c58900060e6c0f381a30022008c00982f50cbe46fc1f988a1107e0004017c2cb004f18ec0d04023801e0044011802500020a1c0f38003058e137423640258652014c197824c8047003c0088ab90b12000c1cd8ac707b60002008c003073601fc00883a3003f02a490f401180060e6c2c48013237e22943b280010152486407183b7047a160c1cc400f80060e6c1ab800f003e00441dc80df034621a200fc0110772000c00f970b10020e6c9d9800f269a2a72008c00f06ae000c543801100b6064455940118002079c0078a8705ce230c00f80030736194c27585a105be228444c88a5026200dc413883f22461d9433b83b70c764b7447b82cf0c6a0d0404f400f803e003c00980030736008c3338aad03aa4cbc20785fb004a4eccb8588751116558c01380111349009e99785fb2222000c56a8ad91332000436d8ad10ca659740b7867303ce29cc30b89850d2d0096001800f0026008c8888aa10cba4cbc00f8357004a016c5598027155600043088068804b003c00980230006444455089a511461e9c3b588992246228440e865d005d008e0118145004a000c1cd92a711461e9c3b588992246228440e8659001e004c017c0030736079c2c7802f02c258640c48a6f022a0cbc55081a12e06140420791950b6100be001839b24161684550854b02610096001839b254e226489190e926ea2aca011c3570772015c00180230dc61b6c0128b05132e2bb2012c6db0006007cb85888b000210a413040238006007cb85884710020ba41dc800f0736079c0d1858f07fa0fec0c7956125ae0b0419a833b067a0584905859f0b42112c09880870a9616ac2d68045159e09cc283828527ed007e00f83570043016c02b401f80061b0435f800f00260e6c00f806715261b6c09386670002079c54586530a7a0b7c2cf858b068e29b454787230c2208cc18e88a1152a41dc098401f80061afc00780130736007c0f38021065e000456783870a12010a010c00314f60b7c000401f80060e6c888801f00020f4428a401fa65e17ec556840f03aa199c00186b90d520e6c45088992492448c155801f0b3e1684098801101ae2b5477b899915a100461cd88992246490431685910021007e5378aaf0d1e1b6c0cd4011914a1d9444c9123114220741dc9241045618d425480a3244e09fa007c003073608bc0f3800f00222acc920924d114a135a008c00303ce0efc1cd80110d461aa4a2e889909ad004600183bf0b6a22ac1cd843b13e62262007c00100060e6c0f3800f0b1246fc44c91232516197c16588a1107e18ec195400f83ce091c1ab800305ea068c76040038002000c06d827700720f7c133800f0022083c36e803902d21b4c1e291ad066e22cc3b280cd07f5004601c83c50da646b445687e702d24da445587170d4a041457d86c3066e0b943f088af107e49241ef826706960d1401785fd0c9a07941678887089a150415b812f0dbe04fc0668304801f008401c82770da60f148d688af107e000c06d83df04ce0044175800f047a155c2d2869104ea1b7410794650c9a004c1c681370a12079a007c0030022008401c83eb053e47ec0078102800709dc0008003020600e436983c5235a22cc3b282cb04460ff2001c0010022000c01c82770da60f148d688b30eca004444a910302d10046010827700720f1402b400981524b8a003c089004a168400880070012017a008c01107c202240008519122e1d241984009802200042d081a30a32002434789170e8e4042004c007034600942d091fb00021d442cf804b062e011c004801f004632042a78c308047007c28c80010b22008c4ef85030a9e3232011d475201a160404a401f8a32093c1d984ec8013168428c91fb06fa004400080090a1219547f694750b1a0f0c13788ed010a0922004c5190002255c008802501ae002409e812302b201c409585051e8d002628c8001083e112c43081510b4e277c282808f18f9001e00391fb00ce007c3a38008803f) (ReplayFast.packedGroup 6 0x84080858f1132448c011800705ea001c0b08003005609acb0b8024804702a4010858f004d006e2c1801a8043004c0f38021004600b4004d2f9001100b6329801d02c2004c1be800712ae002c01584e5004a4c4492688a5288650c2011c3ed000e07141de802480430bd40ff8007015232a41e192e2803b004c00f8367000e53c4054815b004200748fd9725005a000c03c82bb132a539430b90de803b004ca78801d003e001c054871302b60d9c02f86df006200dc2c7802300060f2c9714037802653c400e801f000e02a4389815b06ce079c0d1899513fe00ea018c01f000e02a4013c1a30b06405a011c17f0482070416581430b6e085c3dc973f2455008600994f1003a007c00380a90e2617ec0ad836700420e8c25082350cea02a405a801306fa00c42c7857707b60e2a010d725005a000c03c820c803f004c008830f009e008200ec013292a0c642bd8573034614a44f7852b12ae00dc00192f900a226548fd802706da0af417e85a50bb2132407083508027012c009801d000e02a400f81d303e21c2a00fc04b0346004c00e8007003e02a436f94ab0b06013200fc15503ba1b7c3808040803b012c009801106160074027801e803b004c023801300960044185803f066a068c9c28383045a013c1c18fad270a0b740408011074a0d4c8f08ff5115e22cc1f2881d107e1d9411983ff05825ad413d827d01a2028c336824d0b1a1424a2485c30949004e02580130152056c0d18f4f1fb2007441983271fea0fac151864a803b00741f5802280a3016c25a40138346012c36d82a1002614f4388948b0006001c008802b0786014402980b71fb5014e347801101020e0c28d82b301ed01461f1821b00a1013e36d82748097068c02585830a6614f405480148097012c17c820712c6282400580a91485012e00f804f0b06168402581a31242081a027c01f000e1b6c065404b8016160c0d18a188033015400c82f4802f02a44bf400d9486522c026400b8b3e000c000800d002e11f400384ff0022012c36d82750896068c177800b0b06339c12c84cd00be02041f494830e92004a005c04b0346000400380110db6112c13a800d0006005c2d0847d1452162402782f5001619b41978747016e026c03a404f8b12068c02681a30006001c3a380b7138201d404093c91422526c33683790501013615f80028097005c9058007000a160c0d18317008b0ab45868014802f16840258001000e005c001859f12ee17a4022404b8002167c4ec80030a1214140ac8007002e020c02540459a9e035a021cb0d005e548a019c3cb0786090200ec003006600ac12083cb003a093cba388b111661dac3b296df2432010a019c02b00060e6c9c280330796068c02240338056194c1cd81a31952163c00d85950d9a23b200ec02b00660e6c0268c951952163c00e404da70a0e6c0d180030796011697192f903e6162401c40338056000c120824f072a0eac1e5974702a64b8c45785890b4a0f9c41f8111005e48d4019402b808a00ac18b8383000a487a015c04500060c5c003802b004a0a1c1e383e325c5011600380450021012e4ee8c80808b000430086db068e17ec2d08001008a000c1cd8653000e1b6c13a816f05c6012c63883bd1b6e06b4b1f8bbf00661afc347893d0289012e1cd86530b1e040400e889918da448c0b240458002168436d80030a7a09d42cf834705c617ec02282450756093c16d8677018a0b8430882530d2e21d48838164808b001c16e404380660c84091403982260ae40d84037801a02a201ac5570b4900be033831703460b341d18007046e45ec17592ed07d600bc16982a92aea16141bc402f874600d401783a3000e08dc8bd80370dce0dfa01bc02f074600042db823722f6001c1f582eb112a451c10a803726be543c80c8c870d2a14ac0279010806f0e8c0038040805f000444a81ed005d00d615e82ac805f186480b83af2031008e90f92e307de3f62008c1a30046037c00883b5006a00bc3ec83f0806b008c06f8011076a000c01b85a1228200bc7ed8edf116a00d201bc0df076a0fca017c58300062d2402e81bb057a52047a0401181be0ed400883e6805311bc035851d0442115a011c0df0045009e37e843e8047008c0d183b50006009c4e088b5040e05d47c18195057a3b7a013c74907cd008e1da921e80271b6c29e870e80231d2490f400f8e924be2001c001001e001c05480030736008c00780070026004454e8ab309d6227c3f086c1051a4eec0de88a1107e49fc4778653004e045c0148b09037e00dc0b88b1104ba17f4326941d005e101434c806d059e1ff201bc013001e001c0088a9d000613ac44f88a1107e2acc4c58a850d820e6c3f093bb037a0a3408a8023004e00a458483370dba022c95985fb0b9a103c29a81a327a23f62017c00307ea079a014d3fd0c0e443c2fd8b1115b221ac0f3402780060044037402380060044007800700262a74360839b09d6227c3f08ab3277606f44178b1b062e51acab18b090bf64ff4037401383ce000c32980110736004c3608a8703d24782009c0030736003c00380a9002619d4329960f290a226487491e100b22a92009c6750006194c1cd952104c1003e00180110736003c054831a801f003c0138012801f003c0118024804f003c0f3800300222a2427588a1107e194c0174023801e))) (q (ReplayFast.packedGroup 4 0x3c001875d000e2c343a180b8801f000c004831702f6487a004c00500070024001800f0022068c00980070e92005c14882bd003e07ba00bc6db0b3e112a009c0a90023003c0018009034600e2007c1a30026003c008801f0dbe018c00381fd05610046004800f2916000c00986e9003e001c05480170032169404c82bd09ea13e427d84f106aa14a41b190130092025419889892286119c40484590862055c9159372801f00240018013001e160402380a9016e001c36d89570e8e002c2cf85a105ea112c23480950522057c0a8871101da2844014400f8012000c009918d057a25fc17f800f000e1b6c24e8010801f0024001918d057a103400983e700320fac1b1823704f20c7401a40098026007400487370152068c97c858300060d7415e899501620e740dd40098012167c0074009802602a401080090006068c00d83ec801300240094021804e4be4971400f8026008400780a9004606e401280278066000a012c36725c5008e010800f048207040b0801306fa05ccb0b87f90f6643e4001400f8042214c0d18003000e00ac1e1800f04ae04ac7a180b71e9d003e001801306fa0584003802b07861b6c4ab83470bf6019400582f504b2339cb0b9683007a1fdc3fc8335107e1ecc1b0862521f20b0415a800f0f250086009837d0ca6) (q (ReplayFast.packedGroup 1 0xab43ae80070c0203e400583090e8e168428c84ad0a5d00460018005001e000c0088045002a00bcac980432a9a56ec23e807d00f6455c31191428023) (ReplayFast.packedGroup 0 0x10346000c00280070b060c5c0064007801e000c00880091456)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38094 : (runProg 6 (evenMask 217) (s38094,get4 s38094 0) p38094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h91 h96 h106 h109 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7468 u16 16),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4656 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5299 u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2669,(R Z6290 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z172 68),Z3833,Z7699,(R u68 Z172 68)⟩,⟨Z1126,(R Z4934 u79 79),Z1126,Z1126⟩,⟨(R u117 Z1909 117),(R (R Z5447 u91 91) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z6733 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4142,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1308,(R Z5042 u79 79),Z1308,Z1308⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨Z3088,(R Z7008 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4355 u91 91) u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u32 Z1502 32),Z5160,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5808,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3375,(R Z7296 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z7506,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4690,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1752 106),(R Z5326 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2717 u120 120),Z6358,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z225,Z3877,Z7739,Z225⟩,⟨Z1158,(R (R Z4954 u79 79) u91 91),Z1158,Z1158⟩,⟨Z1943,(R (R Z5489 u91 91) u112 112),Z1943,Z1943⟩,⟨(R Z2885 u64 64),(R Z6789 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4186,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u122 122),(R Z5058 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2081 u112 112) u120 120),Z5662,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3181 u64 64),(R Z7073 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4406 u120 120),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u14 Z1520 14),Z5186,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z5848 u112 112) u120 120),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3451,(R Z7399 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z7588,Z88⟩,⟨(R u117 Z1067 117),(R Z4716 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1814,(R Z5386 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z6469,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z295,(R Z4060 u79 79),(R Z7822 u64 64),Z295⟩,⟨Z1182,(R (R Z4975 u79 79) u120 120),Z1182,Z1182⟩,⟨Z1968,(R (R Z5505 u91 91) u120 120),Z1968,Z1968⟩,⟨(R u57 Z2953 57),(R Z6868 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4240 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1406 32),(R Z5090 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2204,Z5696,Z2204,Z2204⟩,⟨(R Z3237 u47 47),(R Z7192 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z882,(R Z4500 u120 120),Z882,Z882⟩,⟨(R u32 Z1558 32),(R Z5217 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2575,(R Z5865 u120 120),Z2575,Z2575⟩,⟨Z3498,(R Z7428 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,Z7646,(R u4 Z154 4)⟩,⟨Z1107,(R Z4915 u79 79),Z1107,Z1107⟩,⟨(R u68 Z1851 68),(R Z5413 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z6566 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4110 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5007 u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2002 u47 47),Z5539,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6937 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨Z1472,Z5112,Z1472,Z1472⟩,⟨Z2247,(R Z5743 u120 120),Z2247,Z2247⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩,⟨⟨Z917,Z4546,Z917,Z917⟩,⟨Z1594,(R Z5251 u112 112),Z1594,Z1594⟩,⟨Z2634,Z6077,Z2634,Z2634⟩,⟨Z3566,(R Z7448 u16 16),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R (R Z7473 u16 16) u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z4660 u112 112) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R Z5307 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6306 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z180 1),Z3858,Z7710,(R u1 Z180 1)⟩,⟨Z1130,(R Z4938 u79 79),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5452 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2844 117),Z6755,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4148,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z5046 u79 79),Z1316,Z1316⟩,⟨Z2044,Z5579,Z2044,Z2044⟩,⟨Z3098,(R Z7026 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),(R Z4364 u91 91),(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨Z1507,(R Z5172 u112 112),Z1507,Z1507⟩,⟨Z2348,(R Z5813 u120 120),Z2348,Z2348⟩,⟨Z3385,(R Z7302 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7530 u64 64),(R u65 Z31 65)⟩,⟨Z1018,(R Z4695 u120 120),Z1018,Z1018⟩,⟨Z1773,Z5338,Z1773,Z1773⟩,⟨(R u53 Z2723 53),Z6402,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3881,(R Z7781 u64 64),(R u14 Z248 14)⟩,⟨Z1164,(R (R Z4960 u79 79) u91 91),Z1164,Z1164⟩,⟨Z1949,(R (R Z5493 u91 91) u112 112),Z1949,Z1949⟩,⟨(R u57 Z2918 57),Z6800,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z506,Z4200,Z506,Z506⟩,⟨Z1349,(R Z5066 u112 112),Z1349,Z1349⟩,⟨(R u106 Z2175 106),(R Z5676 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3199,(R (R Z7081 u16 16) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4416,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1544,Z5191,Z1544,Z1544⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5852 u112 112),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3458,(R Z7407 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3760,(R Z7617 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z4724,Z1082,Z1082⟩,⟨Z1818,(R Z5398 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2748 117),Z6486,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z4074 u79 79),Z7833,Z304⟩,⟨(R u32 Z1193 32),(R Z4991 u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨(R u57 Z3001 57),(R Z6886 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4252,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1436,(R Z5096 u91 91),Z1436,Z1436⟩,⟨(R u111 Z2220 111),(R Z5703 u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u111 Z3247 111),(R Z7197 u16 16),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z890,Z4508,Z890,Z890⟩,⟨(R u32 Z1562 32),(R Z5221 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,(R Z5869 u120 120),Z2585,Z2585⟩,⟨Z3505,(R (R Z7433 u16 16) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,Z7661,(R u68 Z160 68)⟩,⟨Z1114,(R Z4919 u79 79),Z1114,Z1114⟩,⟨(R u68 Z1859 68),Z5417,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),(R Z6626 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4115 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z5011 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2008 111),(R Z5555 u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z3052,(R Z6944 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z625 u45 45),Z4310,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1478,Z5129,Z1478,Z1478⟩,⟨(R Z2264 u42 42),Z5751,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3331,Z7242,Z3331,Z3331⟩⟩,⟨⟨Z935,(R Z4596 u112 112),Z935,Z935⟩,⟨(R (R Z1603 u79 79) u96 96),Z5259,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2647,Z6122,Z2647,Z2647⟩,⟨Z3577,(R Z7453 u16 16),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R Z7478 u16 16) u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4672 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1715,Z5311,Z1715,Z1715⟩,⟨Z2694,(R Z6322 u16 16),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R Z7722 u64 64),(R u65 Z206 65)⟩,⟨Z1135,(R (R Z4945 u79 79) u112 112),Z1135,Z1135⟩,⟨Z1928,(R (R Z5460 u91 91) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2848 117),(R Z6780 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4168,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5050 u79 79),Z1322,Z1322⟩,⟨Z2053,(R Z5583 u120 120),Z2053,Z2053⟩,⟨(R Z3102 u122 122),(R Z7038 u16 16),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z716,Z4376,Z716,Z716⟩,⟨(R u32 Z1511 32),(R Z5176 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u14 Z2368 14),(R (R Z5839 u112 112) u120 120),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3417,Z7333,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7567,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z4704,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1788,(R Z5356 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6425,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R Z7793 u64 64),(R Z275 u78 78)⟩,⟨Z1172,(R (R Z4964 u79 79) u91 91),Z1172,Z1172⟩,⟨Z1957,(R Z5497 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2936 121),Z6821,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,Z4218,Z517,Z517⟩,⟨Z1366,(R Z5073 u91 91),Z1366,Z1366⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5687 u112 112),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7146,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z843 65),Z4472,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5204 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5857 u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3464,(R Z7412 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3764,(R Z7629 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4904 u79 79),Z1093,Z1093⟩,⟨(R u4 Z1828 4),Z5403,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),Z6498,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4094 u79 79) u112 112),(R Z7842 u64 64),(R Z329 u79 79)⟩,⟨Z1205,(R Z4997 u79 79),Z1205,Z1205⟩,⟨Z1976,(R Z5528 u120 120),Z1976,Z1976⟩,⟨(R u57 Z3011 57),Z6907,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4268,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),(R Z5100 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2224,(R Z5721 u120 120),Z2224,Z2224⟩,⟨(R Z3259 u125 125),Z7215,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z903,(R Z4526 u112 112),Z903,Z903⟩,⟨Z1566,(R Z5228 u112 112),Z1566,Z1566⟩,⟨Z2605,Z5982,Z2605,Z2605⟩,⟨Z3530,(R Z7438 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7674,(R u68 Z164 68)⟩,⟨Z1118,(R Z4923 u79 79),Z1118,Z1118⟩,⟨(R u68 Z1864 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z6670 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z4120 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5025 u79 79) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2012 111),(R Z5567 u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z3074 u64 64),Z6965,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4328 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1487,(R Z5134 u120 120),Z1487,Z1487⟩,⟨(R u106 Z2270 106),(R Z5799 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,(R Z7264 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z950,(R Z4608 u120 120),Z950,Z950⟩,⟨(R u32 Z1608 32),(R Z5281 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2660,Z6186,Z2660,Z2660⟩,⟨Z3589,(R Z7457 u16 16),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R Z7488 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4680 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1743 106),(R Z5321 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2713 u120 120),(R Z6342 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,Z7733,(R u65 Z213 65)⟩,⟨Z1151,(R Z4949 u79 79),Z1151,Z1151⟩,⟨Z1935,(R (R Z5477 u91 91) u120 120),Z1935,Z1935⟩,⟨(R Z2881 u64 64),(R Z6784 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4176 u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,(R Z5054 u79 79),Z1331,Z1331⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5656 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7068 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4396 u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 Z1515 32),Z5180,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u109 Z2382 109),(R (R Z5843 u112 112) u120 120),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3427,(R Z7387 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,Z7578,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4712 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1803,Z5362,Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6453,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4052 u79 79),Z7806,(R Z280 u78 78)⟩,⟨Z1178,(R Z4970 u79 79),Z1178,Z1178⟩,⟨Z1963,(R Z5501 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4233,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1398,(R Z5084 u120 120),Z1398,Z1398⟩,⟨Z2189,(R Z5692 u112 112),Z2189,Z2189⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7187 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4490,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1554 32),(R Z5210 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z7423 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3780,Z7641,(R u4 Z147 4)⟩,⟨Z1101,(R Z4909 u79 79),Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R Z5408 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z6526,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R Z4102 u79 79),Z334,Z334⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5001 u79 79),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1990,Z5533,Z1990,Z1990⟩,⟨(R u57 Z3015 57),(R Z6931 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4290,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R Z5108 u112 112),Z1450,Z1450⟩,⟨(R u111 Z2234 111),(R Z5735 u112 112),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7220,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z913,Z4533,Z913,Z913⟩,⟨Z1570,Z5233,Z1570,Z1570⟩,⟨(R Z2610 u122 122),(R Z6042 u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3540,(R (R Z7443 u16 16) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R Z7684 u64 64),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z4930 u79 79) u112 112),Z1122,Z1122⟩,⟨(R u117 Z1900 117),(R Z5429 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R Z6698 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4130 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R (R (R Z5038 u79 79) u112 112) u120 120),Z1299,Z1299⟩,⟨(R u111 Z2021 111),(R Z5571 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3084,Z6976,Z3084,Z3084⟩⟩,⟨⟨(R u14 Z661 14),(R Z4346 u91 91),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1498 u125 125),(R Z5141 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2278,(R Z5803 u120 120),Z2278,Z2278⟩,⟨Z3357,(R Z7286 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z967 u91 91),(R Z4650 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5294 u112 112) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2665,(R Z6230 u64 64),Z2665,Z2665⟩,⟨Z3595,(R Z7463 u16 16),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7469 u16 16),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z4657 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R Z6294 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z173 68),Z3835,Z7703,(R u68 Z173 68)⟩,⟨Z1127,(R Z4935 u79 79),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5448 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2821 53),Z6740,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R (R Z5043 u79 79) u120 120),Z1310,Z1310⟩,⟨Z2033,Z5576,Z2033,Z2033⟩,⟨Z3095,Z7010,Z3095,Z3095⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4356 u91 91) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5161 u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5809,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3380,(R Z7297 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7511 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4692,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z1755 106),(R Z5333 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2718 u120 120),Z6362,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z228,Z3878,(R Z7740 u64 64),Z228⟩,⟨Z1160,(R (R Z4955 u79 79) u91 91),Z1160,Z1160⟩,⟨Z1945,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1945,Z1945⟩,⟨(R u57 Z2914 57),(R Z6791 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4190,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u122 122),Z5059,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5673 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3182 u64 64),(R Z7076 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4408 u120 120),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1531,(R Z5187 u120 120),Z1531,Z1531⟩,⟨(R u111 Z2444 111),(R (R Z5849 u112 112) u120 120),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3452,(R Z7400 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,Z7599,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4718 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z301,(R (R Z4061 u79 79) u91 91),(R Z7826 u64 64),Z301⟩,⟨(R u32 Z1184 32),(R Z4976 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1969,(R Z5506 u91 91),Z1969,Z1969⟩,⟨(R u57 Z2955 57),(R Z6873 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4242,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),(R Z5091 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2210 u47 47),(R Z5698 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u111 Z3243 111),(R Z7193 u16 16),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z885,Z4502,Z885,Z885⟩,⟨(R u32 Z1559 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2576,Z5866,Z2576,Z2576⟩,⟨Z3500,(R Z7429 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3791,(R Z7651 u64 64),(R u4 Z156 4)⟩,⟨Z1108,(R Z4916 u79 79),Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R Z5414 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2784 117),Z6578,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4112 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5008 u79 79) u120 120),Z1235,Z1235⟩,⟨(R Z2003 u47 47),Z5540,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z3037 121),(R Z6940 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z600 14),Z4303,(R u14 Z600 14),(R u14 Z600 14)⟩,⟨Z1474,Z5113,Z1474,Z1474⟩,⟨Z2248,(R Z5747 u120 120),Z2248,Z2248⟩,⟨Z3319,Z7236,Z3319,Z3319⟩⟩,⟨⟨Z924,Z4548,Z924,Z924⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5254 u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2635,Z6094,Z2635,Z2635⟩,⟨Z3568,(R Z7449 u16 16),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7474 u16 16),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z4666 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R Z5308 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,(R Z6310 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R Z7717 u64 64),(R u1 Z186 1)⟩,⟨Z1131,(R Z4940 u79 79),Z1131,Z1131⟩,⟨Z1924,(R Z5453 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z6764 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4162 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R Z5047 u79 79) u120 120),Z1317,Z1317⟩,⟨Z2047,Z5580,Z2047,Z2047⟩,⟨(R Z3099 u122 122),(R Z7030 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),(R Z4366 u91 91),(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u14 Z1508 14),(R Z5173 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2362,Z5814,Z2362,Z2362⟩,⟨Z3386,(R Z7303 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7540,(R u65 Z32 65)⟩,⟨Z1023,Z4697,Z1023,Z1023⟩,⟨Z1779,Z5339,Z1779,Z1779⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3882,Z7785,Z251⟩,⟨Z1165,(R (R Z4961 u79 79) u91 91),Z1165,Z1165⟩,⟨Z1950,(R Z5494 u91 91),Z1950,Z1950⟩,⟨(R u57 Z2922 57),(R Z6805 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1358,Z5067,Z1358,Z1358⟩,⟨(R u106 Z2177 106),Z5677,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3200,Z7112,Z3200,Z3200⟩⟩,⟨⟨Z811,Z4418,Z811,Z811⟩,⟨(R (R Z1547 u78 78) u96 96),Z5192,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z5853 u120 120),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3460,(R Z7409 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3761,Z7619,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z4726,Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R (R Z5399 u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z6489 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,(R Z4076 u79 79),(R Z7836 u64 64),Z310⟩,⟨(R u32 Z1197 32),(R Z4993 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,Z5523,Z1973,Z1973⟩,⟨(R u57 Z3002 57),Z6895,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5097 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2221 111),(R Z5704 u120 120),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u111 Z3254 111),(R Z7198 u16 16),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z895,Z4510,Z895,Z895⟩,⟨(R u32 Z1563 32),Z5223,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2598,(R Z5870 u120 120),Z2598,Z2598⟩,⟨Z3506,(R Z7434 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,Z7663,(R u68 Z161 68)⟩,⟨Z1115,(R Z4920 u79 79),Z1115,Z1115⟩,⟨(R u68 Z1860 68),(R Z5419 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),Z6647,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4116 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z5022 u79 79) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2009,Z5556,Z2009,Z2009⟩,⟨Z3068,(R (R Z6945 u16 16) u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u109 Z644 109),(R Z4314 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1479,(R Z5131 u112 112),Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z5752,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3337,(R Z7247 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z938,Z4600,Z938,Z938⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5261 u112 112),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2649,Z6162,Z2649,Z2649⟩,⟨Z3579,(R Z7454 u16 16),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R (R Z7482 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4673,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1734 u42 42),(R Z5313 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2701,(R Z6326 u16 16),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),Z3863,Z7728,(R u65 Z207 65)⟩,⟨Z1137,(R Z4946 u79 79),Z1137,Z1137⟩,⟨Z1929,(R Z5462 u91 91),Z1929,Z1929⟩,⟨(R Z2857 u120 120),(R Z6781 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z436 u105 105),Z4169,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1325,(R (R Z5051 u79 79) u120 120),Z1325,Z1325⟩,⟨Z2055,Z5585,Z2055,Z2055⟩,⟨(R Z3104 u122 122),Z7044,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z717,Z4380,Z717,Z717⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5177 u112 112),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R (R Z2369 u42 42) u45 45),(R Z5840 u112 112),(R (R Z2369 u42 42) u45 45),(R (R Z2369 u42 42) u45 45)⟩,⟨Z3418,(R Z7342 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,Z7568,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z4705,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1789,Z5357,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6442,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3886,(R Z7796 u64 64),(R Z276 u78 78)⟩,⟨Z1175,(R (R Z4965 u79 79) u91 91),Z1175,Z1175⟩,⟨Z1959,(R Z5498 u91 91),Z1959,Z1959⟩,⟨(R u121 Z2938 121),Z6823,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4226 u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1367,Z5074,Z1367,Z1367⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z5689 u112 112) u120 120),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7162 u64 64),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4480,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1551 u78 78),Z5206,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5858 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7414 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3775,(R Z7632 u64 64),(R u4 Z144 4)⟩,⟨Z1098,(R Z4905 u79 79),Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R Z5404 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z6502,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,(R (R Z4096 u79 79) u112 112),(R Z7845 u64 64),Z330⟩,⟨Z1209,(R (R Z4998 u79 79) u120 120),Z1209,Z1209⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨(R u57 Z3012 57),Z6908,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4272,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5101 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2225,(R Z5732 u112 112),Z2225,Z2225⟩,⟨Z3291,Z7216,Z3291,Z3291⟩⟩,⟨⟨Z905,(R Z4528 u112 112),Z905,Z905⟩,⟨Z1567,Z5229,Z1567,Z1567⟩,⟨(R Z2607 u122 122),Z5986,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3531,(R Z7439 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,Z7676,(R u68 Z165 68)⟩,⟨Z1119,(R Z4925 u79 79),Z1119,Z1119⟩,⟨Z1871,(R Z5425 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z6686 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4122,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R Z5027 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2014 111),(R (R Z5568 u112 112) u120 120),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z3075 u64 64),(R Z6970 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4334 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1495 u125 125),Z5135,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2271 106),(R Z5800 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3352,(R Z7277 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z956,Z4616,Z956,Z956⟩,⟨(R u32 Z1611 32),Z5283,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z6190,Z2661,Z2661⟩,⟨Z3591,(R Z7459 u16 16),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7495,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R (R Z5323 u91 91) u120 120),Z1744,Z1744⟩,⟨(R Z2714 u120 120),(R (R Z6346 u16 16) u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,Z7734,(R u65 Z214 65)⟩,⟨Z1153,(R Z4950 u79 79),Z1153,Z1153⟩,⟨Z1937,(R Z5478 u91 91),Z1937,Z1937⟩,⟨Z2882,(R Z6785 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z469,Z4178,Z469,Z469⟩,⟨(R Z1336 u122 122),(R Z5055 u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2078 u112 112),Z5657,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3158,(R Z7070 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4398,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5181,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u106 Z2391 106),(R Z5844 u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3428,(R Z7391 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,Z7582,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4713 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1805,(R Z5366 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z6454,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4054 u79 79),(R Z7807 u64 64),Z281⟩,⟨Z1179,(R (R Z4972 u79 79) u112 112),Z1179,Z1179⟩,⟨Z1964,(R Z5502 u91 91),Z1964,Z1964⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4234,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1399 32),Z5086,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2191,Z5693,Z2191,Z2191⟩,⟨(R Z3233 u64 64),(R Z7189 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z4493,Z859,Z859⟩,⟨(R u32 Z1555 32),(R Z5211 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5862,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R Z7424 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3784,(R Z7642 u64 64),(R u4 Z151 4)⟩,⟨Z1103,(R Z4910 u79 79),Z1103,Z1103⟩,⟨(R u4 Z1837 4),Z5409,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R Z6530 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4104 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1231 u120 120),(R Z5003 u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z1998 u47 47),(R Z5535 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6933 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4293,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5109,Z1469,Z1469⟩,⟨Z2235,(R Z5736 u112 112),Z2235,Z2235⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7221,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z914,(R Z4538 u120 120),Z914,Z914⟩,⟨Z1571,Z5234,Z1571,Z1571⟩,⟨(R Z2611 u122 122),Z6054,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3543,(R Z7444 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R Z7687 u64 64),(R u68 Z169 68)⟩,⟨Z1123,(R Z4931 u79 79),Z1123,Z1123⟩,⟨(R u117 Z1903 117),(R Z5430 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6710 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,Z4134,Z384,Z384⟩,⟨Z1300,(R (R Z5039 u79 79) u112 112),Z1300,Z1300⟩,⟨(R u111 Z2023 111),Z5572,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3085,(R Z6981 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u14 Z662 14),(R Z4349 u91 91),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1499 u125 125),Z5142,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u106 Z2282 106),Z5804,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3359,(R Z7289 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z968 u91 91),(R Z4652 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5295 u112 112),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2666,(R Z6234 u16 16),Z2666,Z2666⟩,⟨Z3596,(R Z7464 u16 16),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7470 u16 16),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4658 u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1668 1),(R Z5303 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2674,(R Z6298 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R Z7704 u64 64),(R u68 Z174 68)⟩,⟨Z1128,(R Z4936 u79 79),Z1128,Z1128⟩,⟨(R u117 Z1913 117),(R Z5449 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),Z6742,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z402 1),Z4144,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1311,(R Z5044 u79 79),Z1311,Z1311⟩,⟨Z2038,(R Z5577 u120 120),Z2038,Z2038⟩,⟨Z3096,(R Z7021 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),(R Z4358 u91 91),(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨(R u32 Z1504 32),Z5163,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5811 u120 120),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3382,(R Z7298 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7520,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z4693 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,Z5335,Z1761,Z1761⟩,⟨(R u53 Z2721 53),Z6394,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z242 14),Z3879,(R Z7758 u64 64),(R u14 Z242 14)⟩,⟨Z1161,(R (R Z4957 u79 79) u91 91),Z1161,Z1161⟩,⟨Z1946,(R (R Z5491 u91 91) u112 112),Z1946,Z1946⟩,⟨(R u57 Z2916 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4194 u91 91),Z493,Z493⟩,⟨Z1346,Z5061,Z1346,Z1346⟩,⟨(R u57 Z2097 57),Z5674,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3183,(R Z7078 u16 16),Z3183,Z3183⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4412,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1533,(R Z5188 u120 120),Z1533,Z1533⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),(R Z5850 u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,⟨Z3455,(R Z7401 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3758,(R Z7604 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z4720 u120 120),Z1070,Z1070⟩,⟨Z1816,Z5388,Z1816,Z1816⟩,⟨(R u117 Z2745 117),Z6471,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z302,(R (R Z4064 u79 79) u91 91),(R Z7829 u64 64),Z302⟩,⟨Z1186,(R Z4977 u79 79),Z1186,Z1186⟩,⟨Z1970,(R Z5507 u91 91),Z1970,Z1970⟩,⟨Z2999,(R Z6880 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1418,(R Z5093 u91 91),Z1418,Z1418⟩,⟨(R Z2214 u47 47),Z5699,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3244,(R Z7195 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z887,Z4504,Z887,Z887⟩,⟨(R u32 Z1560 32),(R Z5219 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2581,Z5867,Z2581,Z2581⟩,⟨Z3501,(R Z7430 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3792,Z7652,(R u4 Z157 4)⟩,⟨Z1110,(R (R Z4917 u79 79) u120 120),Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z5415,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),Z6594,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4113 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z5009 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,(R Z5552 u112 112),Z2004,Z2004⟩,⟨(R u121 Z3039 121),(R Z6941 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z601 14),Z4304,(R u14 Z601 14),(R u14 Z601 14)⟩,⟨Z1475,Z5114,Z1475,Z1475⟩,⟨Z2249,(R Z5748 u120 120),Z2249,Z2249⟩,⟨Z3326,(R Z7237 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z926,Z4552,Z926,Z926⟩,⟨(R (R Z1601 u91 91) u96 96),Z5256,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,(R Z6098 u64 64),Z2639,Z2639⟩,⟨Z3574,(R Z7451 u16 16),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7475 u16 16),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z4668 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1706 u105 105),(R Z5309 u120 120),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2690,(R Z6314 u16 16),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z188 1),Z3860,Z7719,(R u1 Z188 1)⟩,⟨Z1132,(R Z4941 u79 79),Z1132,Z1132⟩,⟨Z1925,(R (R Z5457 u91 91) u112 112),Z1925,Z1925⟩,⟨(R u117 Z2846 117),Z6770,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4164 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,(R Z5048 u79 79),Z1319,Z1319⟩,⟨Z2050,(R Z5581 u120 120),Z2050,Z2050⟩,⟨(R Z3100 u122 122),(R Z7033 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4368 u91 91),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1509,(R (R Z5174 u112 112) u120 120),Z1509,Z1509⟩,⟨(R u14 Z2363 14),Z5816,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3413,(R Z7305 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7551 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4701,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5352,Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z6410,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z258,Z3883,(R Z7786 u64 64),Z258⟩,⟨Z1166,(R (R (R Z4962 u79 79) u91 91) u120 120),Z1166,Z1166⟩,⟨Z1951,(R (R Z5495 u91 91) u120 120),Z1951,Z1951⟩,⟨(R u57 Z2928 57),Z6812,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z514,Z4208,Z514,Z514⟩,⟨Z1363,Z5071,Z1363,Z1363⟩,⟨(R u106 Z2180 106),Z5678,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3204,(R Z7117 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z814 1),Z4420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R Z5193 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z5855,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3462,(R (R Z7410 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3762,(R Z7622 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨(R u4 Z1825 4),(R Z5400 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6490 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z323,(R Z4080 u79 79),Z7838,Z323⟩,⟨(R u32 Z1200 32),(R (R Z4995 u79 79) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1974,(R Z5525 u112 112),Z1974,Z1974⟩,⟨(R u57 Z3003 57),(R Z6900 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4260,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5098 u91 91) u120 120),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 Z2222 111),Z5707,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3256 111),(R Z7200 u16 16),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z899,Z4512,Z899,Z899⟩,⟨Z1564,Z5224,Z1564,Z1564⟩,⟨Z2599,(R Z5871 u120 120),Z2599,Z2599⟩,⟨Z3527,(R Z7435 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R Z7666 u64 64),(R u68 Z162 68)⟩,⟨Z1116,(R Z4921 u79 79),Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z5420 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2789 117),(R Z6650 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4118 u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5023 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,Z5557,Z2010,Z2010⟩,⟨Z3072,Z6953,Z3072,Z3072⟩⟩,⟨⟨(R u109 Z645 109),(R Z4316 u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1481,Z5132,Z1481,Z1481⟩,⟨Z2267,(R Z5796 u112 112),Z2267,Z2267⟩,⟨Z3339,Z7248,Z3339,Z3339⟩⟩,⟨⟨Z940,Z4601,Z940,Z940⟩,⟨(R (R Z1605 u79 79) u91 91),Z5266,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2658,(R Z6166 u64 64),Z2658,Z2658⟩,⟨Z3585,(R Z7455 u16 16),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7484 u16 16),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1738 u42 42),(R Z5318 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2706,(R Z6330 u16 16),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R Z7729 u64 64),(R u65 Z208 65)⟩,⟨Z1141,(R Z4947 u79 79),Z1141,Z1141⟩,⟨Z1931,(R Z5463 u91 91),Z1931,Z1931⟩,⟨Z2878,(R Z6782 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4174 u120 120),Z440,Z440⟩,⟨Z1326,(R (R Z5052 u79 79) u120 120),Z1326,Z1326⟩,⟨Z2056,Z5586,Z2056,Z2056⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7053 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z719,Z4386,Z719,Z719⟩,⟨(R u32 Z1513 32),Z5178,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5841 u112 112),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3422,Z7353,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,Z7576,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4708,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1790,Z5358,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z6446 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,Z3963,Z7797,Z277⟩,⟨Z1176,(R Z4967 u79 79),Z1176,Z1176⟩,⟨Z1961,(R (R Z5499 u91 91) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2943 121),Z6825,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4228 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z5690 u112 112),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7172 u64 64),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4486 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5207,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5859 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R Z7419 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3776,Z7634,(R u4 Z145 4)⟩,⟨Z1099,(R (R Z4906 u79 79) u91 91),Z1099,Z1099⟩,⟨(R u4 Z1833 4),Z5405,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z6506,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4097 u79 79),(R Z7848 u64 64),(R Z332 u79 79)⟩,⟨Z1211,(R Z4999 u79 79),Z1211,Z1211⟩,⟨Z1981,Z5530,Z1981,Z1981⟩,⟨(R u57 Z3013 57),(R Z6916 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4286 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1446 u96 96),Z5103,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2232 111),(R Z5733 u112 112),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7217,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z908,Z4530,Z908,Z908⟩,⟨Z1568,(R Z5231 u120 120),Z1568,Z1568⟩,⟨(R Z2608 u122 122),Z6022,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3534,(R Z7440 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R Z7677 u64 64),(R u68 Z166 68)⟩,⟨Z1120,(R Z4926 u79 79),Z1120,Z1120⟩,⟨(R u53 Z1874 53),(R Z5426 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6693,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4124,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),(R Z5028 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2018 111),(R Z5569 u112 112),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3076,Z6972,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4342 u91 91) u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1496 u125 125),Z5136,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u106 Z2272 106),(R Z5801 u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3353,Z7279,Z3353,Z3353⟩⟩,⟨⟨(R Z964 u91 91),Z4618,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1617 32),(R Z5292 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2662,Z6194,Z2662,Z2662⟩,⟨Z3593,(R (R Z7460 u16 16) u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7502,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4686,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1746 106),(R Z5324 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2715 u120 120),Z6350,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,Z7735,(R u65 Z218 65)⟩,⟨Z1155,(R Z4951 u79 79),Z1155,Z1155⟩,⟨Z1939,(R Z5479 u91 91),Z1939,Z1939⟩,⟨(R Z2883 u64 64),(R Z6786 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4180,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1337 u122 122),(R Z5056 u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2079 u120 120),Z5660,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3179 u64 64),(R Z7071 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4400,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1518,Z5182,Z1518,Z1518⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5846 u112 112),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3430,(R Z7397 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3730,Z7586,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4714 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1808,(R Z5369 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z6458,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z289,(R Z4056 u79 79),(R Z7814 u64 64),Z289⟩,⟨Z1180,(R Z4973 u79 79),Z1180,Z1180⟩,⟨Z1965,(R (R Z5503 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u57 Z2950 57),(R Z6847 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4236,Z546,Z546⟩,⟨(R u32 Z1400 32),Z5087,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2193,(R Z5694 u120 120),Z2193,Z2193⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7190 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4496,Z864,Z864⟩,⟨(R u32 Z1556 32),(R Z5213 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5863 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,(R Z7425 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,Z7643,(R u4 Z152 4)⟩,⟨Z1104,(R Z4912 u79 79),Z1104,Z1104⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),Z6534,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4106 u79 79) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5005 u79 79) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2000,Z5537,Z2000,Z2000⟩,⟨(R u121 Z3027 121),(R Z6934 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4298 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,Z5110,Z1470,Z1470⟩,⟨(R Z2239 u105 105),(R Z5737 u112 112),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7225,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z915,(R Z4540 u120 120),Z915,Z915⟩,⟨Z1572,Z5247,Z1572,Z1572⟩,⟨Z2613,Z6066,Z2613,Z2613⟩,⟨Z3550,(R Z7446 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3831,Z7688,(R u68 Z170 68)⟩,⟨Z1124,(R Z4932 u79 79),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5443 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),(R Z6716 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,Z4136,Z387,Z387⟩,⟨Z1302,(R (R Z5040 u79 79) u112 112),Z1302,Z1302⟩,⟨Z2026,(R Z5573 u120 120),Z2026,Z2026⟩,⟨Z3086,Z6986,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4353 u91 91) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1500,(R Z5158 u112 112),Z1500,Z1500⟩,⟨(R u106 Z2284 106),Z5805,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3372,(R Z7292 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z969 u91 91),(R Z4653 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5296 u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2667,Z6246,Z2667,Z2667⟩,⟨Z3613,(R Z7466 u16 16),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R Z7472 u16 16),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z4659 u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R Z6302 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z176 1),Z3854,Z7706,(R u1 Z176 1)⟩,⟨Z1129,(R (R Z4937 u79 79) u91 91),Z1129,Z1129⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5450 u91 91) u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2843 117),(R Z6749 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1315,(R Z5045 u79 79),Z1315,Z1315⟩,⟨Z2039,Z5578,Z2039,Z2039⟩,⟨Z3097,Z7023,Z3097,Z3097⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R Z4362 u91 91),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R u14 Z1506 14),Z5164,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z5812 u120 120),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3384,(R Z7301 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7522,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4694 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,(R Z5336 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6398 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z243 14),Z3880,Z7759,(R u14 Z243 14)⟩,⟨Z1163,(R (R (R Z4959 u79 79) u91 91) u112 112),Z1163,Z1163⟩,⟨Z1948,(R (R Z5492 u91 91) u112 112),Z1948,Z1948⟩,⟨(R u57 Z2917 57),Z6798,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z500,Z4198,Z500,Z500⟩,⟨Z1347,Z5064,Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z5675,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3198,(R Z7080 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4414,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1535,(R Z5189 u120 120),Z1535,Z1535⟩,⟨Z2465,(R Z5851 u112 112),Z2465,Z2465⟩,⟨Z3456,(R Z7402 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,Z7606,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨Z1817,(R Z5397 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2747 117),Z6474,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,(R Z4068 u79 79),(R Z7832 u64 64),Z303⟩,⟨(R u32 Z1191 32),(R Z4978 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1971,(R Z5508 u91 91),Z1971,Z1971⟩,⟨(R u57 Z3000 57),(R Z6883 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,(R (R Z5095 u91 91) u112 112),Z1435,Z1435⟩,⟨(R Z2215 u47 47),(R Z5702 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u111 Z3245 111),(R Z7196 u16 16),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z888,Z4506,Z888,Z888⟩,⟨(R u32 Z1561 32),(R Z5220 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2582,Z5868,Z2582,Z2582⟩,⟨Z3503,(R Z7432 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,(R Z7659 u64 64),(R u4 Z158 4)⟩,⟨Z1113,(R Z4918 u79 79),Z1113,Z1113⟩,⟨(R u68 Z1857 68),Z5416,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2786 117),Z6622,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4114 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z5010 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2005 111),Z5554,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z3050 u91 91),(R Z6942 u16 16),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z602 14),Z4306,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1476,Z5127,Z1476,Z1476⟩,⟨Z2252,(R Z5749 u120 120),Z2252,Z2252⟩,⟨Z3327,Z7238,Z3327,Z3327⟩⟩,⟨⟨Z930,(R Z4594 u112 112),Z930,Z930⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5257,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2645,(R Z6110 u16 16),Z2645,Z2645⟩,⟨Z3575,(R (R Z7452 u16 16) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7477 u16 16),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4670 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2691,(R Z6318 u16 16),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z202 65),Z3861,Z7721,(R u65 Z202 65)⟩,⟨Z1134,(R Z4943 u79 79),Z1134,Z1134⟩,⟨Z1926,(R Z5458 u91 91),Z1926,Z1926⟩,⟨(R u117 Z2847 117),(R Z6779 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R Z5049 u79 79),Z1320,Z1320⟩,⟨Z2052,(R Z5582 u120 120),Z2052,Z2052⟩,⟨(R Z3101 u122 122),(R Z7036 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),Z4374,(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u14 Z1510 14),(R Z5175 u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2364 14),(R Z5838 u112 112),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3415,(R (R Z7306 u16 16) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7556 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4702,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6414,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,Z3884,(R Z7790 u64 64),Z264⟩,⟨Z1167,(R (R Z4963 u79 79) u91 91),Z1167,Z1167⟩,⟨Z1952,(R Z5496 u91 91),Z1952,Z1952⟩,⟨(R u57 Z2929 57),Z6819,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z515,Z4210,Z515,Z515⟩,⟨Z1364,Z5072,Z1364,Z1364⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z5679,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7126,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5194,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z5856,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3463,(R Z7411 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R Z7626 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z4732,Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R Z5402 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨(R Z328 u79 79),(R Z4088 u79 79),(R Z7839 u64 64),(R Z328 u79 79)⟩,⟨(R u32 Z1202 32),(R Z4996 u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R u57 Z3010 57),(R Z6902 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4266,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5099 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2223,(R Z5718 u112 112),Z2223,Z2223⟩,⟨(R u111 Z3257 111),(R (R Z7201 u16 16) u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z901,Z4520,Z901,Z901⟩,⟨Z1565,Z5226,Z1565,Z1565⟩,⟨Z2602,(R Z5970 u16 16),Z2602,Z2602⟩,⟨Z3528,(R Z7436 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7672 u64 64),(R u68 Z163 68)⟩,⟨Z1117,(R (R Z4922 u79 79) u91 91),Z1117,Z1117⟩,⟨(R u68 Z1863 68),(R Z5422 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2805 u120 120),(R Z6669 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4119 u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z5024 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2011 111),(R Z5566 u112 112),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z3073 u64 64),(R Z6958 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4322 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1485,Z5133,Z1485,Z1485⟩,⟨(R Z2268 u42 42),(R (R Z5798 u112 112) u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩,⟨⟨Z941,Z4604,Z941,Z941⟩,⟨(R u32 Z1607 32),(R Z5278 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2659,(R Z6174 u16 16),Z2659,Z2659⟩,⟨Z3586,(R Z7456 u16 16),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R Z7485 u16 16) u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4678 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1741,(R (R Z5320 u91 91) u112 112),Z1741,Z1741⟩,⟨Z2707,(R Z6334 u16 16),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R Z7732 u64 64),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z4948 u79 79) u120 120),Z1146,Z1146⟩,⟨Z1933,(R Z5475 u91 91),Z1933,Z1933⟩,⟨(R Z2880 u64 64),(R Z6783 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4175 u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1328,(R (R Z5053 u79 79) u120 120),Z1328,Z1328⟩,⟨Z2060,Z5654,Z2060,Z2060⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7059,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z722,Z4388,Z722,Z722⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5179 u120 120),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z5842 u112 112),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3425,(R Z7369 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R Z7577 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4710 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,(R Z5359 u120 120),Z1799,Z1799⟩,⟨(R u53 Z2736 53),Z6450,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3970,(R Z7802 u64 64),(R Z279 u78 78)⟩,⟨Z1177,(R Z4968 u79 79),Z1177,Z1177⟩,⟨Z1962,(R Z5500 u91 91),Z1962,Z1962⟩,⟨(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z6828 u64 64),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z543 u91 91),Z4230,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1395 32),Z5082,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z5691 u112 112),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨Z3211,(R Z7173 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R Z4488 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,(R Z5208 u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5860,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,(R (R Z7422 u16 16) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3778,Z7637,(R u4 Z146 4)⟩,⟨Z1100,(R Z4907 u79 79),Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6510,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4100 u79 79),(R Z7851 u64 64),(R Z333 u79 79)⟩,⟨(R Z1229 u96 96),(R Z5000 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1984,Z5531,Z1984,Z1984⟩,⟨(R u57 Z3014 57),(R Z6917 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4288 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨(R u111 Z2233 111),(R (R Z5734 u112 112) u120 120),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7218,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z911,Z4532,Z911,Z911⟩,⟨Z1569,Z5232,Z1569,Z1569⟩,⟨Z2609,(R Z6026 u64 64),Z2609,Z2609⟩,⟨Z3539,(R Z7442 u16 16),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R Z7681 u64 64),(R u68 Z167 68)⟩,⟨Z1121,(R Z4928 u79 79),Z1121,Z1121⟩,⟨(R Z1893 u45 45),(R (R Z5427 u91 91) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2809 53),Z6694,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4126,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5036 u79 79) u112 112),Z1288,Z1288⟩,⟨(R u111 Z2020 111),(R Z5570 u112 112),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3083,Z6975,Z3083,Z3083⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4344 u91 91) u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1497 u125 125),Z5137,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2276,Z5802,Z2276,Z2276⟩,⟨Z3355,(R Z7282 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z966,Z4620,Z966,Z966⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5293 u112 112),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2663,Z6198,Z2663,Z2663⟩,⟨Z3594,(R Z7462 u16 16),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7503,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4688,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1749 106),(R Z5325 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2716,Z6354,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3876,Z7736,(R u65 Z219 65)⟩,⟨Z1157,(R (R Z4952 u79 79) u91 91),Z1157,Z1157⟩,⟨Z1942,(R (R Z5488 u91 91) u112 112),Z1942,Z1942⟩,⟨(R Z2884 u64 64),(R Z6787 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4182,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),Z5057,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5661,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3180 u64 64),(R Z7072 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4402,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1519 14),(R Z5183 u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z5847 u112 112) u120 120),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3441,(R Z7398 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7587 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4715 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1813,(R Z5383 u112 112),Z1813,Z1813⟩,⟨(R u117 Z2741 117),Z6466,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z291,(R Z4058 u79 79),Z7819,Z291⟩,⟨Z1181,(R Z4974 u79 79),Z1181,Z1181⟩,⟨Z1966,(R (R Z5504 u91 91) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2951 57),(R Z6862 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4238 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1401 32),(R Z5088 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,Z5695,Z2198,Z2198⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7191 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z879,(R Z4498 u120 120),Z879,Z879⟩,⟨(R u32 Z1557 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,(R Z5864 u120 120),Z2560,Z2560⟩,⟨Z3495,(R Z7427 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,Z7644,(R u4 Z153 4)⟩,⟨Z1105,(R (R Z4914 u79 79) u112 112),Z1105,Z1105⟩,⟨(R u68 Z1848 68),(R Z5412 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z6562,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4108 u79 79) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5006 u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2001 u47 47),(R Z5538 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z3028 121),(R Z6936 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z595,(R Z4300 u120 120),Z595,Z595⟩,⟨Z1471,(R Z5111 u120 120),Z1471,Z1471⟩,⟨Z2242,(R Z5739 u120 120),Z2242,Z2242⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7226 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z916,Z4544,Z916,Z916⟩,⟨Z1573,Z5249,Z1573,Z1573⟩,⟨Z2623,Z6075,Z2623,Z2623⟩,⟨Z3551,(R Z7447 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3832,Z7695,(R u68 Z171 68)⟩,⟨Z1125,(R (R Z4933 u79 79) u120 120),Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R Z5445 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),Z6725,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R (R Z5041 u79 79) u112 112),Z1305,Z1305⟩,⟨Z2030,Z5574,Z2030,Z2030⟩,⟨Z3087,(R Z6991 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4354 u91 91) u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u32 Z1501 32),Z5159,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2293 u112 112),(R Z5807 u120 120),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3373,(R Z7295 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z970,(R Z4654 u112 112),Z970,Z970⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5297 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3614,(R (R Z7467 u16 16) u64 64),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38094 ok38094)
