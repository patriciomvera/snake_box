import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90169349013516) (lf 90117)) (node (lf 1318945) (lf 1144016568860000314) (lf 108863999754296) (lf 1318945)) (node (lf 68723570810925) (lf 11543150636) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 1008923970718351446) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3424567) (lf 6789077440436839301140) (lf 1646761)) (node (lf 7046766629) (lf 1026938369496236039) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 13825065012) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 1022401787740766228) (lf 893027) (lf 893027))) (node (node (lf 1812111379) (lf 3285391) (lf 990879889018322966) (lf 1812111379)) (node (lf 1433647) (lf 12482723868) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 113262180548666) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 16845635616) (lf 16040714415) (lf 16040714415))) (node (node (lf 50029859676187) (lf 963857190736281630) (lf 104464342564896) (lf 50029859676187)) (node (lf 33538661834773) (lf 10603626526) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 125359358771296) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 124809335259198) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335431) (lf 3178773) (lf 8560136003903971360780) (lf 1335431)) (node (lf 123156108083344) (lf 15301640197) (lf 990910678028714046) (lf 123156108083344)) (node (lf 69823216705567) (lf 9298077842039919706156) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229124) (lf 8486529217773582450784) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155085) (lf 3260741) (lf 7969714097152671875092) (lf 1155085)) (node (lf 3154485291) (lf 1135032459349426276) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 117653516222516) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 15234924564) (lf 1958091) (lf 1958091))) (node (node (lf 29139004497941) (lf 3449251) (lf 14765178902) (lf 29139004497941)) (node (lf 131403519221927) (lf 17046683676) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008919579920498832) (lf 1080966172667232314) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974947) (lf 1130506871703568422) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 11678048302) (lf 96768029491236) (lf 18143888236557)) (node (lf 34638307581975) (lf 113260301500446) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 138554572243056) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641107641) (lf 124809335472216) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1613957) (lf 3522845) (lf 82472901722126) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 927853682350473292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 113261375242286) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1022407284762116108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81604190059559036492267526) (lf 3490133) (lf 96766955749396) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 963857187447488540) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 1144046255204073524) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 1044959918186889238) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517546408279848181766) (lf 3539327) (lf 8560117997202043240474) (lf 84023517546408279848181766)) (node (lf 62125695688749) (lf 126450682986524) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 13825163342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 1022425978875985968) (lf 2056403) (lf 2056403))) (node (node (lf 2214846491) (lf 1105972) (lf 101166210285606) (lf 2214846491)) (node (lf 16644513960) (lf 8855364983772758523934) (lf 16644513960) (lf 16644513960)) (node (lf 8523620443) (lf 963883575995449422) (lf 8523620443) (lf 8523620443)) (node (lf 2072701) (lf 5682263784414951669772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3457325) (lf 6936768483318561112078) (lf 598057)) (node (lf 88859811120685952419553286) (lf 1117005965339246599) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 963865983540953134) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803303) (lf 1022401787338113038) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473615) (lf 3375461) (lf 107762072190996) (lf 3288473615)) (node (lf 103915728511141) (lf 1080959575597105180) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 963883575726948406) (lf 13758931085) (lf 13758931085)) (node (lf 7584210991) (lf 15234973722) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893717) (lf 112159112134684) (lf 7305703374689027883040) (lf 5972893717)) (node (lf 8855234388183685070992) (lf 1144037459110920220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 17046683732) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 120958627897400) (lf 16980582645) (lf 16980582645))) (node (node (lf 4228112399) (lf 113258623778870) (lf 8560172052492199690288) (lf 4228112399)) (node (lf 103916399648923) (lf 1080950779504443422) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523538463) (lf 1026938369496236116) (lf 8523538463) (lf 8523538463)) (node (lf 140204310388927) (lf 6493947545257412608012) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 7231916387398939181068) (lf 286731)) (node (lf 87046200935750735069642768) (lf 13825515598) (lf 14765457464) (lf 87046200935750735069642768)) (node (lf 12685099180) (lf 113261241024556) (lf 12685099180) (lf 12685099180)) (node (lf 57731139018789) (lf 8486529212276024311894) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3277113) (lf 82473304375316) (lf 1812045835)) (node (lf 11342766245) (lf 1117010364258517078) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 15033172020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 792714904921833492) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3457393) (lf 6936768487716607623190) (lf 10134659219)) (node (lf 26941189316623) (lf 1144016568389681180) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214353) (lf 123157785346106) (lf 13893214353) (lf 13893214353)) (node (lf 13577312605488510992432) (lf 1022420480512458788) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738740763) (lf 11543085061) (lf 107762877497376) (lf 50031738740763)) (node (lf 31339638464533) (lf 1144001175226843166) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 138553498501216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 16845881406) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3162391) (lf 107761535320076) (lf 1335443)) (node (lf 11208532131) (lf 15436144742) (lf 108864805060676) (lf 11208532131)) (node (lf 69823216607263) (lf 963864884297777196) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074083391570215076) (lf 9372081019704308629600) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 7231862348601457147924) (lf 81000833945388945089052676)) (node (lf 3959775243) (lf 1135033558995271782) (lf 3959775243) (lf 3959775243)) (node (lf 1777865) (lf 1080981565829988404) (lf 1777865) (lf 1777865)) (node (lf 2056395) (lf 1022405086409916438) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 6936696432321592819738) (lf 83417800140907063963435012)) (node (lf 96218744414351) (lf 1080976068271767580) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069563076752) (lf 13690896460) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 963865986695086126) (lf 104464611000356) (lf 33537051025421)) (node (lf 93696104730988573316399126) (lf 123155906297886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454455960) (lf 139654889193596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 16846094424) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 581639) (lf 3277089) (lf 990876589946519566) (lf 581639)) (node (lf 125905692565667) (lf 1008918475643289676) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 123156980039726) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1022418279878557708) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723245044522893318) (lf 3227993) (lf 8560117993903508357140) (lf 81605370723245044522893318)) (node (lf 90671650296583557193433100) (lf 1035914782559158300) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1495254455082893380) (lf 13825065014) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16175177933) (lf 1130491477735243802) (lf 16175177933) (lf 16175177933))) (node (node (lf 711652314142883974) (lf 95666437472284) (lf 104463939911706) (lf 711652314142883974)) (node (lf 11215841098488869093392) (lf 117653784674332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401683) (lf 131955220676686) (lf 5973401683) (lf 5973401683)) (node (lf 9224480056518695862450) (lf 11811971120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 117656670355508) (lf 104464745218086) (lf 34636831121423)) (node (lf 136351858360472) (lf 86867459080222) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510272543) (lf 8855401038958056620110) (lf 6510272543) (lf 6510272543)) (node (lf 1711436586065690684) (lf 6936642381429482881036) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1253511) (lf 3457327) (lf 101164599672846) (lf 1253511)) (node (lf 783718705347707014) (lf 8926216276) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878649892996) (lf 8855401021365870575662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388457) (lf 1130494775464869902) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956877) (lf 3506533) (lf 14765162516) (lf 9731956877)) (node (lf 130304812916909) (lf 6040223772) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 126450682986550) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 1022413883174158368) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 6040027141) (lf 7010591498306157215776) (lf 10268893333)) (node (lf 1466419) (lf 1144039658134208540) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 126458199326806) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 12348842040) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357582479) (lf 8926216246) (lf 118759067680816) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 8412724190796216795166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556769312) (lf 139646433181780) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204511707326) (lf 7305604284502109274124) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 6936804511016068513804) (lf 548899)) (node (lf 10625756950164750401552) (lf 1106004) (lf 107764756545596) (lf 10625756950164750401552)) (node (lf 138551150198956) (lf 123156845821996) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598382910851810972958756) (lf 9372062999808240975958) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11476770955) (lf 3440955) (lf 7010456383720266088468) (lf 11476770955)) (node (lf 11879653541) (lf 136348368306266) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 16643981364) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 1022420479438716948) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403111059) (lf 3424627) (lf 7969822184643240591382) (lf 10403111059)) (node (lf 34637770711055) (lf 14362001436) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174932113) (lf 136351925076026) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 1022425978070679588) (lf 16175177961) (lf 16175177961))) (node (node (lf 102815008776339) (lf 94566926155820) (lf 118757993938976) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 963857187447685150) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 136354743648356) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 1044959921273897028) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3293463) (lf 5682263785514463297550) (lf 1089541)) (node (lf 12013854883) (lf 16644087928) (lf 127556503011396) (lf 12013854883)) (node (lf 140200551768223) (lf 11677384750) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 9372026979807314968678) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3440973) (lf 6789149498030877360148) (lf 774698310208405636)) (node (lf 11611234443) (lf 1144050653720461432) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 138546787336244) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 1022413882503069718) (lf 7584194661) (lf 7584194661))) (node (node (lf 83572884127876) (lf 3473789) (lf 87971265249306) (lf 83572884127876)) (node (lf 131404458745999) (lf 963883575726948380) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 125358016593996) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1044959919260631078) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 1080959577006932014) (lf 14765293604) (lf 33537050976269)) (node (lf 66524279136309) (lf 136350046027806) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295948) (lf 8486466156383682871372) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056315) (lf 2056412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3211559) (lf 6936696425724523053070) (lf 1630343)) (node (lf 1026915284114751620) (lf 1135019265209892940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55530505150531) (lf 136351119769646) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642341) (lf 1022425976460066828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 7969840197942238478356) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 1144001175226662940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1495254455082844172) (lf 15033172022) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 15906676909) (lf 1022418280818081818) (lf 15906676909) (lf 15906676909))) (node (node (lf 963857191810515078) (lf 9060122652) (lf 14765211674) (lf 963857191810515078)) (node (lf 97318524526737) (lf 1117010363385823260) (lf 97318524526737) (lf 97318524526737)) (node (lf 5973401623) (lf 14362001492) (lf 5973401623) (lf 5973401623)) (node (lf 8121131093) (lf 846777891659677752) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636696870935) (lf 126452763508788) (lf 127554489745446) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 8412679154799943008286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107619407) (lf 1008919572671840334) (lf 6107619407) (lf 6107619407)) (node (lf 139104127525053) (lf 8559955859918876213260) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253509) (lf 3309873) (lf 107761669537806) (lf 1253509)) (node (lf 1035923583015338118) (lf 131950321729620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 9371954891426951331886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803241) (lf 1130512367651176462) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715085) (lf 3457383) (lf 6789095455934860443670) (lf 10805715085)) (node (lf 130303739076749) (lf 136347495333916) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 1135024762163740726) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734831) (lf 1022424878290599968) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780629) (lf 131950321729564) (lf 101165807632416) (lf 10805780629)) (node (lf 3691405347) (lf 1117024657037197340) (lf 3691405347) (lf 3691405347)) (node (lf 1108003719927611542) (lf 139652339056726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 1022425979681292348) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031895) (lf 139646903238710) (lf 7969840217733447778360) (lf 105014032031895)) (node (lf 1548349) (lf 9150611968144450551838) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 1117018059967332436) (lf 15101272225) (lf 15101272225)) (node (lf 3227907) (lf 6493974566855176880140) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 7010609501709550452748) (lf 1335429)) (node (lf 1008894837821472912) (lf 15033171973) (lf 1044956072446328892) (lf 1008894837821472912)) (node (lf 34638576148511) (lf 136350985551916) (lf 34638576148511) (lf 34638576148511)) (node (lf 134705812644037) (lf 1144040757645852762) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3350935) (lf 6493974571253223391252) (lf 13624270987)) (node (lf 15637815465) (lf 1135030260326170720) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 963883575726948404) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1022425976996937748) (lf 1941707) (lf 1941707))) (node (node (lf 14161240211) (lf 3252619) (lf 103364159832086) (lf 14161240211)) (node (lf 105015240155307) (lf 15435874332) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174915729) (lf 927843783860142138) (lf 16174915729) (lf 16174915729)) (node (lf 1085498367919587504) (lf 15235055652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102265185853586) (lf 95666437521454) (lf 6789149506826970382372) (lf 102265185853586)) (node (lf 34638441930791) (lf 102265185058846) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 136354877866086) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 124809335324742) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 565253) (lf 3277083) (lf 5903633721598635327502) (lf 565253)) (node (lf 55528894275619) (lf 16912539772) (lf 1044956074325377112) (lf 55528894275619)) (node (lf 1144019321196232862) (lf 1080959575597170734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 1022398488668962828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891648401540) (lf 3375445) (lf 6789194534027151147028) (lf 918828891648401540)) (node (lf 12550758563) (lf 837756396002066460) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1144039658134208564) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 1022425977131155478) (lf 8389501029) (lf 8389501029))) (node (node (lf 47832447049751) (lf 3383707) (lf 96767358402586) (lf 47832447049751)) (node (lf 8781505959783715651726) (lf 117653516222492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 138552156323916) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 16845684774) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 8925921332) (lf 96768163708966) (lf 1302559)) (node (lf 94300641405253634983526424) (lf 927828390294700062) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16913244364) (lf 113255738146894) (lf 16913244364) (lf 16913244364)) (node (lf 1007675) (lf 5682236762817187397644) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3326247) (lf 90169483231246) (lf 598023)) (node (lf 56628540203047) (lf 1008919575154917454) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 7896134300734210031662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 15234859020) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574514024582) (lf 3539291) (lf 990896381558767636) (lf 7600842271574514024582)) (node (lf 97318390292621) (lf 95661135872028) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 16643981366) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1022425977399590938) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 229381) (lf 6936723457217891975200) (lf 3825410071)) (node (lf 132503030833321) (lf 126450683035676) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511405016791359471638) (lf 15435874388) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 1022424879901212728) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228112411) (lf 139646903238708) (lf 990896383437815856) (lf 4228112411)) (node (lf 105016045559987) (lf 9371909846634584522782) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107553823) (lf 9371954909019137376334) (lf 6107553823) (lf 6107553823)) (node (lf 1139548160517701820) (lf 990874390789013516) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384593) (lf 3473717) (lf 14765113358) (lf 1384593)) (node (lf 3825541159) (lf 139646433132551) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 6040240180) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 15234875406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1319057) (lf 3391851) (lf 6493974572352735019030) (lf 1319057)) (node (lf 8707655931444491223180) (lf 5637586972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 139646433181750) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 138003474546720) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 10604290078) (lf 990895282852429856) (lf 14563942553)) (node (lf 12550824099) (lf 94568603549726) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 16107044954) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798647) (lf 1044959920737026108) (lf 7986798647) (lf 7986798647))) (node (node (lf 855771900802187414) (lf 12483354682) (lf 990899682509619256) (lf 855771900802187414)) (node (lf 33539064438813) (lf 9372062969021915398174) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 1144040757645852756) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 990879888347234316) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 6936723446222775697420) (lf 90119)) (node (lf 18144022470673) (lf 13690830853) (lf 990910677626060856) (lf 18144022470673)) (node (lf 68723570810909) (lf 11543167020) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859747) (lf 1080981565830021206) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3473719) (lf 6936651393026784149524) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 688180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1022405086275698708) (lf 893003) (lf 893003))) (node (node (lf 3422724115) (lf 3375473) (lf 8560009908611962896406) (lf 3422724115)) (node (lf 26941189349415) (lf 927843783054671900) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 12482936890) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9372026984762097385646) (lf 1022408385884373028) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029725442067) (lf 86870479028254) (lf 7305793446681575456800) (lf 50029725442067)) (node (lf 29140480991253) (lf 927828389891833886) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 126458870415456) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 138003474792510) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204363) (lf 3195157) (lf 103363488743436) (lf 1204363)) (node (lf 1335331) (lf 15301910628) (lf 118760007204926) (lf 1335331)) (node (lf 34638307647519) (lf 7896134299634698403884) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074085041039229092) (lf 8855464099248444571744) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42333143965709) (lf 3162439) (lf 990879888884105236) (lf 42333143965709)) (node (lf 3959791659) (lf 1144039658604183652) (lf 3959791659) (lf 3959791659)) (node (lf 1646789) (lf 125351037141044) (lf 1646789) (lf 1646789)) (node (lf 1958059) (lf 16845537300) (lf 1958059) (lf 1958059))) (node (node (lf 46731190542357) (lf 3473785) (lf 127553416003606) (lf 46731190542357)) (node (lf 105015240155279) (lf 112155823800348) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080977173958426768) (lf 1144016568389943354) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974899) (lf 1022421580158320678) (lf 974899) (lf 974899))) (node (node (lf 33537319477275) (lf 918829990421299246) (lf 990893084097576996) (lf 33537319477275)) (node (lf 93696104730989123407855654) (lf 10603888670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 139654083887216) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904835801273) (lf 1044959922616074328) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3178785) (lf 5903651735997144842254) (lf 122887)) (node (lf 88255274414891845003001860) (lf 112159112200268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 11677630510) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1022408384273760268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370651179753903570950) (lf 3408215) (lf 6936804515414115024916) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 86867458637852) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1144050653250650164) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 15234940950) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 8925904903) (lf 101165404979226) (lf 118207768879251)) (node (lf 62125695688745) (lf 131948912214044) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308434414017740820) (lf 123159127523406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 1130512369932877872) (lf 1859795) (lf 1859795))) (node (node (lf 18144022421519) (lf 112159112134708) (lf 103365233573926) (lf 18144022421519)) (node (lf 16644513944) (lf 9150512888952648220702) (lf 16644513944) (lf 16644513944)) (node (lf 6510305311) (lf 8265105228598277226574) (lf 6510305311) (lf 6510305311)) (node (lf 1711436586065756268) (lf 5903624713299868942348) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 79791760605869320014184452) (lf 3506477) (lf 990888684574605326) (lf 79791760605869320014184452)) (node (lf 96218610196643) (lf 1135020364721520718) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412634141899923931268) (lf 1008901980485746734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1130488178395004942) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 3391845) (lf 108861583835156) (lf 2214731789)) (node (lf 97318390243469) (lf 1135002771930857500) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 113255738097718) (lf 15906611405) (lf 15906611405)) (node (lf 8523735143) (lf 16845586458) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 5637373959) (lf 990888685782564896) (lf 3825475609)) (node (lf 1080961229026328720) (lf 1035953265466703900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 14362034262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 124809335210040) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 8926167094) (lf 107763951239216) (lf 88521357615255)) (node (lf 103916399583387) (lf 1116979577060278302) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523472927) (lf 1035945568885194836) (lf 8523472927) (lf 8523472927)) (node (lf 140204511772910) (lf 6789095450437302304780) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 7305703363693911605260) (lf 548875)) (node (lf 10625756950164884652056) (lf 688133) (lf 127555697705016) (lf 10625756950164884652056)) (node (lf 138551150198956) (lf 11543412780) (lf 138551150198956) (lf 138551150198956)) (node (lf 59930162274341) (lf 9150611998930776129622) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812062219) (lf 3309881) (lf 5903651739295679725588) (lf 1812062219)) (node (lf 11879653543) (lf 1117010364392734806) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 15301640244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 1022413882368851988) (lf 811083) (lf 811083))) (node (node (lf 10403094675) (lf 3482023) (lf 990888685111476246) (lf 10403094675)) (node (lf 61026184060967) (lf 13690830876) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101190345) (lf 125356808634426) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662171696) (lf 1022421580024102948) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 50031738707979) (lf 11543814188) (lf 8560181050895361425440) (lf 50031738707979)) (node (lf 33538661720085) (lf 10603642910) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 139653010145376) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528440295513) (lf 1022425980218163268) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597587) (lf 3211543) (lf 108861046964236) (lf 1597587)) (node (lf 11476967587) (lf 16107044869) (lf 118760409858116) (lf 11476967587)) (node (lf 105015911243935) (lf 95661135921198) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 9371981942711529554020) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 990882087907393556) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1144040758250029158) (lf 11745468587) (lf 11745468587)) (node (lf 1908937) (lf 1135024762163740724) (lf 1908937) (lf 1908937)) (node (lf 2056363) (lf 1022407285433204758) (lf 2056363) (lf 2056363))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 7010483408616565243930) (lf 83418980732527781374738436)) (node (lf 105015105904783) (lf 1117004865827602460) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 117661435084876) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1130512369261789222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 963865986829303854) (lf 108862657576996) (lf 18143888187405)) (node (lf 1515577) (lf 125354929586206) (lf 1515577) (lf 1515577)) (node (lf 6107586635) (lf 9371873843126332932172) (lf 6107586635) (lf 6107586635)) (node (lf 9187586568371679461560) (lf 127558584336488) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3178789) (lf 84671925010446) (lf 1171591)) (node (lf 774711505958748292) (lf 1035940073407561804) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 125356003328046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1022420478901846028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938911371) (lf 3277145) (lf 101165002326036) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 1080950779503951900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1495237412451287052) (lf 688182) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 1022407285701640218) (lf 16175177901) (lf 16175177901))) (node (node (lf 7895918115861830975622) (lf 95666571690012) (lf 990899680496353306) (lf 7895918115861830975622)) (node (lf 11216124826914795094032) (lf 1008923970718318620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587207) (lf 136353267253326) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 15235153968) (lf 2007157) (lf 2007157))) (node (node (lf 2214846479) (lf 8926216244) (lf 108862791794726) (lf 2214846479)) (node (lf 1531963) (lf 1144001175227105310) (lf 1531963) (lf 1531963)) (node (lf 8523620431) (lf 9150548944137946316878) (lf 8523620431) (lf 8523620431)) (node (lf 14020088513050675347516) (lf 7010429357724455305228) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3522863) (lf 103363622961166) (lf 1384583)) (node (lf 8486285992611741450374) (lf 125353251864660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9150548926545760272430) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1022413881966198798) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715087) (lf 3359079) (lf 127553281785876) (lf 10805715087)) (node (lf 130304007577741) (lf 125351036878876) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 139646433132598) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 1022418281220735008) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 8926216220) (lf 7969822190140798730272) (lf 10805780631)) (node (lf 3691421747) (lf 1080990361923141660) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 131955757547606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 15235219512) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282391) (lf 125353251864630) (lf 1044956071641022512) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 9298167906335885885470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305049) (lf 1144037459110920276) (lf 15101305049) (lf 15101305049)) (node (lf 1148555360443678910) (lf 7969687071156861091852) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 7969822179145682452492) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 737285) (lf 7969885255928744820796) (lf 123705863954585)) (node (lf 16912982188) (lf 125355869110316) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076771388835266596) (lf 1135030259721961562) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624254603) (lf 3473723) (lf 990876590349172756) (lf 13624254603)) (node (lf 12416524453) (lf 138547391594586) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 16912449588) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1022421578950361108) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 3473779) (lf 101165136543766) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 737308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173961) (lf 138550948364346) (lf 15101173961) (lf 15101173961)) (node (lf 132507057856689) (lf 1022435873675477028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102815008776331) (lf 94566926204972) (lf 1044956070567280672) (lf 102815008776331)) (node (lf 93091568025196665124454420) (lf 86867458834462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 138553766936676) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 15235317828) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 106501) (lf 3326231) (lf 5903624714399380570126) (lf 106501)) (node (lf 12013887651) (lf 16643981319) (lf 118760544075846) (lf 12013887651)) (node (lf 105015844126878) (lf 95663551856686) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 9372063008604333998182) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3457357) (lf 6936723450620822208532) (lf 918813498284261508)) (node (lf 11745452195) (lf 1144050653250650119) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 1035953265466703924) (lf 5167996995) (lf 5167996995)) (node (lf 8389533805) (lf 1130500273559961622) (lf 8389533805) (lf 8389533805))) (node (node (lf 10000416900) (lf 3506557) (lf 990882088310046746) (lf 10000416900)) (node (lf 7010555477762724118670) (lf 113255738097692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 126457528238156) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 11140882470) (lf 2007251) (lf 2007251))) (node (node (lf 10478020867438799962132) (lf 1116988374025961518) (lf 127554355527716) (lf 10478020867438799962132)) (node (lf 66524279119913) (lf 138549069316126) (lf 66524279119913) (lf 66524279119913)) (node (lf 15034196172) (lf 9371954907919625748556) (lf 15034196172) (lf 15034196172)) (node (lf 1024123) (lf 15571116136) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139271) (lf 3227943) (lf 7010483402019495477262) (lf 139271)) (node (lf 1026915284316102788) (lf 1144026464464650316) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412161093) (lf 138550143057966) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 120955675107340) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 990895282047123476) (lf 7600770206283894702214)) (node (lf 90673421238059478307602444) (lf 94561490010140) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980293) (lf 15301640246) (lf 13758980293) (lf 13758980293)) (node (lf 16980484301) (lf 1022420479841370138) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 8925921308) (lf 127553684439066) (lf 1253401)) (node (lf 132503030849709) (lf 1135024762163740700) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 737364) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 1022420481854636088) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080595991) (lf 131950321729588) (lf 101166881374256) (lf 2080595991)) (node (lf 94905178124558541550600218) (lf 8486466131094915432478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523571287) (lf 1026933971449757774) (lf 8523571287) (lf 8523571287)) (node (lf 1139548161054703836) (lf 81373255860236) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384581) (lf 3195187) (lf 990900779202691086) (lf 1384581)) (node (lf 1384489) (lf 136348368306260) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 442420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 120955809325070) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456909) (lf 3539303) (lf 990876590483390486) (lf 11879456909)) (node (lf 130304812884109) (lf 139646432870428) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 1144031961552699446) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 1022425977802244128) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393365) (lf 136348368306204) (lf 7010609512704666730528) (lf 12416393365)) (node (lf 3959840803) (lf 1144046255204073500) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 15033172058) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 1130512370738184252) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014032031887) (lf 139647037456438) (lf 990895284463042616) (lf 105014032031887)) (node (lf 33539064504365) (lf 9371972897029367824414) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709823844512) (lf 1144039658134208596) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260675) (lf 6789122472035066576908) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 7231970430594467725324) (lf 1597573)) (node (lf 123156108132504) (lf 15033475168) (lf 14765490236) (lf 123156108132504)) (node (lf 69823216705591) (lf 138550008840236) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 1144046255204073562) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3547567) (lf 6789122476433113088020) (lf 11476885643)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1080977167783411764) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 120956211978260) (lf 1941675) (lf 1941675))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 104463671476246) (lf 7748434236364146507923)) (node (lf 97318524510351) (lf 16107044892) (lf 97318524510351) (lf 97318524510351)) (node (lf 16175079625) (lf 1008908577555513402) (lf 16175079625) (lf 16175079625)) (node (lf 958563) (lf 16845668388) (lf 958563) (lf 958563))) (node (node (lf 102265185853578) (lf 95666571755566) (lf 7010510435711887654948) (lf 102265185853578)) (node (lf 34638441930775) (lf 837756397747126302) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 138553901154406) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775325369) (lf 15235334214) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1155205) (lf 3375389) (lf 6124994650483552600078) (lf 1155205)) (node (lf 55528894308389) (lf 17046683653) (lf 14765719640) (lf 55528894308389)) (node (lf 139650795946142) (lf 1144009971319881774) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 1022399588180606988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3391829) (lf 6936768486617095995412) (lf 1171471)) (node (lf 12550758539) (lf 10603446300) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1080990361923141684) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1130512368188047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 3408255) (lf 6936804518712649908250) (lf 84022336846697872777953286)) (node (lf 8781505959783715618958) (lf 6040485916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 139651667968076) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 828759095103651888) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454295) (lf 102258474123269) (lf 7010591501604692099110) (lf 18144022454295)) (node (lf 11511308765289750265880) (lf 7896134291938117009438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295948) (lf 1035941170838667342) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 5903597691702104670220) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3375405) (lf 6936723447322287325198) (lf 204817)) (node (lf 88858040197222780681601030) (lf 1008919575289135182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 927837186790375470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 16845471756) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187857) (lf 3318163) (lf 104463537258516) (lf 1187857)) (node (lf 103915460059301) (lf 11677319196) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 16912449590) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 124809334964250) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 1089564) (lf 91270202834976) (lf 5972893719)) (node (lf 132503030833297) (lf 131948912263196) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 16107044948) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 1130512370469748792) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696838159) (lf 1089590) (lf 104465416306736) (lf 34636696838159)) (node (lf 105016045559979) (lf 1008893184392773662) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523571231) (lf 9372062995410194464846) (lf 8523571231) (lf 8523571231)) (node (lf 9335178535360133824700) (lf 82472767504396) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646737) (lf 3506485) (lf 127552879132686) (lf 1646737)) (node (lf 7046766631) (lf 117656670388310) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 126450682740788) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579047833768) (lf 9530466318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1450129) (lf 3441003) (lf 6789122477532624715798) (lf 1450129)) (node (lf 8707709976289488486540) (lf 117653515976732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893165199) (lf 1035953265466703926) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1044959918857977888) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 10603446279) (lf 8560136014899087638560) (lf 14564139161)) (node (lf 12550824083) (lf 7895981169550786134046) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 16643981402) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 1130531062436134972) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771900802187406) (lf 918836583665713157) (lf 8560172056890246201400) (lf 855771900802187406)) (node (lf 68723570860077) (lf 9372080983420424912926) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 1117024657037197396) (lf 811043) (lf 811043)) (node (lf 3482023) (lf 8560009903114404757516) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 91268860657676) (lf 548871)) (node (lf 53328528793629) (lf 13691297868) (lf 118759604551736) (lf 53328528793629)) (node (lf 68723570745373) (lf 102266124582956) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 1144031961552732246) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3522871) (lf 7969669061156398088212) (lf 1138699)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 14362001460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1022407285298987028) (lf 892971) (lf 892971))) (node (node (lf 5570207763) (lf 3408241) (lf 87970996813846) (lf 5570207763)) (node (lf 26941189349391) (lf 102260219002908) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101190349) (lf 117660227125306) (lf 15101190349) (lf 15101190349)) (node (lf 1974385) (lf 1022413883442593828) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442059) (lf 783720902088310828) (lf 990899680899006496) (lf 50029725442059)) (node (lf 33538930286629) (lf 1026907583170379806) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 131956428636256) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 1044959920871243838) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 3227925) (lf 990896381021896716) (lf 1335435)) (node (lf 2617548835) (lf 15435874309) (lf 14765506622) (lf 2617548835)) (node (lf 69823216672815) (lf 927836087278747692) (lf 69823216672815) (lf 69823216672815)) (node (lf 8707908163813707907236) (lf 9371972933313251541088) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42334217805837) (lf 3211591) (lf 8560009907512451268628) (lf 42334217805837)) (node (lf 3959808043) (lf 1144039658738401380) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 136347495596084) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022401787874983958) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 3187075) (lf 6493974574551758274586) (lf 46732801155093)) (node (lf 131404458762415) (lf 963882476215304220) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069697327248) (lf 9372080998813587701818) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 927837189810274350) (lf 101166076067876) (lf 15944730714125)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 138555109113976) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933528) (lf 14496325720) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 188423) (lf 3211553) (lf 6789095451536813932558) (lf 188423)) (node (lf 88255274414894044227608580) (lf 963882479369502796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 117659421818926) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 792710506875322380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723237347941498886) (lf 3178841) (lf 7969822183543728963604) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 1008893184392282140) (lf 33538393350157) (lf 33538393350157)) (node (lf 927853687049044106) (lf 12482723894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 16845553686) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171548823) (lf 8926167047) (lf 990895282449776666) (lf 118208171548823)) (node (lf 62125695688721) (lf 136347495596060) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486509076) (lf 125358150811726) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 1022435874480783408) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121431) (lf 8926167092) (lf 7969849215037097885734) (lf 34636831121431)) (node (lf 136351858360472) (lf 9371873817837565493278) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510272591) (lf 8412679181188222074958) (lf 6510272591) (lf 6510272591)) (node (lf 14020088513050675347516) (lf 6493920523659648335884) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1106053) (lf 3522861) (lf 96766553096206) (lf 1106053)) (node (lf 127005338443943) (lf 1144027563976278094) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026930679425286276) (lf 1144009971320127534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915945) (lf 1022405085873045518) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473613) (lf 3424613) (lf 8560262109091584475156) (lf 3288473613)) (node (lf 130304007577765) (lf 426012) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 123151745450038) (lf 14832738445) (lf 14832738445)) (node (lf 7449927759) (lf 1022407286104293408) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972959257) (lf 117656670355484) (lf 96767761055776) (lf 5972959257)) (node (lf 1080961229026295952) (lf 1080989262411497500) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 120958628094008) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 117653515976709) (lf 8560181059691454447664) (lf 88521357615247)) (node (lf 105015911211163) (lf 1134993975838195742) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1117010363385823316) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 6936669403027247153164) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 990888684440387596) (lf 286739)) (node (lf 10625756950164884652048) (lf 1089620) (lf 990896384243122236) (lf 10625756950164884652048)) (node (lf 16912982202) (lf 117659287601196) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076773038304280644) (lf 9298194958719975735382) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3359035) (lf 6789095454835348815892) (lf 9597722763)) (node (lf 12416524455) (lf 1144031962157006934) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 15435874356) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 828743701940862996) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3359091) (lf 96767089967126) (lf 12013707411)) (node (lf 34637904994319) (lf 13825064988) (lf 34637904994319) (lf 34637904994319)) (node (lf 16175079631) (lf 126456320278586) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 1022424878559035428) (lf 16175194345) (lf 16175194345))) (node (node (lf 85231410240267290920763402) (lf 11543830572) (lf 108862389141536) (lf 85231410240267290920763402)) (node (lf 93091568025198314593337380) (lf 918821190502891550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 126459138850916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528440164409) (lf 1022435875822960708) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597603) (lf 3227927) (lf 14765096972) (lf 1597603)) (node (lf 12013838499) (lf 16107217008) (lf 1044956072983199812) (lf 12013838499)) (node (lf 140200551866543) (lf 11677368366) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 9372026978707803340900) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3342663) (lf 90169885884436) (lf 81000834017453136398098436)) (node (lf 11611234467) (lf 1135039056419192944) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1144031961552699444) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1022408384944848918) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 990879889286758426) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 1144026463994478620) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 13690945612) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477269) (lf 95666437832750) (lf 118758262374436) (lf 33537319477269)) (node (lf 31339772813353) (lf 126454441230366) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 1144026463994544204) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531562716496056) (lf 1802339) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1237127) (lf 3260709) (lf 6493974567954688507918) (lf 1237127)) (node (lf 8412490009117514285188) (lf 1080976069681348684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 126455514972206) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1022421578413490188) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113810124955787) (lf 3293529) (lf 7010609506107596963860) (lf 113810124955787)) (node (lf 90673421184014633310388236) (lf 1116979577059786780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1495254455082893324) (lf 14362001462) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16980484325) (lf 1022408385213284378) (lf 16980484325) (lf 16980484325))) (node (node (lf 963853893275631750) (lf 3489890309) (lf 108861986488346) (lf 963853893275631750)) (node (lf 11216124826914660876304) (lf 1026938369496236060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 138552290541646) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 11812167728) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128799) (lf 125353251864628) (lf 118758396592166) (lf 4228128799)) (node (lf 34638710399003) (lf 963857187716382750) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510207007) (lf 9298122896727891165262) (lf 6510207007) (lf 6510207007)) (node (lf 1711436585663037500) (lf 7231790286609372577804) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1646727) (lf 3244337) (lf 990896381156114446) (lf 1646727)) (node (lf 1035920284480454790) (lf 125351037140999) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1008901980485795886) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 1022418280012775438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456911) (lf 3408231) (lf 5903651740395191353366) (lf 11879456911)) (node (lf 103915460010125) (lf 126450682724380) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 117653784674358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1022420480244023328) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 6040027143) (lf 990893083829141536) (lf 12416393367)) (node (lf 3959857203) (lf 1117019159478976540) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 136353804124246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 12349038648) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014166282383) (lf 126452763508790) (lf 14765391920) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 9371954882630858309662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890961569) (lf 1035953265466703956) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 990876589812301836) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8560117989505461846028) (lf 1138821)) (node (lf 123705863954577) (lf 1089626) (lf 108864268189756) (lf 123705863954577)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1144037459110920282) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403045515) (lf 3506491) (lf 84672327663636) (lf 10403045515)) (node (lf 15637749925) (lf 139646903238746) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 17046683700) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1022424877485293588) (lf 1941731) (lf 1941731))) (node (node (lf 14161207443) (lf 3506547) (lf 7305757412386998288406) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 15033171996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16175079629) (lf 139650460008506) (lf 16175079629) (lf 16175079629)) (node (lf 16175177905) (lf 124809335046180) (lf 16175177905) (lf 16175177905))) (node (node (lf 837756402512576650) (lf 1116987274514333740) (lf 14765260832) (lf 837756402512576650)) (node (lf 34638441930803) (lf 1026907583170396190) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 139653278580836) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 16845930564) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 172037) (lf 3162395) (lf 6493920524759159963662) (lf 172037)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 14765572166) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 1008901980485500974) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 124807187226684) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 7010510426915794632724) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1080989262411497524) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 1022418280549646358) (lf 7584194637) (lf 7584194637))) (node (node (lf 10201768068) (lf 3539325) (lf 91269800181786) (lf 10201768068)) (node (lf 8781505959783715651750) (lf 1117005965339246620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 131955086458956) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 15235072038) (lf 2007219) (lf 2007219))) (node (node (lf 10478020867438799962124) (lf 1144009971790233646) (lf 6936768496512700645414) (lf 10478020867438799962124)) (node (lf 66524279119897) (lf 139648580960286) (lf 66524279119897) (lf 66524279119897)) (node (lf 16913268957) (lf 9371972922318135263308) (lf 16913268957) (lf 16913268957)) (node (lf 1040507) (lf 16846225512) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3260711) (lf 990879888481452046) (lf 204807)) (node (lf 1368103) (lf 963883579015348302) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 139649654702126) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 124809334849548) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842263877932630150) (lf 3473755) (lf 8560136008302017871892) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 11543085084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 15435874358) (lf 14832738507) (lf 14832738507)) (node (lf 16980484269) (lf 1022421579353014298) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 102258473926661) (lf 990882088712699936) (lf 1677910037)) (node (lf 132503030849705) (lf 1144031961552699420) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151127) (lf 15033172052) (lf 5839151127) (lf 5839151127)) (node (lf 8389566565) (lf 1022421581366280248) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870927) (lf 136348368306228) (lf 103365904662576) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 8855401012569777553438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107619359) (lf 1080977167783510094) (lf 6107619359) (lf 6107619359)) (node (lf 1139548161054703804) (lf 5903633720499123699724) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646725) (lf 3375413) (lf 108861181181966) (lf 1646725)) (node (lf 2751782949) (lf 136347495596039) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 5637586996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063144) (lf 124809334865934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187981) (lf 3228009) (lf 8559982887014198624278) (lf 1187981)) (node (lf 6936768500368374268044) (lf 442396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 126450683035702) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 1022435873407041568) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 139646903238684) (lf 7231970441589584003104) (lf 14563877013)) (node (lf 3959840787) (lf 1144050653250650140) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348821) (lf 15301640282) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 124809335242812) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014031999119) (lf 12482723845) (lf 103366441533496) (lf 105014031999119)) (node (lf 33539064504349) (lf 9150620975343705309214) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859683) (lf 1080990361923141716) (lf 1859683) (lf 1859683)) (node (lf 3326211) (lf 6936696424625011425292) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 7969840193544191967244) (lf 1138823)) (node (lf 123156108132496) (lf 15033171975) (lf 127555966140476) (lf 123156108132496)) (node (lf 34638576082975) (lf 139649520484396) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 1144050653250650202) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3195205) (lf 6936696429023057936404) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 1035953267681312868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646791) (lf 1135020364117164084) (lf 1646791) (lf 1646791)) (node (lf 1958115) (lf 124809334915092) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3408249) (lf 107762206408726) (lf 1220629)) (node (lf 105015240155303) (lf 16643981340) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079569) (lf 1116994970223018042) (lf 16175079569) (lf 16175079569)) (node (lf 958547) (lf 1022418281623388198) (lf 958547) (lf 958547))) (node (node (lf 102264984453258) (lf 11677319173) (lf 91270471270436) (lf 102264984453258)) (node (lf 31339772698647) (lf 9371783745845017919518) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 139653412798566) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 16845946950) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1220741) (lf 3440925) (lf 6789077437138304417806) (lf 1220741)) (node (lf 55528894341157) (lf 17046741118) (lf 127557845188696) (lf 55528894341157)) (node (lf 1597507) (lf 102266258800686) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1022401787203895308) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 43433863553039) (lf 3424597) (lf 7010555462912068419604) (lf 43433863553039)) (node (lf 1417261) (lf 927828389891653660) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1117019159478976564) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1022435872735952918) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 7969822186842263846938) (lf 84023517438318590189256710)) (node (lf 8781505959233624260750) (lf 123151745450012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 13825114190) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1022418282294476848) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454287) (lf 425989) (lf 7231952430489609371686) (lf 18144022454287)) (node (lf 11511308765289616048152) (lf 8265069173412979130398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305367) (lf 1117005965339295822) (lf 6510305367) (lf 6510305367)) (node (lf 2089211) (lf 6493893502061884063756) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3391789) (lf 990883187016384526) (lf 335889)) (node (lf 88859811084653856798556166) (lf 1035941172919189582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 8265069182209072152622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 1022399588314824718) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140973581) (lf 3490145) (lf 7969876226739257507860) (lf 1140973581)) (node (lf 95119232770189) (lf 963865983540641820) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738501) (lf 17046683702) (lf 14832738501) (lf 14832738501)) (node (lf 8523751535) (lf 138003474497562) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797333) (lf 229383) (lf 6936768493214165762080) (lf 2214797333)) (node (lf 797232803100295312) (lf 136347495645212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 16643981396) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 972878681226281016) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563215) (lf 1105974) (lf 7305793455477668479024) (lf 2080563215)) (node (lf 105016045559963) (lf 1026907583170691102) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538511) (lf 117653784674388) (lf 8523538511) (lf 8523538511)) (node (lf 2089087) (lf 5903651734897633214476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384601) (lf 3359031) (lf 5682272796012252938260) (lf 1384601)) (node (lf 3288670245) (lf 117656804606038) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 12482723892) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052578913616040) (lf 16845488142) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1204243) (lf 3457387) (lf 6936696430122569564182) (lf 1204243)) (node (lf 8707709974640019669132) (lf 136347495350300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714383) (lf 1144046255204073526) (lf 16040714383) (lf 16040714383)) (node (lf 17114718415) (lf 10738229280) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 10604306462) (lf 103364830920736) (lf 1269787)) (node (lf 102266595197074) (lf 95668115193886) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769431) (lf 16912449626) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 15235252284) (lf 17114800375) (lf 17114800375))) (node (node (lf 855771900802154638) (lf 102263507550266) (lf 107764488110136) (lf 855771900802154638)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876195) (lf 1144050653250650196) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 87970325725196) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3227913) (lf 6936768482219049484300) (lf 155659)) (node (lf 10625473221738958618640) (lf 13825064965) (lf 1044956072177893432) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 112161729380396) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 9371954913417183887446) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1006739467) (lf 3227961) (lf 990874391325884436) (lf 1006739467)) (node (lf 7046897705) (lf 1080981567239487574) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 737332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 1022408384810631188) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3441009) (lf 91269531746326) (lf 1812127763)) (node (lf 34637904994343) (lf 963872580610506780) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174932173) (lf 12482986042) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662171752) (lf 1022418281489170468) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 50031738724379) (lf 94566925893676) (lf 8560172043696106668064) (lf 50031738724379)) (node (lf 33538930286613) (lf 1080950779504132126) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769417) (lf 136354475212896) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 12751495230) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3277077) (lf 104463000387596) (lf 1597579)) (node (lf 3422855203) (lf 15436128358) (lf 127556100358206) (lf 3422855203)) (node (lf 69823216672799) (lf 963864884029325356) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003056068993060733092) (lf 8855473106447699329120) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 87970862596116) (lf 80999653353768227677749252)) (node (lf 3959775267) (lf 1135033558861054054) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 139646433132596) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1130488178931875862) (lf 1859755) (lf 1859755))) (node (node (lf 46732801187861) (lf 3219847) (lf 6789122479731647971354) (lf 46732801187861)) (node (lf 131403519221903) (lf 112156226453532) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069697294480) (lf 113263388508236) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811059) (lf 1022424878693253158) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 95666437783598) (lf 103365099356196) (lf 33537051025429)) (node (lf 93696104703966975552176150) (lf 10603937822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9150593986187843141784) (lf 139654620758136) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 15235481688) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 319495) (lf 3244321) (lf 7010456380421731205134) (lf 319495)) (node (lf 95119098552483) (lf 112159112249420) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 11677679662) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1022413881831981068) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590043142) (lf 3211609) (lf 990893083023835156) (lf 81605370723245044590043142)) (node (lf 33538124849165) (lf 1026907583170199580) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 13690830902) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 1022405086678351898) (lf 16980517101) (lf 16980517101))) (node (node (lf 118208171532435) (lf 136348368306183) (lf 103364428267546) (lf 118208171532435)) (node (lf 62125695672361) (lf 139646433132572) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 126457662455886) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 124809335144496) (lf 1728691) (lf 1728691))) (node (node (lf 2214846487) (lf 5637570567) (lf 990896382766727206) (lf 2214846487)) (node (lf 136351858360472) (lf 963857187447930910) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523620439) (lf 8486466157483194499150) (lf 8523620439) (lf 8523620439)) (node (lf 1711436586065756220) (lf 6789068428839538032652) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1187975) (lf 3408175) (lf 7010591488410552565774) (lf 1187975)) (node (lf 127005338427555) (lf 117656670355540) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 8486466139891008454702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 1130491476929937422) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288604689) (lf 3457381) (lf 1044956069761974292) (lf 3288604689)) (node (lf 103915728511117) (lf 5637570588) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 125351037141046) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 1022408385615937568) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 117656804573212) (lf 6936804522011184791584) (lf 5973155865)) (node (lf 1080961228892078224) (lf 1117018059967332380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068102) (lf 125358687682646) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023543) (lf 1044959920468590648) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282395) (lf 117656670355510) (lf 108863462883376) (lf 105014166282395)) (node (lf 9224227824150620029098) (lf 1144001175227154462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 1144031961552699476) (lf 6510288929) (lf 6510288929)) (node (lf 140204511772862) (lf 7010456379322219577356) (lf 140204511772862) (lf 140204511772862))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 96766418878476) (lf 548883)) (node (lf 10625756950164884619280) (lf 688135) (lf 104466221613116) (lf 10625756950164884619280)) (node (lf 138551150198956) (lf 11543461932) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 9372026971011221946454) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3391803) (lf 6936669407425293664276) (lf 10403029131)) (node (lf 15637749927) (lf 123154228576346) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 16107044916) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022418280415428628) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3391859) (lf 7305739397988488773654) (lf 14161191059)) (node (lf 61026184060943) (lf 688156) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101190289) (lf 131953878499386) (lf 15101190289) (lf 15101190289)) (node (lf 16175194289) (lf 1130511269615927332) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590831888008332066826) (lf 927836090164428844) (lf 990910676015448096) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337364) (lf 927828389891850270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297449857048) (lf 131956697071716) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66527500640313) (lf 124809335308356) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7158066364012550996100) (lf 3277079) (lf 127552744914956) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 16643981317) (lf 14765555780) (lf 11476983971)) (node (lf 140200551866527) (lf 1008901980485484590) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 9372063007504822370404) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3375437) (lf 6494001592850987663380) (lf 112711552835723)) (node (lf 12550774955) (lf 1144046255673950320) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 131948912263220) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 1130494776001740822) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83572884127876) (lf 3441021) (lf 8560009910810986151962) (lf 83572884127876)) (node (lf 131404458746023) (lf 113255335444508) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107603027) (lf 123158993305676) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 124809335062566) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 1035923580733145134) (lf 1044956070835716132) (lf 33537319477261)) (node (lf 31339772813337) (lf 131951999451166) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 963882476483821644) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121530463204868280) (lf 1859804) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1368199) (lf 3309861) (lf 6789122473134578204686) (lf 1368199)) (node (lf 1026913085091496068) (lf 1117004866700378188) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734412128323) (lf 131953073193006) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642343) (lf 1130511268005314572) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113811198828687) (lf 3342681) (lf 7231970434992514236436) (lf 113811198828687)) (node (lf 90673421238059478307651596) (lf 1134993975837704220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 737334) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1022413882771505178) (lf 15906676941) (lf 15906676941))) (node (node (lf 963857191877664902) (lf 8925904924) (lf 990910675612794906) (lf 963857191877664902)) (node (lf 97318524526761) (lf 1035945568885194780) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973401671) (lf 139651802185806) (lf 5973401671) (lf 5973401671)) (node (lf 8121131109) (lf 16845766704) (lf 8121131109) (lf 8121131109))) (node (node (lf 17044242358287) (lf 125351036878855) (lf 14765309990) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 8265105202209998159902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523620383) (lf 9371909873022863589454) (lf 8523620383) (lf 8523620383)) (node (lf 139104664395965) (lf 990873291277369356) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1187973) (lf 3260721) (lf 104463134605326) (lf 1187973)) (node (lf 1035923583082487942) (lf 126452763508820) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1144009971320176686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803273) (lf 1130507969604599822) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187983) (lf 3424615) (lf 6493947550754970746902) (lf 1187983)) (node (lf 130304812884133) (lf 131948911951900) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1117010363385823286) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1022421579755667488) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877015) (lf 126452897726492) (lf 8560118000500578123808) (lf 14563877015)) (node (lf 3959873587) (lf 1144040757645852700) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 138552827412566) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147447) (lf 16845832248) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421577519247) (lf 131950321729590) (lf 127555160834096) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 8486529181489698734110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 1080989262411497556) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 84671790792716) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 101164465455116) (lf 1204357)) (node (lf 88521290481808) (lf 1106010) (lf 118759872987196) (lf 88521290481808)) (node (lf 34638576148527) (lf 131952938975276) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132901) (lf 1035953265466703962) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476787339) (lf 3522875) (lf 6051252713483388846100) (lf 11476787339)) (node (lf 12416589993) (lf 139647037456474) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1144026463994478644) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1130511268542185492) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 3539315) (lf 7969840199041750106134) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 15301640220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101173905) (lf 7896134307331279798330) (lf 15101173905) (lf 15101173905)) (node (lf 16175145137) (lf 1044959919126413348) (lf 16175145137) (lf 16175145137))) (node (node (lf 86871821664394) (lf 1144008872278605868) (lf 127554087092256) (lf 86871821664394)) (node (lf 31339772796967) (lf 1144001175226859550) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 131956831289446) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 1022435875957178438) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3244315) (lf 81373390077966) (lf 303109)) (node (lf 1351717) (lf 16912523388) (lf 127556637229126) (lf 1351717)) (node (lf 139650796044446) (lf 1035923578652377134) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777063) (lf 1022395190134030348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3539277) (lf 91269397528596) (lf 918828891447050372)) (node (lf 11745452171) (lf 86864908501020) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 1117018059967332404) (lf 5167996939) (lf 5167996939)) (node (lf 7584194605) (lf 1130507970141470742) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 3359103) (lf 990888685379911706) (lf 1237015)) (node (lf 8781442908838841073806) (lf 1144027563506122780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117661905731730) (lf 136353133035596) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056439) (lf 11141079078) (lf 2056439) (lf 2056439))) (node (node (lf 10478020865789331144716) (lf 1144009971924451374) (lf 990888686185218086) (lf 10478020865789331144716)) (node (lf 11511025036863824265240) (lf 9371864810638310735902) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553499295948) (lf 963883575726997582) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 5460875833932270125068) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335879) (lf 3309863) (lf 87970459942926) (lf 335879)) (node (lf 56628003282983) (lf 113258623877198) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042086981) (lf 927837186387722286) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1044959917515800588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574581174406) (lf 3490139) (lf 103364025614356) (lf 7600842271574581174406)) (node (lf 103915728511147) (lf 94563637493788) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980237) (lf 16107044918) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 1130507970409906202) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 102263507337244) (lf 90170691190816) (lf 2214797335)) (node (lf 132503030849681) (lf 123151745499164) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839052823) (lf 15301640276) (lf 5839052823) (lf 5839052823)) (node (lf 8389566549) (lf 882806688678707256) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080595983) (lf 136347495333895) (lf 7969849220534656024624) (lf 2080595983)) (node (lf 94905178124557991190806554) (lf 9150548917749667250206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523571279) (lf 1144027563506221134) (lf 8523571279) (lf 8523571279)) (node (lf 1139548161054572732) (lf 6936651388628737638412) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253521) (lf 3424565) (lf 118756785979406) (lf 1253521)) (node (lf 3288670247) (lf 139646903238740) (lf 3288670247) (lf 3288670247)) (node (lf 127007486189767) (lf 117653515976756) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 9530269710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879587985) (lf 3359083) (lf 84672461881366) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 113254932594716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197967) (lf 136347495645238) (lf 13893197967) (lf 13893197967)) (node (lf 17114718439) (lf 124809335013408) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 10603446277) (lf 7969840204539308245024) (lf 12416458905)) (node (lf 92484965266054652776169490) (lf 1144052852273938460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882133) (lf 15435874394) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 138003474776124) (lf 7986798679) (lf 7986798679))) (node (node (lf 720663361889681550) (lf 12483338298) (lf 104465953177656) (lf 720663361889681550)) (node (lf 68723570860085) (lf 9371981904228622581790) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 1117019159478976596) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 7010483400919983849484) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 990895281510252556) (lf 1204359)) (node (lf 1008894837821472912) (lf 15033491552) (lf 108864402407486) (lf 1008894837821472912)) (node (lf 69823216705583) (lf 9150503889449974857772) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705543946405) (lf 1144052852273938522) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7010483405318030360596) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1117018059967332359) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1144027563506122804) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1044959918052671508) (lf 2056431) (lf 2056431))) (node (node (lf 29139004465171) (lf 3424633) (lf 108861718052886) (lf 29139004465171)) (node (lf 97318524477583) (lf 16912449564) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069697327304) (lf 963872580879171642) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 958515) (lf 1022420480646676518) (lf 958515) (lf 958515))) (node (node (lf 18143888236565) (lf 11678031918) (lf 990888686051000356) (lf 18143888236565)) (node (lf 34638307680279) (lf 112160789856286) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454570696) (lf 136355548954736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238713) (lf 120960775381080) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1351813) (lf 3490077) (lf 6936651389728249266190) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 15571058792) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 112161863598126) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1022405085738827788) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 43433863667727) (lf 3473749) (lf 990888684977258516) (lf 43433863667727)) (node (lf 26941055131661) (lf 86867055984668) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 1117024657037197364) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 124809334931478) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 990893083426488346) (lf 84023517546404981246148614)) (node (lf 1450033) (lf 125351037141020) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 117661569302606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 1022424879364341808) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121435) (lf 1089588) (lf 8560118003799113007142) (lf 34636831121435)) (node (lf 12416516248) (lf 8486430102297896402974) (lf 12416516248) (lf 12416516248)) (node (lf 6510305359) (lf 1144027563506171982) (lf 6510305359) (lf 6510305359)) (node (lf 2056379) (lf 78074720927756) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598033) (lf 3440941) (lf 91268994875406) (lf 598033)) (node (lf 88859811120682653817520134) (lf 1117005966212005966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 9371873826633658515502) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1130485979371716622) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731791) (lf 3514795) (lf 8560172037099036901396) (lf 2214731791)) (node (lf 103915460059277) (lf 1035923578652311580) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480325) (lf 113255335444534) (lf 15906480325) (lf 15906480325)) (node (lf 7584211023) (lf 1044959918455324698) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410069) (lf 1105948) (lf 7231916398394055458848) (lf 3825410069)) (node (lf 1080961229026328744) (lf 139646433181724) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 16912449620) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1022435875017654328) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228112407) (lf 112159112134710) (lf 990899681972748336) (lf 4228112407)) (node (lf 103916399648939) (lf 1035914782559649822) (lf 103916399648939) (lf 103916399648939)) (node (lf 5839118367) (lf 1008923970718318676) (lf 5839118367) (lf 5839118367)) (node (lf 14093884496544902529086) (lf 6051225687487578062860) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646745) (lf 3408183) (lf 5903633724897170210836) (lf 1646745)) (node (lf 3825541157) (lf 1008923973335646294) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 13690830900) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 1022399588717477908) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 3506539) (lf 7969714098252183502870) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 139646432886812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 112162668904506) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 15235022880) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437673631771) (lf 927828393717252126) (lf 990896382364074016) (lf 32437673631771)) (node (lf 33538930286643) (lf 8486285987109820284958) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287332425) (lf 17046683738) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 16845865020) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771350710796430) (lf 1080966174076698682) (lf 7969885253729721565240) (lf 855771350710796430)) (node (lf 33538661785629) (lf 7895990184446622285868) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892579) (lf 1144052852273938516) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 6493992581253686394892) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef49a5934d9c0a17146eb534b8b8e172c6e053499b1635cc2e98d64a683146499e52898f7a4a22955c16f0291203e955880ea4ff121c2814f7b8b3a3dce28e80829e4b24844404f218eba244649089110e55232648c88c89a17210c40ac92510292aa61048a299192285e48c884693bb4c8444949a1924e203a4c6c17911fb03dc04145ab94724d1c39f87370d3e1cbc38c87a726820a5c07d85ab131a020c94b80510c8223f455445ab8b56263601f80411f6a3c6c3048f948b571d5435c80fb0e5e1cdc3d393410bee16aa47ecfb51e7218b47ce45ab8d3e1cfc39b92970c820a5c04187bd0f621efc51f89f9142e28a4371877113420d4c4c682a307f627741b792c311262244485892111fa244434885ab0e5526863de8a3f0f7e27e44d0841f086a277412c8f2494734d1c39f87370d3e1efc397933724fe342c33387190c421e9c14b80fb0082020c94b80510c8228e44fc8a291e420fdc4e04f219ef63c843168f72a68f1cdc397866f268b12a43d2534381f2020a685d3371efe4d0c3df8d0aa687364c1fe8b16a4ff4cdc3df93411efe199c6c9866724fd4d0639b872f0f4a05ec3d3527fa4fe0fdc685533f901e249c415533d8b623ec299dc5b51f6137162e985d71b894ce645c8540a66f1efc206480980c620244655335852e4cce0bd83be954b012c19e4aa395462a94041533181de020a997c17b0105066e3a08737265d06660cd802303314cbe2c9856aa65b0d4c37a8338a5e71ef437f92f2912f225c44d88d8a6571ef43c186f70fc94b6607b821e91ef1a4438392d911ed4ca60bd8297264f03ec04152718f72061c93853259136225a991c8832643242c47852c58d224b1444952c38f72106c961531f8f720dbc20c83ce8fbf120431f47238f6a1f7c39183cea63b1494494531b8f7e1f5439a83e6a59317e4964531981da034a98bc46d0c5d4c560528457099d20d64928834a6272124988c80900c54c3e42388879232221a445c8db11154c363df842d0fd12006400885aa61723f434853098de21f8a495c7850fc51fde3fb892aa60f0ad41af53058f7e0ad421686ff0fd61cf41f753038f7e0ad421686ff07ce1cf43f548d19272234246ec6f10fd11ff63fe88dc8b4704440a8459f8b3e01fc2d143638f7e10bc3f5435f86c601e41af456f8d96104a131c263067915a62b7873b0ad14c0637587b50eea10943ef52ff8de61aba97ec4c3098200ba97dc7b50f861fec97cc7b50ee21b8c3ef52f78bfe1be424087870c894bd625d92d68f9b1afc3ab87cca5e710b43f252f1851e0a2431152ef8bfe180c13552ed900223dc34848f98d220c4c47c892d10cd4bae3e58691125224e447b4863916a237c43148d78ffa235a25fc4bf097a00ba974c02b032d4b9e20386d505ed0c7618e8364a5cb23bc49e52e38c02180c01748b3921622ca970c5af0da61f6296fc6b70962029426652dd8e124b6e495892d12094b6649c8902a5af1b5c94e52d58dba4b4e3da87dea5a31b3c35752cf8bfa1d943668622a577460486d81ab204d24de06782b508560ce2447c2b5067121ae2fe86d125391fee95d893689e317e444788930fee1fec43388ed11fa0c5c31984f10d211ffe3ff886a91df248447752cd854a0c4a965c2a106820c4a1e1c3c30d214b262368632a58f03cc1b252c5921623f2961c36f079d4b06152836f07ad4afe26688d1127222ba95ec8d1257724e449452b9921621a295bc2690df609b295ac04f04d21bec93d48898776018c444880992022022959c44109090c860278637064209aa958c03f051208a412752af81ee0882058c03b05ce02c2956c8232557249c42252a981c6081a087c10f021a1d2209ac03d02694a9e24e84f90a454a9639e87470acd4a8e01e817301054a4631c84a125214a862ff863b0d5d4a7e114824ca3170a2c14482f6a30f1b3c3648676a307460c8c5848f230d460e249849723054a763df82af0d5d4a6e37c929989761aba946c2ab25194a460279290a52f013c1468082825f042c097529588661bfc21b5293821605cc097529184da00b4243528f82ee085a946c6fb066d4a2e02884a101054a263df8436a50f0bb49415285a50602cc36b82f6a50700ec05852818d2218c447c892d11d949e60279278a4f70a2493d527f8cce322a93ec177043d49ee027822904d949e61368019010549de027828b04dd000600580030002018c23788031147249445152758a26020a939c80112521f2a938c3d50e5216b2937c2af05fa0bdc1f6808f01e602ca3fcc23d07fe1fe2936c7bb0d9a1d943ea526b8956020a934d2690f9624a4400888d121a0f3c346872aa4d31a04342872b079e499e48889211121499608481328ff3115c3ad80a50bee184c47287f910be22c4168868f099d498e03b85a091ff22d434887fd11fd498638085028a4b24e4446451f8a3e01ec292525f8962133292ec47b005d0b4636182d0a49717dc3ae86bd2495496e0fc832303ed49662fe8620a4af20b448c8818a4ab12943d252538eb21b0420087c4a4a324ec927c92d111d0b4605282d0a49b0db41e7524b847a184a924c3c122e10f0e49688f887830f0c03e83c0a48f1d3435f87c4a48b0dbc1ea524386f209b2920c44109361d8c232421d927224da10dc21b00ee0872245c447091519d603b807d06cd19ce33980810ce9) (ReplayFast.packedGroup 6 0x1f523e9c7bb0fa549e602592789c3f1ecc70f4021807e00822d5c6c50b5529263658a48a483013c977500180824902162c2c5058240023f6c7ed00254d6e068809726b302643575153a0f606f48a953579b42314c1a08c1aa6ab3f5483f81a521d94d3e35382bb05721d249a3c5330a6a00ba04fc6a7013d396e0b080391cb5027e352809f25c54d063718630a4f303bc27b9278a67b13d4999c447090949fe39887390f4949e604c80d2a4e7012c0278336a4cf1d8c926c5fd0c461e9c1498f7a9c271d8c33387a497d70f9435742cb8d7a08f41654be597d6173c2e08be497d7384c2ed8bea9c3f1edc3da8e1e8fbf1e0437985ff0cc21f7a224c449237701442b451a98c061a9c12782f8a33b41bc18491c88c431d8c92a8620a33744e40d0900ea333432c0cf9142a2ff1e042b587330f511ebe0a285990f5d436601384c324fd11263c08569089215aa3d7c7810ad215ac24e8449889212123d6c7ad0e5a1eba812d02521b206ac8bf50b58986033404f4ff582f208827f2c19f03563fb27d4c16f02da1ea27cac5990ad93e2639e87351ef71e9499987a69eb716642b4402180d600841274f43a25a44040e790549d8b007400f81969cbf2ecc6c48205163d2a4e3d98e5e94c749e419a488d8bf21b9c3bc82590c612006400888c94131ccc2ad87a892f317dc47088750c1e0e3432383ab0f4d23c63aa86b90f8b1ecc3e248818bfe3d0a3f2c2af05f1019603289be8f971df43f2406580ca292451b80410b5600fc511898b080208f454980650f9628f4434c77d25e51f2e03282b514920d2c43487cb10d201c4039834b00ca01042d58a231492262c11e83bf13b60ad4037803f00ea46a48d28399233a298c93c87350cc21e9a434c06508563b144bc4861921621823e5c73d14c50c568d390d7071247d2032c9bf062a17fc513899f00ca01cc9778071007a00fc4ed83bf04b23c7474383891e0518ce0d28ec6862b26fc51b80410b56019400c807304d23d0c7ad8f891102288c31989db133e289c12c84250eea0194039801904d20c52319c03b007e0fc4200898b055e0bf218ac6b90bee289c4cf8759007e3dec37587b300e201bc01d803f055e0be419f82210f9624c4485886911e20c5431984f30a1a28227c4c7dd00e201cc1df8065003209a401e803f086a267c4fb89db144e107c12c8f88910301c403983bf00ca0064134803d007e288c4cf89db144e109412c88811f1346ec85a8389233522064ed899f144e09641b586b90fba0194039801904d21d6401f843b11023dee4c5823d2339220621287750dd61ecc01d803f055e0be417e833f07e20f743e58931125e242c490886911020c541d480bb026e07da3e3c7b30f8d3dbe152924c9eb70d2c51e877d26113d0e330877f0f613ce616b86ae9e573bbc12a833f06253c6e8538f0f9ffa06948984eef8cc21bbc38c4ec58bb6285275dce971fea06948944e97833e06ac7f24e5fa4e6223272dc53d1cbd393e7498e4d03563bba55ac37d0e912a663dc82a5082e0f3a473c38d10f3239c48588789527102c8d34a6388260f9a524c03b007e0d4c15582f894834ae44494a39a4ce1caa4fec31b06460fba4c9c041246126461a984128fcb1bc43f2498f807600fc38c86a305f1261e01f8041233246fc30491bc8f631bbc32046ab8f02164c3d245ab8bfa1d8c333862086970d2c01d803f0b5628e43de86ab0e2e0be43d88507130e29044cb49879482263c2eb89928f6319843de89fd0f622a4c55a89870a1a175c53149878b822a623d8c6bb0c8e17dc3de87b10f7e1d544c38990948300ec01f8a40948f242c4734a419e9e3c6c1618e5a93fb294c52385c1149214342eb8a40932327f44c88a4314ee29bc53483fb05461b8c25a92ea930f1d5435c803d007600fc02085f70f62115c3068e4f1d2e3c3c4728921125e1f2c163838b130d10e63de87bf064610e2759cb99084e3312757c6e30c5d201e48c880700c539c64728921125d39a60b680829453083c514858c934b2314414c925105123f60bb88fc921f24b4487872a869728e42d59347134a0d2a4cdc99b180a0fdc600499b87f6100463e434b8e6e1cbc4cd87a90e2e198433886050e0a3d3c7d48e6901064a8c0a9817702da3a8c7808ec5006a039c0228e7106023abc13692b1005a3c6c232827d1f2a12540318807123221b41a54eaf808a3d3c07387bd0d561a7c3df8337066a10dc0dc81f31dc6067c2a885e726a6082450bca17105939c63de87bf04de10d479c8f8907420c1c6184e699f523d3c3a087370d561a7c026804b009e01447628e7d1e720cdc7ce856d0612154c4d54e5f8b1e04ac53ec8c71047249c411458f892a163a52ac8470421266e4cd89a58a3a4d0240ec87111b620724cdc7a30e2e19c4355869f1ede167428685931ef64a2c026804b009e0cdc734899b1d66397c75d830909e626924cdc04b13362954738499b9cd2266c52ac55714a9266e027869f0d56012c19b8f4313363d6a52ac7bd14aa2a342eb8a7c9cd3013c025804d1cd23abc795855709e629527b7d33d0a0e4d3c34f804b0d56013c19b804d1ede3d3c7628e7d1e72266e1ce830913354d4e07f813ca69f020c2cc87bd269e370e6e185bd0b7e17046e74dc39b8637642e88e069b87174c2eb8dc2a69f1ef49a78e1526a337442ee8e00a69f)) (q (ReplayFast.packedGroup 6 0xdbc1e853ff82de053a9fec28d04dd4fee03c807d04314fe63238622a7ef1a8c1f353f582f216a403d821ea7e705dc1e353f180ee14a29f7c17f07a14fb61ee819885df0bbc35753eb82d605229f4c6d10c514f9e34187c2a7cb0db41ea53e38e021aba9f0c52d0a7d4f7e1ee8436a7bb0abc1f353db92761fdc3e153d98d721d543e153d7812e03629eac09125054f4e0bb8082a77f1dfc9df53d18cbe1e92222c44508c14f3e3c186f70fc54f3610d9180a79700941be53bf8cbe18fc32186930df64bc49df82688ff71fec3e253c98df618fa9e3c22d04954f1609384030a864f0e3e293c1918224ca9dfc2290c454ef62208482a777115c29f84c9277322cc45f53b78b5e4df29dac28f04d14ece0b983bea763100c3e253af8d9a1d943e953ad924e1e44335c8df123518863358620a7570ad419e53a991ae21ca9bfc6cd26fd4e9e04a80d0a74b1d849af84ad0f514e8e3fb891ca5d712c497553a182224e7e0b68148a73b4b049cdc02b09094e6614d8676a72f1d3c3258792a72b0a6c33d5393852e0efa9c8c87110094e3e0b98130a71b0ad41f34979847a25e29c5c09501b149c635d9270a7134af43e253878d821f129c2c457245d4e0e09f938190521fd29bfc76524b14a163c0807d0b321eb494287a8a6fb1b4c3e9537b812a4c629bcc09501a54dde37f93758efa1f8a9b9c6ff12554dc637f87e8a6df183429f88c111d14db62d987d2a6d71afc3e1536981de035a9b3c6d30fa94d9637e892aa6c703e410c52eb8f660a941fe92eaa6c3415c0e29040a6bf1d843d3535b853219da9a9c485268300ac0a4531782220522985c7510b021e42965c80510e20d32960c5690ace14d40a452858ec619da938c4570c1949be14c867aa4d31df4922c6fd0fc546a607680d6a1b3110424343c3878623b2444c16311113e562bb879092f31d744bc44f18dda13c27b7c7bf24dd3abe3d992689d2f012c9ad4a098bfa46a23d7c0690f5d27f600e90d8927312d4938492d80764a12310c5fd0c41249e3bb9316924b17e49a049218e76282248fc7bf13f924660d68e96922f1ee47b74915808a4d4a489c5f91d5d23f614b88fc921b1e047ca490b82da0efa484c6e12595098e15982629203105c96048f585260efa1e9c7b907a518362fb860c825300d4094462f8bf218ba120c0370481090e01b8242847f00dc11f445b8072116a22cc03908b1117601c845c815700cc05540a78066029a054c033015102b601980ac827f011409f413d808a04f20a0c045028104ee022813a825b00d409640c180860302062c0430189030e02180c28193010c06440c78086031a12ec04704b9097e023825e84b7011c12d4245806e0912130c04704c104ae01a812a91d71ee49224471809211c2239c04908e511be024846e88eb012423a46318bf218c242ec92d10b922ee49688ba91c724b4471480b9272202a46fc93911d521f649c887c8fe724043f948a19202228242ac90110a92136480884c90272404409486f920221ba40dc901103522a648088a88fe324643f848a7923223d244fc919113d214e48c8852905b246441648259232209244dc919114d221644d888490cb226c432484191362102460c8df118122d646f88b4907f237c41f48fb92164c2a472c90b1211236e490891e90ef248443b48bd924222f2467c92111c9226644c88ce915b2264456487191b621c242bc8db10ad213e46d884e86ef249c1bb47ef924e1fba44ec92711391fb649287ec8e57245c3954873922a1caa406c9130e55202e486872a8d2323ec348437790e60dda031c80d00c5201640580629007201403147f59006018a009c7f500251fce3f980128fe31fc400947ef8fde004a9aec4570d761d6c26780a105fa08dc30943cf8f720f3a1ebc7b907ad0f463dc83d087ab1ee41ea47c38f661f0a3e4c7b30f91491e3d992468b5b1edc2d6460f8bee183a308c5f70c21184e2fb86128ff31b0c3fc533380a24cca99ec05126794aae02692aa8f971ef43e5531980964c623d8c5ff0f610d2e3dd834aa65b0aac99648dd8f7a2372984c7bd26114c3637f930c92571ef4495432185160c8295ac28925694ade02792b6816303cc05852f18bfa4bc2959c05125654b9e15792e6926f1c0449b45a3809a168a970c7bb25c14a7e144929ea52700f49495291851e4a42097c03d025d4bbe047928684d3013c134426b809e09aa136c04f04d909c60278270890f0144243448580a21212241c0510905122602884888917014424547e78f7a1f9a3f4c7bd0fd11f8e3de87e28fd71ef43f5426f809e09ba126c03f0499490e027924287df1efc1f747d78f761f5a05bc03b016d02ce01d80b2846b180c11a444b8c02112a099c03d0265035602580d481b3012c06c46458bfe1912932c03d24c9052e026814a829b01340a64151809a05420a7c04d029d035e02580d681a3012c06840d38096034a05ac03b016902e601d80b8826300f40984149809a0522311c5fd0c45189e2fe86268c8717fc32146418bfe190231fc5ff0c7d092e01f824a84a700fc129424f807e093a128c03f04a1118e020846288c3010423044678082119a232c04108c911a6020846887cf1efc1f343e98f7e0fa21f5c7bf07d50fb63df83eca4a71ecc92946258bfa1892314c5fd0c511f6e3dd87da8fb31eec3ec47d58f76) (q (ReplayFast.packedGroup 6 0x1e948348a338f1e28ca530c04920ea151c83b85e7008e417c24086392b1e4f3c83d8a610f1e21648344a6180a6015402c8ab30b1a298446485e30cb1015e83b804720be012483a8a810c5618e431e958f00ae41ea32cc847041d015e73c8e7d2a42179c023905f009241d4029805500b2015c42c90690f1e29d40a6815100fe05a40dc9037041e14f44239071114e110432c860508c92a0683b804720be012483a90d920e2565493d929120b2189c83d860914da2a042bb8a9eab2b4a44aca816d0f5956560a6929100521eb4ac9c28d04d9564608481690299563e31c863d0f495636114824aa36b0c448da464385160a64321558b849e4ac414a8640ab130de415c83e6a76b19149da863eab0f18a414a9258ab0b1b5c17e558382ea04baa9dc74f2a75560607593a6aaff1c5438786aeaafb013402581feaaf703dc7fa557988ae553aabbc77525a555d63b0943ea49b1d8c333924caae7206c41c49278bf2249a95ed2bd0b5955c637e8362aadf1f0c9d18790a75b1b7c2fc864f275955b60b6814eaad7237c494556992622394383556789021e1c2b34a55900e2952ab2c6d105f5558e3288790a53717fc94d5561a64a2504969555f8f2219ac317555da5a61a241e7453990ee236c488838f0a721e52483c79311b6241aaadc6f112555566976885aaaaf23ec4065555a8fe4b4aaa9c44508c211042b35551948e2352aa7c60d2a9b132445ac8b511d1495623484a724a9552e14a8252aa930dac4055547a71e1ea2aa2c4a708c5550e1d585730f51550615183ceaa6354c449f553f8e7a0fb2482c8e3120954f6328860f2a721e4aa9dc6510c1954e6471891ca86b291ca1a553782f24d8aa9ac21d25a554ce1fe87c8aa632394384552f8eb20fdc3e2552d8eae1f0aa95c88d04b223cc44283a8aa53147c29480ef0a05549e29386610911549608981150f331e743cc8748aa4700a401181432789548608a81130e91547e04680e9250602cca5480d129d712ec38094eaaa3b11bc40fc8ad103d546e13395198df60cd2a8bc53d282703fc09644eb8cee504c33e44db89d6136c357551586f20ae41f6551382e204c2a88c62d04b9543e368862290b305b414683c48c2b18b412e8475115a216226fc61509be118aa86c6350a021212a85c0e30066011407f88031046541aa84c029004a0672386c4ab0a521c4438686aeaa0f06ac09552998202067c0955187894218e48c39299090954164568832aa0701dc0595501871214f465154ff810201fc1df54fda3ce13cc83254fb81f614a2a7cc4e50a5153de07a8526a89301f4a2454f58276003412d54f386ca0a5c14c87aca9e305dc11054ef80f60882a76c6ff08621fa2a75c6d7284153a604080790a4d539e47a82f8a9cb192422d54e38f4619eaa70c1112555537e07b836500fa0882a6ec0f11fe94b7635992dca9b7124c40354d981f6149ca6bc08106c9535626b84e70d5d534e13f8037008a056498854d189f60352a67d3211019045e08b8748a99b03fc09554cb845a093aa64c5eb0b41531e30d824ea98b0a2413454c3800e029aa60c55f029952fe2a385a0a97b187423254bb89ba1182a5cc08f016552de22090d90cbe1192a5ac087018602a4a59c9a1102d52c636886af05ba188aa57c12928ba04f2a56c84f106152ae24085070cf5031604380c4a953023407480d28e4708742928722a94f1ee4a5288fb112624fc39154a58e421c9c928d2d324a20f3aa51c0f5016549769a393c50ace051c92e54a18522093a96ed2dd0f85516e97e945aa93f1874234549d9926306c1f98d12a93710d40678436a93314dc3a44ca58eb61d743a78ca4a92f19fc96954959016246aa49c36f1d5d52460b983c8a91f022c06150a9806a00e401b90a8a91b3e5c796862d1f45522e4278804a91301fc04083c6a90f14c42968de89987521c661875f1bf9521e3a88753194d52169d187c6a78b4d1c2b552e58eb24f12489c77125f24b944895483823600baa40c07f078d436624d90d8a8ff236c49e547d85c60932a3dc3f915c951e6a3c83f307ea2b52a3ccc0507fe2c02a3bc32301da0d72a3ac40315a951ce36087c8a8e30abca34943ea8df04cc1579466a8db05d409a546b855e0faaa34c73507d9519e1bd83eca8cb15d4093852d0a81518e07880b8a8c305ac0a7545f82525176411882aa8b71be43575459811e065aa2bc0e901715156093838ea8a70daca06545185024c42a27c74d0f8d51362028757270d512e35d941aa89301dc1b2437786ee200a267c4b5099d511e0938542a88b234441d544382fa0fb2a20c7610f4950fe36a84070fa950f635f87c8a87704440a554398d460fbaa1bc6d50fa950d611b860ea8671be43c384810c7d50c611e875d0c1d50be1b58910a85b17dc488491787ee245aa15c7570f8d50a63b087a8a84f1dac488542585560beaa11c2ab0671508615586aea83f06241ea541d847a0e32a0dc4570c2550661f08748910f081458d486da5fa1aba1dec86d110e0ef29a7d34f07d94fde3f387e90e7a4fda9dfc763277d505e3be87e6a82b023401754138efe19129d8c759276150460b48148a81f1de412c888d26474c8c1d1540d8bf21de448842bb85760faaa05c4030eb21f1aa04c80b12514c4e9898206a80f01f42d454058e9a4daa9d4c68d2751500e35682faa803) (ReplayFast.packedGroup 6 0x19e4a7c8f8d1e263e8c3048d56a9f317fc2fe87890cf215f473e83c902da540c7d98de38bfa17fc6f1864b1bc1228636a93450f3e1e242fe85ff114253e2a81c7390e8615aaa7ccff5044201fc03e86791cfb3ecc7d3878f1ed525464a885fd0bfe365c3258d8e96d717f42ff89c196d6192c5b249518bfa17fc32786511b19221e4438bae901317fc301826c8f3f1e7c53086d50f3e567c4a88407101200ec01e95a312b5202636a8e7d101256643cf959f0e621ce44a8958b2a061ea44e095af0ce253e2ad9c3d52b631a3c2d655af92be020c2cc95ab962216f458949c18daa5664acf879f12a239f4ac595030e621ce43d4946d1d42270477f95ab190556b62fe8603052a093aad5c19f0bfa180ca7c86710e2e093c50484e50166023c76883891d9553e635385fd0bfe19dc9ad94f9052a0be24e0d5990e621e7c39c86d52b3e254473e958b2a061ea4a368ea10e6256643cf87390daa2024acf89511cfa562ca8187a9024e27042cc95a9ab4e32129b7c6bb08ae4dbaad3c5bd190d270609389c10d4e020c3388295053253e417c5503aa06007c03489c112be04c475081271421540e14d87a301064a8c75095032b422c3aad2c53d1f2556867c9853d1f4d540e77f81ab033e396477084e5011e540a73ec6d50f3e5664acf87390d3a1a9c39887a70f4a5684040806b00e6566ca7c8e7c9d2b049c22b8e94ab4727dc00b8015033a28540c38ec71d0206ac71e55a18f3e1ce43988f7aab3f1b549a2558b8bfa1804232534580de01e407a80fb14112546ac59344929f2684053494b929e254404149499292252c041559d8d3a17f430087191f660b8478c86091f261374233479f8f3e2022acdc35905361c623cfc79f1b4e17046bd55998e621b543e95597873a3aa2acacf171d3e0e247b3558b80de01c41104b718bfa17fc5b6cb6716e219245b654c182e604d29d2c4a301ea1384294535192763d6692783d0946717f42ff806d00d619da404cd8714662022791ce5503563a72536c9470f55296e78386091eb12286450817700de0882519ca5b05ce28cc53687310daa1f4c34e85ff0c0603d427280b3011a508c1388f22a0b303d4a7c4f85900e196252dc73914b628cc53686d520b23e1450f93509f0b286c2fe85ff00f228241ad935b1b02360c6c28c490c92107c7c25351a0b229b45198a1b0d4e17fc30186d5274a39f49a8873926be28cc536828f1e4539f60bd8083052e39f29d2c7390bfe180c398927f0f520a6c9a8c26b1e4717fc6c18c4919a2107c12c8f22a68b1ce439888a11fea1ea282cca330e7217f42ff87310daa4d141a79058a68b1a7435385fd05f24ac419a505986a64d6c7bd4e7d85260be2559c0f50a41296e03f8081077e4e92519ca5b1466298639c873109564d1252dc7390d3a1a943a1804d009601442b8850314fe177452d4a338fba101c21b85fd0c0629845198a9f8526093a519ca3314c21cc436a87d30fba101c35382f90076228439c869d0e62139407a85210a5202cc38c949b138e023c7d481f69467298439884070e720a5c5198f7a95031f746e1935094671f742fe85ff14664e62530c7310daa1f4c3ee84070e721a9c2fe85ff0c064d7c540824f0cee298401d871705f12a0603e8b15191204d475081271aa929d67758ee507123a0a536c4071a11298639887390f521a742fe85ff0cee28cc50484e501ea148404180b30b3203344fe4a3386a610d24ebc1f30a05228645094f0939f0d4c38c49c785360efa4a3c5fd0bfe251603f807d0ced228603c80f701e2282242cc079044120266c5879f8e721a743f1463d81f6149a31dc6dd0ed24b4a02ac04500aa410230cc8090b111596349869b067111e6118837c80b31b4492c405782de530202ac057009241d423c855f20ee0164932903700aa41c4800844108ba186431d907a80ab499481b8059009241d423c855f20ee151c02b804720be14f44a289c70aca015430292b120b218241c4907b20d21e7c42c4565809a179c82b816b01f2020c94b828920d20e2482c445d8882119202cc049093a41d202ac00500aa01642c4845d1142232a23cc057008e417c0249075252241ec23c90770c7a01fc040849b029a41c4014810904da40dc2b2853d14ea1e3c1e390688c7b11e483b804920ea011c82f929120f618f40a6816902da40dc83487ad0f1e29d429e907120f21104a5d463d80ae012483a802b0052042424390370aca18ee02b804720be2164834878f14ea275c29e838920e2416430f84648acb012483a804720be18ec39690010ec6562c83890590a7a18245364479809241d4023905f252241ec02b816f093e05342d2810920021e843b1903720e241a49589059071218244e74057808e417c02490751cfa39e402b816f0abe127c0a6802b2a4218f42434057808e417c02b828d051e1eb48349077146641ea02bce791cfa012483a804720be015c82b816b08f241a42b2814d0052548431e826c8acb011c82f816b009241d473e8e790ac608c4136958f078d11e602b905701f2015c82b816b008e417c02490751cfa39e423c826d005208c42b1814c88f341dc023905f009241d40268e7d1cf218e431e958f20f654843c7814d128e11e404145638ac615943a44057a0ee011c82f804920ea39f473c80570ac615943a4823114c209b4147828d20f6)))) (q (q (ReplayFast.packedGroup 6 0x1482b1ec089015158ee3c295eeac730a6c0415637911620c2b1ac28d077d58ce34c8502a877078ca1d5631810e0374061562f8cce58b63628718829754840a5530f840e4c3c1dd562b82220532b14c08d01d202cab13c10903ea052ab12c2952515588e37e87e8ac4312a42f885a6925b023c49654db8092536ab0fc017003e020ab0ec22d06f9586e00a801d0105586603b961780f616a2b0ac07700f20efab09c4a901f21482b08c44308c5583e00380a8ac1b19d41559448ac17071c4a856098df2190294cc5050b3d024e0ae92988123024404986aeac0f187423154bd894e52f2b02c31101815636144958cac07073ca475601887e18b423855ff83e64e9aafec2e906bd57ee0b7943aabf32af456185d715a157de0749282abeb00ec0788082abe713dc27e86aeabe3123c21f846f08b2227445255ef8dfa1faaaf6c16d078e0a3414b833a93af10c413445018e9a1f1227fc6fd13ae1fa2193c4ff0a021aba18dc31b064e1abaaf5c553027957a6080838902510b4e16180aa85930b2434282d2abcf201444583b6abcb01ec03c84652bc700b41274a7d825629f42c455e1804e0352aefc1750261498e03d926284eb09d41128242abbb0a6c14986229f0b039c7c255db89c61c4429155d9812e0c6c06a526b81f649aaaebc039092a4c42a5dc4a32975575604580c0923324647e081a31f91574e3b2824e820b1b5439881050fa93b4e76981af034638f2ae8c2f705fa03cc05955cf8bce3e8aae6c09525c53ace7478ae49d233a4468a8cdd08322ed2748ceb3083610845c54e8f9d223c1c7a9838b1d1d37b63278decab970e1c0af8128ab8f055407f813aab7317f42ff8d911b1e56d63278d8cab4b12a42d44cb58bfa17fc659ccb3196e193c65a55a381d202340684ed39da60684725559f807e00ec17e550b8d4e17f4301824f05ed53be07194c38112029aa45c5fd0c0652829a2c1750b513e4603f94ee9f1b12942324f0d81ee05c41104cbf88621faa65eccbf19793a467868e91070a3a12786c38707123c2272dc4e50165378ea45824496e32dc40d681a31d012dc6748819f1da52d8e6f18de492c7258c72581ab1d21258e0d68962967f007403380b296470a5c1e34ae7811a0352507d18b04d9258e0d78e388f3f20bc09e4105820a1e7c39886d50bd61f4a082d5c716e21e7c2f284070e621b549db94c116c61e2477f81051d41182e38b93988b1f3a642a98e7e820b04147d3423981c60224acf410582ba17f430084671c420af408282391e1a390429e858f01c6231c0d589a12986396a11dc19f0202396a11ccf8d020b4d1471094c10bfa180423390a929723e4c2fe853d020a354c6818b0f030e3b2a082c15d092a14f42c795b5020a34a45078d57119608ec11c811f08a24c443f980db010a02ca082c53d167e258c5738b231676182c11d81049f1b17f430084672b4a3e32449c8fb11260f527c6ce21298217f43008467215256e459f896315ce2c8c59d823b0d763e4c082c4b502ba12542c78e5b1196040408293110b5a038c95f4b63ab8e3bfc5b894891c461b543cf94c10bfa180439893b708ce388434e85ff0c06568c286959b0e3212141e482e706a6054c0b6826b1d423e44adc85fd0bfe542cad28f131f1a52343048b62aa1717f42ff8b41167e192c5a24f919f463c5c7608f911cae3cc424a853d04ea542aad1cb712b92388c3cf94c10e624edc75095a316d72dac7d955a38356568ca5c8e58ab9301e403b83c8ab8f1b5439895c50f3d2dc636a87310f3e2dc4ae2c5ef0fa5570e0b581eb042d57060b88134ab7f19246cf4df79be219246fb55bd827a26942c44b7196e23daaaddc10b026552063248d989d2b193c3288b6296e32dc436a879f29021cc43e985eb1cf92dc65b894811d2a1e7aadcc1ab1cb13a5639c8731276e1e9c74a4cbf8c9232fa5b8cb711dfd56be06e931096e3058cad74b6b96d62dc2ad7d2650f3e179439882bd276e3b0c09a813300ee008c08580b31dc239640d095ae9d2b17f43008467163a36446488d371d2a3572adbcb0b161e115c58b55b59906322c22b8c7eab5f038c04481bb2b3f029cacec80f041156664218829027553e61d88af4a90312acad6879f0bfa17fc30087310daa0af43e9958b290219cc33c870500fa09cc14c81350a1a17ac8548eff090a058c7c98fa71f363d2c24a80492595520639c87310bd61ea2713c4a32b15388e2fe85ff0536520433c4e218bfa180c54f48a1914238843288e269143192c3278e228f3f53e4450879f0bfa17fc6c08d830c963ecaa7cc79f0f1217f42ff94f9095619e2a7cd5990daa1a9cad6829905f201f404085fd1142562c2728b151b0232246aa81351d2a34baa03c3b119a129d67688ecb07123a02450c79f0f1217f42ff8a7509522284a0386789de318247784b6b8bfe2dac3278b1892a3055c09e48a194ea12a4450879f0f1217f430186d50b5251b403e817b049e566477f8fb30d3a17f44a8871905ce3dac7508f192b3a39641c481ab15d54b2e07392ca94eb1e7c3c48a7500fe020425583c91cf929d63cf8a750b023e9a53ac79f29f229d47d9869d0daa567a53ac07d026a228436a93450d4e1cc4ad6829b05321f4c75082f9161e320c27280b314ea023cad1c19f1dc1567e4a883590e3153e630085fd08ca1e242ff8603049e) (ReplayFast.packedGroup 6 0x144c232542f8ede50bab9ac1cb22d120fe43d883f036d0b3e05286c3059d5cce84f81a51fed5cc6869901f035645e2828d05103ba43f2b97c1b122f15cb60e381cb207d40f681e90fb03ba413a81ec1c7039640f2819d12703a643ea7eacfd5036241fc0ee90329fab3eec0ee8fd4ae57069c89356f784b25bdab94c64f0e115c9e947807927e55c962fc877904b221faaa8c75b08ae5544b91c52f2e3d5c863c0856a9ecb51247b2535d948e22cc9ae553d8d6254f27e8c1ad035e3f42b8fc4b50b595c7604880b2ae3706b40d78fc6aba3574404782fcae33202c4705551aaa2184ab8bc0f3017118363ad86b10ca214bc22b84b50c1a55442d657158dc21c22b89c65f2e231dfc32056f9adda5be423052e9804e4ba2b87c07b00fe085ab86c76d0aee1e52b85c647046e188ab84d163217e067c89b447f80a211fc01751ff8aee48e2481c0f52ced237e46f89029ecb03dc10b4f619eca3d844055111a222155c8ff4e2b8c9e38aab83c6fb04ce08d4aa58640ae0b045c0cb51f9a406431c29e91f8ae0714bc2d65701809a012c0fe56ffac8249642509586adfb01dc06a56fb81f60d9a67ec36b19f94a9695292ab0ae1561eac3867b24b15be6b768081094e092c31156f78ed61b6c32786310cd61e4ab7ac0270a6d5bce3db852f121d5bc636882e10c4618a4253926eaddf03b41b353ad8ea24eb2b76c6292b0e092ab75c353126d5ba615a842b07dd5b0604780b6aa6316bcb6054358ca21d3c35895310c760cfc49f943505ed5b9e250867c910709641d183132572220ab72cceb08322f2ab71c6b90eaa183a93ac51724e94c7e3e2931d263d5b8636596df855e0bdab6ed5592a29224e15286e70f72224aa98c6dd0d6218ec328953085a31aec2fb823d05420ffc976885b05a14c8e12c93232db7192c4464f2b9e562202b6cc2ab0d961abaa50c6d72b0a528417d5559804a00a40cb553986820a84aac82ce920f241c384552f8d7a1d7432896d52a7250c298dc6d5055e4c6aa3fc4252daa51fc31d42cb88020a841a092530596219449a47fb8ff64b4a7b9c51b1ee5245ea97931d122d5b5e324888caa830db41fa93ee87e70db41f995409bdb19446f656d587621dbc3c95187851e461aa2dc5ff28b54d3e3df934eada31accb6855278952549aa83c15d2a0d542e34a950a8c2b124c30a54b18bfa52c2a55c4a1295555863ba9560ad771264b5d53e18eae4f8211cc1a10471548e0389522a8230424a08552b8ef254aaa52c68729494a1603f928494131a5450456d386de5b4aabbc6dd2aed5afe0ad96bea68701349a155e982be57a2169c0e505a5580624b9600abd7056caf555db8956576aacdc6cb2b3552d606e94b4aa2f056ca8b551184f65442a71c29b29c552de25394b6a8f70fcca3d5475880251d29cbc76b272d5b1e07996c6ad7b0a54b5e44df8956137ab52c4a12d49531e14a94c6ac4305e4b10562782d2589ab03c4a72c0d59461479650ac2717c4b09553b8d6254eaa77c1a129dd5436250950c924f1b944935471880e51c2062c0dd018951f6148947c924b1dc4492491582aa2452480c7b9120157de04695f6893705c409740558086015222ec49b08b92b9e0748ae6a77b1294ac5533d89364ef234bc49d26790d2e34b834aa56b08a495a52b389364aca94fc03f253d0cf638080cf0679558620d956125855b4e151841b079d5b469ed9576ad9f06ac8614a7d82c229f2a12c35328495b363be9308ad97225c1ea467f8cfe1a1492856c9895a16a2997c297265d5b1e14882e306cd21fe487887f074559c6230967108c95b1607a80b8ad8712a42d256c18da61f6ab5fc553020e04faaecc7630c454d6607680d52bb24d62a4fc4a7293d5af630e824ead770a1c0b38806ad7303ccb3b56b78d461ab4281552780ee1664a9356b581f20882b59c0f509ca52e2b58c845040d57560de95d48887110c230486f90de2122b57c0f91fe95ab62709640ad5703bc06a526b853249aa04dc09d01361abab54c4c72c815a9e07c8528ad4b18d427c8484ad474bc413654c584525312b50c44129755a7e0778520ad3b1bcc25d969b8d921abab4cc6bf2d2f12d4264534382d64d0a65fc6ff197d5a5618d969381da3a5ab48c4b109915a3e96d870aad1b1d849db568ba7620daca0456898e661cec3d456878ad21e044908566ad0b18042ff87430e72159cb41c49d09095a06b408bd9178a17445f35681ad02373c2ec8e04ad03177c2ea8dd6acff05c410b433b902a20a4061800702750cce19d86a3066559f60759378acf70fd41e8567981e259de0479282a75b1ddc2bb93aca99b0554a665675a622232c2c641178232045ab39c0872ce5216603e8858ace7037405456718d9e188a16ec2dd0d5d59be03e8079042d59b624b9310acd7535405956698952020aaced59d0151599e24f8082accb05dc1df56638372085ab30d31110920822b2fc7050a3d396e07a8e5aacbb12ac36887110cf9596e2f681790b510bfe3c483c085eb0bd434d82feaa0f021c0d5805f1342208c05484532a0d5966a828472acaf05e4afa565583ca547ab29c0232505594631c826cac9f05ec1e3564d942e083ab25c1a52c7959262538464ac8f092c02c824eac8b05ec3d184ad0b495666acc8206ac8703c405952ad82524ab410356418882126c230563f89c2)) (q (ReplayFast.packedGroup 6 0x202c43f420d82de5b22105c20b00b60832475d78d11d556c6a908150a92f0514b64545bac520be27c3c64f1ba324044ee888c94370ff4bc843d78dba5b421cac1872b620f5a19ec33d072a33443a887891ae614bc64483c107620dac58a8127143621d41c783f107fe4c6c6084a1b87621edc7b4954890ff21d41c7433d9ae634246688a1b1b16106c1b7876f0ea20cf46c28dd10c750cf650d8d8b0ba635942eb8d431a12516c2978cd106de1ee43b78751067a360c28394331a5e191c32e8d810bee5c64938433d883632243dc836f281a22442fc876f07620fcc43f8c1104aa096462482ab067937467c38dd0a8b7286c6c593e79752176c6b94a1b9a124f9c50d97d91ac9286e9958d830bf233441b787b90ede1d44296880d2642286a9f3cba91ae617542ec8d652c76350a910c28f04dd286e46e94ed1b0a31241cfc2592f090e56a4b8d892442362c3c487b319a21dbc50f8a1b0ea235cc29785d70bb6350c5d497eb084a312438080cf0b6a3eb4a2d817d072a2444469892f27cd0e562da839f072a4484af697f2a8b70ad419e893705161efcb7483eb2f420dec1bc945b2485525e6c492211b1633443b787511a120dbc20d8f871ae614bca26c7b3121e244449d892f292d48866c48cd10ea21e24bec859f1aca15dcc0a8d091ae617443f3932b1a861ce46c186fd162a4884b86892f26d6513469792f518215c3646d97a5072a5c32c0accd106de5f646b2852d1b121ecc3a8932b1b06503449797ff1629604e04d819cb0234d946a1580f8bfe19cc7d9580da1ae56ec8a357af8a5a5ebab21c08f2c853e5640588b912363e52c05c23d286221e41c957938eda4ce2928c41f0dd60a94928564d82fe10849a8d35125a54ce63a8852d0aee202c99c52ed81ce593251cc6ed09624bb2439c4b92f251a2e29781270ea20db40c383f510e616b4347868b14720f52c04c0cf03f9601e50b8140a44316d491058058d460beac01c6cb05f1525ea4b87c28b0b11fc22fc45f08950ed63a88585076a1e52c00c6cb05f52f3e2e98bcea7cf4f9cb81487386da1d4446988d911ae22f443b93250a820e3c1ea878d0d1a21cabffc3fd0f8d507e292941e912717e444957fdafb24a5449557fb8d8e1f4a9dac4810f0e1be49da57f98e7a1faaa21c787269d23e62fc86e704b223e2425c52f0f6e24bc494891111a20da4a21972286eb1974a194373819e0cca11fc37506e61fb4425823e9c03178470057f788d25fd6874923b0a7a48babf9c5b524111cae3da872aafe31bac9695535aa6a24a2bf7c8912fdd1caea52872b12224c94bf7c93d2ab95d1e97c97471275529634694a4afdb02ec18b4dd1ade624ea5decbbd2fda178c2ed8dd0afdb38542ec8dd8afd716d491257e983fa07e404a80d4afcf41ac0e5917c977b2fb45ed85d717795f9690b92110a7a435abf1c08701ba02aab6cc6f52db15f8625285a8afbf12842b457dd8ad615a42998484afb70a2c1ae42b78ad615a43a087430a6a14cc02882b6aee3026cbb857d98f0a1f9aa6bc07b29ad5f5e29e91fcafab4654be9d0e9035640b2be8c539125d5f3e21787e8af9b41ac0ee9118af535ea41f743638f0a0d8a15bc2b70d5d5f2e3c187b0af93128c23457c783125c8a9fcc2370eca4fe2a2fc0ff02aa517abe2c09b2eb95f0e0d88fdcac2f3fd40bc9616af83101c9ee4125824a5672bacd6c9095a5d62aa4c76f2a9118fe37b863ea8431b540829420af7f129423448ff91fe5a42bdec785197d5eee3b286cd0c515ee6020803f0c515ede3c28566af6b191ca1957b3846e0e4a7b0c36b1ec15d0e2969742af6317e437284b911f5509e2fc9426af5f15dc7cacf952f375e6c29f57ad8dea10eaba5c92911a25c8c297892f117a24c4459974b099d5cdeb9b84ecaf230dbc3ab9790af571264b3a57a9855e104abd3c1870b595e963ab87b30a5a5d22bc8c52d2f215e8e0c4817f16bd516e174945aaf43104c1f5579f8c12116abcec7632dd9276609389d8af37191c2269258af331254b3a5797856a10ac1f557958efe18fa975c6bf0dda4baabc9c6ed11f55e463bd8eaeaf1f061cb9e578d833e1502bc5c04f00a21912bc4c6ad05f1215612d8855105d5ca636d9728a9271dbca4957878ede0dac29c57858db6193c3b58630af071b4431257819a160822acec08901c60684ace577f8d9e4962bbec1010251517ea2f813aaef700d401c8542aef3193c3b58792aeef1b3c31257498bf25d22bbac10f02652ad6015802d15695dce460887a856f0adc159802eaee3045c0ca576f916613228c7c53d231d5db645a84ceaed714fcbb4c8c110e55d9e2fc86e511f50f4e44b83d2aecb2344b914f958ea23e52bb1c5ad0d1e0f4ab86c7512e195d1e3a89746aa77115ca9d5761811e06728bac1872e45433e8ba81ab219d56ce46885252b655d7e0f382169f2b1db47ca575d822e0672badc07f2eb301f433e5445ae4651140db57578dbe194435884572a7624164828706ad975b2cb915755912216b43458910aea744fcadd90c6ae9f14bc0c3974eaea3061c5f3574fae825c8aba6d5bb24ca07e2ba5c1a50a855d263bb8910ae8f17e43b596f2ae8b1bdc3c18640ae8715dc2a057418f72234c46c8911264a1a341eb45398ea214e2b9fc4a508c15cf629784b90b595cee01f803b05e95ce612a8640ae6f) (q (ReplayFast.packedGroup 6 0x243c405891d10ea60443ca83b12f5e15646498f9519151566bd787b90ede0dbc3a8890f123a5934405887530221e443238795076222e429f83950f12181443f864b0c1218fc19e859f0ab246b44668c8d25625f2a31fc7510bf6323c28a8c7e8ab31ee43b7836f0ea2243c46185c9163e366c5d987830c7e11ac2ac932b073610c4c0c8c52af5f0dbc3a887b90ede202c43a83952f5d60461ca85772f5d5256a768c44919b1d443b7836f0f72243c48e94950eca1b342c08751121e23327cac7650d9a3e52475c3fd11d55fbe297852d1c095ee636697b88cbb197431257b5926222ccb48579b80ee1482bc3c0cf24c123fe25888feadab01dc2914395ac9a556c1ca5485a63a2a621cac3951af20e54b26948526e6311aa42c751279e35dcb7b83b1190d0e56b26955b2c9a14bc3c287510ede0dbc3dc9373279e1f9c20a839516362b6ca428b18a7df0dbc20c93eeada71b6c383564d848235fc120876f0f722c843458c94aac74f64ab596da8cd71dbc327839f0cd64c2aa98c44d0c8e4dfaa57c3b1185952563b787950762323cab18c8aa90b193ca6752d38ede0ec41fb94850f292a661b78a98919b202c48e88b92f364c2a43fc5f7292a558a3a5c0ff295d1ba63c285458ad21274bee42418dd21514286887f0482106c3b7863b06de35e41ca8b1a8dd321fc20d876f04824b4c374836f1a820e5458646e38f0e5e1a2a2c8cd2a621d2c43f833d0b021704371926d0a0e35d46968545190d54c643f833d0b82106c120863b1af121fe20d82410c7621fc9e6850d1ab550b66c285c11af14f36b268d5490ff106c3b7824125a61ba469e474b8482106c3b792d30dd21a266a085c11a850906120893b249e1d2c3a886888e970904466836f0ede106c49d924f0dc61d2c43f96d316265bcc93693cc90ff2b541ca8c0e8e97090449d924f0d132c3cb698c0a8483233437186d504821d2c3ea4241848224f443f88770ede0dbc3dc942d0d1260449e6c5f7162d21fe120982d1b02233436a893d11b621dc45e86e308361dbc1b787652a6221fcbf793cd2f5e0e54ba385d72daa2c64bda8b0cb05b09043b7893d11b616043ca83b10b82321a120c2bd161e320c49e88db1e4a106c3b7836f07620902bf7cb132fde321a466d82d119a0ff43a6841b0ede0dbc58792c3162560b620d876f06de2c7c6af83951af959ee156826884835b541d283a304f609024e7c6cb0dea273aadec6b50e15529636e870698431ad4610541b90de081a436c6f310d915360ad95bc848324f446d87951276493c43b83f52a8249441c6872b071e09042a688311229248e0c3967a91771a84276454588ae1aec3a7876f076252943ca8923123a291c45d941b07161512c15c7532da90e560c38394aac71d3cab157ef8d9a106c3b7836f07621d4c1fa97ef10ee236c1c693f92da960a60739312b0431eecc1043958f721d442978394b04f10d40fd574f809a05147b953cd95ca31fcba78c869cbf397c9e6581d8e02508a120c22504814e5e05286c30999249e37a8336919b1dbc3a6867e909f193c49346e3b03a1b8c3a98c828483215c427825d272e0902371c8cd0dc66074b26c5c11aa52336c0e8c828dc70fc43b7841b06de1cacbf788db1e4a21dc928981d07625b541c7838d0f2a0e941d1827b01fe055424c854d044a162453e88cd118a215c414825d027a1b8cb26571f830e5c7ac0ec75107e2106c3b7836f0e5652942978c86b0231d443b7836f0f7221dc48886890a5e2c4abd7cb110d123212bc3c4810ae150b66438c8b0a5e50b2baac5dd1ac5513615197548d131d441b7981c8cff0dbc20d867f0f8a1a24a26576ba1ae429c0d181af212a52e47e957558dba5582ba0c6990d421c62172c7870df6190216ac2d505ca1abaab2c1a91ff9533e2fc94cf111917ee2fb84572ed50dc62fd8371101516169a384bf0b0a00baa17c2af2ac9360619e8cd090ff1d44bd7484b87fe1a1e1508341059d0cf66b9833d2e821a1c2178ba9109617546b2484b9ae61a1c9b28d43067a5d04343842f0bb22ea2343cd730a5e362c3da876f0ea21e2434383f1162a32241e083b106d6049c7b4887e8d0f35cc2978d8b0f6a1a1cba0876f067a1d4493685db1b022ea42fb842b18925e1c49e942f19111a1e425868707e23624ba0876f067a1d446b987c70bb624a45d4821d08565e1c624435d855e0d72343c6871097362c6b9833d2e8210bc5d485d50bb260446b246879b125d043b7833d082a1d44baa8d2f26d624a410e978725a6312434382b5109635cabaac33d0ea235cc20a85d707ae350c2838d84ae8334243dc876f162a35cc3458c88a89b19fc3fd52c38a5e5132344c9290d1214949614395ae825d541ca58258c6a15c2bd2c7512f49608e1528a92b0431c04a1042cd85420d04166581f8ea20ec409396d52e160e42c0ec3b13037049c1fa838eb0330a941b7876f0ea214b4488889112020f3c0d39338afe7007cbf9415182260542a9ac6cb0e312a4e54983cea89b513434086872a6a1f0ab9cc6f70f065ce2c0bc87707195d0e3a89742b02b1acc3e157f380d204c2bf5c5f728124f62bd2c3b106d6100ca2a579188f6112abc6c041007613b2bc3c4252fe13e562bb87511f2952961d8841b06de1da43dc97ef294a5e1ab69c3f92da55c3612c88911e4a0e8aaf6c12710ff) (ReplayFast.packedGroup 6 0x1cccc2c58638a4617acbfd56338d2658caab7c74d2add618637e985f8976140ac2ed6cd0b514df63b0937ca2a7454c8cb57958cc25e52c2dc40330a1589601f96248907127c02b855f0056120ac2cc04d00a215c2aecc36b076214e2952c73d25492846b8986d10cbe5314aec4a0d941a28440415857816602e43658090af1b1274953852309ea1abab33c0512ccd1ab6356869b2f193876c2b8be30b9e3872c2bc5c10b862fe22fdc75b0bf5248e1b6892286271b9c18955ed878247daa34c7b70a5e1d7caf647db8daa101c15794690fb54f9636084050f8940660d59018a593127424347778eee4b2277ec7791df911e62ff878709021be437187490c8a548423c4eaf89860334281471b87ea061c9f244d18e4a1c6c39087271d5d132e2688683099561562ff85fd0cf1346e68d8928b0a74ea473893f8b0a31acc3e2555d8eea557299cc75f2671290635d87550f890c4e20b8a9904b22904189584f852a0932c26c37905720fba964c6e52591612e3af81270725519e09995bb28cd6126047802eb08f07e404a81fca69b370c9a657438c8a5d0c32058458b8a3502c21cd0d067a33528c5d18b04dd6106328864b1b2d60fe6be8d4d0bb22ecac1ed83d19ad60eec1d8d04b07b0cf4687583b867a3332c1cc205162560de689833d19b5557e3b6846d0dca557ac1ac4a1090950963659424b0336064938583387fa2c82c18c71901f61482c17d1e30c124682c16c7330e5a1654c0fc1450ad55f6e076831f2fb559f60f2967ca19f043466e4203867a331a0dac203014606d280dd0cf203560462138cda9a33107cc084ce399c6090468c53e188ae4ea49e093e0aabf192caaf553baa76606673893a8b02f4c046675811884a331268dc21d2601339668d824119c92f26c088bc90ba62f1ac08c5db0bc23772c07c5811b015ffe2da9194947328e445757cb830e35eab4cc19929720abc17d4873854a21ca9ecd3d9126222cc22b9698af6b14bc22b8542af671ccc396857097eb19245fa57af89a20394385579f8d62115cbc2d7b527515db63ba8cd8aea703ec29152ad82ba4ab233fc7750cfd5d0e25082950cf954b6359952ca92f50ccab394970dc558be23d8570aadf1dac359864f2add37ee35997852ad61f0a6fbc42f0fcd37d66bd86511ae937be6f78dfb0c9637d26f6cded1bed4ca603f807d1c2719dc3d646218ec61bc43be86208ccf127c24346218d8a199cb178e130c424ca43d3570981ee0d9ab5cc19922a158e62559638acd3121c28154f588ae4382a37c1792cd1510e3fb87c8a673049cbd946e98f0a164c92286e890a720b442994f4a323021c0604f6f85ce5ae27b0c14f02921e04a904f5d8ec21f4a7a8c7a10ab61d22746d1e9218214f48f14a3fa312464429e90a690ff0dec1f7487b904e04b205bc0b701725b04b8b9463004601dc09897088d0349c422b976c821b04345908d6110f6548c68a8789078221fc64a91f3024e0ffcba990c7183a05f4a37410d964235846bf87b70ede1e240868d710aee0f0443f8c9506d6049c99c8e8d28da3d72086cd61164204341c8c127192904366bf8f511ac214bc59087b710f61d443408da9147a548c68a876f0f120f0443f8c9506d60ffc60e86d5021a5bccaa4891d10ea22e41c885410a8608dc2c08d8b0b5e34ec7b784570e6a607c6ca410d947e28f42fb85f91d1a36546ce81332b7604343b294429ea335846bf852f0f6e21ec3a887891ec222e443f83c1192a3d44aa44f619ac214bc43d87510d0236a42a085430b02362c2d78d3b08ae49b46ca487b9ac21d4459086811b52548c68a87bf0ede1e241f883c110fe32541b5812728aa21d443d88c11afe1edc297880b2e863d842fc85f51d1a35c43e78d9d2e5f1e1cbba570d80ee04c2b71c2591b39239e1ff88e69ec31dbc3c483c110fe3d8464a46818d022c82b6ad817125d4f8e15a93e2ad975b8c73893d8ad1716fc6a7564d9b1616fc6bf4681992a21fc3a6876f1afe0dac6b084030f665154297887510ee202c49786812761548e120833d1ac1516e37a82ab06a6516c19b5485a90a1f12a71c4b511f54b3e967958d0c81524e2fe980ea8971d5cbff5431892e5e7aa10c1ab2e5d50360349522a7f31d6ca2553a98eae4daa98fc7bb284149c63ad9270a6371af4a1852d3880e4c6a94ac4ad29c52a7e1168a9ea35b1d64b4548e78d7a50c411e88e69f5b1b2438c4e2d8c9638b23cbc87711b60e349fc87969f4b0a8c5fe4f95953227741cf4efd86de5c3454c4c8d8e5a1a843f14c6787ea32525e9c693125523ae15292c5153123363dc818722ea4ea4b6548c38e5a4c2243fc3b119291a3646988d912224c9434683d489e3096427847c78fc64a543f3455980fe5b521cac22f04e10cf61ca833d0a5a14bc6b1433d872a1d443b7878906de15643e3833d0b3e16049698fa50ea21ee4488892f2ffe2b923e3c5592c9a1d443b7836f0f721f1c4978929117a2444a0685250d1a1a047d6887f0aee4b4c7d285ed279e3bf44758aec8f8f5ffc3e383f715c921fe3a885590f8624a4292964d072a21fc1fe9493263e2a6420a932b17a653b4633487fa79e2d3a31fc1ab296915662ac964d072a1e241b7863f067a167c2c08fa48c7f17e434685f71f5a4f3c58c8d9b1b1a16bc9368d771a660fc40c396ca8ab31d443b7836f0f72))))) (q (q (q (ReplayFast.packedGroup 6 0x283c71a4aa5954a0ebc20640cb875e520c55280cb081a3d4a552c8e318aa28f455248e391c63372715c70925b661421d7c603020a17f41c882510e6233740658739121a38d43d38647075d17d61d08eb4875f3c1c78b83991e4e3c0a1c8ccdd11c631541d783910bea26464c880cb0bfa17fc74986731c553a4e39c85fd0bfe1cc4c4387a69bf317fc301828b04d92a966fc804f15492a8e5518eea954b1a74353842b154a37e2730cf2730650ebe1d78c949bf31d146fc4a7581d659fa326cea9039e39921d7c3910bea59241d78a750c9a2ed459081811afd29d61d7817d072217d4353874507de10321d7c6a70d3a592493983910bea032c2ff83af0c9a0cd419c8ed524f660d4749464d885610321d7c6a70d3a592493983910bea032c2fe85ff0c0629d49328f8b066e09b4793807900fa09cc0978ed11cc23b3c76f83af0086104c10b988d1b3a365415e8ec70c9a28ec9654f8bb06a3b541968f8ab06b00f43018601012a042c0174a75ac920e442fa869d0d4e17fc53a927b2b5a0cd420683dd306a3b7a53ac3910bea032c7498a752f470f742065751af465d4456858358c8e60ce06587390e621e9c486580b85462a4ab24c8e318a9586e0bc85ed255d562e34a87310fa50e4608285fd0bea0fc40658739192a0dac6ca890d183a1d7435e935f0c8e0e44c054f278bfe180c147826c8beb3c9cac585f5020a17f430182511e1238d664a98971b2917d671a87790bea17f464a8da91b2a35fc59086b9235a14bc6b055979086081a692d59708060fd4692559796ee0fdc584558ba906041464a8c1d07fe2c82a41cc951b52100c590545b9d5a3b043168eb89f173b34752839d1da12a8eacb8ee691c724342ff8d9d0bfa365406587390e621e9c323888d11da238c3fb8aa3183a4c6c64a4aa38bfa36540828da91642325435c93b08197032c7c58aa29c5738ac7d94f8b8e721cc49de958b0f4a5222719ce331b4538b603c94f099d733ac7794e2b9c5617f42ff8d9f1c5a38c2793c5ff1b3937ce0bb92ae99d73b9c3168efa98cb3c9c7d94aa398ca4ecc5514c658d3a1a540658ceb052e1c62555c5ff0c06564a551caab18ca33ac065869d0bfa1a542ff86030e3253fc14b80fb311609b46f9817b154662746ce862d1e2628f4b334df381963194ad08df29e273e2c3048f109be71ce439887a51be52aae6328ceb01961ce434e86950e622aaca2d4e859e2614f4742545b8e321e9459181732b4237ce2fe85ff1bfa37ca79fc3c7010216a2555c17b18ca33ac065869d0d2a17fc30186010e621c643ea94ff052e03ec591826d2c3e586c032802f2cce2aac793cf350c5a3e6a6fcc9b72dd133ae632988d1b4531960658fb2951b3ecc7c986091e3127ce7788efa936f06440c992e2921b433c6d340cb8536032c4a383be8c173454c198da888c73cfc7a240cb8c16388c33796490f4617fc301829b04da17f430085150a1a147423198350196243495189b713e62a3412c8cea951b17f43008e230cde592428a8463053614742ff860304da1e8c28698350196243495195a11bf127ce2fe86011c4619bcb24851508c60a6c28e85ff0c0609b43d1850d306a032c48692a318c926de7968f271d0e14f46b0490d8bfe01344f98aab136e540c12c8a8d1e5a3ab42a98f288197592434e829b0d4e49cc0658a3d1ee5032e3008e230cde592434e85150e860a6c28e86a724e64a8c2ff860304da0cd419b850d306a1ce43a2873100e23ea448695ad28b662acc56843703e6032ca4158ad8d4e1d14215937907d962ae353869d066a10242159680a8b71a54a2d5649ac92362a305c5fd0bfe182ab24d6490bfe180c14d826d0d3a1a9c2fe98ab066a182e255860ab1575924353869d0bfe180c14d826d31561c5c19b80ef315a388c3d198af9f4e179c77f58ad83da49f2c55c5ff0bfa53fc9cc58a99a2a105c66e56e381f253c2b24c6010bfa592471187a30bfe180c14d826d077e05cc79a98a92dc63196ad08c64b153388c3d186010bfa5924675d5a119d55b8e2ff96e28c6718cc740c1ab03423a02c44c5fd0c066222c53c20517695686ad08ea08c6718cc74158a583c6085ac51c8a308dd3a4e7858f5507123a4ac50c7390e621ea2c4fc5ff0c02157c243589d9e061824793589b82d6085a6fecdf90c9637f2c4cc20516413bc67788ee489d70a54b1284ad09d53cfe745853d1e7d625e11e8c1cb12b3c647a582c31cb1624e78c8f6b07123a82c48c5fd0bfe623e03d80790ced60d62ff8601306938ae2ff8e2ab11b17f42ff8d950c923672719cc5506823072717c5bd1afd38ae71586510c9238ca715c5fd0bfe38ac7174de99b7e17446f4588b8bfa180c1709889852209327c7cf150c123e3ac43c7a9095a4d6aae6c1112b9962162fe85ff00f2144433b5883ac32620625485269bd737ac6c349d993b225d2c3fc4ab30a90e4659083911ac12da65ba8b690c962dbac3ec593288161ee34d86a30e314bb69768914b0f3038c0ae81ab040d61de25a82d09bd736046f55875a1b643041869036b0e712d425c8d26a66312a49985157a2ae3ff4161916490cf36046c3485d90ba219ac38cc470682303abd4d7a907d161be72c8ea103563bfa4a5c401080a252ac36c497270161ae35f874d0c9e55a49b558698cde19c40415867980a029458058658e5a) (ReplayFast.packedGroup 6 0x17c71380e301be19340588e3726b63d4c72b8e4301a2394421f862d010a38ec1218e3d020e06ec13084732a0a2542130c0d10aae3942121ce2701a2394421f941b1c72071c2ab8169acb22452042c0e3016219349ad8e5701be38dc7a98e4301a2394431681690096573404241699c4e17f42ff803f04c22a6a042c0b101c6193406f8e371ea6390c9ad8e5701a23944316804b1c4e1ce43a186a70e8a17f42ff8e3d010a00f40b482431c960fb468683cd1c9a07d4b138567266207041488bef04c3182472042438162038c32680df1c6e3d4c721935b1cae0344728862d1c4e17f42ff988b1c8218246c6408581c602c471e864d01be38dc7a98e4326b6395c0688e510c5a036c71387390d3a1a9c3a285fd0bfe090cc458e410c120214c628e4d07de34343f598bf19f5021605880e30c9a037c71b8f531c8639041128e2726b6395c71c8101033e0344728862d087e014c02f8039004602141308e4d037e004c3f988ad1072580423985d1031d0986713935b1cae39043048e390bfa07d49cf8e4903820e245c242439c7a38e40cf8f531c864d6c72b86a70e8a392c1f682430046098472681f5273e522c74781c1156d09862ff83cd037e343455c862d019a04a472842439ea6390c9ad8e57009617fcc628e4d079a06fc4ab8d0d15724b8c3168147259239420c5c05b00be32ea058c0df1cf202c4068c4fb025102c632680b12d66012c7c5803b011a4b8c07e935b01a23afc0e398aa81a31ce43a18f8b0ae219340468f5301b64c6406a8cbf019603447978fab0c5a3e620a1ce27089a3c4c316989c81a3180c32685fd28fa389c22680d11f1e3eaa068c5fd0bfe38242e98e168163012c01d808d25c619347a9935b0c0617f4a3e805301b61ce43a285ff1f02034498c80d506020c8c48f81430252062c0588cbf1e063c4478580cb0c5a343420d8cd4831703f471385ff1d4a3aac7568eb928b6089421f95111a1a062c42841298bfe1804b4140b19c4e050c304808d01b6034406a864d2632012c01d92e31ea61ce42fe85ff197a051c65f92c9019602c40948e8704863a62094c08d26321ce406d80d5197e032c71386090372012c01d92e301fa3d4c2fe85ff02520e2c5528f1f1ee2090e6e2862d1c2d02c60588b708253016c02e85fd025220844138835109a09d41218ecd001237140c741438c9a4d6c7d940d18c9a4d6c7d986030c9a17f4a3e808d1f0213bc27d80db0286070406841439ea6389c39c869d0d4e1d142ff8ecd1d963a9476c9601044a631431688ab0fd60fbc76a8d0d10ae032c20f951081a3180c32685fd28fa02347c084ef09f61d1439c8f5300ba036c713844d0d3a1a9c2ff98c3318a1fac1f78c37019603441808143313a182478996011e1618b44558d0d10ae106c130414389f6012c01d808d25c61ce43a185fd17ba174c2e08bd117d2159c0a1850526620d3ca2b58c583ea0c8c06858c39cb63afa61bc0cf09de13ec3a287390d3a1a9c3f583ef01963e6c025803b011a4b8c07e864d1ea6180c2fe947d00a63cd4713843f0bfe18b4b008d0d114a062c785841f083630da0c5ce27007217f42ff82250c121fbc0c58e16a6b712ac9ad4f818c9a0234025803b25c6180c2fe947d01fa396c7c04cbb997604f2c60c43f08dd3e063268f5300b6017406d8f151e5e3b6c11281bb3156035418083231f020e8442ac855027562ae09b805b00be389c27784fb31563e6409e843f197720bc454846e8c9b039c3268cbb011a396c7a3420b8126208c422820a9e0b0a1414382811e0a3cf2108c0e70421592624993109e0b38847824ed181da3b42b1ec80313423e4e0d0963c9eab6284c2a4f1d9db6067c74e4e479db6068c7ba4cbd809a5922437c86f069132ee07380e31c8d17d678e85f51ea932d635385fd0d2a180c127825127f63e4c17d43af8bfe32d465e83af0ca232ea7c9c6030c02012c046802f0e861d140f481e5023532f62ff8cbd196922864508d869c4f389c7c958bf8836032a3a5c1550e9562f627785cb17792a0627785cb150162ee6328a84b17303e410b58b78e7217f42ff87310a2a17c433993990f514d6e2fe85ff0e2e4d6ac5acfa10aa63afac59c52d0a8562c60788179042d62b60348220b1573e642ab8ebeb13f17c4b57534ba6962a027cbcf970a9e154475c4f979f2e155c75e543b82d650ea7c5c04d02223e2ac4bc1e3043152cea5980a6aae755cc0c7588d893e627ac43c7390e8615b602680510ad950560259414b09353a433b583589524d12c19c4e50b755d7e0ba84a90b4d22862fe85ff1141592608492e2ab7f1394b62554f82e25ad2a41c07d025d506e0259834a59317fc30092c8a5b713942d952cb8b12603c2c65273873230c2920c69d0d4e17fc301880927f6079c0f2833904e13e2e3018601007661227a9c28b063e4902783c6bb2a9d3b7e04380a69da30c8caff4e9381e239860bb975e9cbb0bb4afb4e3583da4b62552c08d0161096e13c839d04b5283e20d8c3c932335d411e8c0e91c7039ca0d83488c9b037c0738e6a875f192cadf43918c9a06ec0de8e5c819739841c8841511c6032c62a83af19ba1a743538745066a2ed420c8d1513220f9a065c8e30722105462a80cb0d3a1a9c2ff927b29160cd2065c3af290633741c886a70bfa1a542ff860301960e645528f091e3e)) (q (ReplayFast.packedGroup 6 0x9541c789e3138a494c200823d07620dacb6a438f871e0954384884d0f5628c44dc9253047a24c4c298a4713be4c6c32889ef0a0e27a42eb89e0871f1eac518884d0ed209542fb87b50e1226fc929840107620dacbe842558e1221343d58a310e9a1da43da8071008201cc4a5892f11b60f1412a8a6b13d627341d88401071e1e5212ac94b125e236c7928925109a1eac518874d007e01043c986270c4a1cb439986930d8a1b3c12a89bf129624bc46d884d0f5628c43a68769074e2c8c3ca43a78f561c24200807300e20f144a58931116624bc492884d14621d343b487b5008215dc1c789ed13ce27bc4ef943313c24b7c4a9438f90ee0ec41b58539071e14f47ab42558ed2278c53789c50c820ec41b582550f2a0e9c2b981370aa215ac5334793929624bc46d87ab14621d3442687690c8e1e4c59189be924b1eac38486c114621d349ed892512971eac518874d0e121b043e2807100de01cc03a894a924b21343d58a310e121da43da892f124a2e545114925925e236c4989321109a1eac51892f90e9a1da43c989250732276a5cac5f9007e0104323864f0c4a1b144f78a7113a61004aec4b858d8a1892384c98b149228b4155884d0f5628c43a6803b007e010436e86b3170a0be4acf833f07e2614449888e50e12191c328862514452e1642887ab14621b5c3688a232a7628123d5ca31109a1da451b8b850f6a01c4037807300ea26fc506898b0f5628544ad868b13ed2e1651b8b3d137e2d8e11e807100de00f401f807300ea28344ad812721592cf63f58a2296470ec44ed4ab986724adc1994ab7939a19444e94aa587620dac1c64aa3808a4e0a547c5f71e412a0635f944294b71acc3e44a5983a640e2426c84d26ee28f252bd185231e428a500ca0112ea00f400b8015030e067484a4a17807a00ec01f8fcf058642aa4f9c76327d127c636b82f892af115c052900891573f2484e81a1211d21be0b190c488db11b4919484d9462213442889f7067a276a433c76b0c9e4c2a428c07100de01cc03a8a0c909b4c3442647ab880e1eaa426c9f1021a2ac2413c6c13015202604380dd296646423f9c7f3151e172c52b47f38b82175c52c47ef8d664bea3f5c7652f711eae15586d52b3d193621f8063115a52fc237446381de118a250c28f094218e433b45f590de083a2c7c19106f65ba2231c49d09f6148a1e6c0ef093a13ecaf08484872300cc02195ae84eb0c241a44261a56e508c134424d98aa090e2108c3c844b49149e78488843306ec0ab95988287285c10340d18f764cda05ec8671679028e16c93d4810b1de4a67405b8d7655e2009cec30026090c00980db1fea016c04296c509ca57dc05e80db2506008c05180130bfa180ca8195132592088403f807d049a20247aa81431cea09840708f3c817b016c04296c509ca036c94180230146004c2fe860328fa4d6c6fc8ff52a06544c964814304c23d8a042c01301b63fd405e80a30026016c39c85fd0c061cc4a8192c91f423e64c5a808528fa4d6c3d58fab2b8209d45b14085802602f4068805b010a1a5435382f70076553c65a40d1aa064b2405e8e270026016c1738f471f423e6407098b51cea58a426380d10a7a553c74e40d19c4e377c6ee85bf2be102f6082983300b5028e00980db1f5e17bca7840859e8e038473a405f8bda088202ec2e70825014e713844d2b41004e04280d11d8e041c02d80a3010a3b1c02d803b01b6389c22685fd0c06017c732839101c2022c774947d26b63b944f98df900260144964849d2a0607dc9978aa31729004e71380851de610fc77d805300ba00e47738ceb044a004c3f788ad10a2580405e825c81a3021402d96b31ded02c6b6284e50fa5028e0118e5b1ded017e01d86030c02505202dce5901ca016c02f9503259203447a08eb101ca3d142a98e27087e037473580851dd2036c39c869d0146506c0b88ecf0432041c0dc81ed0162062a051c0e501ba39ac0428ee901b6389c2268e8b08c62ce40d280a31d9e57c40f284ef26f1034602f950325920214713844d0bfa17fc9ad80d11bf20f347548ef51df633ac77985531c12388477843cda6b605dc93f8b2281a3017c02d8e5901ba0214068873926b61cc43d59503259239f47cb8cee81a337e455180d10b1e3b0c1ce8f3484c31ce439887ab079a09822c7cdf91cda38d42fa43cd9c4e11342fe839d1e523cc4c4e85530f1e382a068cdf926b605c4a81948b2592050c1e68e270bfa3af47608e7f1d563ad40689500879b1cc439c87ab04c209d41e68f31073a3d9a1e6cf9716c509d671385fd1d0a14f4c078e9f0b1e182470542619ebe0e7479641439c4e1cc439c87ab0bfa17fc0a18e8504ea52341308fa2828717f42ff8ce719d231d40a1959484eb389c29e980f0b1e33ba130c60919f5017e06d805b1fea017a068ce27089a1824c4e8a5b073a3aaa02fce5901ca03740428e651dd20344042935b1ea633ac77d8ef31d52389c22687390e8617f42ff85710aae3824a458ef080b7021402d85f10bd63bda02dc7390e8615ac72c80852592017c130805b1d5217bc75f42619dea17bc7d0405f9c4e1134352869509da17bc77f405b8bca039406e808500b6017c71385fd0bfe090c7328ee91de64d6c7a9843f0aa633ac2398db11c12228c22b88c50b11090e2f78fae81631fac54080ca810b) (q (ReplayFast.packedGroup 6 0x19e4511867d04aa0064039801b074e289a00dc255133e0064039862b04d6006a33ec255133e0064039878304d6289c00dc9db0762006a33cc03f00822e121e2c015146d0e9e13487b080cb005451b80410b56288c1e2801500ca1b2c038806f00e601d41d38a0c878b00543648a04803709644c34015937e006c038803f00e6005433c867d234e0e241e291f48cfb0054038807312a519e600a801b00e200f4039895321ad18364a18924898b475480782c7234112ce134974486c31f4c36a84088037005400b87eb04aa0064039807504d2006c3c19745261219f200dc01b00e600541f880170fd601d433c83610d8e1bc438c833f04aa267c51389f713b60c4e152831286c3006c00a83f104aa0d84518899f144e27dc7ca89da86c327fc6cf89ef067a29c200dc407002a1fac00d8a311446289c4ad89bf13b6262c3a9864b06d60ec4473429f8eba507200ac0170efa1d840398071077e1ea47bd80150fd601d400d985d0ced006e9e78017806228f200ac7bb0062095400a801b09665a3459e85f7002e1b1c30680cb136a294c3918a950d761edc1b0850d14ca131437688ff053e0a84abf898e86c32cf4259968d006218345298a9506c21d6c323927111d223044ec97b48d0309643bb460d89665b3400b43618966005c01896cd14ed005e259968d006201bc03a801714ee1df49228522802f2cf4259968d006209540378073002e26d45298aaf12ea18344cb836106821c22306c031002e2a54259957513b2280200bc4b30fd6005c00d807300ea1df49e7867730fa14dc3be87610f761f8c34e8f890e9112ce59e87eb04aa01c4037803d00e601d425989b31292214433e860d134616bc35689a713320d844c28127142e42fa306c25510a226c44d689a70ca21ac401e80410c1a1a0422b81a521bd214612a8031136a26b43a785152ab6268c4d389a9261214bc2bb878326de192c4d744b3806212cc5588a9110a2556c544850d0ba2297a428c4b312e600f40208a7310a2275409386ad29ea293a356c6d504aa01bc01d803f00e616bc356896090a312cc4b98d9f14e601cc03a87eb0cfa0954037803f00820d844ca83410e12293c2d791eb23be18248cf4709807601044ab44b390a200c451e85f70fd61eec00a801b00e601d425984c70d76115c71387090d8e1bc44b587b7096a4c243c186790a1a1c644b284c52afe192c264829f147229724b5c9cb12d51c26263806f00ea1c249b285228e1301cc03a867d08ae01c401e80410b4a25943288709139a2a1a4b2c457132512ce3f5807100e601d44e8867d12ca16942598ab7138627242d791fe92cb1e143f18a050d421a4c01d80410b5e13b2259c07300ea1fac4e8867d007a12cc5438965148a194409385af21cd12ce03a80710b4a01cc3f589d10cfa00ec020857709661b4c9db85af191a13b2259c03d149a12cc32890e493a3145450249cb94d201c401e804100ea556c4e585a514f6049c4e6c57721b9263e0188719131e1bc44cb47938d8e1bc438c47238062294c22b8a7689671e4c5214031929600c42598a2d139a262c1a087eb14460954037807306ca00fc39189be939b252c01884b304aa01bc03983650dd600ec01f86d52e764b9c17c83f113ee0a7cab089da909b069489c4031909a28dc4df87eb14462d8c018495392860f144924943807a00fc1c283872159249601e803f234a0e2c86547f386da4942391c23d234100c64268031146e1b1c391895313151c8e4a58723137e28c41b6876924a20fd44ad47238062213451b86318d8e12de3b087d4806321340188a368967213451b4031931600c420383f113ee26fc4a5836d24a21da4518423f87124302018c98b080e27dc03a87bb0d8e262c3b08f5d13a61fac1f8894b0dd6107c15280312d1a277ca5389e124a20db44e184b5139500c603a87bb0d8e262c3b08f5d13a61fac1f8803b007e278c17c987b0c8e00c428387f28063252c20f86eb054a1c8c470801900e6095413589df00621dc44928a4b24e229ba018c94b083e1bac15294a70e46238401897f124a224fc38f836d2642270c4a189cd13a212dc259860f0c62095c11f49e392960a9420f80750f761b1c3b08f5d13a604143f583f10dd60b5c3f986f30a0e1abc4ef84af294d27863b88a2693bf0064039825504d6252c4ef836d24a21dc449286bb1495277e4e186bb1399274e37786611dde1dfc440979505ae1e9495085eb09ea1354c1849c5807e0104bbb49b98eae0f5a4b8c25500de00ec01f80730dae0abc4b0c36505f1254eacf82af13ed213642688508cbb1b1432e484d909a276a1d3c3a71315197601f80410cb9252e12a899e924b01042d58881153521363ba875704aa267c50a89bf084a0dac96147ef86d62a3a3d5c6dd084e5b423c9c961024e270a1d3c457074d1b2636480648e13274c09389708a731b1c7ae425590a20954426807100de00fc020807300ea26fc3af85390e12288c3f585ab0ec6189c314865f146e28b41b386930d36289c3f7841514c51c265b1898a8a7326fc12a884d00de00ec00c803f00ea0aac5248a2d0e12288c29c8a050dae528417c83f1067e1e4c51b87bb020a5a34a7585268f271ac436e968f11e11c2601f804113e514e6428803d0082115c4ad812721c10e9e9298e7124950e3e361931484ab1eac518874d0e12) (ReplayFast.packedGroup 6 0x5da2164c83d144a2864517861114260b2451585b30b7e141c50342c9942622d451a8a1909960fc4019803712b2282c38e89f52aea26244de86b70ebe255442f82cd059216fc2e1899d067e281c49b897689971d8493687d514421b4c2658a02916b284c4dd88b5145526ee50989bb1431184650c8a130c2228d445a8a2b13775b342e08a3a916b26ec50546118a7228ac9be8a0309964ebc51044cb8c2222d40198039099520f641e8a1312b2299c50186bf14de22cc49893b11379299e5338a7114161d5c9e18a6894e31acc28a8a2a94df1afc5384a6792b2100c4de49fb8efa1ea24ddc75714d24f04c0a4955806e00d4533494d885e237241eca35145e1d84b468a871416262436a95750faa284c1f88037006a20f44aa8a6f129920f61f8803300721c744fd89bb0ebe29a445f88b309951c760198035030e1c7441e81b6950f5a345058a0314261b0c543875f1379133e36184ce8c231ac43084a87806600e426793b914d129ee1098215010529de08795de94e70daca074a71806600e42674a6f86da29ba308c037007219243084a6f8a5e1d7cbbd9773072529ae01b80390eba184a41ec83d0a5e22f4bbd471d8e3e1c740198035030e06dcad9883a94d314bcbbd4a67917a21dcbbd872907250b360198037059929961378271010200b42424015802a4cc2531c0152b9926de00a89b694bf0054c344a5d802a599a310c0150c41294e00a946e90db00544364585802a1612528c0152e9d0ade00a82b688ff005423f4a4f802a49d2526c0151ee5292e00a9342949300549974a45802a49aa521c01524b928f600a934e947300549e24a37802a4d1a504c0151411027e00a809e931b00544c648fd802a23f2518c01525f912fe00a84be945b00549714a27802a4a5a511c015251500be00a802e810700540414a178f7e066250ac159077a0d32506c48f0c99281617d82b1055e0652161d0230586469a500c6f12f5927fec15899912351cee3a1873b0e821cccad8426b8dfe1bdc13549f7aba61f524f9c01509524c9a4f7d36103b60724882413b82b204ea4f6c7811ea126c637089b092b7256ca62421f82ee087a259c16309650866083821893d71d1c95249e98bca4d324f3c74f2abd278e6c08ce490e71edc43949ad8eaa26b2214c7bf27c5090e214824293c305acc4b49df895662da4edc75930b527663ad97b493ab1d346fd49d3882e3bf24d1c75f1345274635d955092af04044ab485181de21424e6c48f318100f624f803c93971df46fb49c981be57524e2c07b3109270e2999790937f03748c849b583ca56024d9c17302ea1eb24d8c6b72a7126be3d991ac935b1eccbf542b385665c1a4d4c75328fd269e3bc932293470db4c0d499f8ebe5152345c7b70d1526663a99548932f1d3ca9e49958b3a549a30ac27b0c29264e35a9690931f0054256829913191e7e0ee815501fe155c484879e9317262c8c081e120ad262e0e681cb20dd261e2e68d4e930b173c2e58ba0924b24942028403180125d668d936a92e71d7ca324971a24241e40e1919492d744840e7907884eb09dc9c8827492cb05940b1879492c30d4cafb495ba4f619844e7958c92af069cae5421fab92087a4a9caa92595025e93c80d701a6149c29080970dea5a6a4a5c4ef317a2ef42df8be692930054b1c4943806658f249ac1bb02792496a3a8ae49213206c45480c3001611ba483c15f07120eda473c1cb0411217601980dd0fe9214627d80d290031a5cabf47ebad8a02cc17580908fcb0a841a0890910ba0b3a3e4c0150e761e94b44829b27a51ec6067870108564eaa391c0150e021e1c24086452f0e3abc13392fd268e051c2b8470981c63e4a364c03500663f0a356c8db1e4a1dbc1d8982b0746191cb9c467d81f259fa1ddc279073a05061dd9637028119e61868309238d1976831905d060e41b2306d0d70356408a29dc02700560672259c1a1037a4aa2243c0ef29a1100636b82b1015e0be21e4c1ad2b950f160f893a0859700dca28425592b24c4a03ac15b027901ce44a932511ae24d42d686830f9101c636a82f505f608ac1274065802a0192037c01501f60196935932f0f4d00fe00a804d1cd100f62af80570056121a01dc39b2b8d00c63ab93892e05006e3a692dc80332a6498e9246802f0a841fc82cf10022a6200ac01504aa0064039801b002e00c401e864700762ab452889c5154219242598aa6807700c4502803b131609544cf89bf007a191c4e280710596288a01ec01b145a252c01889bf002a1b8451b8a050eb21acc01d898b08020d04715403b84aa01bc039801b06ca00544b8803c806301bc03a801b0062131c2914031806228f401d9269146100ee1e28255133e01c41e48065067e0d0435989bf0ea600ec01f898b05ea18341f886d10f8a288c497865111b660ac4ed43c980e226fc00a8255146e267c4fb89db0d660e9e20b891680e3006c5164065803628b493483c5137e0954518899f0d661d6412a801900e61b8413489db07621dbcb7b8907144e191cba240418ea65bda01ec40d2e75006e4df8031147a01cc038806507920954037801900ea0f143d98759133e28c400d8647074e288c32e8a0d04d6289c4ed876b007a01041b583b1299e09648de853b21610e9e1d38a308c1b00ec01f87e4874f006c323860d13b623c49d1982a8037)))) (q (q (ReplayFast.packedGroup 6 0xbc678f8c1885bb0bc416e4fc98d325e226c9c6b30d62364a7dec341180630547ca8c049f77359c6a285d11ae93e8e0ae9312996305bcb154cab902259ca610c6b30d6e308264ecc9d196217446554fa182c64c3a7ccc2e106bd3e4e01a803900663f327aad64729963d527a0cf4120fe056484d4f819f0256d46c84bf596fa0d045bc4bf18382071c87a4bef97ea2fc43278bee9ea33d4413f8287235d2fd63288bf49f17022c7734f89823628b255ac60115693e0632894809de303a40468ef129513d4e0228f529ee70c6c1af4f71838243c2796c15d1e593d9e0ab9807040d3a2e1ec8748929f021c0e192a91d1621141a0894e818b021c0198807018a20441a080a69ebf3d7c8f0848f23c93d7e24b849323b93d5e06d852897bb2f741288f558c061d22160c2c11825031642e8815018931ee3168c7a9ea7011c021903a9ea3468c14092069e8b013c14580829e87459483281c3221927be4f7906f2302070c88d486f9bbe21ba7a0c15f02ba055487d4f3d9e9e3d2c3a44cb7809632da798c04f01053cbe83294b5201d28c651892609e533ca482680dd1fe13c467288f109e5b058c0ab90809e53038c06f8fbc9e4b42bc85c90bd24e642bc18890349e432df462385d91881215642a8c069e3f0d046284f13a226450c0e790689dd305747744f11a062422c0e1907c877b0ef41a44f0b89c2581a781c15d040d3bf607080e51f753beea5996309deb03fc09f4ef3861a2022778ccbf01a93bae89181c320f53ba60b0815521fd3b9e06188152b2d3b960ab816521093b6602496489dab30441a08c489d9f03bc7054ecd81ea14a2765c16f02993b060f885a29d7f283c62a4ebd8da23aee3b192589d73171c2de8b5e9d6b011401a87f51d6320a42d0854712293abe48a945d29993ab624f855f02de169a755c0eb04413aa63dd85e526753a962df85cb1afd3a7e7638eeb1d063bb41c381a715c93a668e0827723a53a2e1038d0b01813a1e21f818a876f05541cd803b2c6e0eda15dc2bb005d3a1638186ae9cff0dec4f54919915606bc48c4e7586065ca2738c02d2dd939b6a3c8ae49cd7069c0d48fc291573aec4554e699cca5cca004c309001139960d0819f1fa539460e08a588f3f13cc3cf4e4d96022aec0c48b1294b339340eb8a589c9b410c0ee90ec9c972e04644820515c90eee0ac83ba8e271a4c9ba43678e261b541b34e438efa1d8472187e30d265712721d6e31c85392611a8a36898b1d843be89590fa50b1613f828323410b0e26282c50585390e3b0877d2d5e1ea2426c84d201d390619e8b2e9c77170c5894e378b822d2271ac6c70fa938ae12c89d49c2f2bd420b8ada9c2b2c7419e8b0e9c17128c2944e098d6a239445984c92a621c1a703c75f288d27d63bf89f4897f12fc96b4e01880e4b826fdc17701f225226fcc525043a0dbc20d955c802b012c00a4471887e226c44f94e508e137c6115824a9bbf05840b28167213537165d28dc3976a36c62e98ba69a330b5c174832699f713a4a5c44a781ea128cb1f432184520c8402784a70c3a4a7c16a84bf2c2133a607f960a845b17f4314979d005208b4a4c4be9a8da2fa25a0c9d31681339e848912b03563f9a4bcc80b12f121e61b5845710f1339620b8afe997b04dc7a181bb038641225ced75117391f9612c87e496972d2c2e98b5699770d041894cb781da020a10cd0cb214e42547e990b72112068410c4b63822e2f62557caaf16c62fb470385d51c2932d630e954a994b5b147e94c8d809e0a3c041408586d602124cec36d0a5e061cad9899c986f51b4aa342d18dd60b425c2cb8522fd2fa6bba94c1026a1dfc9944bdd845a09425edc1170e922f669e5819c97a31d845e7c7d7172b4d9c2d9450b8a1e142c0414b858f0215a455687a509024e625b1cb631c022f6a5b1c5db179d2cf6afc85db0bc62cca548c5d30bae2cc2317c62f1fee45cc0d8909e8c5f18bc0d68a909647109456d4879853e21e49254ab78e7a0f9a558c2c70c12304a557caaf0b9e17242e18e04955f2abc5f385bd17b12abe2e385c117992ab63c097df0f491af635e897895531dfc32f92ce93d3370c4f44aa7810201f42d049e9a69627a470a4aa1865649e4357467f8eb20fdc33f47f387ea1fca3c8d0e928da48ea317d0192199035e180862b04b24ff482f938b01b2035c89a802300ee03ac0a4915b0376441a2a5c76d11de236ca13862f0a961e4254dc1ad1ff92a561bd819107d12a4684f81af1f952a261d8876f0f292a1e0d88ff294e3115caa693f894df049c052944494d301fc9f84a678d6a5b4a51dcca5196e1d7c6f8438585820e146004a35855659ea517c29705260bd2515c0912cd5289606e94c2944300cc072931094330114b5f8491270126960ad858d134a01d24ffcc47188614bc32885f70f6e30b44ff8c30941f34645078c3090ab34d41a08c3e90a717f43b18748801309dc42988190182001c0048854942710bc9fb4a0b81ba5e044df4a0783f2526c0fb4a03893a13ecb4f49f58ec21984777978b26be1e94254817b00dd26f639483d0937718c42da499d917221d43af81271346550c2a049898bee0e2c1c097190c250f4e1e9973c92b31a4c3f1495582ce579a45ac4b5257a4daa41ed2572c611c7625585288c230d04b8a44cb8f6e538a10cc39d04310b364b9875f0a5a) (q (ReplayFast.packedGroup 6 0x3f347e84f1b8e0a044c254807b0a453c46089859e9cdb39b40898e650e0a01ec2cf93cf0ae612a42f585231f9a49147e8872d0fad39b6089870500f6167c25485eb0a464914b11872d085e0d82732c1132c411836306917c997712a42f590ae97073c6c55ace6521da42521b0c361081918762178df704931fa439e9438822b3f6c0d5908882270454382926926ea092478886a30d264ddc3be835f0226561414883650c3a5792089d269022a505c124870526ea3c44252937728921684b46840d085e42ec9c993cf2f463e640898fd505de44bc78d8e6503863a0484a81ab1fbe3fa47dc84f3170514de0f9938a822b1df455a87c7156a4dd429b86a30d26045417d870524d23f549bb9417279e07cc4558e6d19752ad629b81150e0a49a47ea9377282e10bc55a938b115532ee56a8b0115b62c6465d8af4956b505c93491e48a6f2ad412493750d461a4c08a82fb0e0a49a478881131faa4ddc7948537033244ba794c11326ea1a743be87bd03ee14ec7c6876316c640d255ac24926ea1a8c349811505f6505c38292691e22044c7ea9377085e421429bcfc5156a2fd208ac70524d24dd41248f11022a4ddc93494170a6e3ca4931968d08193ca6a0b926926ee14dc9ba86930efa03540138f8d0c3a100420445378efa1ef41ec842f01b2009c01185371f193c4645d85eb1f6d0456382926926ea09247ea8693282e044c26e8f5d2f4604547888a949dfb3bf4794461d8c3a499a08ac1f71e1e42aa089c77d0f7a05bc0a6802b022a044c8cf4fd58be23ede9319880956b3edc7ea9050888b129422297bf2e7e1d8c55a4fc7896a00c27dbd72d035e06b40e58fb6984306bc0d68fd2849309249bb92690e0a535cba9437d8bd6147a124d417236e4dd434e86a30d264f3c3be87bd0e0a3f1c256879d022e30843ea83dd08120be414a867704920df481ac11710a65bd4bae4c218b7230824a7c94f224130869ba86931eba47648db86a3282e10549bb92692f460bec7e68c21206a47962179084a3c305740ab9088a3bf125c24992289f8f46dc9ba86a30d26505c3be8fc70ec21f549af83dd02f6539c2044fc79f8e17ac2dd4fc7a82e46dcbd191d91f9a3f1a8eec15d02c6432a8ecd2692c25471e0e390f69f8f49a454a4e819d0206840cf8fc6a36f46dc2f59269152a46f68a890e9034a40b28dbd2692cbd46be1ec840ca35b5cb48be4eeb9dd6465a8d1d02f232e06ac875519f90a63e328c9d3ed24d9464635186932c3a0be2792cf25231f06ac8074009a2ca415c89a91050012456a8bdc19306f200ba8b9c105022d457690e81ad21d544d68b89105073a456a83ed07d1e1f3c3c874512f838642aa134c22f04d1440e4218845102a2684a4787091f7d43fe0cf81ad228d43c636b82df0d5d439687291ee8a6f14dc4294b7f8db61b845bf4fdf83560e247ef4efd81ce3bf2787d195033e454210cc21921e23c3a87dc1a5034e408a87ac6d705f543c610c819f21db06ac7f750e5a37218b48f350df8dae0ab417c48bb8d2622ea51aca35298a0be21dbc389076d43761d0839d23ed435688d91070732444a866c2e32f054316a5a902ca17b1d843eb496b92d6454285dc32323513fe68ca921b034645427f6cfed1ff245e285cc0f300c9169e03680690b4d42c639e811aa15f29a42d350ab957a2b0c2e88ac0929f055c816894f20f14296141931294b30b9cb8b41c394b2070482581c321ed427ec1791eea13b12a42944ee7a0963fbc4a790f69abf021c773491981da019233cc9192329197633c865d1abe4762848d7a1081d423e860819f2271401e1948e969e8724949ab8f429f8b423c8038fc5035e42ea847d15d1fe206c484c508b897616c2765d6772506008c765508798fa320c639833d192141f65648ac1157e2af49d68acca03f05644ae5007835606b480340b5811e02d2765cecb03ed3fb67f6901f034245127f6c1a31fd93cb683e91629c7b38f479650859576420658685df162141f680681ab217d41b634a86a509d92a565898b0d0ba22c4215dd589152a0aea82ecad506822b6a6afc311236d1366c1b8d5e80b3016426c94b09f131d143a18f88a087069c8964e9f96e23a7a810d10303a644ba7f2d8431ab11dae3b6876b1ad13f4658e8b1f2ade2c624aec39d001109564ae82549f9f129422145a5aab2093a03dc07b00ee1692728c4ad0cf601f42d24cbd9ca232f48794f39a9ae51242d2426b845209aa164c2c9262539ae1748f3892333f9484981a11f9d22ae48c88ab1cd65f0c8454e819fc606ac8464e3d9fa240840d590d49c730e2472546338c6638fc7408e39033e38f2368c6d12b0d364e6c99034a0770a6465b5039963a53e45725035963e2c04572891715b50a7617382ed081a0a7497982709fdb06bc7f64ff99ff206a48964fd99fb206ac8434f1194b23f9478846798cf21972818cbad0c922eaa64ecc9d20330fd42018d12993b32741fe8c7c85fb1a5435382fc9ff7045c1ee981293cf3fec4f34ac78d2a1a9c17d49e795922b1c5608abd13ce2b327fdd193243206b48734ff78d32500a7f3c69330093f367f38fcd21453f9eb9881af035a3f3a7e6d4211ff13d0621781fc9e5b45ec85281b11ff52db63828b6c9d2b3cb47a04b6d9d2a2db2177c49f09110b6e16d82ee9f97193c5d64f1fac5607f24ffc9ff1895) (ReplayFast.packedGroup 6 0x916ac184112c321c340479677250e0b7cb0c9677057a52e4874920923da46c414183891fea3ec48748faf03721c142a39195048a620c9d294d513c613e47ef4245ad925d640b786052242091407f94ad12a1278e0a295a4903b361c4f18dea8e1b560c0dc8547103a13bc38681e31abd1c36386881d88221c14c41441198be5374208434981c2031c40e83488823104462f81e309de560c0dc85471abd39263df819307c60f844db8e490f31357e81690e920f2238c8904c5f8e0a104434c958318be10348749079241247b41ee8937210a4894176830d23620e246164c5f88221c36ac18c5e8d331e043dd935f275e3d749be86930d2a1a6434d85030e1a1204c474c5f9dfa13bc0dc97d5232a41e481691dd1abd26febea894f9dfa3e32471c83d122922eebea8eca8823165cac181b90e0a620428f94f701b603e426397d508220af445d81f10abe24847f491dd040e238c42289a1015a3efc1869026924353f479748bb88220af4382851f098e620407c80db0b2e53dcac181b90a8e07f41ee88bb060210d245dce952faa22ec471905710123ff2471c20711c6210c1418815202e26fc83448bbafaa317a276d1db221a0e6c8e94411ab061c142cb94f7310203e428f97d508221e7426380670f0206e41f884ed1242403465e8ea51d9513b6382851f098e620407c80db0b2e53dcac18547037213b2320d10d0e964302276d7d5129e317a208c7050a3e4df4c4080f90b2e53dc3c0958303721e9c20884132faa40b483c91ed244a0af477944118e661e041ee81f1082215c436b8763200222ec7e484ed25621902857c0ef310142263dd8407211142ae1cd8f66a11345cc0ce50638f7e5062806c7bf07c226dc3a44fc98dae3f242764c6f9d4a40d262fd00d2216418c85f9673267e245262dcc5f0b96170462d4c5f98de16fc62f5051a0a22452842c7051daa38cc2e09870a0fb245441488431e0519063208696a0a320ac41789a110365f8c1a089bea0872c8458685cb162940d63448d4ea0433fec37d84348013459482b80e100113fa682b8ffd1de646027d0c2831f413f56249879e9dcf3b9c88182069fa3438487190890aae27327c4c0e120a93dde82b94b51ff93ce63dd8117011e59dc203819c9e3743c49414ecba18a41e2482c0df01ce418a307c9050c1d3ae675c8a91166617745a44eb996aa2d7c2e88b369cdb52a4ad196292bee12ecc104e6596422c4c71bc5d316210d3e1a8834f010508c638096b7146208c419b4b4b96962d8475c8b5496972d2c75c8e369ca3394473290a30346424a732ce51035a410a728d0d322f2067c8a24d939eee068c76e4cbd9b163044684944d19a132ee35886b7182532764cd913103a644124a7c94f2329279e07793a6933707048e34959a32a40b40d091508faf266ca4e44ff8fae1f643968958822712b4ac3867280b30fec189403da8da4f3c382805909fe044c934962327fe00f40fa98611975044e08984ff0e0a364a27fc05902de5b0c02c926926ea1a4c7ae93ff1396103464e4059822601642728eca853b12b4937405989fe3b2c94c870509fe4f3c7658e5113ce044c732829d00b239b42708cbd1dd603cc9e79677219a3e02765c1131cca03cc3de8ecb1e35279e27f89e72532044c73280f30f7a279c765d2450e721bf43f549e789fe044c732829d00b24f3c2b987051e72394476584e11ede03ccb3b90cd17de279a765c059053a13fc7654f399cca3c6e3828f1a9e23072c0e390409ccb399408987051e22139465d4f119cca044c9e780f509523c4417784f909f627f494c80b29e23044c07a8059279e1ef42548f11248a1bf439c951f30c227f40594f118952044c732829d01ea01649e787052952148c7288fd49d974f3c83e4e65a4d2044c38284ff1b2713941be4a95a11e459227fc29d09fe49a4a0b80590ae64fb476544ff853a49a47878a94853b044c0788179042e016638294ed053a3ce47c480591e22044c7e88e651b264f3c25d84ff0a76199a6c9c7051e224f3c14e8e511fa253b408982ef15ce13947ea405982263f4473287051e224f3c14e8e5129da1ef40fb81f915ce105492286fd0e5a4d9cafb80591f02364c8ae91969f13044c788829d1f123f447328705279e3944a76840d0a76167c33385af0a0a2b9c7eac4e11fbd3996a76842f1cca3d027c4cfd11e2253b408987bd03ee012c573808d1f121bf425d90f12bed3b2e54a91950f2206b490d429d9fa253b4089926915ce07dc14e93750d3a1df43de879d022e3f54089429d82263c443829269095253dcb46859d01ea13947e894ed15ce07dca0b842f053a3b2a7efd0e9247e46548f69079224248d48ef80e70f3d0a76089808f26ea1a74934877d279e1ef40ce8029022e587c3d0829d193b2a5464e921a9fab505c21797609fa35884089870524d212a42f894f69e23044cb1481131fa203d47884fd1a3b25882788d4b903ed3996b118ae697e3038c054411382263c445f885051529044e73281130b3e17acbea4fb9a2a244840dd91949443124c5104fb7a20a077482b4f1b89525d4a736d0bb26e246a25f8ce6d27fe1c140898cbb1cca39b49e785731e3639445f84f29aade3f925f8d2450e5a588c9e78f2927da3c3c7e893af17e13e665508e9697e32db455d8bf120413ca63eb8f289f1b46544a791ec9e53))) (q (ReplayFast.packedGroup 6 0x16cc27184dd1d76165c82c946d0b32151c001800702ae0114860900f23de478c48a80e3092e20bc1658eb5234209ec95891b8800f138c26e8ebb0b2e51b42cc854701ce055c263870520b2001c81790eb035643c2003c0e702ae0114382905909ba3e4c26382851eae3dec7e990e1092e201440187f510ae268444e8829027a001c006800f01560b4c22d82bd068242b4324929f04ba42da7bdc157008a24540d5882f2cda40a27abc0e702ae1c1482c84c709ba3d5c8788fd29eaf0a140738157122a3ad4414849710864aa48144003a8da47847ed910d01c651b43829123022a0a1400188492551000e019881b1db2447c001851f140613bcb1890408007204c01984c709ba02a488e80032cd93a1e3b08f7a93370244a3685990b2e151c4cd9105193a1c1482c8e871fe2449484c8915105620bc4d0881b11523edc06d8efd1eae620426e84ef09f6457c4e691609f6f592c263909d0a3e03bc277960320993a1e8988ffd01ca1b247fe90a7232e24540aa8285105620bc75a8ed91342125c8c6964b2d5246224cdc99b0e0a165c04890590a8e3edc06d80e301ce3bf4c4085291fb63f8427784fb09ba041c8058e8720113ede048946d0e0a165c82c8ab50a8e43147db84c721a53ede7db90bf02ae43c610390ed9086211441489a12c1e04f2869d09d01de07da866c157040d431655a8abaa17f43dc8f090be9f6f3f6c7db8feea17f1c247efc9a12d613ede0ab8107028604f249ac10712692f965f28bfa81233ebc0484f119e223eda27bc98509ed3d8e088945896c3361c20ecd811aa9024620e809102de5692122d195038e4482048c41d09524d1420e82450952086c3829619310616a429484bb00fa3d8c7d893a52a3e139c04886f909f219ec7ef4b57a44a44840ed9078930b26145b085db16ad26162e185cf16bd252e4a58bbd130a2f12473c0df11cd42a60c8917a863b0a2c18e486f82ba21ba1b3c7b72f610a6614c8366a0db02740ce49f58d8e27d2308c6b70c2124d60ab893490bb010c42e490784fe241a77ac15528253b960aa8ef4897b0574772445f897a117a7e4c29304953e363c0987c84d70a241354a638096298a4e1c4c113851e5e366879684eb011c13a4f51895201ba780d3b730c53b8e35a97ae9287038c4a14e558db661aa562cf0103823b8a4c3d195038245424a7d079232a06f48a8441d9f623ebc20e8705129e1e8c9d282450b324d8c2a3946d1586465487491ed247e448491791e1006a0a1424b8ce91052039c02287f4929f3ebc382894f26ca53a420e87a10f461e047bd494f883a1e843c0894f1f6229da4a7cfb1130e09142cc9363083a1e8c2cb8ac32faa40b48ca90e923da48fc071815d050a44844a781c71d6a13ec249923495871e844f84987848a16649b1841d0f421e047d88a770e191076a36841c8d33068472a4641957a2b0c2df8ac48b4b418c0cc44b3977a26144c3423f867227bc5fa91a10c8208fc8e9441d883a16642cb82450e0a1a6439787310f3a104c25993a51d9a135ca7b951f05da43c427790a909f23d447e444b3883a1a642068413055e1d8c122859926c61c147b190af29d2147c26386d705f2169425946998f0216642cb82450e0a1e9c34c80f5274a3b3426b94f709ce32344e184ef1f5e48bc8e791ed1f6200e413b951f01225a947e44699848a16649b187051ec61a6428f4f63a6ca5f545908f61957626fe2ed8b128d3309143c0859926c63e3438290af0d32131c25990630ab626fa34cc4c7033212ca20ec5970e0a4df4294851f01de1a62126c5bf174d090e1268243083a345278dcf631dee3a7471c8f148123024478d4f3f8f7627c62cc8f6089ef2b0c56285c115a10b268c695f123110916122817b1e7e0b24122817b0e0a42bc27b80ef09fa427400a937d0526104c206906d055e27c2164d89f0591203e0fe9701022200ba3cdc1fb03ee156c2af81470d3e1aa2164c705048a05ec25485a905921e843cd880f217e01342ad900d1f623ebc5ed50bfaf4607f2839c4ef1abd203e0bd84a90b521c140fd82c91f623ebc0fb91af13d90b26254937d2c2a14a2122d46d048a203c38284a91d9a135c83994f6848b0b2412284a90b5205e44f142c9901e53741644fe9866a2b9a7e4cfe921d248248f69079246a3f2491742c98f02165c407870505924914a7b50bb9b16350c855c5d71ae50b262cb880f0e0a3b3426b94f7059241ce27e906dabee3ec47d790f085931c142cb880f29ee3b3407a87810b3209140fd81f7009a156c2af8147010609cc1644fe98092010c8394fc982be038450642c989ae1a7c27396b7253607dc38293a50f1206e42b986a91e1e1e7402a8791232a48fc482815d23be0b224f1c9e303ed1aa602681f50462140c34e87488d3f1a7c354850284630f641189826901f51b44074f8da77a41b2779c7630cda1e9a407c245313e203c9b286791bd72c5458985c11641203e3828deb215e147c26384b39dfa45448ca90e920f24824816964b101e12ca765c1551d6937ae2548c5f81f2149a1dbd5f307b610d2122c1b9048a07cc0f78c5f2b0657dc17690e9241247b4890922523620a0c1db4c5fab0609140f281f303de06e42a397d5232a48248f69121244a039c855470dafaa410a208c30d069109161228785248a1c14c41824512561a4cbec8f5d2f45) (q (ReplayFast.packedGroup 6 0x8cc9b293cf309108ce3c087bb0e92051c38286a929d2097208ac001000600340a3855f0122156c026879d0f021c142da87bb0fa21d2426a84dd215e57cc22580cd046600ba007c2952c3a51c49e3400d81220034165800100061e743c0800f03fa0f7404785b50f765d72007c091001a0b2c000879d0f0203a479c85b4801b02442d987050122000400182cb022a131cac181b90a8e003c0064115876e42ba007c09100021e8c16595831d2a000c3ce87810f121c142a3800f022a0eec85781fd07ba1c14a7490af2b060b4c27181b90b6a1eec08b8ffb033a00941a189d7065e18dc381434381ce0d0a1ddc4e30f3a1e049b283b703fa0f742da87bb1ff61c0421a4343868606ac80b900512ba3efa007c4c700021e8c04882cb2b063a5400181b90e0a151c1dd90af1dfa003a1ddc4c72b0606e42a384ef076e3cbc073800e876f12b42cc8509191a138c3ce8781009616d400a84fd0f760a5472497c4801f003c10343478356405a1a1d0cb077642da169d18f21810b2e04880030e0a16d43dd87d1043109761ec87050c5219dc21a86fb263e102210cc1f903ee42bc9b280cf076d003e421884510522684007967321da4102007cfd3122a3f6a001c21100021e743d185990f0212b40488705001e4164271946d000619dc00a8219142e02ac04d86370df653842da93ed03324b4c0044219812200043ce825d193a000400780030e0a12b42cc867704324f3c4a54219a5ee1424646400381221e04000879d28da138c38284ad20b21e8c14a94e90006285c05580950802026c38094e1051e4fb4004ce951e222aec0048bf51e49000e048870529d20004277828f00f21e74a3684ad20b2131c3d185b50f7627c41658efd1d2a086400142c985923b240eb8e66859307040e58e62801f003c2728090801f00043ce8091001e097679f85b4801f00043368599002a3c44000866d0b32005477e86cf0f3a024426e86290cbe003ca3687a30c8209742da9193282e252a12ed27b043102ae50b9704801f00043368599095a005428480831e2225f2006d165214e3ff4882905120ad000e0e182c88003000c04884a9268a1c1482c85472c32620cb2d85a90a5213bc0b784e309ba003c0dc80ab13c63bf40fe83dd001a16d43dd87cf0002157427c97c48157000c0078705310606e404884a92c3214a426e84e30b5205bca1984ef2cb64d1482c854709fa13ecbd9977f04ba0b4c2da87bb2be60f8cc0980fd001a04540558951105e22a47e889cd035640a2006c00d22090b4e55a800d26a909765b6825c801f024438284a90006586429484dd098e16a40b79883286613bcb2d934520b20b4c1a185b526fe4fb44f7800e86871c14254809120b2000cb2d93452c32620c2d4816f05a614a426e84c7286613bc2da937f0386003e5f7800f232d0b4e2548529059713f427184bb0b6a1eec74b94eb08521022164cefd1e5e3b9c7bb425da3de448c8cb90eb01ce41f212ac829108661e2108c5b3012102b6afb967703fd001e2da80908007627c0014005922a242441740038b321e042cb80910e0a151c001855f000a0844a36870520b2131c26e80071dfa460c3648ffd214e465c8b2918d2312415c14284f3018a0b2423881231955001e00a82730e0a42bc27791830d923ff4853919722ca46348c482c901ca11c4003881102be048c8b880ad0526455a108d09d00f23a1c2dd40c58092200c031889d115a0952003c04914190016382859701224164001855f0f0251b42a38005213a147c06d80ef09de1a7c003800103722b0c9af85ba80030314000900f23ce478c1089064818b40bc91b9231042241ea000cf9323be0a14062800102ba3f4c870903704232734043881f0185000602a880700021fd440c88a30186273483840c580aa438c81580ab20ea0574062400fa05e43ac31f907a800f157c34f93650ab61e04bdf8fcf0ec61e9c561879b20c61112002c7050b2e024482c80030abe51b42a384c709c6137400281b9001e097416582111e9e072c0e69065000e476a165c1b91f6a072c0e6907b000e489a108d1df042109760ae91dd1d462b0a108c28501ce01247c994db0fea200c42388111146227412a902921c206ac10880a90b9a0002007c1b91f3a072c0e69075243e001e85780ef09fa3e62002c7050b2e024482c946d09ba3e4c26380030abe166400290c1201e479c8f18f5f02ba06ac0718049124242bc00a84ef04e61932002d46d09ba3e4c2af8599000a40bc8759237246205740d58049091e60a41398343068e0054404907a800b039c27184dd1d7651b47c984c70abe151c8ef8285000a003c00380ab00921fd440188a3113a095481481ab21c1095621f94e508e502ae87181ab2055003e088855b0f0205748ee8ea3001d001e1428006801f1e844f6906317b1001e0738254800b3e4c2af8ab5000a05748ee90951d463f4c87090e313da1c2421f8a9f102242b444f9430800b0a142af91df01ce166400391df229a40ac914870912862044023800500aa227c8e5801528620a248d5400780924c4a001c0910f0251b42cb87050a8e266c001910520b216cc26e8007001b1b240228ffd214e465c8b2918902aa245414280e530d9000e4cd878101221c142d98003000f06e47888a1709c642bc27e80952be621441f185710e665dc2001c0910e0a) (ReplayFast.packedGroup 6 0x1b1c29c85b30a0e362c1db8be70b9a0d921dbc5c30b7e2f121a1cd7f0ae614bc1a18e2917da1d5c2ec8dd90a0e0eda1a1c5c30a5e15cc5fd8757285624bc45e853f0b7e0d0a22dc5db1745112e2ed8ba8888b170421cc5cf174d102e2ed8ba086cb2a5c1b28dd6868711345e285ab0a0e2fcc9ec8bb6865f0d0c19793cc87b32a0449d432f86860cbc18c878107e20f6436385390ec2101c2d9924d0a0e102c3da8c81199235046a28c090ebe0dac3ba852f0bee202c35e43d986860cbc18c83d9087211146688d431a5e362449b875712ea3122222c319065e0d0c1ec84390d1224dc22287570b8234b46678975188d11162e08d7c8873141c344440b8b9642aa1ecc4ef0686172c85d43439ac20c64b2683d90a720d0c2d943d99c3e593419783190ae6104c3658d4f0de61f7c283929d1f9e16ac66e8d7f192a34ec6ce8d9506d614bc3bc85fa877707f41ee81f6876f36cc35f87c5125e22f429f844d08ae16ac712434791e21ae44398930865f0c642068347076e14e42d98d730a0e0cba1dbc319081a14e42d9850718dd0d1e18c834708190d96379851114be1c621a3c5391b1635fc2d985072d150d0e2838d4e865f175c6a14325809a07da191cd791b0a170c5d7431f800250b218cc001285a00046d142e586de0db463c42cb9f5a146452f40658a821ca4c254007a8c640b2000c00100ca622c9ad8e27089a1c147d98a8d2b724d6c2fe85ff0e62001c119805118ca2a7214ec347219509765e987d2847f07f40fd97010ab640345ed421980962462108c04b01da4c649bd91a920763d14013834f05ca12142058e7f123d08360bc92d8813f16d4386406580021c1425494fb0c7a12ec03287bb0da6027c27e8e6b1ee5027e3828001095218f4a7d84bb00ca027c07d820d0952074411985a8841b01ac028926106c9031618c83250d5d027e33a98212891019606295370e0a0004254863d041a0194a7d84bb01f60fc404f804b09f613f4bd9821904660a742d487050cea0ba494e8e6b2de206647da8ac517dd027e38284a90c7a58eca9b89ef29f612ec108809e84671e042cc8f5084331e1c97b8643063e0d9204fc09f067e044c5d9421189021be428140c58e0a0004254863d041a019410880cf289203142d44211b13e07f2106d89f0e0a0004254863d01f60c7497b8065067e0864108936507e23c4410642198e0a0004254863d313e0194a7d84bb2f4616d40fb925b09fa0d7c7d88e6a84230c8c21c84fd2bfa5a4a106c09f17ca044e359968f14b503163c080fb0952012c06240658e0a000425494fb0c7a156c2b0816f0abe01943dd81d10e9254844f5855b0f7615843a484bb0abe044c369978706be0b5c20395f3313e2d8c0fd41d18ec216a2089c11306be101c9b2843480cb00040b7804d13e60a4407d84a91492627c03285b524ca43a490491951c7246c2032d89f0e0a0004254863d02de01344f982910ac2157c3218a4529f612ec27784c701f606e4bc3835f05d20b5c17380652be616d493288ba80cb1cbc7da80650c463e02089c32324c1031627d97b300c9027e36e86db17ed02460eb9052802701340a381f5013d001e39c873115561e9a000c0910002001c254946d0e0a4164713989f018a3ecc72c8eff1e0a125c76180451d42004c713803923c206ac0e39312818b0004003989f0e0a12a47138039277a1a743528547311a4994a9484c71e963ecc77f8ea11f36039c78291df02ba0312003c001277a1ce434e87430d4e17f434a85ff0e621c142a38947146662442569295022632342758789000e04140e895831fea59dc20483dd201a0cd4a7093a71d2a3d2c77f8ec313de0d0c11f41d1800e000438284ad3122251c0488c8d0bfa1a74275810528da1c14c4889470442416431981cfb12a2b5208acc5b18b902ae8ce8307061a417a007c1df03c24102000d89f0001002642690c08007000c00481d103aa4102004d04b03b643da001d06f2236073c8a44001801e000c00080910e0a002425696192d925d64a5c8cfb25de59dc03e816f0d9e18a416f867b0e5a1cbc399982509b5002604885b3001e024408a8a170e0a000400184ad2d9201f433d878702de05ecbac93450d9e16d43e780ab27da066404a809b25a61bec31b8008822b02442d980030e0a000425696c900fa19ec9e7878702de01a4bac96190122003c36785b50f761f3c08b81150d9e611c0ce858507c64a6ca8d97e8822b1e1c1ee9020801f1c140008003095a5b2403e867b0f0e05bcbac9619001e620c84e94ab25ee1be436781150ae21d04803929a822b000c38298832c32427400084ad2d9201f433d86f92956617a007c21100061c14000800f2eb2024436785b50f760862007c00100060832006ca0f31523afa001c705000212b40489059012216cc0008003001a003c0f887810f3a156c04881470abe04548b297d9046504560008003001a003c0f897d90122051c2af855b0f3a1e0408a8233a0c641b41f884e30b6a1eecbe28749232232f475290852f0e40d208ac4c7001e000c00681ef0abe49940dc82d31241003e0078705022a08c6077909c822b003c001800d028e157c048855b009a00043ce870503f60df43c093650d3e08c43a4400f800604540fd800d0abe02442ad80010f3a12b40a387810e0a138c26a84dd0b6a1eec3a4800f0c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341c1fe8d41188e333c6bb82590eee2a62278c7b319b234dc35f84f093db0ff46208cc91a96349c152836f0e9a27b2555cd070ba6341254ec7270e4a35fc393c7271537174c2eb8d3e8e4f5d546a0441b8836333a392ca9b1ae11c8639287210e4e1a342d64a9b8ba2353a506c5d71ac5273e4e786471e0d26f61d5899e903f0db44de435d8e9a0ff41ae47fb8ff6207a449c1871f0d207e5068d6e89b313646d247fb8ff6207c68294ed279e35ac1fe86b31ac635a469f8c45199a061c25c836f1125207e40f89f29503213c6bb481f8ff62a041198a8115362aac54d836f0ef60ff440f833d156a2a7240fcd990bf2207c6ae49eb867a27aa278cd4b18a23664152841709e22a62555c3fd199233545558cd8956b35646ae8aab8e9a213cab59850953b351c6a58d3d0aee55ba54dc3fd0f064cac65f8415152e286c4f5cd5d13d6310a54bd32b082a1e0c65f86b31862245c6394a939a9217446bc4a81a82e105454085d1199e286c6a94a819a7a286c6644a59a426154488a49f18ba635024dcccd71ab6106c50d47fb93e235c46b787fb1c06175c6e447fb8ff6347c2eb8d168ff71fec2eb8ddd19da106c4dc47fb87fa33846e0841b0eea061c3fd4a33925237e466649f193e2353c2e88d7e943f174c6be4a0d9a9a17446be49f39a02174468349f18ba617746a047fb8d661b7496a87fb12761c7c7ac49ed8d7e2a4a4f5c6b30e9a52124dec1272f250d1e2fb834691bf2d849a4926913d51ab61b586ac8c2326f4bb1454b873e237c3084397aef20e5c2a549eb9aca35cc2e88d4293c71be4b8849dd8e7a1ea24ebc5f9135d266e90b855122311dde4ee87768d1b1ee434649838a625c7a4bfc3612179207e3d987570a5a5024a2544d19d02207a16fc6cb05bd0d7626892ea856b0ad41ae495d819e0274407495183622a6a490cf1d1ded247ea36840d1ca124665b88eec91e3435c8be819f228d22ee76a8d84913f466c8b24887804602cc4ac434f819e0d3a439c2652a310b4625a82d0869f1c041a7942290a339a4673484d921607da40fd09b1fe606948934811811e4224b3b4805a9d610d2401c2d322c918fe31f921a8fbf3c7c0fd479b81c2407a3c8d0112186069489d4755884a3342394d6cd26ee53ca38ec4bd1dd2428238ac279050646e2387d16d21460e248aa470d9f02363cc208d9e8e0701fc03b8526845b39c411644438946110a364d2790e2a1c3cb4a42438486283c5da46bd8a0e1bccb1684668d733aa426d434381f61c5c38e41d5a262415c0ea9180837b06f41a1413b873604ea354c0871df516362a784910b19198e685948e88ef198c3bf847727911a2623484670102578a336c3872559193691d91210aa648d2320d195035e40b231fd195035a43a231ec0f5297118de6f38cf3067a3842314c7570eaa1d6465145819826115c60345758aea35442c08d6c8c4751e4a3d8c008bf716f468345ab9ada60ec6a845758afa15d46ae459788362bd22c2cd89162a15762018c888a33249458f8c1b07fe324a239c07f2f3511c69a483d3a32a0d662f3923a8687037c7c5432f8d964bfa11fc23f16e908ce1198d9e864b33e4a918d22863f3f6488042df85be2acc26b86ae8633367c66b83b1191d09064868d07199e09046bd42cba06e0c2485b423f968e2c2419e8afe846760f46ad409781de025a10cd0410612441a106c6f30a05027e66483b1190101be3c0809f0e866164106809f2b16165c04f869d0e6216643c085b3043201bc1654219813e1a74495831f0195084610d8f1a841b027c2da8fae813f027c000820d0422361429c85b30a0e5b345de4211865e083418c957b0f021d842cc8597043208fa106c09f143e165c2cc832f042211c404fc319041a0cbc2cc87810b2e1d8410c957b047e027c7628232813f0c6410687610f020cbcabd85990b2e027c10c823f08e614e42d9850703860f4c106876104660cba11fc7bf077608fc2ad8e8a84230d0c209420d813e5b34197809f064a08442da85990b2e08342ae841306b20d0c65b85188abb141c52c84ef28da16642cb854708260d641a18cb7009a357a108c5b5064a027c19785990b2e08344a5841304220d0c28cc04d12e113ae1bd83df10d911ce3df89f0864b027c18c832f0b32165cabd841306b20d0c65b804d07750c8e3788362813f0004191832f0632027cabd84070ec213ac192423f8f7e08fa192c7bf0649027e197809f041a000444397fe813f0c64225832f0b3200042b9809f05ce0b84a3685b52af64e4c3c8920923625f541c48aee813f0c64197809f08e61ec414596fa89d710ac1af409f865e0c6423982b5085651b4abd90911ede027a239c35f065d0c962cc87810b2e086411f431986325b3419243d392fe16fc4c14357830e0f4a192c319065e165c9b2863c86330c941978319081a14e4b0d81990ec23cfc2cc87810b2e08640e1897d04650c961978319081a14e4b0d85990f02165c3b082190d8e1eec23986f506aa0d5cbe28325010511ce19785392c3616643c085970ec2086436387bb086a07ec38797c486870d641ad8082865f0cbcb66834308e300046c2444b885e5f6221ccd790b7e35221dbd6cd1ab50d0e19780012d9a35e42df93651a910cbe2cc8319065e0d0c1db84391ae50ede2cc8319065e0d0c1b2c5c108950d0e6b083f10686) (ReplayFast.packedGroup 6 0x44a45ac3670032237c039835512fd01ce37c877f2f1601ca1aac5d306aa22d463b485b9af200641b3847d190e1fce4ed89311252239410e86dd0d66605c62389370fdf0cfc385447d91be00641b387ef0a1a1fcc3d9847d1982383c7188759281614c449c447d88fa35c23f9c85b1b461fcc49b833f1c321b6c08947ef91be0d9c00c86f90efe5e2c03988df06ce14341b3885b0fe6267464a87ef1ae12676209835f1c6647523f7c531281624bc37c87b314221fba3f9cc9518aa368c4ed8929043a1fca480c3550ba632121aad40b0ba62402133c3d906aa141c133435588565bac49b87b108260d54921938c92ff174c6b54939925e33f4ba448b5916a24ec3fb89db190911f666e85310d661dec6ce89d719290ce637c85ff25ea099e19c8267302e30ca133cc471af6346ca2740738b1e10ac06787b100e6099c23e81fa920324a410e8ccd116b4c0462247ef99ba1dec3f7485b880632523f7cc950fde36523f9d8171afd11f60c9880f08fa28c21b3ca9d29da0d9c54e8019085e4cac4e588dd1afa35bc6d287b70a62324c6298da11b36336c3a987c38c9e02121b3ca9d29da2a7400c842f2656272c3f988dd06ce216c3e185d11a950d9e1b38d6a90b717446a443679ada34fc3a69815126223943598c451ad2275473a83668f871744359874d0f8624c49908c411a8e0e7c66447f38fe6358a427c405181d1fce217932b1396350450988dd07e235e46bd874d30a224c49908a80845b1d8c11647258d7e301a38fd473289e50f460f46fb95361c921ecc403190d0ce649d87f7287a34b2172c0232df9080e37d83388033182c00c82030dfa4f3c68687e9082a53b49348d051a0e1edc2988d11198a30f46818c7d0ea20ec41b597248407006468a80191a0a0f6400cc8df0c16006417292690b561bf43f1872d276e1fa420a9269210e1a2c491889511ae260c101871e8d17333c5198d5285cb1a2c1728d708ccb0a8c167885b11a2149449c42e58d16237c00c860b0fe60b943dc8c9506da049c4278d3b0b5e5a343328da6909f14c40c391750d1a1dec66e47f39ac21a2e42788df0032182c17287f3116a1da43458c84916b14bc0c38d6d190a1d84b4683f5133a34ac3b3868d22e9224e20492e0909f287c6a847f38ba60b9628682e51af118de1a08c44883727fc62842e585ca358a192c7f91ae90b966a982e50a5a0c92172cd7f12fe5a343b087050f760b94311840924da3df45f496c50a1e17bc45a42e58ee61b744bf8761286e0fc4172841b019e608426185ef03ee564472d8b8288371dcc31b42e582fa0b9420d93508ed75f54395d58312b118de64387f3188d0c966bd95230eda0c9463c83f506da1d4c20d872a8c17182c6838d010ba23412305c01911be182ca76876b109e18dc44981870a5e5e3c46c9325120208cc363930911ba1cb43b384150faa1a341f8835728020a946154901af1e236499281872d9a505c9ba84150d2612dc1f8835728020a9461c48939af25b345198cce909f1dac69e89ed2d9a35223b5d3cf29da1c1401e89a3112627cc50681872f1e2364992876b067a2404628476baf1e23549908cd90ed61a2c66a884f18ed28365068a33867a35ea506ccf719ea4eb467649f39aa6061c6658d5913e63e1c2e88c6093e717446f248938e0a268c9e794ed112627b6664833d1a95224e62b8db91b7a337c4498dba93471d84b4689fb103f53fcb0a85228c17006430588de8f1b175c12046378c6e3542390c78d13451a361fa836d0ebe1a32332c5772f263a6ca368f9e8c6f17446a9460b8c16199431b8cc31bd227b464a87b907ea35fc0c384b90e42207c6d346658ec25a3463386651b9e379c7028cad2fde27aa332cd61192a1d8463394870cca35fc4f5c75f06da061c54b978e8ccb375c64f8dab030e26741b6875f1466260a305c9eb141a199430549eb8cca27cc6db8c991b9627ac6e04665ad1a1d843328d51190a358c695875f07ea0db40c3852f22ea2a5e4ce8a338ece1a32332c5dd0cc9287e2e98d5292ff1d844bf49f39a96174c67149f18ed21dd467749ed9b9e375c6ed8c9f0eda1a2a4f5c7690d15218e425886325bd26e62e98c0c8ccb27c469f435d9a4e1a1c60440198cca0d74934801892a345f481181a1228d01ce380877f2f1601ca45ad76b12a2183223bd265170501ce380847700e629ea3fdd02d243606c48744777a892291200cc01909b1199600c826489e3589417c42659b52287c6b7407384ca1994b88401991be0d74039850d003249a42788d0f198a34446819815125e21dcbd28c7c80331414a7683fd24d20064934877707fa08cc4f5823319962a5c2bb8f288407080c69447779aba314466c841714351c7e69b89831af500666b68ccd188a0064695407386ba237c28680728c17174c120407380e63454039835d11be182c2828d3b287a24a44688d6122ea35fa039c0731a1e26e46b5407386ba237c555807307fa28cc359953280e71dcc2e98505083601ca278c7570e9a34721b4c73506d24ce49f443d98ba6341a1e8c5d3188d01ce1fe83d91afe34ec2988187116a01cc38f83d087b30ff42e98d791a5a0f6496a435d91be1fec54e96cd09b2237420a93090ece4f3ca7696cd0eee341428a83fd1a7e3114278835d1a551dde46e8415279e53b4b66877713e6174428a89ec8eef)) (q (ReplayFast.packedGroup 6 0x26cc09908914720f8c129823490c7079c0f188630ad527b639687330ad5276e87392390a7a48b24ebcc31295e31424e9c2ab111e0be24dcc7692ed926a64d4885a920b13e42b443bd877a24147c4414187360502431c7470a6a218a4a3d84703fa4224b77470f828a0efa2fac13500fa01fc33d89472e5d0ef62fa870f077926c61cd8aa29353027c2eb890c934700d401b90968a4f03bc293471d9dd21c740ad907e901f051cbb0447f8f1e5eaa223d701066608d44078a4308fe111c742488fa8464ad4199486f90de377c447499f84e209bc012807901a910062dc840121be28da4ceca37148642c4017491b923643f2293c4fb0a4d26666808d4b2a463322489c90d0e1a244c6cc8d8d286a365a447c88f22d52646a7f8a26911f057c0b190a0863b531495a888e833b5b1c18e8234803f023c0ce801f12fd21f643e917692ff542451c8147033920fe61a8c6306d620fa4bccc6f217525ce0228043207d24f67698eec92732a1c84d491ba10606ac7eb491182ca28a2487d08d0346426a480c30d20b522d6a60813528da29b4bba4425884a307241fc127107e267a37dc1050df521f686881ab2039218e04783e70339217e68883b1198901066218ccb1aba35640208d5a90971c3471e409f813e352a3f7c135026651b4a0647c380421e142da87c324ca394433c840d1de210bc0fd47c380421e140fc81f7085e3bc42068fec8f631b4c1ae4527893a149a13ac0e104e91db6093870d21cd1bee15786d51fce3fdc35744dba36a4182051c0f30146136a356c72d1bed155693281711d5607fa26cd0cb2286069480b44cba28e43ec86b43a582f616821b0c06731590d7653496b4804300841ae84cb0c1625341d2435d86ba008426c8d6d0996182c4e5836089b30d746b187b71ad6321401087530996182c32283a5085e4f3c9b88ccd1ad21f0c62244cb80420d742aa4367985202946d7435d86ba17141b344c18dde27d21b3c02106ba16f46a0435d8cea006446f8367004210bc9fb94ed0fce237430e92d307e21cb40be93b70996130429898730b5a235443085d106ba31021b3c4d9190a00841b385c50042320426cc4d900420d9c2aacd3f0b7e358a26cc02106ce17140108d4d00420d9ca05892f117a25cc69e43a580422a721b0c6fb1ac50b361b084fe804300843f995a900421fbc1668d6d292a33341d2847d1a090e961d883f51532105c4e988910d5a35a2166c0210fde136416683a52c4501ce0398c46874b00843a987f30afa1db43f783c1082a1ec41b583b11512247448d887d074a3db47b48555121d1ec62de8cce859b1fcc66c836b0f6230641ff82cd1a220a8c42597cb07a90b363f98cd906d61dec217932b1af636643db85f9059a35723d8ccd90f6234441fa884b153253b4628484b912222f44b98d5c8f6310bcab8873d2f81136626c8c8500421fccad384d98fde212c2d5884b0fde00843f99019081a0f042f2859f0aea13648f8940b0f62152a425c47d00411fce23e80188fdf49a401047e59a5202946054623a8f2188c63e47b5b0e235e23d8d3c112e50d2618483488f2f406463e83fd1925008601087970f6217046b147b18042171c3cb46b18a9e155c88b460f8d62183a3cbc0210ed738bc6b8467580422a72192c3251a591916298852f1aa1152e6418d5d0762332a192cc0f190e0c946a945499802049c60544cb991e35e460b8d3514de356a260cd41181e321c6968863188d1096601842517f90f461a08c428043237c265802100310b4680896cf22cd099633c83dd2049091e4cc88748043143401082470a0a0994b62835f07a20b442a487b71b3a325469d8c1d1b4617e41ff835485a3321c6bf8d79181e333c6bb8d2d07fe10943f24247880e0abcaba92d328e23804936946703ce143c339870d297238f2039c85b190e35e46678d7b008235da010c50d00e60084282826507a20d7c2a582d11219008637c85ff0f7e101c15786d5287e51c4700926d0d5e1cb40c881932ba2008495884c1048d152e48696c50a93152c4bf87b10ba634aa168c35f0fe61ed41e0885b190e35e46078d63199e35ecc0b89a906d61d4c1ff9871127a24ec6fa87971e7615244874247805e582432282472dcd01ce37c87bf0ec25a34aba89f515521dfc03996c505a231545fe8c2d189e31146238c3118961ed43ba86b70fdd0b461af86750f6e1dac6d18c8f182e34d41688d8e8ed71b843b5884b18061ec4663484b99761edc3ba89b90f6231fc6958d310fdf0dac1ff85310bee1d744bc47b186821edc0528e4506aa174c1ff8c848ed71edc64a8d3b183a61dc6ca467586be321c6bf8d79181e333c6968d7506d6264442587b50eea61c405285f70eba3ffc42f89110a562f721e8cc5507a231122a5c9b91839132e00c8367022611f6217962287b3193c2a54355814a12d44d843398a0e5b12145c5f90dce132a132c42b019e24dc3d8867505165c243ef411382260992133c5eb0ed5044e08988df06ce0d5428683670032099c2e98c8500320d9c133940b126223942e989011ad624dc35986dd0fdd099e1ec847d04ce0f0442d91f50672104a42dcc87199e0ec46bd4339add60ce223ec47d190d1fce3b989f088fb1fcc6bc4355921a044e46f83670a1a11f442d897f116a0d9c00c86dd06aa10ac49b87b1067e0a2c921938d07e2) (q (ReplayFast.packedGroup 6 0x275cc3a830d20ae06ac7df46ef881a112cb59863d0a0a18ba133c0270042103422580c704e20eec377829d135213ec1338568853b0a748b846ef8042009c20683bb08960fa4bd19701136e034420982af05e65accaf9862f93524822288c5150b710fa60108027081a09c45c18ab51e1d09c6add87ef0e7a5ba45b140278042031c0138593141a17cc5ed832e804f009c1f4863f15de5acc13842cba2e206b486542718042009c22583e915de24340dc97972a2a2a544788519121e0af4157946b13ae0a0c1f6873d0e8e0decc2c885b1352175c9da827109ea07d455581ad059513d60fb808d13390fa601095bb2f2e2d8a1dec50d143d009e01080c7004e1e042c98a87141a17ccb4387ad0f521d8c0a084a1065e5acc0f881ef0c5e5f64199800c865f2ad445541418ce22942013c0272b7618fc01395bb17b5009e0a08797018e008413088f124ca1fbc0fc81f70f0a10d4a4d80ef0662009a130c91f0be5009e93287ef0e7251b42b4849d004e138c2914141818e0504932826105be0504130926517b509860a092650f2e23c20a0c0c7028207e40fe95bb04c22bba16fc5150c7a3f320a0c1b90042151c06385e50f2e05040be95bb1d2a45f48ea911925da60320a0c0212ab605040fb42618a2a58a20a0c90d293604563c68998818f0084063878104c20504037840d15021ea40f181eb022905061308021018e28340a085b505be1e048bf87a903c607ac39a83e885bf53743fd41418f2e098401080c70f12151c0dc8bed23ea47540f181e7050644640a0920e84c300840638a0d0f1206e45f3806f08262a0443782bd17ee5e8c0f785b520f247b4bea83d324124894186828305da0ef208ac7352f51031e01081b9065e031cbde93cf26ca5f6422581eb03da103427a40c7865e3e4408a80210a8e06e413081e303ce126c0f2893923a6444c8fb90cb20d22454070830d105e206c06384ef18bd09861308413081a04541978f9110b20d8401089390a221554bd484d90e7a1d1c16f45119ed63e440f5835d313e317c48292f484c30cbc42c836100420f343cb85190a22078c0f381e503260644ac493dd04c21cf4199899d152d14465f6832e879b24e48fa432f804206e41e6832f2f7a4f3c9b297d9089607c40f997a309eb1e5c275d11920d647d48ea879b013e470c2798a6524290cbe1e6811500420cbc20697a3121a25e449b893922e247dca168001240a179c3aa432f879a0cbc8fa84eb06550cbe1e6832f22e248240d796b3202d0cbe2c2832f121913ae8be85e724362f7490b43cd80420f349b287c2879b24e48b891430342405cc199208865f170442d41158042556c54d80d1081a104c15783cd06c2216408a81e303ce07944db932d09d61444529832f09ea15a2275c9a923a647dc5379068822b0f347c8885906c22a6c20986cb081a0abc01080d12ab604541f7984d0aaa1cf43a2874709d626a426c82dfa9ba607cafa41159536103421583cd03da07ac20980d10372045437985072a6a16dc4ff8a35147904566048a9b081a10ac1e681ed03d63e44010841301a2556c4d48f6b23a641a426c81150612537416f91c10ad21bbc5324c09aa9e0f3654d84130d96103401080d12ab60f34bd19701136e56ec4bc85111812141c2db97d498131bcc283971c879b2a6c20683cd17ef2e0cc198f0e958b46648b843cd804249940fc83bb08560f3254dc0210a8e06e45f38bf703c6079c24d81e515361464b3c8ac5241d2a6e5f38bf703ca126c0f380212ab62164a85932d1536590c2838c090f2e28ac9074c09a65a5b8418e8a9695371b2c010955b1fee3f9c54d929d14552fde5f38bedab8216d44e94be98f2e51ac28c4be78b6a18fcadd8ff897cb485c2f3832a97bb51b45edd6b315dd0d5e1fa82a506ad2f66b438a230f592ef6add8bbc97a716d433c43afa926624c1d7471d8a765c04c2381fd0ad225fc27d849d0e392f1687f81a722612ef6932925b16c52bbe577860c96c749944f983cda8da1fbc1e6856895df30847fe81b1214d2b168fa906b2232408c86b80dd010e0e6c48a8831105e222c40d89072c0a469cac691c29587068c84a49d3a1d245440d3921a936305644d845658aca274a51ac28f2cba28d255ac4e50b712aae82b834922b50f363c383cc955318f4bea4a9d8b6a5f5254dd0db204e06c49074a97822a2a2605591db23720c448324a878b2645fa540c06f22fd29be186811494db13cca474a3da242473c90491ed0f3641e251cc491092a48a251bc2b5142354fc5084a3383ee15a468c9358814703cc051496183ee258428396289457283c486496192c22b9a051c0a32e391d563aa8c48945304d409980772ca5287e1e089a9218e45b40d691f2822b045462d8c6d0bae31c2509c0f5145528462b589ed0e8e28f2506c7810fdd24e642d890d0b820cae6c3940719110b46168971b1271009e39b878726661214357802700560cacb8680d493ff21647c880f130aa615a487c90f035a5caa49cc93922cd1e464d4879085cb04cc172813492030c1c48042dd8f7e5b7cad682dc93eb400c85981ab22b11c763c38484897b12f438e414182b205024f9d2652b7607da178c2f11b3d046e29a837b023527c6abe82bb07d611ecb5b499d805e28dcb1742ad8ad2014451c40cd88f6033419382ad133908d62b585350e8e) (ReplayFast.packedGroup 6 0x4b4c01097d9020a1b543dd82c505c22164b0b80cd03c607944f685690fa60904240950905ae16cc13694eb12724704507911320d20c4486e8c3a8483008401386d5058a0104bec92d30569033601080270daa0b141709617008209041b08f9110b25f6408287bb07d257d40a281ff0ad203344bc42e180420104bec80270daa0b14ba6827125a60ad429d950905ae00344ae982085af24e48fb427192722b12130d0cb202e444c47190688483126c2aa40f38bde46f2020c0270daa03cc020802103d617bc3e9989f13d9045601a803921c103ce013804103ce51c40f581050daa1eec01082c52c2e27b43e985b301e64d9440240f38042009c36a82c50082585c7c881eb01e61e149e797dc81e7009c36a8021008207ac162961713da1f4c2d995c103ce13941384041804e1b54010826100e601042039471032603cc72d87d880e71e042c994288083098420a802100824d9421a850d00424d944868241210e08cc4dc92d51276493c49189f9198a3444681872306d65d1c7f24041882a008408a97bd279e556c3c287ef210e01cc0209087013e152c4eb835710bd045608a890c84c3105401381050daa1eec01082c504c2112c2039471287e0abc93687d903e21cccbd985b308d625e4a4b969d12250b163c08761096e01bc3d442b5903a24342e5899884c3009c08287bb004209849b2949b086a53ac4f985b315523c3a130c021004e03dc4bc87852f7a4f3caad87ef210e01cc1308041a196049c0204261865616fc04f41a3a41643ac1c491b2833b0e848e040f78f021d843d4806f172a42f2079d5bb15dd031e06395652261031e0d181af1fdd028e2048623145223c202ed1712286068480b40278042009c051804d028a067402e8593148a1eb202ec02104c2112c0ce80a324ca013401380c703c607acbd4984d0e7a03cc02e83df01ee09c64d484d881ef42d42f88a4281e7098405180c703d607a40f1802701ee0084225926513e22fa41f5878d0f21031e01380f308260b9c0108261089606740519265018e26a4bea82678a0a16e2079c0a324ca2bbc31f96b3004e028c9328aef01e609843c6863f018e008422587bf033a3a7c1f689a90e7a1d1c2f584e50fd61434953856684c3028c13081e3081a067493285ef13a5098601080a3028e4994206879711e25d84306419d814649940108145004e4abc0ce841305ce2a720cec0270042028c0a292af24ca0b12051c0270042151c0dc80a3033a0984206805d0896099c543841104ce17bc051426784c20084206844b150216d449c920884c306740518261004e008415a827104ce17b427882af260d09c6a6f957b08565e5cac4938d032609c215ac0a30f2e0ad4165c5ef24350ad601380a304c20084a6f957b26e645fc1e6419dab82028e130802700420ad41658a8701460344206841308960eec17382d705d20b8414e83af2be626a2051c02105962a1c15a8261004e0cbc3df844b018e2bbc31f82e52d8e03cc3c68519075e0bac05189a90e024b1c035835b0322064c67d89c3215200bc0ce93dc86b7545408d83ed0e7a13d2197c2b50f2e0b92165c2b5004e0084165840d08262a0422582e705bf24e414e42cb858a0ad60138bbd0041098615a850d0042098415a8a872ab617bc317426784ce1fea130c2b5004e098416f81930596104c1dd835306b6143406a42cb80420ad40138bbd150e556c16583bc85bf008415a8027177a2a1caad89610cf2134437785b884c3008401382b5177a103413082df0597144415a4261881a00845de832f04c10ad60108027056a2834540917f2af60b1215ac0212ab6009c2a381b905961d5415a805d07d207942da920920e626a21f4c93909b10ad63aa8361004e55ec42c80f700421f0c15a83e9146d1f0e010955b0f2e0f323aac2cb0042556c01380c70eaa104c17397d51352141c2db47558042556c57780f305ca1e5c28c878d05d60b8c4b095d10ddf141c4d442e595de18fcb5988f08597009c7868021004e0b2c068840d08260eec1a9946d0fde15a439c8d1905c90b2e010802728da1fbc2b487370e721e1c16587970a320abc40042cba2fa2f948fa42c58b6a18fa063c2cb158a0a747b791f4804f008406380270426085416287810b262a1c5ec96870f5a1ea40f181e903d63bcc33884a10e6a5f6419997a9081a1e5c006920e858b009c37782c50eaa49940f191bc8eab0b143aa840d00421bbc22580270a8e06e4ae08411a41226a427791bd03ca357a162c755081a00843778413057a112c01381b905da1f0c0f481eb24120b144d484ef23da41e420892248f871d5420982f305da103401086ef055e112c06880c7004e0854ae087c3075e627c01085e50a8e06e42b496ad2f1a14144d492052196444c8fc91fd01fe12542a647c38042031c3778755081a112c286862e8f3761d44eb4755804e1d5493281e30dde274a3aac027018e1d5437782670f36126c3fd479bab82274a133c021042a627c3c6826703ce2adc431478d855e4f523aac6ef0f2e486a377c0270bde031a2b2cda519260ec466d44f184ce0fa60f381932b120f9c138c73d0559099e2b480511421009e01080c7004e103420982af07d2099c2c98a870be65a1c3d685b9028a5acc28b86d709e1099e01383e92f460084063840d082609c413381ef0dde200c95d829d0aca)))) (q (q (ReplayFast.packedGroup 6 0x85407681eb03c6271c35587352f5202ca079c0272dc6007a006c021004e03a400f817701e253c42c980ed03d6078c0f49393138e2644bec86ab06661cd4bd48797081a17bc006920c81db1e042b489ed0ad6014455687c881a30aec0c9802e8143240426d40418ed255543ca401f804e007c01080410b260f02020c021004e007c02083c100de1e845e74041803e00840748593141a01bc31f802101d2007c2c985b4803f009c010801f052e1c3c4f6856900a201042f980fb2a06127404180a10f7616bc1e087810f4a0a6438b960d2f1902860108027003e0a5c387856900a2010407d849d010617cc4f680e90f021e942b587170b7214cca2484e309aa5a9415b40418042009c00f82970e1e15a402889ed014203b412087bb01d21e043d2856b05321d0c29984b72a1a01040f98095128e422492697db046901060fc925b146651da00fc027004203a402085f301e6012c077801f0b5e3e3414d84ab12921c3c7ad84fb0f5e148caed8eee803f03cc02085f3004203a43c0801f01a207cc04a81ef055a066ca81871d2b1203dc20940d181e601042f98021004e03a4506801f115618cc068840d08260abc07b814503ea271c1f787350d5503de025878113da15a42b586ab0b7214cc20084d52a1a0b6a079c0410be61794010802701d228343c08789003e151c07987610b5e3e3414d84ab0e1e2134aa985690ad6540c29996a501ee0eecb0a926d0faa18c45c295da81ef3e4c25e87bb1dfa5f1436386d50fa21b343118fc5094221f44b989f5203609dcbcc40f3808217cc010802701d228343c0801f01ee09840a3814503e258544e388f513225f64355927f0e5e1ccc39a856701e6064c2dc851509c6111c1f18aee84c317cc3c089ed0ad2066c2b581fd2a061aac2dc85332d4a138c26a8beb2f8903de02085f30042009c0748a0d003e22ac0fd884d081a104c14983db05f2138c2dc40418042009c0748a0d0f02007c050804b153a1d843d2829b0e1e15a42b58aad0e8e1d0c29980f7008207cc04a82ad211225fcb0a82b904c20f4c79693af0a7219dc15988ba84c354343dd87d10b660c9c8c383352fd1010601080e90f02007c02040a1804203a45068781003e009c05082410f761d843d2829b0e1e15a42b581fd0e8614cc07b83dd019a1b54b5297c4848303a40108a0d003e2a72050c021141a1e0400f8027109a0a6c3d2876117a5007e013802104c20f04b0a967729721b5c050801f09ca17ca050c781011e07bc0f989ed0ad215ac15687a50e821d0c299950905725624a8683271ede461c7f4401f8042098401383c12c2a098c3c0817d01420eac13683d30b0a007c12097a31ede0eec0a289910666197441f8c2e848309840138021048218fc136c3c12c2a16d4131d6770f021d84408943684c3009c01083c104c617cc2729629109a0a6c13042638482098c78784e52c51098e010802704820f043c0884d05361e943b08bf684c33e3455a4241a982009a07bcb951f9903ce2068aee81d30f0401340b3881a1e5cae084ca80e349b403840b1a8e250fc96981f113d902b61dd926c814726e4486404180421fbc5c14027804e00842a381b9008202b403980a32b8202c40f181e703ca59e4bec80b3135213bc2f78d5e816717bc90440b1814602b4ae08041016203cc2829462816302b405195c101e6028c0108027015a01cc02094631126112c12040a38042009c05680730082028cadd890315de0a7420480cd08964aec13680b3019e14341af880313ae02c421240b3814601040108027015a56ec4818aef0812064c0669701032228b4039844b04da5f543e783e10f760eec0a285630a1a142c059870104c628c2059c29d06be200c3cd854913ae02c61a083188147009c056804101462e0c78785af2d89028e0568021004e01040518073145227cc5b1805d019e26a2056c027004203dc0598021015a4d9427780410a8e06e405881e309360794b3c893904c102c605983611f22216401080ad26ca010401395c12c2e0fa419c95f50f6205144f680b08167009c01080f7004202b49b28041016656ec48182de819b0f7420440b3804202b49b2827124ca51b44f984fb0ad102b6013802101ee02cc056802103ce0332056c021016657041b08f9110b2010407497d907d203c4afa8145015903a6059802700820084ae0961703d627b45e7840908960fa4a3186d325b61f4a059c02101660336bec89788167009c01080f7016607cc0f88041004206e44bc97bd279e556c225835f0812188c27540b38082009c01080a301ee02ca051c0210f0a112c3f780a3170502ce0208271145226a402e4041804e008436a80412fb24b4c066807301d2084c15a80b303c617bc3e9986513da16441a782d681670334013804125a60ad407482152b82008403997d9020a1eec2f782d7304253ac8de84c301650b5e5159224856b009c066802100e60104bec862f019a17bc07442418b5e18ba074c021004e033436a804125a65f6408287bb2e9a090407482b5028e5d84c0992bb0e02003215ac0cd004e03a428280412e9a008496997d903fa6024b14800d257503a6013804125a60334ba682410a76008403997d904da203c0fe80e92c522b9c97093b705560b9cc1697b313da127c52e8873090909b64d4829c848307ec5c18f0f0b5e58a2066c0270082) (q (ReplayFast.packedGroup 6 0x1a7434a87191dfe60d47d98fa70bce2282009c173017a00e406580b9020a62240298df301a6004c74780e900d9004e065810502e602f405c87390d3a1d0c398821b08121f8c006900d002503a6074821a819705cc2da4039817a05cc16e80f300a6389c01c87390d3a1d0c3a286950e621f8c16087190352032c79e8ea11f6639647b584971e0a228407281a502be173c2e585c71dc2490479a8047100e4c4440c882f2c62245473c8a631d8503ce05e817301a7014c14c406d80a617f42ff8aeb15da2bc4569806d0c960b1a05ec0d305ba02f49ad948b01e5004e353874507de410c27b8b4b216a004c08d8a2c817b034cc4580bd1c4e11342fe935b05be2a34c498aea817b05cc069805305b60b7cc5780bc81a705cc34e869501a609c438c812904a22b1c07a84e5213a0842138c6950e62014c39c87430d4e1d14711987f052a0bdc78c8f3d1efa0e147b540d384e205cc069986f05810b760b980d284e3014cc3f829504e20414adf986f039d09c60b9827082533ecc0298e27089a17f42ff8a8d025232ca163cf17058e395a16dc0fb09522922128c5fd0c060942160c0530d3a1a5438c8b6a85333e4442c985484e3014cc3f82950d4e1a54c1982f9082505ce2f582710a1a5a1434e87390fc605ca138c053053108460298e27089a5684a4980530bfa17fc6f680530bfa17fc6f741ad852e52420d3c3fb104d01b67138f090c123de2029c06d0e721cc4029935b0f4d03ce17e81a680a701b430185ff2b260a5c07987a302f6014c39c873101f63d4452e85ff18ca25ba0d3ce270bfa3df47d98e5915623c62094cf7d1d420e2c78c406d835a01b407980530e721cc43d395ad28da3aca036c1ad01e61e8c0368e21034d01b60d6806d0d4e1a5409484e505f603cc39c87450bfa180c39887d50f4e613c1389583042109c634a86a705f63a3c1618c0080db06b435386950252139417d80f30f4601b2108c3ed0fae3df20d3c6a70d2a0bdc713844d0bfa3dd47a38fab1e2a3e3c160406d834e01b20d6c1ad1f5d06c65a18b6508ae2ca20d6c0f300de1ce439881ad02ea53040d885eb01e501be2c9806e8363168425687a6835b1ce439881ad0f4e56b40d6805331262b920d4c1a900db1a9c34a82f91c4e11342fe806c835b03cc2f5806f09520e92079d8a105b603ca0d4ce27089a1ce43a1873f0bfa1cc41498f548253014c0d640f39f5e06a4082812901a6014c39c86030e623f243d2935b01e506b671385fd2b6d06a609485b4834f180c7e44129b142014c71387390bfa17fc39887a514c2069c9cc816d0a1a1454a8181291f2e2c945a684571671069e02987390bfa17fc39887a514c20a6c9cc850d0a3a2934094803f310e3e5c4b340f39c4e1134ad0989515ad014e079989f01e6069c0d681a9035a069c079805301a6560c16e41ad81e6069c0ba84a900a601bc2d041a7842206c40d396b31eea3bdc0d68e9c842303cc02984a900de0bac1d2827101ea2484977800d04210bae17586330bfe1804079805300de199c34e86a526ea032c4f48aaf0a065e1c02581f3136e283c72742eb8bfe03cc029806f09521a7472d80b3011a27f20d4d58303510b767238ef685b71ce439887a505364eca079c7390d3a1cc49ba87a50f52298414d80f32a065a144e2803e81e7014c0798053155d034ec1980b9820a56fa029c0d30be2014c0699583017217ac16d41738e4e032a069c0530e7217f42ff87310f4a1ea4530829b02e64e64bf98a4c80a73ebc2f585ef017206c439c85fd0bfe1cc43d287a914c24d6c14d93990a1a1474b428129007e3e5c06981050e721cc43d286030bfa613c0298f19184e378411e8ca081a71ce439887a50f520a6c5048412817302e42f882eb0172167406981310046560c93285930bca1a74a51968d26ea044c7dc8dc481a70bac05c83191242240c0828593011e166c2ce85e51c4e1ce434e85fd0e624dd408980f50c7a3b142828a4f2172034c16e87a71f560a4c78c86091f750b760cc89030d3a1a9435386951e4e0cdc16e93ed0cba3c8218cc5f101710bae2f580b981721ce439882eb2c86277c3d242eb8be65acc05cc5e50e721a743a1873126ea1e943d4829b05d603c40bb80b91446159c089928e85d70bac07a84e5017216e20d3c91916e23b1c0d38e8281735a3408280b885d71ce42fe85ff0e621e943d484ab053603d49cc8515167e4a8c49041a99da624f471f81a91d8d0b6e16d8ef685d3003410b42e587f21992170cd931df101b65469895182501ae036806b30a90b7e77f8ea1033e06ac7708f6f1cb10b6e34c8eda85af50445c1417f830205fc68342bb9762603c5d142b9a8ba3bd20ced0d50736067215bc4dd0b7503de12180f683ab1c348d141c98e2a3a620dfc1d5039206fc82542b59fce0bd47fb886b049d009e013913c85672e045d883b117150ac63e8856e853317f42ff86730e1a3eca0d8c9631c7e3bb40d88e8284ef190490d42719e463bda136c025003a008c158886c84c7061c5d34261893a02ca120c6cb0de203d4b8e4235a392437488d41f9801a086c5c1419b91e22f1456190a681ef460486d819f2291031e272851e816713945594027a2d606848094021818e254200fcdf125a2094a006c021004e007c0bb80e9001a03cc4e38f8c801b00840748027003e05dc00680f30b26) (ReplayFast.packedGroup 6 0x99c2f280190f0a5f642dc851309ca5f740f8847684cf53b42f2926926ca1fcc58e8357069d06a604a96aa832753b49e789cb085e112c30e8df72c462374b5981930e5a5aac7a087df2b2201fc03e85590cf61374bbf81a903ab0d5c56d41a980fe01f433d81d482a314440a8416d8bf21b9415286bf09620f0c340415182a2099c0db93cf058e05b45678ac915962b3436d86b30c9e55a40d4416d858e0e14bfe8b1102da177c1e64385a6ca0e121e6caf71c822c0a1a7cae315c22b7456f82db15b1054613381b7279e054428d955b2d9a14342449081157e2b245608acd157a15dc236415184ce06dc9868adb279e05441ab416d96ba176459a4151836e099c1a793cf157632743de877d24d205442dc8513079a4b040b69686879b12141f5802b273d0ed65a88afb16720cf4583434f8332099c0db930d13ce0d3caad85a31e222aea1a7c1b704ce4c3456d93cf069e0d5e58f8af516322c6c7158b1c869f099c55d81b726ea505c1ee96b304ce09b47f38693069e4c344f393cf0b36156426e95592f3a25143d693a11e8646b21a7d30d13ce4f3c286850524d24d942d18f11159e2b245658acd076a2b0218cc6b114b10b1e3be87c684db03ec394426784da099cc1f426d84da06642dc84e5081a0082136c31904ce06dc9e7930d26d216e426e84d50a26145427184e504da0b1c20093cf0bfa0d3a163c477038509b698693cf058e5f641e6834f06ae16742e8826c858f4f3c97484850f7a4fb41f2840b0fc217fc16383c1056656ec16845ffa79e5f7496097b724ca01f4399867b2b0e212a2fecba10b8f17445d2459d978617445eb431984ce06dc9bb936926ea1a8ca0b96cd0efa4f3c3de85b90a2e144c27287290b4e0c64374859d170516965d68b8b04b22df218cc1510632046c2d28b828b4f22d409a876300fa19dc4d945a5a7da56ec87a8fc5123621f45fa855117a90c6618c81c282a31cecab6814f02a21eb4429894486334fb476090f5235a213c2ea831888031e1423b97dc876b395416d8b8c84db2f543a686b316fe605449888e51f961c1a0dbc26d036e35f2198d3a71e210b1e2d18f10853b4da41988548836f144413685e5058e16e426e850509ca06dc14e8b5b12da25a459d8b5f16662d7435986dd03521da4498892f11ca236c38594a50bc60a14327865716b21e1c3f78ae9147e0ed47c2429d84da0b1c2dc84e5036e0f0442d829d2b7601720dbcb13001a28342828b8315de10049f6898b036d16760889317273e4a122cdc401262e3c42163c26d0bca16e428282c716922d7c2ee8b32858f044c1638d7e880303bc9bc426d880216e428283e91641004e009826c8b0b004c509401f8026007a120c013048115c600986b88adf004c36440c5802603122b1c0130b49052e009814a8aab004c7cc44bf802612fa2a4c01315410c86009832089eb004cc0944eb802629da26dc0132ca910a6009842885ab004c16a40978026025a269c01330ad133e00992f48997004cbba409b8026026a25ec01329d5128600996d888d7004caf9431b80260c6a08bc013022d111e00995208887004ca8f443580265492213c0130f31109600994d48833004c74b410f8026043a208c0132539102e00986ae8807004c3a44401880216e4282800d0bae102a200c5b907f314140068d4f0bb22ed21f5d28526a50fa62eb8b0c87c72c8c57a43df8d16341a1ebc3b114e50f4612c91c486af0d5c5e043cd8372168c9c589ee877b175c5d041b7801a2e9a0d9c1b70366038c48842c7877a35e45d38bc90bc21d5c16343bd8bb6174c5d243af8832286a1cbc18117110e165888b130baa2aea1b0c6b30d7e2ca21adc7690eea2bf21abcbbf17862eec16d8b8e869f2f345c98bdf17c20b6c5f14337814a133a138c1b904e235fc2ea8d70865f04cc09a802b065d0cd670d85d51c1d0cbe03f84608657109cabb417f82fe098e1318b98864f2c74580952315e90346ac480d082e705cc5d14319981a10146b742fd8bb62432138c2711b890be6393968085d724c4459838e85bf52249ca42dd830e184216dc74d302a24bc46d87b30db6193c1cb89d4858f1eac67642c583022e72160c5e50226272c00c429985322d542ea8b5e8533176c2f08b4884e3176c2f08d6284a30cf457a423b821a2bfa108cd5d024e32420e7c3d715e906fe1e88c0a835b18dc60641a9b02a1d5c3a68b44812306fc0d48091225506a60e081cb208d069658e8b0f15ea0cf45804173976215dc5d2415ba1ae485c8be914704764842094c73513b9046e5d984031701041621d97a881e701cc16240e98e2e1dda069c0dd0d51032e2f89536817b134c22140b993da2e12036c75d131101ae0b2895280bf056c50c40538e661f22028c4a91e01013e0738fa080732cac22b8b6680273ebc0098069009e019c02f80390025013e009817300d900e6c43805300d60144027804d0bfe00e2036c05300d60144027804d0e721d0c2fe85ff30b2169c7cb8a8b14fe2a0c542864b2b9e33aa01ccf973175004e01c801302e63c340298039002606b403680b902e6014c73e98af1b0d01b69ad8039802600e40b9954e807301b401c40b9802605cc02987390e86167c9a2849f24ca15c2036c0cb00a617fc2fe867301721ce498481050c06613c0e7801302e61ce43f7800d155d00e6009817300a6))) (q (ReplayFast.packedGroup 6 0x17542ef8dd48327176c2f08e02832346040e3911a82e717ac01041518d961042042c085177217445e34141999e311c4468d768163128493c932c815b30f4618833d18a10266960849d2d064d04bee40858baa17646db403183121d5c1b683f70f8a00c4494868f283d00a63248084804f003458940218042009c58940218042054401380290132556cb6688dd0a1a10bc05883b4813316bc0568099034902c658e85d1079902b62d787610efa49a44fd87a50ab2271a04cd4ed085e112c30e9623032206a42ac814d1e8100fe04c840a805305440108027005200fc058823f0a1a02b475c403f8052009c19381410052009c01081510b5e38dc039878129fe554c1f480730f0253fc7c6829b0f76143c28589c3007e3d6ca0680b9140e5a9436684f48283009c59040298052009c5908027016314341f440ad89823e3428d850d02821122014c027004205442d78029161608ec05686d501624b4c1579471080e18f421595d105f65124148850b152102b65878b1b0a5e12d43db86dd07820d6c57a8ae5163a2b54a9783b10ebe0dac58b8f691c122032014c027004205442d78e6500e63e34a7f9615138e148c0a28f5b0172118c0564027801a00860a88021004e00a2086c2412d8900a60148d07058e1a2a014c029161e2c041638251163900a62d780292ffa19140868b8117162e645d18ba50ebe0fd41b6877b1199043616385d50b5500a6bfe8267173d009e0a880210b5e064c0138b13174e075436396c5190e303c1928d531a5a049c3b280a50051009e0138abb02a2008401381932ab61754588402782a200842d781d503265b14aad810d0d8e2e8c5cf81b70c421d9418c83c1056605cc013410daab606040ea81b3021a08b4133c5d51a5508b60c084b5014a5c8c46a88b3066e0e3c19785d51acd06ce2ea8d508327064c58985af0326075455d8b1b16162b5457a81b3261a2b6a0d9c4b50d6a1edc1a082a1084623e49e78b18832706cc5d385af03aa06cc6a98c0f190e0c9469681270d9a1d940528192836716bc0d98ba3045a1edc0ea8baf17022e7c09383ff014a06dc366876506324c145fa835f16fa0d547228a291d1108b60ea8b78836706cc0c085af021a08b42ec85d51a4e4d94695422d830212d4b9180a50d864afa086c52f03aa3004603972311aa234c45988bd10ee099c086844d24da5eec1f8823718060dacc2541b38b5e07546ad8c0b1a521f9464183ff096a06cc45b88650d0e4c3462141b38d6e1332010c151004208b40d98b1302a2008411681b31576176c59041b383662e9c0d98d7f0bc614346a041b38b5e09b45da8ba317322e7c2f281b284db176c2d78d3b1ac214bc0c0972311a622f443b834f1986325409385411a2a09b46d3434f9ac214bc3b0863107e2345464a850d13d6353a136c7210d1908b60a88021045a3d840a88021045a16bc136834f1a5a2e9c11685af03aa1b1c64381270bc6143461280a50ff2374c3b28192869f00840a8822d0bb6175c1a3c50d17410cbe363926d0eca0c641f896c51fd614f4a22426d88b6354a116c5af045a2b441368b5e86334ba4aac96f884db17642868b36845b07545da8d611afe08b469d402182a200841368f6104da16bc2f2831917322e9c5d18b9f0367061c8ba852f11a6236445e88411702381c1fa81270ebe1a3422985410ed21dcc0d943198bb6341c6bc8d5308420c646bd863b1276493caa08c868633341c2108c8707ea0db4aa085e11122358c43b89bd00e509b659085af1a762ed46b08d7f1a2a319cbe388d9264a4fbc66e402180423d84136423b84762dd2136cb210043054401085af1a7609b469641d5880e0752136c5af0047176c5cf402182a200842d78023080e1f3c3e88ba7181e354c6438325014a049c0c9c5af032600a618c80292ab204cc1364319adda5be419792e904db3f0c0e08fc0804749b40ea83248043008c0a885af00421f3c203826d0bb62e8c3dd8b79170206dc05281270ba62e94652832f0bea4dfa136c151080e0fc42ed8ba3170206dc2e98ba51f1a01cc32f83ab175a17e43b8946906d62e2a133c52f066e381c600402182da56ec01041d5adba1b5415794712ba227dc03c82912d3106de5d58b790ff22e02086cc010b02381a011c1511afe099c6b0802317f204345cb4023896a0604b9188d51166008c20381d480470604b9188d3117a235425a926d004606dc0c0972311a622f4936802311aa22cc25a8c1d071e32e2133cd61176a55d4116c4b503025c8c46a88b303ab4e5c60e41b78daa0abc9ae8cb88047049c4ec8d94804300840cd8e5b004604ca0c9d6b328e25b120b6cbdb0335056e0c08187173505462f281b7279e0544a76819302b6556c286851500322b6c58f87b315ea2c345808b19161605b4588415b836e0544a7693cf069e07540db93cf02a2064c2f28789282e4dd413686a3045a1ba40f892650b721374272840d21ea1f5c0ad422d836e4dd43518693282e0544a7693cf04da1df43c4834f0326099c3de85e5070a2b6c1b084dd0a26139420685a721ea1f5c1168347063207c40ad434796a62cc45a48b07068e2d321b0c1b702a253b41a78adb26ea1b649e7819304ce0d821c2c49d04490d8658f8af5161a2c0458c8b0f16162c443d983610ef20dbc25882a50bf214b43ab9556869f06dc9e781510326) (q (ReplayFast.packedGroup 6 0xb4a02bc0bb001205f40fb926502fa00248b280df0372430454a8057104601fe4228f0280af4304004916502ba05f454a81bd00124594860817d152a037c0dc8f03218200248b2815d02fa2a54bbe80bb00ae10540fd4057801205f454a81b9011643040808843106a063c25c8057031a0a9442289a10dda13bc8b2801d1e9a3d2427991e723da0984807870929de1b0c96283f280fb06e478140578012015c0be80bb03ed01e615e82ed29de403a02bd265001245944e48815108605f406f81b921822a5478140098012627c8f440098a2244340dc801d0aa2002489c81e520ca015c0b890c1122a20ac41789a1103601e403f900e80f306e400e808701ba58c42778473098e003405440578012015c89c40098a2244342a881b90a22443408380751056208c07c817d0ae6007411094f11f22553c8e980092182255ca6695e923da475474691a109ba382ca4f84730de60ac438c40578936079c8ed81e520ca144488685510ae6015486080ff01f215040418f31065e46e419983111355015600e807900fa088402a913900ae45948f680b30102430401a91e902ce02d41398079037200742f38a1d027607bc83280df041e211c42496bb2bae47bc8f1844109ba55143348e0a8277015c8f491650bce04ec05983ab003a13b4668413b81024304059805723d2059c02a91390372079c0f881f322ca44348f690650aa2179c06f8ce910525acc42182d30411020602a94832271015e03e8079003a08848b280552272015c88680b323da560c860816300fa02040dc801d2d66403c169846d2551015e02a9139016a044402b40558276015427291ec82770154263817d016606e4807841122ca227c0b1870913422114954405582fa02d4059827300f202040dc801d1e9e062c02a9065082245940b180df0a420cec277900f113e58c401984cd1032205c2f3880723da47a4a36813a86773b3455984f909a5062e05a801d140504eeb5090c123c60404a8340b5a3da02d400e85b2816b47b405980b522ca1444886815909ca403c01984c723ce0eac03e80810372007426e91e3091e10fc19d9139020e11dc06e906503da476c2ab813b031620ac277889d18be116425381351d19129e03e8081154e16a4bd986710f021e9a23bc48f009209cc00e9311105e57ac09e91e90a8e2a9a19dc0b30a2244340ac83ab04e606e40f281e720ca13b406e885d09e60cea05ac4e5201e00cc26391e7009202cc139807d0372058c07184dd23c6123c4a19139025e43041698fa2816715b4040801d016a02cc8f640b5a3a615b42238081003a06e42089165016a41648f640b589de0a4c14d909f23c6166c8d0803700f2020403e8a272372011c8f78273003a1c1428386f32b3602d423b945722724194a4788191136229c40396010cb6055c0b291e70f12443475691e8888f007425393a50de6111a2cdd1ef003a125c24991e323ce129c9d284410d7915b68e984110ada16068b282d32526227a2b6d1d30822459480780e30526468401b8079010201f451391b9008e0a6c8f78273037215b48f48581092e124c8f191e70882007414d829300fa02042d487a12ce116060dc827323a601e4040807d144e46e40238293234200dc2089165201e038c989916502ae0574259910c8adb05942b1c4990bce5982208c01d10b1002600e8f4f082200222a0d0c1091a12a4251849d23d2478c74691e702c210fc279854f08de22944118539801a04aa28dc7810f524004b434511803a05acb5a450f898e16ca27ac01d0435133606f866311cd1306ab980c289674994860401d803a47b2250c2871db111de07180df201e515c832401d803a17ac8f4401d803a443402685730bde00820d7c11103c64faa00ec5e5026e11dc8b291ed032a17ac8f4855109420084025801d065e396c4c0900f003206bc1dd91d4894311dc8f685eb23d21544010832f12cd11de2f791ec88db3ac4421446381be0054832444987ee2c020cac195038e44320cac1b9039607040e690652272476ca08844902224e7c04a90c123a606541ee91d5070e2b92224cf4f2822110c16944479e9e03d427084d280ff01fc7a78411a3da004e72d95bf20b202cc3658012880303fca69838910f50fae2a8911087cb12cc4a543cd801a2b921e1c8c31c6909a637c92f708164bc413443b5801a2c8204cc0990b260ed435583c30f5a05dc00689ed2c6a4e4c0f581e9066617bc32e8ada8133164c1da87ad078605dc3c0851b0a1a1474513888101310f0e2c98781076a1aac399856d066d0ed61e6866f078619c4330859307ca14e41da802087d31afc31487c487cb14542dc85930a1a19bc33886610be6292c22443b58a1a0ed21e6c3c30ce2198428687af14990f0e2c9832e876b1124485816b02924e6cb43438f883e33921b0d05f073a41021adc44725550d569b28354829f1c0c0a74355807a0cda1a7c59300790cde01085f2866b0e748e1410f821e30da0a5cfa902950cc620392e103a90ae615c8914865f01348dd4325955e1df42b142fb898e1134b2084c9095e0b16767850284e31bf41b188de81b31ee4475403fa7ae00fc06c426d8bee194447b41138fe6044a133c00d15b502b60568c4284835d4458482c51a4508fe1388dc484771b04392422d877a2e9a0dbc331193906ce59083e91625064e0c983348353) (ReplayFast.packedGroup 6 0x2b406c87c100365b3469b8c1907f60a8c38f893110c20b3c58e405981b21f0400d96cd015a07fc0a093090f0653b402c414181b21d340ff836f0dfa1fa49b284150fe6069c56a40599832366402c8c5081b311f43e08cff081e1f5cb629867204502b6b1180d908fa1f5c218847d02265b3405680d908fa044cb6681ff032a0504111871f1252149410342238b7a35f20a0c1950a8e036423e811303fe1fcc111822902822c7a114d6cd1639088e49889290a4a2a646898cff180a341c11d82a1279e0a2c686419581b211f408981ff032a088c0a089290a4a2a64aad8d0484475b3498487851ad90656aad8d6e828308ec28040d982260cfc0ff86fd078614343c993cf0fd24d94a7683f10c8e10bc46f80d9028231146b48d631a0a061c6e84141832a088c47685bd0281088e9278207953217ea06ccadb16322b545808b13161617e437386c3096a0362089c113037b4d949e794ed040e06f401e8705003649a40ff86fd0fd213fc21783f104461fcc56d8b01163a3e5458c42238bca0d741e94207840e49a40ff86fd0bca1fcc3f48b0f085e2c0419e8b1c841f436416242078b6606f60de94ed04cd06f60ff87050036081c92287850e5a4edc3c1820f037a105c1118271045235a42de8d7684530f643358c0a844730141ec8d0c841f1c14180835f0f0610bc00486231f7906f60ff8705003649a437e8207248a0c0436987bd0976102c3c183950f0a00f439693b7041e09c468481bd1b05083e382830106be083c2ba91d6841f0c040d683410afa0f4460a4207801a49a458e41ff801a2bd20fdc1eb0ad1006e00d811388fa49a4119401ba4d2006a03ec481277d006e00d86fd00fa2c74495811280fb1bf4495807d03f60cf400d87f3161d01f600d93650fe62bd200dc1fb2c4610c49e7936500fa336c6188cd90036335203ed365007a4f3cb11843100fa314c6d28d6f1b360964327857d239a488491e407da6ca588c218841503f60dbc9e781ff1b32313403e835683ff07fc6b68e2b188907fe35982db18a20e9c64841fd85e202320fdc47d001a2c0200dc64f0dc21acc3a689d5302a006cab78047060e095c49783450afa161c48b88db13ca2554bbc41bd86de105c15286e11f0e193c1cf825902fa54ac47981370ffe5fb40ff41a1990a33341d88d6c833f31140cac5bd188d062e3cb8143963e1e5c224879715c904ee29784b5277503568b881c122850346a0884eb0ad502ee42d92488167364464583b119a5024e4df8b20811b0d7c0044081819e10ac2c7958901a211ec518407f86b615849ff407d8d661d341fe982280f31a4c25b406b8d7e3f1a02bc109271d01569ab8008807709e41ce8aa2803b2cf4afc8b5f0bb22cda004c01d22ca002427a401d8076015489c801d23d247b4ac1808080ab00748f4817d007651b4847403b832a002455d4025aa3a523a00ec195001200742f38ba8801300747a781b90012459402b906500fa44340228157004a47a402a900f0066038c01d9139012a47b42f3855100f2280c293848709c6135426e86f523c6102c24a832900d64b2c2c088cb03924c4203cc02523d201f400491650bce00742b488de8077015c832800922ca015480780e30076268401291e900fa44340ab81b9003a041c0d08709098e280c8f381432bd5015602b808d20c900ee02b9065011a21140049165201e038c006800922ca01f488681570372081a012c00922ca01f4886805720ca01540dc801502ea05ec86091d301fe00948ed84ed007620c441588291116208c4218907079261e48d091d51cba403a012d0c100ae41940049165037200740f99139152a47b40128a03098e139480780e30e12268403f402580ae4194077807d221a00248b2805503723d3c8f38557122a1d2c418882b070e0e2442b89a123aa468403c958d04a6092c6f891b90e2a0094111839d04be096c87283010c2e11ac06a408d811a396c8f6407d896600248b2801d023a01f4071900f088e024c8f48e8d0bce3552049c00922ca01540b7846280fb024c02b906503de44e40049165033e01f2049c00922ca057408e805720ca07bc89c81b9003a211442388231192024c05991e91d1a179cc0791ed0b1a479cb2084c709d2567480740b380ae419402a816f0029015e00491650372007406f80572272003405991ed2b06430405d910d03e23c0c58a8843102a5acc807963109de171482197d9162102ee05d800922ca015c89c80b323da560c86080df00aa06e400e80ff027605ec0c585a90f421e8c8f78fd523ce5a848f184971d960a0413d91a1237208a4b23418b891a127c3cf91e68177062c2a3800922ca015c89c80b323da560c860800d01be02ec0dc81bd221a07f448a882b1342033415e96b31dbe403a0dec0b3031601bc2a38057227200248b295832182003406f81b9003a05bc2af97e123ce478c279848f12122124781418b8166015c89c818b196244320c5c137003a237c02b9139016600248f6800d017606e41dd96b3201e062c27784f30b8a172c8f38b55279e0bba0c5c0d3057a102209dd1d5001a00248b280df037219b48e940b589ba16ca059c00922ca00348f481650bce239c42388c9108a2684421881500ae44e48f680df037200747a68f492d66403c04380a9014e282cb1886c305421bb447f84952596151c46f4081ad66))))) (q (q (q (ReplayFast.packedGroup 6 0x131cb2f413b961a2c3c09d86f7162617442ec8b1115ea2aec19e8363160104ee09d8e55163104ee58f805b961a016c09d926d162e5d5c0df8b05049e07eca1b405b80b62c340fd813a849f1ee425886df0d6a5d5c13682a315ad07ee3b28b172eae2c3a02dc05b0277093c58e405b898e1c1428f825d0fa2093c58684b1098e1c1409d802103664f3c5898b0f16321d4402d8b172dfe17642e88abb162207ecbec413b84ba1f441278b0d053e15cc36f86b50e0a4f3c01e8b13161e2c64bec93730b221edc3a8813b0bf22b6c58b85d92b0e2aec226842f11fe0a94580425d961a0a7c58985d104ba2c4214fc29f1641093e3b082a70fa60aa458a81b31c86093a154c4c70e0a179428f42a78e2606ca14fc5d71625096e2cb8b00849f0d3c010424782d66292120d43f0d5a0cc20dac6fd099d061e2f7802082430d4c1559802823f5b74127407d80e601f41fc8b2080fb2c846c5800d0b862ed2039cd611a76115c2978073048e01f4584800d1c0e0904bb288b880fb34ec22b84b50a5e0ac4123875d055e01f446a88d311ae291c45e893327f204842a1838b1482047c5bb407d856234ec25a852f053e091cb91807d076a0abc22b86bb1576381c97288bf17f6047e20386d526b901f63238605037206044c2801d053250cc5b78b690c9202645b94073853e091c039860900fa22e408f8dad165a04862978e06823f01f4457829f00e61824303969680fb01f408f824680fb091c14f83cb00e6181c304807d11a245d409084b51a4a2ddc3e6976f12610486123807d11a20db43ae85f70f6e14bc4059175053e091c3ae813b0ece191c2b9878b28822dd203ec52511a236b4596871b0d1e061a039c0730d1e01f446881211b5a2cb40c3c52f2f4d048603e80730d1e1a141238a71023f14944688b47001a0fd4b7282dc80fb01cc15382a90d0a091c1b6829f0eba238441d887505ae184c53593f908aa11445a38a79001a061c1fa8bcb07260e34090811f050e1fb40da87f480e7091c1b6829f0eba181416d852f0a6234a46f384b505a621d449482e5168e37fc006818707ea1c6c5e5838d112a0eac46b825b00e601f46fe42db85a6091c47082d727f20b6c5a342e587ee0fa216dd71f112e1c6a16bc87506da36b459683f530950b4e12385250e362cb412385250e3612d435d8a71168d0ac659082471a7635843fc8c1c80fb17640c48dbf0b5a14ac03e9566853f358469d824724e223a446084570a5e381c5904247992e329c12388d52e462bcc0068396848f329c35d8457096a5dba0eac5f30ae604ea0dfc1bf1ab607546a985c10bb6175c6aa8ba3001a143459741d59ac207540df83b683ab06fc6a98d5b03aa355c1e185f71906332c1b5854b1aba1edc1f884071816556c14f8645048d07565878d53001a2e8c0c081bf1ab6152c1e086c70f761d949d7943f03aa16bc08687e506323f8a0eac5c31aa906fe0df840703aa49b46ab41d5837e101c36a87d90c0a06fc20382af161e0034b6e81d509ca52820dfc2b11ac24c34382835f037e002206cc7052d1a49a41a7881f01b10b3e0068b0e858b12ec214423d8ca21d3c36e823d0c1d0ac66a98b0f001a116a145c7510ea61d3c6514281a8da5704010424b84962aba13dd23d0aa2448a138c5cf19a109a62e08ba884bf362c5da85c31afd096e12d8d551c4a27446d9425b8b862f2c5db89d117e5016e324805a843f4fd410f920284af05ac9b1425381de1552125c00d1695091625e85b2811b1ed4046407d890201f2040c6a30d3603bc20c404b8096020211dc04b06a908ce02583368043012c0104173809605ca114c04b1bf503a602580e88447012c53d4219809612fa029c04b00a5081e025965683ff012c4c741bd8096297a0cac04b148905b6025898c8107012c47e402f809600ba034c04b0105019e1e98b60809b05b431f404b832a25f4025806900ce598a025c04b009a3c420cfc42f0c150656006895e82eb101c1f640c5818a10ea0b4d1c3073a47d209dc6bb027505068e8803b82b200ea089c139043103d616b8c9c81e71afcbc240d98efa50a2056d033038e3dc203ec0ad01b21b8c0b794332d921e1c37c978b286612b497b828f01b21b8c0b780830cc21e7403e8509002a4954a94869f1386130c21a8427005e0de423c40d9a86612b497b828f0f0e1be4bc580d92d92020c33087a30ab61d0439984ef0a8e142400a96a701ea58cc07985b11e2213ac6af40d98ab650cc256817502f23d6c39994330c56036428383750e2211a42a3936d0b6243a49179235048a4484247843f02d103663a0873328664bdc37c975b14d212ec367850308160ca413440ada8664bdc14787870df25e2c2ca850a80b32c741d88ae4802f044c2838017015a1bf402c97cf19fd0166a7681ff0dfa11f46028d07187a1b0c3db84b505424f3c3f48d0d082a23e200bd36529da016405681bd03fe050406c8c0f188e005c58941419a6a30fc1e193cf07e20c4c69940d9837a07fc06c8c4f182e005c58d40d983fe1bf41e1850d279e1fa41f8841501b2225446b8141130616f458a41419ad20c4c62240d986de2a647d283ce80b301640568c1b1a7235f41728b1e80b307fc06c836f02821d3419e80592bde10540d38c0a80b353b40ff80d902821d3402c836f0f8208ec23e8785033e105c3eb98228283) (ReplayFast.packedGroup 6 0x2c88c801121ae03fc0aa801f027a20a4421917d009e61e4811404fad66486a024c0150a8e12a400591190022435c07f815500921d8485e863126ce5acc1be96a70462408c277801f20d620f409e4049802a151c254800b223216a40bc817b22fa47d400f805901f63d9a00fd17d0016071c88c40158b3e004400f80150ec218c49b392632139007eb57804c802b5abc90d96b32046002c88c917d0092071c90a96a124225acc811917d01c612a400890d7001644647bf822b0b3e2a9c1d2878923ea015c90e8015132a013ca2f908b09f2002418a82d5003e0d0a02bd1f50022435c0059119008a125c14381c4809345f40059119038e004486b80ff0aae0954b05401180220a9c90d4025926a20ac4d0850f0e1100468be80110bce51b490b4011a8da004200ac00b223259149488168802308cc005899b242e44648be81c702ae3dfc46f856924361274b5080132422408c24a80e3053d002e008800b004a005411988de802b009400a800b002245f402480572b2232c486b820b228d0096008917d0bce485c254800b0bca009200ac00b002245f400a85e72436485c0b7822a802b002c00a921702de017c25485a080bf0054083921680af002c008917d03720704afd91468093002c0088cb1010500560088573046600448be81650ae6002c00a8d8116c25644bf2921b00924854248854f0b1a2314451846f087a52ea024d33d21b24004a5b958f13c5002e024800b00ae4994bf24057802245f402492170bce02f46aa400b802245f402492170bce02f400584e109ba09dc58a400b8016590490a400b802245f4024921702ca179c05e8547002a124496588c5118e228c4d089cd08de484421e800b094611848be84c709c21374811827717e101262af921502de02f42a3801122fa0424060921b095216a403f80fb0092123c02f9210809306e4024816f002245f402b921d0f4606548fa8009001a429202bc1b9095201240b7801122fa018c8fa8057266a435c0268009050a3e8a031c1b9001a018a07dc0e304f2408a031c28700920054008917d00c6429445691d508ea03ec7a2862d238501fe05e816f0952486c7bf807f03a216d2084c03524ca435a083c5eb24350306008917d02c605748fa805721ad005600a80bd802205cc90d4015802a237c00a801122fa179c90b84a9004b05bc2d0401589de00448be8015004a485c2f38ba92fce07340e085e3241e451c29b93731b15009600a84ef1efe157c90a84f320d612a404b401589de00448be8145002a179c90d9217095208842d4906b137642ba00ac145037200448be926521ae057401a84ef1aaa36046c380bd0abe088490a906b03de066c01280ef002a42bc1048273037a212476c921c817b1e0427797e5243602f422e92b320024f4205ec5670a6652ea012cf7f01ce038c06f91d5204641acb148ae709ae139c18d4011817a004490b80f9059603048a3921b020e07a40a3951321ae02840b081011aaa00340958825004a4b6c81141078596095a072c4fb242900960dc81e9004a41aa061c01321f5030616580f913c102f6a30943b228e00440f4906b2b22486c16580f90142003486b8101242e058404581b90256208441a80e481435f9405e84a309ba382c2909641041900960458819106e58c42df818e802300442f6921a802305ac0838011028e4d8a008c4a9149606bc8a381070ac2157c2a3816b029207a40f5906b241e0884008951321ad0046835808b037203e42549215023a0094004830d01c2030400888190926209490e8229052a47d400695e9234d009690a829703fe3d140b6864323ea48748e18315073231ea008c03520d6022c13980490186009440c8011100e057c8fa829b052e0a3490e80a10c2a470a083c16b029a4ffca1d9147020e408c044810921ae43ec07e81b903d241ac06e8206844313bc27984832429081e58a8b110b8a16f4260410781e205ac11040e5831e2c542de8b10805747d413f802b234d020e932819a80bf1374bdf926d0b7500ce07c85290e0a58a4811803309f648542ab84fd008a13bc7bf810703a604f4418882f10e222a44e69211010647d4103856f0012017c072920f0942094c388921c840f13bc27d92150aae041c0e9813d105e22a44e69211106221c4382962903da483c02f8343243a124c237843d0551017e1cd902300660024072828309420d3402f921d0586081c90b40838452020c90e8009050a288213ccf7f01ce037c8ea906b2c5257dc36b84d705b211ac18d8ae6838b45f48fa8163006a201c423807702de446452a90cd0bca07148d6859f241e57fc3c4832d066a2222015d1f51efe09e4141828723864754015921c8553128c2304293a1ae0c549fd81b9001a1d2a144c16d05260a54144800923ea48748e184970076039427290228523124424a9215088248420b6c29102d900aea5e802b06410a7e14f92ca854f17bcaa742a381be29b2117c4412d4a137cb288639045e1a5c205429f91921962115c4a92991081e25281ff2d7a32d414a802d0456081c87a9606804b13cc012426d8aba362212ed365049e2ea46b985d91a85093e0068b148277417458d405b961a0a7c263805b0b7204ea0fdc5f30ab262e209dc05b163e04ec58686df0d6a07ec58793a9126222cc47289930e0e11343238b1d069e1eb4a6097f483f7)) (q (ReplayFast.packedGroup 6 0x43d47fb8fe701ae10bc06e873d0f0a1e0c1f680e5260626d410d970f0196013c974966903f503ee2ec8d7881cb0abcc0080dd0efa43d407280ef945e593c1e380ed846629a2072cfe701ae0374157873d07da1e1476087830efa10bc17a9303298a6004a1789e70ce61c3477582b30b4a46fa06ecfe70fc5036e02d8b0a81af5fe49ee40c3817e2c32039c0731b6902d673083ec812f4bcc05a405586be0152021c00d037e354c0ad96b8800f00349d787bb098e001c36a87d91eba101c06b80db08860b9c17680430186590c078970f2e4e62c410b846902d6354c0ad9049226e44cc8a59093227e453c87980e1092a025a061c043000e1b543ec80db0186101c263800d0c7a354c0ad912c8087001c36a87d901b60bb417387bb001a110c06b80c3057a131c9d780dd214641548b189a322aa048c093804301c209f407297c92309039622b84531bc5037606d80d7098e00349d7970f31625fda06dc0070daa1f64203800d033246f406bc4c72b82035a061c4c70402030c06bd5bb026a04cc03b888681875f4c10084c70c7a3c3a003c4c7000e0804061800704025f5400382012b762562061d6c114523c3a060cba7199e04e46b14007a32a001c00680a5098e4ebcb8784690181001e26380072329008e0118d2c8183304c9c28c0a817b5fd46aa40b586be04ec00440a9947248ac2479232807705dc01d40a1835a35aa04bc1590801022609b83ea81071ef4086408184ca3f3203fc17f1c9901d60e082a280d31d4c55240638fe6067a030c00d0235017e3df86fa80af0a2c51d404f8bd6061a026c16708fd01260dc80d6808b0d84834403b82f24ca201ac19d046900ce8fb92230f1e489a012c025001a110c0198f831dba07643df8262806700940069289088500ae27e8549010211aa012d1bd12b205c407582e8803f164c076401581d607a4c4d401188d62b9a005d615042d0016002800b01f645f2005c005003e41ac07091d501ba408c06d80150016446400890d713365f3490d95bf0bde0b8c6f980a1062a0ae200fc01f2c52139490d401f802a002c88c801121ae266c165801f037207948a390fb24363abc05a97e4803f0b2c10d4005803e41ac01d85e5002a485c00591190022435c07f8155000a009490a899b2f9a179c03a917d243620ac417883301f20284130882311323abc15c90230092162c1c883b3001a49f48fa4025803e41ac00a92170016446400890d709221e7a002c01f20d6005490b800b2232004486b84ef004a00ac90a85532f9a0012015c4ef003e41ac01d85e5002a485c00591190022435c07f8f7f093a266cbe68075243620bc40d96310026408a012c01f0076005490b801121ae002c88c857b0afe0134be68eae803f00ec2f28015242e3dfc027801f091a12440728096803f013c00a9217007603bc90d85e722fa002c4cd85e52232004486b8155006a01147bf801f2fca128c26e94bb0056025cb20843d0fea13bcc519214803f005490b803b009e49e4077921b0bce45f4005899b0bca446400890d701fe055401a804500ae13bc27d84fd242a15a4012847508de2734315843d2422128c26e802b041e119c01987f50d8a451c414801f00e9009600a800b1336485c88c801121ae03fc0aa8035008a229445188ad10462314419812b025a162c03a802523ea0ecc3fa40578022435c00591192cfa52a48a390fb03a63aba027c015242e00ec07785e722fa002c4cd91190022435c07f8155006a01140dc8075105620bc4118049262200acbf285388057128c0154049802a485c00591190022435c07f81550afe0134095402b84e600ac0bb806880770054005899b0092005490b800b2232004486b80ff009a00ec02b827300be15340129665235900960dc804f0049017e01d8049009a005490b800b2232004486b80ff2436017c4d28187301d017e00581b9009e00948d6404f8016013c88c4057807601240268015242e002c88c801121ae03fc0aa8035008a1864b3a87f5301e20a490d80750042013ebe681d303be03ac8a38e61241d00ee024804d002a485c00591190022435c07f8155006a01148fa803b2386013c30c96750fea26c4c078829241e486c03a80212f9a074c075832d2bfe451a027d1f5002a485c00591190022435c0aa802b24225f942c488c5118e20a44118ee5075a545a026c015242e002c88c801121ae03fc0aa8061092a126424882912422487490a804d045247d4027813f106220ac445882300ae0c5477a85830771015eb038f0b09ba1fea027c00b22323dfc1ce822f2385012600a804f0092002c2b48b10809f00540088049009e486cb5097e4809f005490b800b2232004486b80ff02aa3dfc53e812b1d5e125424c8491052220840dc9211243a485426f88292d4a3b9411791c307420e7490791f504a608a48d64049802a002c4cd4015820e0052012c0111efe110c3064015802a627c8be40158952005402480fb228e002c88c81bb1efe486c00990230112004486b8155004a151c931859f1fbe02a426385bb0c624272024d1470022435c7bf80c313a500560088015313e013200ac049002a484415b921a803f06e400591191efe59f44da84fd0a92077c9074015809200542dd921a802b00542a3801f095203e40bc80690016446400890d701fe00d490d82891c5a0a4a00fc0150a8e) (q (ReplayFast.packedGroup 6 0x7a400f8eb880cb170c030c02900c201ac5d385c12d9a2ed2014c06b016a01ac014824d174100a65d180dd176601ac5d7952d005217945cf80650dee24c445986bf05f602645d593d9174d026637b80610ec6197cb898ebd2b1a189a032c0610efa2e8c06e8bb300d62ebca96893111ca22cc2f28029173e1afc3ab8bad14ce1b6c32390312b7a01945d086fd2bde0bec20a8ebd16f22fd421680a480cb00a45cf8ba301ba2ecca96893111ca2eb436d95bd14ce40c432388b300c21afc3d980f30962497cbb3844d057e3af45bc406180d62e8c06e8bb300522e7c5d89405125e236c0648061175e219c059406180522e7c03580dd17662ec4a02893111662e8c35f80cb1742497c49987fd0bca0aec2f480e30132115c5d58453089a24bc46d8877117a1d5c4bd89770d8a035c985879512ca191c1438625262608dc03081ab00ca2e0206bcbb10ede2e2a065c0c901964d945d240cb819601aa064c06b016b2ed42e08ba6813300a45cf806b01ba2ecc5d89405125e22f42f282bb17461d5c29f852f174d01ae0358bab01322ec405a86470c962eb40648bb51b862e94a19822c819301ac5d58099176202d432580b2816b03745d9806b17562e8c0149819173d02665d480b5068e2ea405a8099174a03242ee8bb481935b3405ac029173e2e8c0358bab01ba2ecc5d780b52f3e2e8205ac0b516fa2ebc3708029173e2e8c0358bab08ae03745d9875712f625dc9348bb5275225d4c0c9853126224bc49486470ca6195481888b311ca22f410e94331dc62e94296877327c262cc4d692d50af2089c0818383083e0dda05ac029173e2e8c0358bab08ae03745d98757016a2e8425880c9139e2de455d82eb27c903260148b9f174601ac5d580dd17665e7c5d740b580d62eac5d180dd176600a45cf9269176a02d45d798190c8e40c4a198db1174902d62868ba880d72e9c0148b9f01ba2ecc5d193a900d62e045d1892f0a5e2e8c06e8bb30eae1ecc9e780d7175902965cc81a706de2e2a035c02901ba2ecc0358b99016a2df45cf86bf0486245c5c0406b976a02d45be86eb00522e7c25a80dd17661afc5d18757157616e4030806b0f9a175c0be892f2e962e8443b844d014a2e041b48104814b00a45cf80dd17662e8c3e6893110c22aec35f87b316f20294150868711f62ebc19c8e52816b2ed401480dd06022aec2dc8b8b00c21dd45d1852f00522e7c06e8bb30d7e1d5c3d9897b12ee01ac3e685d702fa06140c189292e9600941b8844f0fe220640648e73016903760148b9f157603745d480ed809e001a072c04f275d03760148b9f157617942d98006805300a407280dd01da4d945d040ed974e00a42df8ba881cb2e9c0148ba90b7a2e9206ecba704d22ed206bd4531715032e2de8ba68053032c5da802917462e2c9e78bad0ef217e45d98515175e1acc5d38abb0a5e02d64d78b80809b2ebc1af804c805300a428a8bae805302d45d1968d01962ed49db8ba70e5a49145c08ba10b8e2e9c29787b717562ec43a89373279e106c5d680291715032e5d38505077902d62d793ae81674f3c5d640af90b60bf415940a9995e2e1c2ea85d919524d9464d405f801a62e202cc5e31afd01365fa8008805f627c157802f00b207ac278800d085e3992017c2af008a0fb41bd87470e7a1cd4a8a8059004203c4947966f042e5c3c0bc804d0f52017c36b80af043213a417b802f1402591c05a845f0c6a1b4202fc045009a51c42dc404d855e01141f6837b27d600843df84430fb625ac0594045804203c402c81e7042e05e40a9821b0bca3a4c24d970f2b860abc49687bf09b6590c04782bd084a017c13581b50dee1f847a997dd044a07240028009032e02d407e81170c3e186c08a80a9008a03840658275239a441c8e085510099032e13d91230282482a042c0851aa502e604f85d910b5017e3df82af0042590c0788425125a4ad401080f12c8601640f395c30dae10ec16287bf09b64a3410b81792e1e4ba4242856905f1016601080f1055e1efca3593dd011e136c496837b111e0c740cb800d15122b6a022d07120d241dc02290370a7a0e1c63a402180be008405c80cb00b2164c16080d71cc9032e010805901ae032c2cc824a8197008405c80d7055e600406590f505ea0af447a800903724824141897909de24dca6291cf069208c483c40cb855e43d402f85b681730abc02f90f501ae016401080b90b62032c13b84f68173164c11f40b5acde047a059cabb00c20012010c05901661eb417a942f055e008407c8a9f016a0f9a010c0b300b21eb417a942f055e43d4c0080d700b2008454f83ed07ce0f142f9851f017211c2010c2af21ea017c01040b380b2035c157980121ea017c7fb8fe7285e0bd414a84ab0cee1dfc05980dd0a3e54a424080e481bb0bd415790f530020164a178295095619dc3bf8233016712ac14a96a70452088c3d496dd298d008601085ba80b350bc15798010166035c17a80dd0e7a0fb41f3823700b2079cb3796dd05690376157980101661cf41f690f50936560c076812e81670bd4a178fe7055e600406e92b12e8619cc059870d241502ce17a942f1fce0abcc0092b12e8608dc02f870d0aca5b2c05940a396da27046cf405995de2bd458e8b1b162e028c02c899681cb16ec23840dd945e4fcc15790f5300203ba06bc2af3002) (ReplayFast.packedGroup 6 0x1842e78007083a00b202bc05700c10166867802d80b20274016807b2d9a324204ec5db005a321a04bc35f014100ae015829c8087010c0168c87011a16f46424043813a02240218735012e50fc0cc409780861cd4a1b80430e6a1cf43a38097000e086c5c180430e6a1cf43a38097013e1b543e99365000e556c063409f880e001c04f82e707ca027c7368007043610dcc0e80f6813f001c10d84371d22214204bc7bb01a101c6aac819702220ab2021c0432ab6001c3c2924526e6025c27f94e9018e53640384097800e022404b80432fb21e1492287ef2ab6003410d93ed3106019c0638b82812f022400680432aea0b1a047c42f27b9010e047853500e6010c04440738f76025a021c007001a2d8403e821b0f760f0404f807307ca387420393dd037e603c21d82450085027e00680ae80e70f0421b807322d1023e047809d805a0f3204bc7610f02100a047c08f012e001c10d843700fa3a4403f912a812f0abc0ba408f8daa1eec0cc8197013a101c9ee808f018a2812046c007005a3222044c02d15c902160118bf880fb001c0168e4a80f700b464a4073805a018464a842118f901b620b836f054a1ffc4428317259a0e8c1d480e10506285202cc02d00b1015e2e185cf1afd00b60168057000e0034030806d0b9e4f9a036c00d000e097a02bc0071bd600b60038051005a2c54589926900ad00b6028802d001a0b1a028c023000e361c6bd8b1d001a0192016c007005a018401180512d9a35ec2e18d8680a3001c016806100a2361402dc5c31af10146003802d00c2008c3dd80511b0e2c5412e8d651ae61d843be957510d206040a59417182222ec1af8cd107fe04e488493ed21dd01460168061004601442e18007043601843dd8d411af660e49b287610efa55d4434814b06be61c406090f880a300b42e68060805b008c006842f163a1df43e59575012d008e0038023001a00b4028824f160211f458980578b7e2c32028c023059e0034128402d805a008c0068007162a1704589402d876a008e3c4800716c200b40118e3a8087001c10f916c805b2aec011c0610f120f042e485cd040a1e24011802d03424d9404f402d800e086c8b84023888a433a003c04f00ae008c02893b70e5a491402195c11c86001c9d793cf0fce4c2428985172b8619cc05197dd070a016c036802d08ca276c042406d8086008c0038e4300ae01449db872d0fce145cae18513279e4914bee838500b659bcb9393af2612028c33995c115ca574c0d1405b81de0f0404440578be2010a028c0430be2010cae080231c864ebc00380512e4e5c3c2348057020a06fa02bc04300460144b8782cd01f21cb492293090a45014602195c10046390c9d7800729da03bc1e08adb279e13fc1f897c923f206fc5828b4115f1010e028806d00464edc3969245000e015cb4693af279e145477886730146016c021406d800e4edc39692e12d1a4ebc01193cf0a2a1f9c33980a327da016e07783c1240d015e9d7802300ae014436993b725c21cb43f187e70d420f7429d973680af01b4028c5f30046131401193cf275e5f240038051047614341e09039036219cc05191fa80a34ebc02b800700460144aad8b0f00b6036c59481d516c9014601196c300f61564461805080db4edc3968505275e1454b4686d3098e0324003802315ca17943dd93cf0fce028c3398b0f00da0a74021406d837203bc1e090c9228245bc09290148087454c55d40398146482a003c0070046013c46197fa800f001c6bc8043000e00e41ef4043800e008c120930d011900e606c8022800f008c9e780072d1a4edc97085af001a0324396876500861f9c33993ed00721db40544039a2a248fc0c08bee800f001c00681990072013c8a84039801a05fa013c4090c460012003c02304824c34064804f001a0d7c9d7800710aa02dc796970f08d2040a011c03925c201cc01180e500da009c5728b17064e101c56a8515047a2c6a013c02701fe01ca036c0390b5e03240118b1d042243a201cc073004e037403e80c901ca008c02b8073004e1edc5728b0f16162c5c58e852f0bee1aec22b876905fe001401c806d06fe5da44ec4039800a2b9402b80fd0716469434491fd00721da407640fda196522417f846900724382076cf6907020e2cb7991a5123a1a24beb879480fb0fc40398023004e039403e8407037e03b42ed806100b2003456a8b1715ea03bc43c40ed81ba2c2a03ec02700e6008c07e807c81bb003403ec5db01b901ce011890c80b30f340304023ad1a01640118b0a80b3008c58780e500462c5c01380e500fa115c35d8027096a1d842ed8061079a016445884c880b3115c3ad852f0f6e233c45e927127f2276429f8647070615cc54787670f49008e006968d004e0394076802300e5009e5898027009e041c282806100b23502083c0071a59041681c91f88207010c02f81792fe903fe00685db00c101a646d887730565c2c034407d80fa365201cc039168903f6006832681e706440ef81cd220903c60d794e104650286050800881df003481c408996220224888854f221d038e0e5912681af075c0e0904e819710bc03040b5838602d2064d46d050257042f940b583ee2aea02dcb2700b62d6a059c5c50b7a2cca005c00b0131029612d8b2081330f8c590400b82ee002c20a9635272658541e083730666)))) (q (q (ReplayFast.packedGroup 6 0x2bd4590877526021bac33f893f12824ae40368f2b04b22c62022c34b0dea009c36582ab0b0a015ca1240038866000a01ac42f00334dc4001d7d900061f9c01a88dd008a179400c8b1a808b5f6401e85e50006505c3f3803500322c445808b1d1c2e488c2bb8b0e80070184bec804f2c4606e49b480030b462d5a019c0510465005e01987bd006a1f8403485150a3a134c217842d002e08cc2f5878527fe1054026872b010100ce3c28069006a005c119803d085e00cc0398060802f005c01a842f0f0a518403480330f065c3c2f8850d0bde1224326401780fa00d4216807b136a0f74217878528c200cc3c180052cde3d941378009008a005c09d840517fa044c601407b80f601f6065803480f700d4217878528c200cc3be807b0baa030203dd0f703ae175482080eb251e216c88940738baa35e201ad30d0f0a092403d85a300c2588c9c589ef00e60eac3c188dd2cde3d941378009006a02ac618407b80e61df40774073849201a4b1180330f061df43c2872d261a01cc4a687e900f608cc01e8a9280f701cc10a824700f6444c2a88557240a0bbc900407b8d264fcc16f95dd0e1a17c413d40738b464e2c03089ef2e4e01c68fb906903b6444a001c09128c2000a034c77d16c200cc034803900d200cc23e80b280d300cc00685c900c100e62e48aba806701a401987851ac900ce9868785188a1e14019842f00e21ef43f08783011e303401c86cb007e0544245809700fa12bc03d807280fb417c8e584f31a7d01ee03d80e91ad209645c880bf20ea18b483d407b9b8e096467040738f061e143b380090a2a54d4695864700f60c2c18483031cf639dc04e807d04b201ca04ec6bf0d2223bc666888d1ad101ee79b905f23963ccc182830f09e601ec6e386bf2501025e91092772e8100e63c2877d0f0600e43c28c4480e31e1462287850f061df4286803980e233346b48d6d1c5635aa019c785006602743be8785078206848fb403380661e0c3be87850782068400691c115f62b6c12c8b4e8067588c04787830efa1e1439693fd298a4884019894d012e543c0d0800d007100ce3c1899f0f0a00cc04ecba5188a108c66640338f0649dc91093fd0efa1e14837809d006600f405a80b7017e2dec0578bd4816f2ffc0578c68816b308c6e480af8de254d204ecbd718d602fc6e5408f8f0a1df415e930d012e1bc43c18ccd1ad23114150894d00c2108c6b68ccd034232141b583d7013a269c323833f2c5a359a034c78500d24c346224069815e1e140478c0d0efa35b43a687831ad233343968301012e02d41f89387126224bc99096db1ace1b140348c84816b1e1404780af181a00142028b10811f02bc3c2877d1ada1e0c6b48ccd0e7a1cb4157930d188a09647158d6b0d9602d404793dd07da0184760918b220e170c06040b587e23214588940b125e558c0348d66815f1e1403840a980860296042800481471bd436582ab0b0a048204dc09b00ae001201bc06f006d027e87b81dd2095011e93295c12b7602d201bc359006e4654114800b026e45fa01bc00b026e1e044f687a48017028c005809f224205140a3803702620f4c28d80bc806f028c8ca923b02ca00348908145037223d4b1a9393138e1c3c8d891cf001248fc1398037008e039c2b140a3801644840a296b481431ea411487a4801744842f981e303d65f64005409fa242027c050922503d617cc5b040a1813e10545b097d90be6078c005c00b22a1027e0a285e52d6a0f4a00fc215003d027637387791105001e003826c8037001c00d409b800e062a046c0070ac902260039810810b001c28c4083800e5e8a03fc0071cbd01f60038cf080f7001c6e64079800e2c7a03bc0071a9901ce0038e0c80e3001c6b7405d800e368202cc0070b6d015e003840c80ab001c2dc400b800e48940be85f100aa002c05292092f5204a407740558426017a028c0510be24f3c9b287852e1e0154bee8077273a4faa02ad70f2b865f72028c5f1279e4d943c281eb0a8901360db8aba8087001c209402d800e003420681430009008e00385b4802f0154003c0890086001c006807d0436008c00b86230812015a00bc00701120134011802d001a086c03e801701ea02141b280ba802f005c026c04d00a21df43b087bb099501460268761000e1eec0878781049501360448007004600b40fc4023809a022400680510332005e00b8043261a008c0fe4051a82e4dd49f68078809b01340038089001a086c03e80bb06ca2432026c007009a2834125404d809a001c044800d17a21eec55783e50f0201bc3808051013601c2026c089001a06640038bd107c20f743b0804d00b202540cb811900e60c92026c043002e013202cc0070112003410d898a80af01fc89440518112010c0038409037e1d84006821b00fa1b3436987d124aa295a016c08d00a2010c01693750d2656fc7ae402d8112003402b4017800e00b43c480590de22d8400b93090786237439683db2ff601742b8808280bb00b43c480070112016402188dd07860334006821b0782017407a82b2802f005c016878900b2556c0038b6100f616fc2de8d3e80f700b43c480592ab6001c5b098451ac5005e0168789000e022402c8b610086005c10d81990a0e0ce4030817f040a3f74016878901120164aad800716c2010c2e485c306cd0166044800d00b2) (q (ReplayFast.packedGroup 6 0x3e030800f20de077488d401980c60aac0518049014200ac00d8437012e000a008c1990021005e00b80a7011e179400c802d0071005e00b801583320022009c01301350026004801100c200540e981d7317205ac8204015802259bcb878a4b0012027c03040098012013c0088a750042110c0048015004a46f4014401580120044075821702f229d400a8021088601442b484fb237a0072012c061004a0a62014c01700a200e2010d2890022018401081d903ae074c75b80151cdd008600880611dae077c0f08ea7002a398a009c003015100460048061009e261a004c02300260044004821b2822018433c8443129d004e58a8e3b00c1004610d806105921ef41f284fb0f7a1d0439b8061130a2abc2b38011008a000401182e0802301647d8400984363274030400380620f040018009001a015c008809923ed0046008800900ae003400181b9078200c43df82bd060241a440490170042004cc0e84bd06a252e2010c0310006004403b83c1001200340dc8301057a41a44049017055e51ac1f7984d05ce0bcc39a8ab904060ccc14796a3007500460048057001a004404c80cf002700340d94009800600240468031078201840ef911280130abc01883c1000600240308015002207348b8401180060232004c06100e20024008973520cd00460f081cd209d00260d7887f27d5000e1e08031000649940048061002229d403480ac80230024030800324ca0f04018903d09363c4a004c003001a011c00183c1006207b4004946d046500260119208800710541e08031006a2b94004800300ae10ac133801303ea07b40088b210dc245c458e8753008215cc03d401180420f0474a81b900620abc3df82bd00c600448b89017047201749044021878200c48a14013800600d400483c100620f2c15e8013004207dc01991430bca0f04018823322e201f48ee802880670f040189068804306e40f5914320d2022c86591130202063441b882d122a151c2a896212409004e0dc87bf07962c548a190cb20d20404045818d1072206c4098a25202e00847c8801324110086834914303ee45c42f38075240a3ab490040038042018401a8003012500860308009078200c410d80d4801300240f980688013020c01a83c100620af401081b900ae079c0f88e950012410c277906901a6405c96d9208801310ac133803515ca0f0401882bd0bca45c48659069000a0e2c06f88e7234a2114a6289a123820c2400482e300e6405a010c03300c2020c1e08031043640f47b1806d004100d61e080310f7e00340308035043600fc041806905a23d8c81e403f80c2134422180d701c6411201ac00d00c20f0401887bf0066035426c803508863c4a019c061078200c403480f120d2077488940038bca1efc017806b00664c340018063007e018456d83c10099001e0038b1480d30f743df844300d102ae0308aef08863c42046c0312bd900ee5b6920a806b05ac02f403181de216c01a82b30076216c018802f011d00c62a5808d210e00c442f403b921a216c2ed803a8037249c00d402f8e0a00ba053c94d0035028e051801a804f009c00d40a18162006a04ec3230035025e4ad801a81235b3400d408faab6006a03bd32d003501ae378801a80c71b2c00d404986a6006a022c507003500f6286801a807703bc1594017805e005c9844035834203bc2ea82b2805f4c34022803b007a00cc0178060806700d4127402f805e06e42ec85d518ba31640198018807b00bc623403b805e311c01785bf188100ce019805100d500be0179417085e00f400d834f002e4f3c119803b014100f6180802f282e0124217806124d200f2024c02f282e10bc934801b04ba018c02480610b9a3322031c061279e17346a34049a82e10bc03080170fc61a4c9348063111a5b5c3238049017e499c6a2404980c249a402487a70b9a1d8c6a2406391da1fdc2e680772a5a34f2017c057008a00bc031830100c200f600b87e7007a086c0a78c9c807b168c29b808e805f024400b92450602015c9b483c1005e023483480bf00ed00be017803c809b40e40619068807b2494026402f8602006c031803d00ae005c92280910466025c9b48019013a0f74017409da8c217bc4b54097803600f402b8f650465024602b806080c70c049b2844b00c60064028806100d701ac64e85371e2101ae07883c101720352031c06304ba112c10d8023232a0814030406384ba112c9b28abb0b9a2c3202dc5f10141000e02280028027013c009402d80c619d2014c1cb0999006e6ad8d790036368c2e0802c803700b402d8029003610e202ec5e50045016e02d802d805a02440c9806a805b025c0488e03013a00b404b806b00ba335c1d78d20813b01ac02281a8812f01ac2ea80911ad500c60c4803107ee0db4342868307aa225cb81409180d602446bc85db1b450246035936501f63522035c06b001a2c6a047c21b1e21021e2c9823280fb13bc2798483240101ee11985e7162901b68b880d5039601b2039d4c3014e450c043806d9da241a2034ced10041015e00b8df680a3014400c403b8ec608cc01d966f2e1e0efc709404d80860012022c017248900e6588802d805a151c732402d805a00e458a800315ea1bfc58093751c2900e60168038806700642c98032804f009cb6686cb057a2c040228adb054a1e24382838f00f2) (ReplayFast.packedGroup 4 0x240d7802f0be259e4b2180030a0a014cb9082f8800b0004119800d0002013c00a800901e2560c3df8061000a006c040400580c2110c4b84001801a086c0118011000a0074003859f000218fc481810b00065d8200ec00516c20f4c002827700025d7cbea4011800a019a003cff91e1e00145b0801d07a500160068009000a0fc400387dd001a01849ef801114b624a410e832b04e1001e010801f0436362cc538006803f001400f8d8b004600da00fc0210ed6237a008c061011201fa002c01129820012003c02323290016006801100424994002801f00c200948829171000e009c89a839b230210ec1968f10804f01842e78cdc804b01841028006804300bc04d401f802205c402f4011801a086c00880090f7e2bbc7b180aa803b0004baf401b83be0c7a009c7bf0031002e589800b0b82004a005cb150016004c2eb803d1619004e0058013004e0692009cb210016005c58a95ab00162c845898017162a0274032400b801600e40178e648017026c00580130036164c3c080872cde5c3c02d8a4b13d9006e0058061005e2c5410d8023232a626400e98388017004c010801b005e002c01180550a0a06ca005c06f006e002c58a8137003e17ca00dc02f0035008604d802f00f20264572875900f2073c590401d8b822c5200dc04b0365))) (q (ReplayFast.packedGroup 2 0x3a00ac001012100460088199000900460028a17000200540088005002a0f740524015800a01844c580f3012a04440cb4011803210ea004c3c10062010c04291f2800f003410d4005801a0022000c007001a00140308001002a19f400481af009e1fec89083dd03be4892003c005001a000400a970f01f2) (q (ReplayFast.packedGroup 1 0x140068011002e008c00380030011001e002800d002a0042002c0a90136001400381e70002086c00b80130875001e00281af0002001c01e967d001a) (ReplayFast.packedGroup 0 0x580010136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35648 : (runProg 6 (evenMask 217) (s35648,get4 s35648 0) p35648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,(R (R Z6805 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z758,Z4418,(R (R Z7717 u64 64) u128 128),Z758⟩,⟨Z1518,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5789 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3575,Z7042,(R u68 Z173 68)⟩,⟨(R u4 Z986 4),Z4599,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6106,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,(R Z7198 u46 46),(R u1 Z392 1)⟩,⟨Z1129,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨Z2022,(R (R Z5510 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u117 Z2848 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z603,Z4088,(R (R Z7460 u64 64) u128 128),Z603⟩,⟨Z1294,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2254,(R (R Z5632 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u121 Z3028 121),(R Z6586 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z6846,(R u65 Z26 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4445 u32 32) u96 96),(R Z7787 u46 46),(R (R Z810 u78 78) u96 96)⟩,⟨Z1569,Z5136,Z1569,Z1569⟩,⟨Z2607,Z5838,Z2607,Z2607⟩⟩,⟨⟨Z228,Z3637,Z7077,Z228⟩,⟨(R u53 Z1027 53),Z4686,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R (R Z5373 u90 90) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z452,Z3861,(R (R (R Z7289 u46 46) u64 64) u128 128),Z452⟩,⟨Z1162,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨(R u104 Z2078 104),(R Z5562 u109 109),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2920 57),Z6412,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z654,(R (R Z4204 u32 32) u96 96),(R (R Z7511 u64 64) u128 128),Z654⟩,⟨Z1358,(R (R Z4980 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R (R Z5648 u32 32) u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3094,(R Z6674 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3458,(R (R Z6916 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,Z4470,Z887,Z887⟩,⟨(R u65 Z1689 65),(R (R Z5236 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z5974,Z2661,Z2661⟩⟩,⟨⟨Z302,Z3713,(R (R Z7117 u64 64) u128 128),Z302⟩,⟨Z1087,(R Z4742 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5414 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6226,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z518,Z3886,Z7351,Z518⟩,⟨Z1186,(R (R Z4863 u78 78) u106 106),Z1186,Z1186⟩,⟨(R Z2159 u46 46),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2940 121),Z6466,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 Z709 47),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7587 u64 64) u128 128),(R u47 Z709 47)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5008,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u47 Z2404 47),(R Z5717 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3158,Z6732,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,Z6972,(R u4 Z157 4)⟩,⟨Z942,Z4543,Z942,Z942⟩,⟨(R Z1760 u106 106),(R Z5268 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2697,Z6038,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R (R Z7151 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1113,(R Z4780 u78 78),Z1113,Z1113⟩,⟨(R u104 Z1963 104),(R Z5455 u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2810 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4002 u78 78),Z7427,(R u4 Z561 4)⟩,⟨Z1231,(R Z4888 u78 78),Z1231,Z1231⟩,⟨Z2225,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R Z6517 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4326 u91 91),Z7665,(R u47 Z725 47)⟩,⟨Z1479,(R Z5032 u109 109),Z1479,Z1479⟩,⟨(R u47 Z2420 47),(R Z5755 u106 106),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3255,Z6767,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z6821,(R u1 Z13 1)⟩,⟨Z780,(R (R Z4426 u32 32) u96 96),(R (R (R Z7729 u46 46) u64 64) u128 128),Z780⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5116 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2576,Z5802,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3585,(R (R Z7052 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),Z4610,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6121,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3829,Z7228,(R u65 Z415 65)⟩,⟨Z1135,(R Z4825 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2060 104),(R (R Z5514 u32 32) u96 96),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2881 u64 64),Z6362,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4137 u32 32) u96 96),(R (R Z7467 u64 64) u128 128),Z615⟩,⟨Z1302,(R Z4951 u90 90),Z1302,Z1302⟩,⟨Z2264,(R (R Z5636 u32 32) u96 96),Z2264,Z2264⟩,⟨Z3052,(R (R Z6600 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R (R Z6862 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4452 u32 32) u96 96),(R (R Z7802 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1573,(R Z5157 u109 109),Z1573,Z1573⟩,⟨Z2611,Z5852,Z2611,Z2611⟩⟩,⟨⟨Z250,Z3647,Z7087,Z250⟩,⟨(R u53 Z1043 53),Z4704,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5386 u90 90),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2749 117),Z6174,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,Z3873,Z7297,Z461⟩,⟨Z1167,(R Z4845 u78 78),Z1167,Z1167⟩,⟨(R u104 Z2082 104),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,Z4218,(R (R Z7538 u64 64) u128 128),Z660⟩,⟨Z1367,(R (R Z4984 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2294 u106 106),(R (R Z5652 u32 32) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,(R Z6928 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z897,Z4486,Z897,Z897⟩,⟨(R u65 Z1700 65),(R (R Z5240 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z5986,Z2667,Z2667⟩⟩,⟨⟨Z307,Z3727,Z7126,Z307⟩,⟨Z1097,(R Z4746 u78 78),Z1097,Z1097⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2782 117),Z6236,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3982 u78 78),(R (R Z7369 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R Z1203 u32 32),(R (R Z4868 u78 78) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2190 47),(R (R Z5604 u32 32) u96 96),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2945 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R Z4278 u90 90),(R (R Z7604 u64 64) u128 128),Z713⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5013 u106 106) u109 109),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u47 Z2408 47),Z5721,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6738,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,(R (R Z6991 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z964 u91 91),(R (R Z4558 u106 106) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1764 u106 106),Z5281,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2705,Z6052,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z361 68),Z3782,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1117,(R (R (R Z4791 u78 78) u90 90) u109 109),Z1117,Z1117⟩,⟨Z1968,(R (R Z5468 u91 91) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z6302,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4017 u78 78) u109 109),Z7435,(R u68 Z574 68)⟩,⟨Z1235,(R Z4893 u78 78),Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R (R Z5620 u32 32) u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3000 57),(R (R Z6529 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z736,(R (R Z4338 u91 91) u109 109),(R (R Z7681 u64 64) u128 128),Z736⟩,⟨Z1496,Z5036,Z1496,Z1496⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5767 u106 106) u109 109),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6772,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z6829,(R u1 Z17 1)⟩,⟨(R Z784 u32 32),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7747 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5120 u32 32) u96 96),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2583,Z5815,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z207 65),Z3593,Z7059,(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),(R Z4638 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6130,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3837,Z7243,(R u65 Z424 65)⟩,⟨Z1146,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨(R u104 Z2066 104),(R (R Z5518 u32 32) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2897 104),Z6374,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z637,(R Z4150 u106 106),(R (R Z7482 u64 64) u128 128),Z637⟩,⟨Z1312,(R Z4957 u91 91),Z1312,Z1312⟩,⟨Z2273,(R (R Z5640 u32 32) u96 96),Z2273,Z2273⟩,⟨(R Z3073 u64 64),Z6622,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3428,Z6885,Z35⟩,⟨(R u65 Z851 65),(R (R Z4458 u32 32) u96 96),(R (R Z7817 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1599,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1599,Z1599⟩,⟨Z2635,Z5865,Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3674,Z7096,(R Z275 u78 78)⟩,⟨(R u117 Z1059 117),Z4726,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R (R Z5395 u90 90) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z6186,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3877,(R (R Z7306 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨Z1175,(R Z4850 u78 78),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R (R Z5592 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4238,(R (R (R Z7563 u46 46) u64 64) u128 128),Z669⟩,⟨Z1398,(R (R Z4988 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2395 u106 106) u109 109),Z5675,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3105,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3500,Z6936,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z915 u90 90),Z4506,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1718,(R (R Z5244 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2677,Z6002,Z2677,Z2677⟩⟩,⟨⟨Z328,Z3733,Z7132,Z328⟩,⟨Z1101,(R Z4750 u78 78),Z1101,Z1101⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2786 117),Z6250,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z3988 u78 78) u90 90),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1211,(R Z4873 u78 78),Z1211,Z1211⟩,⟨(R u47 Z2196 47),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2949 57),Z6493,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z717,(R Z4294 u90 90),(R (R Z7632 u64 64) u128 128),Z717⟩,⟨Z1470,Z5023,Z1470,Z1470⟩,⟨(R u47 Z2412 47),(R Z5725 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3204,Z6746,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,(R (R Z7015 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z969 u91 91),(R Z4574 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,Z5297,Z1788,Z1788⟩,⟨Z2710,Z6076,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z371 68),Z3789,Z7177,(R u68 Z371 68)⟩,⟨Z1121,(R (R Z4796 u78 78) u90 90),Z1121,Z1121⟩,⟨Z1990,(R Z5479 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2834 117),Z6318,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4034 u78 78),(R (R Z7443 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u57 Z1250 57),(R Z4898 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2241 u111 111),(R (R Z5624 u32 32) u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),Z6542,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z743,(R Z4366 u91 91),Z7692,Z743⟩,⟨Z1500,Z5044,Z1500,Z1500⟩,⟨(R u104 Z2498 104),(R Z5776 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3321,Z6781,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z6839,(R u65 Z22 65)⟩,⟨(R Z806 u78 78),(R (R Z4441 u32 32) u96 96),(R Z7764 u46 46),(R Z806 u78 78)⟩,⟨Z1565,(R (R Z5124 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2600,(R Z5831 u109 109),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z7070,(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),Z4666,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5364 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6142,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3854,(R (R Z7256 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1157,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨(R u104 Z2072 104),(R Z5534 u109 109),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2907 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4190 u90 90),Z7490,(R (R Z648 u78 78) u109 109)⟩,⟨Z1346,(R (R Z4966 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2278,(R (R Z5644 u32 32) u96 96),Z2278,Z2278⟩,⟨Z3086,(R Z6638 u46 46),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,Z6902,(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R (R Z4464 u32 32) u96 96),(R Z7844 u46 46),Z873⟩,⟨(R Z1603 u96 96),(R Z5218 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2649,Z5958,Z2649,Z2649⟩⟩,⟨⟨(R Z280 u78 78),Z3707,Z7107,(R Z280 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4737 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z5407 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z6206,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z512,Z3881,(R (R Z7342 u64 64) u128 128),Z512⟩,⟨Z1179,(R (R Z4859 u78 78) u106 106),Z1179,Z1179⟩,⟨Z2140,(R (R Z5596 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2936 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z705,(R (R Z4254 u90 90) u91 91),(R (R Z7577 u64 64) u128 128),Z705⟩,⟨Z1418,(R Z5002 u106 106),Z1418,Z1418⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z5709 u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6715,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3506,(R (R Z6958 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z935,Z4526,Z935,Z935⟩,⟨Z1734,Z5259,Z1734,Z1734⟩,⟨Z2690,(R (R Z6026 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z333,Z3741,(R Z7141 u46 46),Z333⟩,⟨Z1105,(R (R Z4769 u78 78) u91 91),Z1105,Z1105⟩,⟨Z1957,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1957,Z1957⟩,⟨Z2806,Z6266,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7413,(R u4 Z554 4)⟩,⟨Z1221,(R (R Z4878 u78 78) u109 109),Z1221,Z1221⟩,⟨Z2213,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z6502,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4310 u90 90),(R Z7656 u46 46),(R u47 Z721 47)⟩,⟨Z1474,Z5028,Z1474,Z1474⟩,⟨(R u47 Z2416 47),Z5737,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R Z3208 u128 128),(R Z6760 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3568,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R Z4587 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1799,Z1799⟩,⟨Z2716,(R (R Z6098 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3803,Z7190,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1125,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1125,Z1125⟩,⟨(R u104 Z2009 104),(R (R Z5487 u91 91) u109 109),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2844 117),(R Z6336 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4070 u32 32) u96 96),(R Z7449 u46 46),(R u68 Z590 68)⟩,⟨(R u121 Z1279 121),(R (R Z4908 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2246,Z2246⟩,⟨(R u57 Z3014 57),Z6562,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4372 u32 32) u96 96),(R Z7708 u46 46),(R Z754 u111 111)⟩,⟨Z1508,Z5055,Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5782 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,(R Z6789 u46 46),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z6808,(R u1 Z8 1)⟩,⟨Z760,(R (R Z4421 u32 32) u96 96),(R Z7723 u46 46),Z760⟩,⟨Z1519,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5792 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3577,Z7043,(R u68 Z174 68)⟩,⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z6110,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3826,Z7200,(R u1 Z395 1)⟩,⟨Z1130,(R Z4815 u78 78),Z1130,Z1130⟩,⟨(R Z2029 u111 111),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2857,Z6350,Z2857,Z2857⟩⟩,⟨⟨Z606,(R Z4092 u109 109),Z7461,Z606⟩,⟨Z1296,(R Z4941 u90 90),Z1296,Z1296⟩,⟨Z2256,(R (R Z5633 u32 32) u96 96),Z2256,Z2256⟩,⟨(R u121 Z3036 121),(R Z6588 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R (R Z6847 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4446 u32 32) u96 96),(R (R Z7790 u64 64) u128 128),Z811⟩,⟨Z1570,Z5139,Z1570,Z1570⟩,⟨Z2608,Z5839,Z2608,Z2608⟩⟩,⟨⟨Z243,Z3642,(R Z7078 u46 46),Z243⟩,⟨(R u53 Z1032 53),Z4690,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5376 u90 90) u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2745 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z453,Z3862,(R (R Z7292 u64 64) u128 128),Z453⟩,⟨Z1163,(R (R Z4839 u78 78) u106 106),Z1163,Z1163⟩,⟨(R u104 Z2079 104),(R Z5565 u109 109),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2922 57),Z6414,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z655,Z4206,(R Z7518 u46 46),Z655⟩,⟨Z1363,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨(R Z2291 u106 106),(R (R Z5649 u32 32) u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3098,Z6682,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,Z6917,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R Z4474 u106 106),Z888,Z888⟩,⟨(R u65 Z1692 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z5978,Z2663,Z2663⟩⟩,⟨⟨Z303,Z3718,Z7118,Z303⟩,⟨Z1088,(R (R Z4743 u78 78) u109 109),Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R Z5416 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,(R Z3911 u90 90),(R (R Z7352 u64 64) u128 128),Z523⟩,⟨Z1189,(R (R Z4864 u78 78) u106 106),Z1189,Z1189⟩,⟨(R Z2161 u46 46),(R (R Z5601 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),Z6468,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z710,(R Z4266 u90 90),(R (R Z7596 u64 64) u128 128),Z710⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5009,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u47 Z2405 47),Z5718,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6733,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3533,(R Z6978 u46 46),(R u4 Z158 4)⟩,⟨Z944,Z4546,Z944,Z944⟩,⟨Z1761,(R Z5270 u106 106),Z1761,Z1761⟩,⟨Z2700,Z6040,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z345 4),Z3776,(R (R Z7157 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1114,(R Z4782 u78 78),Z1114,Z1114⟩,⟨(R u104 Z1964 104),(R (R Z5456 u91 91) u109 109),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2817 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4011 u78 78) u106 106),(R Z7430 u46 46),(R u4 Z563 4)⟩,⟨(R Z1232 u96 96),(R Z4889 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z6518 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z732,(R (R Z4330 u91 91) u106 106),(R (R Z7666 u64 64) u128 128),Z732⟩,⟨Z1481,(R Z5033 u109 109),Z1481,Z1481⟩,⟨(R u47 Z2421 47),(R Z5756 u106 106),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6768,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z6822,(R u1 Z14 1)⟩,⟨(R Z781 u32 32),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7732 u64 64) u128 128),(R Z781 u32 32)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2579,Z5804,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z186 1),Z3586,Z7053,(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),Z4612,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2731 53),Z6122,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R Z7234 u46 46),(R u65 Z418 65)⟩,⟨Z1136,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1136,Z1136⟩,⟨(R u104 Z2061 104),(R (R Z5515 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6366,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z619,(R (R Z4138 u32 32) u96 96),Z7472,Z619⟩,⟨Z1305,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1305,Z1305⟩,⟨Z2266,(R (R Z5637 u32 32) u96 96),Z2266,Z2266⟩,⟨Z3060,Z6602,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,(R (R Z6868 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4453 u32 32) u96 96),(R (R Z7811 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1593,(R (R Z5193 u90 90) u91 91),Z1593,Z1593⟩,⟨Z2613,Z5856,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3649,(R Z7091 u46 46),Z251⟩,⟨(R u117 Z1053 117),Z4708,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5388 u90 90),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2750 117),Z6178,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z462,Z3874,Z7298,Z462⟩,⟨Z1169,(R Z4846 u78 78),Z1169,Z1169⟩,⟨Z2083,(R (R Z5589 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z663,Z4220,(R (R Z7551 u64 64) u128 128),Z663⟩,⟨Z1394,(R (R Z4985 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u47 Z2306 47),Z5662,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3102,(R Z6694 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,(R (R Z6931 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z911 u90 90),Z4494,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1706,(R (R Z5241 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2668,Z5990,Z2668,Z2668⟩⟩,⟨⟨Z321,Z3729,(R (R Z7127 u64 64) u128 128),Z321⟩,⟨Z1098,(R Z4747 u78 78),Z1098,Z1098⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2783 117),Z6238,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z541,(R Z3984 u78 78),(R Z7373 u46 46),Z541⟩,⟨(R Z1207 u32 32),(R Z4869 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2191,(R (R Z5605 u32 32) u96 96),Z2191,Z2191⟩,⟨Z2946,(R (R Z6490 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4282 u90 90) u109 109),(R (R Z7617 u64 64) u128 128),(R u47 Z714 47)⟩,⟨Z1447,(R Z5020 u106 106),Z1447,Z1447⟩,⟨(R u47 Z2409 47),Z5722,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3183 u46 46),Z6739,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,(R (R Z7000 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z966,(R Z4566 u106 106),Z966,Z966⟩,⟨Z1765,Z5282,Z1765,Z1765⟩,⟨Z2706,Z6054,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z365 68),Z3784,(R (R Z7172 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1118,(R (R Z4793 u78 78) u90 90),Z1118,Z1118⟩,⟨Z1970,(R (R Z5472 u91 91) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z6306,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4018 u78 78) u109 109),Z7439,(R u68 Z577 68)⟩,⟨(R u57 Z1239 57),(R Z4894 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),(R (R Z5621 u32 32) u96 96),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z737,(R Z4346 u91 91),(R Z7683 u46 46),Z737⟩,⟨Z1497,Z5040,Z1497,Z1497⟩,⟨(R u104 Z2491 104),(R Z5773 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R Z3263 u111 111),Z6774,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z6834,(R u1 Z18 1)⟩,⟨Z791,(R (R (R Z4437 u32 32) u96 96) u109 109),Z7749,Z791⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5121 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2585,(R Z5821 u109 109),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z208 65),Z3594,(R Z7064 u46 46),(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z4642 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6134,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R (R Z7247 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1151,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1151,Z1151⟩,⟨(R u104 Z2067 104),(R (R Z5519 u32 32) u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2898,Z6382,Z2898,Z2898⟩⟩,⟨⟨Z639,(R Z4158 u109 109),(R Z7484 u46 46),Z639⟩,⟨Z1313,(R (R Z4958 u91 91) u109 109),Z1313,Z1313⟩,⟨Z2274,(R (R Z5641 u32 32) u96 96),Z2274,Z2274⟩,⟨(R Z3074 u64 64),(R (R Z6626 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,Z6886,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z854 65),(R (R Z4459 u32 32) u96 96),(R (R Z7826 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5214 u91 91) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,Z5867,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3675,Z7097,(R Z276 u78 78)⟩,⟨(R u117 Z1062 117),Z4727,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),(R Z5403 u90 90),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2755 53),Z6188,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3878,(R Z7316 u46 46),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1176,(R (R Z4851 u78 78) u109 109),Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R (R Z5593 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R Z6445 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4242,(R (R Z7566 u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1409,(R (R Z4989 u32 32) u96 96),Z1409,Z1409⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5692,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3501,Z6937,(R u4 Z144 4)⟩,⟨(R Z916 u90 90),Z4510,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1723,(R (R Z5245 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2678,(R Z6013 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z329,Z3737,(R Z7133 u46 46),Z329⟩,⟨Z1102,(R (R Z4752 u78 78) u90 90),Z1102,Z1102⟩,⟨(R u104 Z1951 104),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2787 117),Z6254,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R (R Z3990 u78 78) u91 91),(R (R Z7397 u64 64) u128 128),Z546⟩,⟨Z1212,(R Z4874 u78 78),Z1212,Z1212⟩,⟨Z2198,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6494,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4298 u90 90),(R (R Z7642 u64 64) u128 128),(R u47 Z718 47)⟩,⟨Z1471,Z5024,Z1471,Z1471⟩,⟨(R u47 Z2413 47),(R Z5726 u109 109),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3205 u128 128),(R (R Z6747 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3555,(R Z7018 u46 46),(R u68 Z166 68)⟩,⟨Z970,(R Z4578 u106 106),Z970,Z970⟩,⟨Z1789,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1789,Z1789⟩,⟨Z2713,(R Z6085 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z372 68),Z3792,(R Z7184 u46 46),(R u68 Z372 68)⟩,⟨Z1122,(R (R Z4798 u78 78) u90 90),Z1122,Z1122⟩,⟨(R u47 Z1995 47),(R Z5480 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2835 117),Z6322,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4038 u78 78),Z7444,(R u68 Z586 68)⟩,⟨(R u57 Z1253 57),(R Z4900 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6544,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z745,(R Z4368 u91 91),(R Z7693 u46 46),Z745⟩,⟨Z1505,Z5046,Z1505,Z1505⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5778 u106 106),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,Z6840,(R u65 Z23 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4442 u32 32) u96 96),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z807 u78 78) u96 96)⟩,⟨Z1566,(R (R Z5125 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2601,(R Z5834 u109 109),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3620,Z7071,(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5369 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z6153 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z436,Z3858,(R (R Z7264 u64 64) u128 128),Z436⟩,⟨Z1158,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨(R u104 Z2073 104),(R Z5544 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2916 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4196 u91 91),Z7492,(R (R Z649 u78 78) u109 109)⟩,⟨Z1347,(R Z4969 u106 106),Z1347,Z1347⟩,⟨Z2285,(R (R Z5645 u32 32) u96 96),Z2285,Z2285⟩,⟨Z3088,(R (R Z6650 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3451,Z6904,(R u68 (R u65 Z62 65) 68)⟩,⟨Z879,(R (R Z4465 u32 32) u96 96),(R (R (R Z7845 u46 46) u64 64) u128 128),Z879⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5221 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩⟩,⟨⟨Z281,Z3708,Z7108,Z281⟩,⟨(R u117 Z1069 117),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R Z5408 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),Z6208,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z514,Z3882,Z7343,Z514⟩,⟨Z1180,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1180,Z1180⟩,⟨Z2145,(R (R Z5597 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z2937 121),Z6449,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z706,(R Z4257 u90 90),Z7579,Z706⟩,⟨(R Z1419 u32 32),Z5003,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5712 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6716,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3527,Z6961,(R u4 Z152 4)⟩,⟨Z938,Z4528,Z938,Z938⟩,⟨Z1735,(R Z5260 u109 109),Z1735,Z1735⟩,⟨Z2692,(R (R Z6028 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨Z334,Z3756,(R (R Z7144 u64 64) u128 128),Z334⟩,⟨Z1107,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z1959,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R Z6278 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7422 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1224,(R (R Z4879 u78 78) u109 109),Z1224,Z1224⟩,⟨Z2219,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2219,Z2219⟩,⟨(R u57 Z2954 57),Z6508,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z722,(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7659 u64 64) u128 128),Z722⟩,⟨Z1475,(R Z5029 u109 109),Z1475,Z1475⟩,⟨(R u47 Z2417 47),Z5751,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3209,(R (R Z6763 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3569,(R (R Z7036 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),(R Z4590 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,(R (R Z5322 u90 90) u91 91),Z1802,Z1802⟩,⟨Z2717,(R (R Z6099 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3805,Z7191,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1126,(R (R Z4804 u78 78) u91 91),Z1126,Z1126⟩,⟨(R u104 Z2010 104),(R Z5494 u91 91),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2845 117),Z6342,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4071 u32 32) u96 96),Z7451,(R u68 Z592 68)⟩,⟨(R u121 Z1280 121),Z4912,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2247,Z2247⟩,⟨(R u57 Z3015 57),Z6564,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4373,Z7710,(R Z755 u111 111)⟩,⟨Z1509,Z5056,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5783 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3335,Z6791,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R (R Z6817 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z762,(R (R Z4422 u32 32) u96 96),(R (R Z7726 u64 64) u128 128),Z762⟩,⟨Z1520,(R (R Z5102 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2560,(R Z5795 u109 109),Z2560,Z2560⟩⟩,⟨⟨Z175,Z3579,Z7048,Z175⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6114,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3827,(R (R Z7201 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1132,(R (R Z4816 u78 78) u106 106),Z1132,Z1132⟩,⟨(R u104 Z2058 104),(R (R Z5512 u32 32) u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2859,Z6354,Z2859,Z2859⟩⟩,⟨⟨Z608,Z4122,(R Z7464 u46 46),Z608⟩,⟨Z1299,(R Z4946 u90 90),Z1299,Z1299⟩,⟨Z2258,(R (R Z5634 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u121 Z3037 121),Z6594,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R Z6852 u46 46),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z4449 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1571,(R Z5140 u109 109),Z1571,Z1571⟩,⟨Z2609,Z5842,Z2609,Z2609⟩⟩,⟨⟨Z248,Z3644,Z7080,Z248⟩,⟨(R u53 Z1038 53),Z4692,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5379 u90 90) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6170,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z3866,Z7295,Z456⟩,⟨Z1164,(R Z4840 u78 78),Z1164,Z1164⟩,⟨(R u104 Z2080 104),Z5586,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2926 57),Z6416,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z4212,(R (R Z7521 u64 64) u128 128),Z657⟩,⟨Z1364,(R (R Z4982 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2292 u106 106),(R (R Z5650 u32 32) u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z6685 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,Z6921,(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,Z4478,Z890,Z890⟩,⟨(R u65 Z1694 65),(R (R Z5238 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z5981,Z2665,Z2665⟩⟩,⟨⟨Z304,Z3725,Z7123,Z304⟩,⟨Z1090,(R Z4744 u78 78),Z1090,Z1090⟩,⟨(R Z1919 u109 109),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2780 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z526,(R Z3935 u106 106),(R Z7358 u46 46),Z526⟩,⟨Z1192,(R (R Z4865 u78 78) u106 106),Z1192,Z1192⟩,⟨(R Z2162 u46 46),(R (R Z5602 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),Z6474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z711,(R (R Z4274 u90 90) u106 106),Z7600,Z711⟩,⟨(R (R Z1444 u90 90) u91 91),Z5011,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u47 Z2406 47),Z5719,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3180 u64 64),Z6736,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3534,(R (R Z6981 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z950,Z4550,Z950,Z950⟩,⟨(R Z1762 u106 106),(R Z5276 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2701,Z6042,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z346 4),Z3778,Z7165,(R u4 Z346 4)⟩,⟨Z1115,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1115,Z1115⟩,⟨(R u104 Z1965 104),(R (R Z5466 u91 91) u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2818 53),Z6294,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4014 u78 78),(R (R Z7433 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1233 u96 96),(R Z4890 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,(R (R Z5618 u32 32) u96 96),Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z6519 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,(R Z4333 u91 91),Z7671,Z733⟩,⟨Z1487,(R Z5034 u109 109),Z1487,Z1487⟩,⟨Z2454,(R Z5758 u106 106),Z2454,Z2454⟩,⟨(R Z3259 u128 128),Z6769,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z6825 u46 46),(R u1 Z15 1)⟩,⟨(R Z782 u32 32),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7737 u46 46),(R Z782 u32 32)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5118 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2581,Z5809,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3589,Z7057,(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),Z4620,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6125,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3833,(R (R Z7237 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1137,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2064 104),(R (R Z5516 u32 32) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6370,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z620,(R (R Z4140 u32 32) u96 96),(R (R Z7473 u64 64) u128 128),Z620⟩,⟨Z1310,(R Z4954 u91 91),Z1310,Z1310⟩,⟨Z2267,(R (R Z5638 u32 32) u96 96),Z2267,Z2267⟩,⟨Z3062,Z6610,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4454 u32 32) u96 96),(R Z7813 u46 46),(R u65 Z845 65)⟩,⟨Z1594,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1594,Z1594⟩,⟨Z2623,Z5859,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3651,(R (R Z7094 u64 64) u128 128),Z254⟩,⟨(R u117 Z1056 117),Z4714,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z5389 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6182,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z464,Z3875,(R Z7303 u46 46),Z464⟩,⟨Z1172,(R Z4848 u78 78),Z1172,Z1172⟩,⟨(R u57 Z2086 57),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z664,(R Z4222 u109 109),(R (R Z7560 u64 64) u128 128),Z664⟩,⟨Z1396,(R (R Z4986 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2320 u46 46),(R Z5671 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3103 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,Z6934,(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,Z4498,Z913,Z913⟩,⟨Z1712,(R (R Z5242 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2669,Z5994,Z2669,Z2669⟩⟩,⟨⟨Z322,Z3730,Z7128,Z322⟩,⟨Z1099,(R Z4748 u78 78),Z1099,Z1099⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2784 117),Z6242,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3985 u78 78) u90 90),(R (R Z7382 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1208 u32 32),(R Z4870 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,(R (R Z5606 u32 32) u96 96),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R (R Z6491 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4290 u90 90),(R (R Z7626 u64 64) u128 128),(R u47 Z715 47)⟩,⟨Z1450,(R Z5021 u109 109),Z1450,Z1450⟩,⟨(R u47 Z2410 47),Z5723,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6740,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,(R Z7005 u46 46),(R u68 Z163 68)⟩,⟨(R Z967 u91 91),(R Z4567 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R Z5285 u109 109),Z1782,Z1782⟩,⟨Z2707,Z6058,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z366 68),Z3786,Z7173,(R u68 Z366 68)⟩,⟨Z1119,(R (R Z4794 u78 78) u90 90),Z1119,Z1119⟩,⟨Z1975,(R (R Z5473 u91 91) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2822 53),Z6310,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4019 u78 78) u109 109),(R Z7440 u46 46),(R u68 Z580 68)⟩,⟨(R u57 Z1242 57),(R Z4895 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R (R Z5622 u32 32) u96 96),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z6531 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z739,(R Z4350 u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),Z739⟩,⟨Z1498,Z5041,Z1498,Z1498⟩,⟨Z2493,(R Z5774 u106 106),Z2493,Z2493⟩,⟨Z3317,(R Z6775 u46 46),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z6837,(R u65 Z20 65)⟩,⟨Z793,(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R Z7753 u64 64) u128 128),Z793⟩,⟨Z1553,(R (R Z5122 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2598,(R Z5822 u109 109),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z212 65),Z3595,(R (R Z7067 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R Z4646 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6138,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3840,Z7250,(R u65 Z428 65)⟩,⟨Z1154,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1154,Z1154⟩,⟨(R u104 Z2070 104),(R (R Z5520 u32 32) u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2901 104),(R Z6386 u46 46),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z646 u78 78),Z4178,(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z646 u78 78)⟩,⟨Z1342,(R Z4960 u91 91),Z1342,Z1342⟩,⟨Z2275,(R (R Z5642 u32 32) u96 96),Z2275,Z2275⟩,⟨(R Z3075 u64 64),(R (R Z6628 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,Z6889,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R Z4461 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u128 128),Z859⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5215 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2645,Z5915,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3677,Z7098,Z277⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z5404 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z6190,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3879,(R (R Z7331 u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1177,(R Z4856 u78 78),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R Z5594 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4250,Z7568,(R Z676 u46 46)⟩,⟨Z1410,(R (R Z4990 u32 32) u96 96),Z1410,Z1410⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5697,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6712 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3503,(R Z6942 u46 46),(R u4 Z145 4)⟩,⟨Z917,Z4520,Z917,Z917⟩,⟨Z1724,(R (R Z5246 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2679,(R Z6014 u46 46),Z2679,Z2679⟩⟩,⟨⟨Z330,Z3738,Z7135,Z330⟩,⟨Z1103,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u104 Z1952 104),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2788 117),Z6258,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3993 u78 78),(R Z7407 u46 46),(R u4 Z548 4)⟩,⟨Z1215,(R Z4875 u78 78),Z1215,Z1215⟩,⟨(R u47 Z2202 47),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2951 57),Z6498,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z719,(R Z4302 u90 90),(R (R Z7651 u64 64) u128 128),Z719⟩,⟨Z1472,Z5025,Z1472,Z1472⟩,⟨(R u47 Z2414 47),(R Z5728 u109 109),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R Z3206 u128 128),Z6749,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,(R (R Z7021 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u4 Z973 4),(R Z4579 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1790,Z1790⟩,⟨Z2714,(R Z6086 u46 46),Z2714,Z2714⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3795,Z7186,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1123,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1123,Z1123⟩,⟨(R u104 Z2004 104),(R (R Z5483 u91 91) u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2836 117),Z6330,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4046 u78 78),Z7445,(R u68 Z587 68)⟩,⟨(R u57 Z1254 57),(R Z4902 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2243,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2243,Z2243⟩,⟨(R u57 Z3012 57),(R Z6554 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z748,(R (R Z4369 u32 32) u96 96),(R (R Z7696 u64 64) u128 128),Z748⟩,⟨Z1506,Z5048,Z1506,Z1506⟩,⟨Z2507,(R Z5779 u106 106),Z2507,Z2507⟩,⟨Z3327,Z6783,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z6843,(R u65 Z24 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4443 u32 32) u96 96),(R (R Z7768 u64 64) u128 128),(R (R Z808 u78 78) u96 96)⟩,⟨Z1567,(R (R Z5126 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2602,(R Z5836 u109 109),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3633,Z7072,(R u65 Z219 65)⟩,⟨Z1018,Z4676,Z1018,Z1018⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5371 u90 90),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2742 117),(R Z6154 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3859,(R (R Z7271 u64 64) u128 128),Z440⟩,⟨Z1160,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨(R u104 Z2076 104),(R Z5548 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2917 57),Z6406,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4201 u32 32) u96 96),(R (R Z7500 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1349,Z4978,Z1349,Z1349⟩,⟨Z2287,(R (R Z5646 u32 32) u96 96),Z2287,Z2287⟩,⟨Z3092,(R (R Z6652 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3454,Z6906,(R u68 (R u65 Z63 65) 68)⟩,⟨Z882,(R (R Z4466 u32 32) u96 96),(R (R Z7848 u64 64) u128 128),Z882⟩,⟨Z1659,(R (R Z5222 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2659,Z5966,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3710,Z7109,Z291⟩,⟨Z1076,(R Z4740 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5409 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6214,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z515,Z3883,Z7348,Z515⟩,⟨Z1181,(R (R Z4861 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2151,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z6450,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z707,(R (R (R Z4261 u32 32) u90 90) u96 96),Z7580,Z707⟩,⟨(R Z1420 u32 32),Z5005,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2402 47),(R Z5714 u106 106),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6719,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3528,(R Z6967 u46 46),(R u4 Z153 4)⟩,⟨Z940,Z4534,Z940,Z940⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨Z2693,Z6034,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z335 4),Z3762,Z7147,(R u4 Z335 4)⟩,⟨Z1108,(R Z4775 u78 78),Z1108,Z1108⟩,⟨(R u104 Z1961 104),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2808 53),(R Z6280 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7424,(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R (R Z4880 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6513,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7660,(R u47 Z723 47)⟩,⟨Z1476,(R Z5030 u109 109),Z1476,Z1476⟩,⟨(R u47 Z2418 47),(R (R Z5753 u106 106) u109 109),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3211,Z6764,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3572,Z7037,(R u68 Z171 68)⟩,⟨(R u4 Z982 4),(R Z4592 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1803,Z1803⟩,⟨Z2718,(R (R Z6100 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z387,Z3806,Z7192,Z387⟩,⟨Z1127,(R (R Z4810 u78 78) u91 91),Z1127,Z1127⟩,⟨(R u104 Z2013 104),(R Z5505 u91 91),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2846 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,(R (R Z4072 u32 32) u96 96),(R (R Z7452 u64 64) u128 128),Z599⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4924 u32 32) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2248,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R (R Z6566 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4382 u106 106),(R (R Z7711 u64 64) u128 128),(R Z756 u111 111)⟩,⟨Z1510,(R (R Z5060 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5787 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R (R Z6792 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6819,(R u1 Z12 1)⟩,⟨(R Z779 u32 32),(R (R Z4425 u32 32) u96 96),(R Z7728 u46 46),(R Z779 u32 32)⟩,⟨Z1535,(R (R Z5115 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2573,Z5801,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z176 1),Z3583,(R Z7049 u46 46),(R u1 Z176 1)⟩,⟨(R u4 Z990 4),Z4606,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6118,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R (R Z7226 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1134,(R Z4817 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2059 104),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6358,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z609,(R Z4126 u90 90),Z7466,Z609⟩,⟨Z1300,(R Z4948 u90 90),Z1300,Z1300⟩,⟨Z2259,(R (R Z5635 u32 32) u96 96),Z2259,Z2259⟩,⟨(R u121 Z3039 121),(R (R Z6597 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z6855 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u1 Z819 1),(R (R Z4450 u32 32) u96 96),(R (R Z7796 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1572,(R Z5148 u106 106),Z1572,Z1572⟩,⟨Z2610,Z5843,Z2610,Z2610⟩⟩,⟨⟨Z249,Z3645,(R (R Z7081 u64 64) u128 128),Z249⟩,⟨(R u53 Z1041 53),Z4702,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R Z5381 u90 90) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6172,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z459,Z3868,Z7296,Z459⟩,⟨Z1165,(R (R Z4841 u78 78) u109 109),Z1165,Z1165⟩,⟨(R u104 Z2081 104),(R (R Z5587 u32 32) u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2927 57),Z6418,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,(R Z4214 u106 106),(R (R Z7530 u64 64) u128 128),Z658⟩,⟨Z1365,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1365,Z1365⟩,⟨Z2293,(R (R Z5651 u32 32) u96 96),Z2293,Z2293⟩,⟨(R Z3100 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,Z6923,(R u4 (R u1 Z91 1) 4)⟩,⟨Z891,(R Z4482 u109 109),Z891,Z891⟩,⟨(R u65 Z1698 65),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z5982,Z2666,Z2666⟩⟩,⟨⟨Z306,Z3726,(R Z7124 u46 46),Z306⟩,⟨Z1093,(R Z4745 u78 78),Z1093,Z1093⟩,⟨Z1924,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6234,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z532,Z3963,(R (R Z7361 u64 64) u128 128),Z532⟩,⟨Z1195,(R (R Z4867 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2189,(R (R Z5603 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z6478 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4275 u90 90) u106 106),(R Z7601 u46 46),(R u47 Z712 47)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5012 u106 106),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2407 47),Z5720,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6737,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z6983,(R u68 Z160 68)⟩,⟨Z956,(R Z4554 u106 106),Z956,Z956⟩,⟨(R Z1763 u106 106),Z5280,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2703,Z6044,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z351 4),Z3780,(R Z7168 u46 46),(R u4 Z351 4)⟩,⟨Z1116,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1116,Z1116⟩,⟨(R u104 Z1966 104),(R (R Z5467 u91 91) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2819 53),Z6298,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4016 u78 78),Z7434,(R u4 Z566 4)⟩,⟨(R Z1234 u96 96),(R Z4891 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2236 u111 111),(R (R Z5619 u32 32) u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2999,Z6526,Z2999,Z2999⟩⟩,⟨⟨Z734,(R Z4334 u91 91),(R (R Z7672 u64 64) u128 128),Z734⟩,⟨Z1495,(R Z5035 u109 109),Z1495,Z1495⟩,⟨(R u47 Z2461 47),(R Z5760 u106 106),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6770,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R (R Z6828 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z783 u32 32),(R (R (R Z4431 u32 32) u96 96) u106 106),(R (R Z7740 u64 64) u128 128),(R Z783 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,Z5813,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3591,Z7058,(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R Z4622 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6126,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3835,Z7241,(R u65 Z422 65)⟩,⟨Z1139,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1139,Z1139⟩,⟨(R u104 Z2065 104),(R (R Z5517 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2895 104),Z6372,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z621,Z4146,(R Z7479 u46 46),Z621⟩,⟨Z1311,(R Z4955 u91 91),Z1311,Z1311⟩,⟨Z2268,(R (R Z5639 u32 32) u96 96),Z2268,Z2268⟩,⟨Z3072,(R Z6614 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3427,(R (R Z6883 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4457 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1595,(R Z5201 u90 90),Z1595,Z1595⟩,⟨Z2634,Z5861,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3671,Z7095,Z264⟩,⟨(R u117 Z1058 117),Z4718,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R (R Z5393 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3876,Z7305,(R (R Z487 u78 78) u90 90)⟩,⟨Z1173,(R (R Z4849 u78 78) u106 106),Z1173,Z1173⟩,⟨(R u57 Z2089 57),(R (R Z5591 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z6434 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,Z4234,(R Z7562 u46 46),Z666⟩,⟨Z1397,(R (R Z4987 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2388,(R Z5672 u109 109),Z2388,Z2388⟩,⟨(R Z3104 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,Z6935,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z914 u90 90),Z4502,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1717,(R (R Z5243 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2671,Z6000,Z2671,Z2671⟩⟩,⟨⟨Z327,Z3732,Z7129,Z327⟩,⟨Z1100,(R Z4749 u78 78),Z1100,Z1100⟩,⟨(R Z1949 u46 46),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),Z6246,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z3986 u78 78) u90 90),(R Z7388 u46 46),(R Z544 u91 91)⟩,⟨Z1209,(R Z4871 u78 78),Z1209,Z1209⟩,⟨(R u47 Z2194 47),(R (R Z5607 u32 32) u96 96),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2948 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z716,(R Z4291 u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),Z716⟩,⟨Z1469,Z5022,Z1469,Z1469⟩,⟨(R u47 Z2411 47),Z5724,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3203,(R Z6744 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,(R (R Z7008 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z968 u91 91),(R Z4570 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z5291 u109 109),Z1787,Z1787⟩,⟨Z2709,Z6068,Z2709,Z2709⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3787,Z7176,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1120,(R (R Z4795 u78 78) u90 90),Z1120,Z1120⟩,⟨Z1977,(R Z5478 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z6314,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4032 u78 78),Z7442,(R u68 Z581 68)⟩,⟨(R u57 Z1248 57),(R Z4897 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),(R (R Z5623 u32 32) u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3003 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z742,(R Z4354 u91 91),(R (R Z7687 u64 64) u128 128),Z742⟩,⟨Z1499,Z5042,Z1499,Z1499⟩,⟨(R u104 Z2495 104),(R Z5775 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3319,(R (R Z6778 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z6838 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z7762 u64 64) u128 128),(R (R Z805 u78 78) u96 96)⟩,⟨Z1564,(R (R Z5123 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2599,(R Z5823 u109 109),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z213 65),Z3596,Z7068,(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),(R Z4648 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5362 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6140,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3841,Z7252,(R u65 Z430 65)⟩,⟨Z1155,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨(R u104 Z2071 104),Z5533,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2904 104),Z6394,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4186,(R (R Z7488 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1343,(R Z4965 u91 91),Z1343,Z1343⟩,⟨Z2276,(R (R Z5643 u32 32) u96 96),Z2276,Z2276⟩,⟨Z3076,Z6634,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,(R (R Z6900 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R (R Z4462 u32 32) u96 96),(R (R Z7832 u64 64) u128 128),Z864⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5217 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2646,Z5954,Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3679,(R (R Z7106 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z4735 u78 78) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),(R Z5405 u90 90),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2757 53),Z6200,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z3880,(R Z7339 u46 46),Z493⟩,⟨Z1178,(R Z4858 u78 78),Z1178,Z1178⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5595 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2935 121),(R (R Z6447 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4252,(R Z7574 u46 46),(R Z677 u46 46)⟩,⟨(R Z1415 u32 32),Z5001,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5708 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6713,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3505,(R (R Z6945 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z924,(R Z4522 u109 109),Z924,Z924⟩,⟨Z1729,(R Z5258 u106 106),Z1729,Z1729⟩,⟨Z2683,Z6022,Z2683,Z2683⟩⟩,⟨⟨Z332,Z3739,(R (R Z7136 u64 64) u128 128),Z332⟩,⟨Z1104,(R (R Z4758 u78 78) u106 106),Z1104,Z1104⟩,⟨(R u104 Z1954 104),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2789 117),Z6260,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3994 u78 78),(R (R Z7410 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1218,(R (R Z4876 u78 78) u109 109),Z1218,Z1218⟩,⟨(R u47 Z2207 47),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2952 57),Z6501,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4303 u90 90),Z7655,(R u47 Z720 47)⟩,⟨Z1473,Z5026,Z1473,Z1473⟩,⟨(R u47 Z2415 47),(R Z5731 u109 109),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3207 u128 128),Z6754,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3566,(R (R Z7030 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R Z4586 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1797,(R (R Z5318 u90 90) u91 91),Z1797,Z1797⟩,⟨Z2715,(R (R Z6097 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R (R Z7187 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1124,(R (R Z4802 u78 78) u91 91),Z1124,Z1124⟩,⟨(R u104 Z2007 104),(R (R Z5485 u91 91) u109 109),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2843 117),(R Z6334 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4069 u32 32) u96 96),Z7448,(R u68 Z589 68)⟩,⟨Z1256,(R Z4903 u78 78),Z1256,Z1256⟩,⟨Z2245,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z6556 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4370 u32 32) u96 96),(R (R Z7704 u64 64) u128 128),(R Z753 u111 111)⟩,⟨Z1507,Z5050,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5780 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z6784,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R Z6844 u46 46),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),(R (R Z4444 u32 32) u96 96),(R (R Z7781 u64 64) u128 128),(R Z809 u96 96)⟩,⟨Z1568,Z5135,Z1568,Z1568⟩,⟨Z2606,(R Z5837 u109 109),Z2606,Z2606⟩⟩,⟨⟨Z225,Z3635,Z7073,Z225⟩,⟨Z1023,Z4683,Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5372 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6162,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z446,Z3860,(R (R Z7277 u64 64) u128 128),Z446⟩,⟨Z1161,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨(R u104 Z2077 104),(R Z5551 u109 109),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2918 57),Z6410,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z653,(R (R Z4202 u32 32) u96 96),(R Z7508 u46 46),Z653⟩,⟨Z1353,(R (R Z4979 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2289 u106 106),(R (R Z5647 u32 32) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3093,(R Z6673 u46 46),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3456,Z6907,(R u68 (R u65 Z64 65) 68)⟩,⟨Z885,(R (R Z4468 u32 32) u96 96),(R (R (R Z7851 u46 46) u64 64) u128 128),Z885⟩,⟨(R u1 Z1663 1),(R (R Z5235 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z5970,Z2660,Z2660⟩⟩,⟨⟨Z301,Z3712,(R Z7114 u46 46),Z301⟩,⟨Z1079,(R (R Z4741 u78 78) u106 106),Z1079,Z1079⟩,⟨(R u117 Z1907 117),(R Z5412 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z6218 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,Z3884,(R Z7349 u46 46),Z517⟩,⟨Z1182,(R (R Z4862 u78 78) u106 106),Z1182,Z1182⟩,⟨(R Z2157 u46 46),(R (R Z5599 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),Z6462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z708,(R (R (R Z4262 u32 32) u90 90) u96 96),Z7586,Z708⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5007,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u47 Z2403 47),(R Z5716 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,(R (R Z6970 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z941,Z4542,Z941,Z941⟩,⟨Z1744,Z5267,Z1744,Z1744⟩,⟨Z2694,Z6036,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z339 4),Z3763,Z7150,(R u4 Z339 4)⟩,⟨Z1110,(R Z4779 u78 78),Z1110,Z1110⟩,⟨(R u104 Z1962 104),(R (R Z5454 u91 91) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2809 53),Z6286,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7426,(R u4 Z560 4)⟩,⟨(R Z1230 u96 96),(R (R Z4882 u78 78) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z6514,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4322 u91 91),(R Z7663 u46 46),(R u47 Z724 47)⟩,⟨Z1478,(R Z5031 u109 109),Z1478,Z1478⟩,⟨(R u47 Z2419 47),(R Z5754 u106 106),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R Z3233 u64 64),Z6765,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3574,Z7038,(R u68 Z172 68)⟩,⟨(R u4 Z984 4),Z4596,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z6102,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3808,Z7197,(R u1 Z389 1)⟩,⟨Z1128,(R (R Z4812 u78 78) u91 91),Z1128,Z1128⟩,⟨Z2016,(R (R Z5509 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u117 Z2847 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z602,Z4080,(R Z7457 u46 46),Z602⟩,⟨Z1289,Z4932,Z1289,Z1289⟩,⟨Z2253,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2253,Z2253⟩,⟨(R u121 Z3027 121),(R (R Z6568 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z757 u111 111),Z4406,Z7713,(R Z757 u111 111)⟩,⟨Z1517,Z5064,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5788 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,Z6794,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35648 ok35648)
