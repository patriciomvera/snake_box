import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564845453319) (lf 1153025969352065062) (lf 90117)) (node (lf 3288670247) (lf 1116988373152989230) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 1022420479438716948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 7305739393590442262542) (lf 1728691) (lf 1728691))) (node (node (lf 1646745) (lf 125353251864652) (lf 1044939574134571070) (lf 1646745)) (node (lf 34637904994319) (lf 1144046255204073524) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108003719927611542) (lf 1022421580158320678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 828743701605318676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10403094675) (lf 622620) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 17046683724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563847118798886) (lf 5903597691702104670220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 855766398881218582) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 10603823134) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1080977168588996686) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676909) (lf 846753701128798220) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 7010591498306157215776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 8926101556) (lf 1153030368069730352) (lf 1204359)) (node (lf 12416589993) (lf 139649654702126) (lf 12416589993) (lf 12416589993)) (node (lf 1071970524325265550) (lf 1022425977131155478) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147447) (lf 972855591146553358) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 1117010364392734806) (lf 140750776680518) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 963883575726948406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777865) (lf 124806918438968) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 972858889681436692) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 8322121756) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858360472) (lf 835674) (lf 136351858360472) (lf 136351858360472)) (node (lf 136905372803301) (lf 8559955859918876213260) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 828750302701617184) (lf 3506491) (lf 3506491))) (node (node (lf 88521357582479) (lf 7896134291938117009438) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505150531) (lf 125352647884890) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114718415) (lf 1153049057351761932) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 8560145022098342395936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 9060532278) (lf 882806687403638840) (lf 1613957)) (node (lf 1417261) (lf 131948911968308) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 124809066528856) (lf 14430134467) (lf 14430134467)) (node (lf 113643491687329514818043960) (lf 828747003764080660) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 81605370723237347941498886) (lf 131948912361479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 12482871354) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451359) (lf 1022424880303865918) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277077) (lf 6936696430122569564182) (lf 3277077) (lf 3277077))) (node (node (lf 3825410071) (lf 131948912263196) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 139654083887216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909387) (lf 972862191303327756) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 140749837647928) (lf 3244369) (lf 3244369))) (node (node (lf 1297054836503805968) (lf 86869740830750) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 963883583311200390) (lf 1022398488668962828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 141303419314353) (lf 1153003977508569102) (lf 141303419314353) (lf 141303419314353)) (node (lf 86870478536732) (lf 6789149506826970382372) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 598033) (lf 15301640199) (lf 1153025970828460092) (lf 598033)) (node (lf 130304812884133) (lf 17046683700) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 8560009907512451268628) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 11543085084) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1116994970223067194) (lf 12550824099) (lf 12550824099)) (node (lf 57731139018789) (lf 140754334302278) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 792716004097916950) (lf 3195173) (lf 3195173))) (node (node (lf 14563942553) (lf 95668115193886) (lf 14563942553) (lf 14563942553)) (node (lf 12685099180) (lf 136347495743564) (lf 12685099180) (lf 12685099180)) (node (lf 1859755) (lf 1153011673955860492) (lf 1859755) (lf 1859755)) (node (lf 3473755) (lf 6493992592248802672672) (lf 3473755) (lf 3473755))) (node (node (lf 774711505958748292) (lf 11543347244) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012101) (lf 124804905680910) (lf 15638012101) (lf 15638012101)) (node (lf 679987) (lf 6125057700878335901710) (lf 679987) (lf 679987)) (node (lf 10603446277) (lf 1153025969217847332) (lf 10603446277) (lf 10603446277))))) (node (node (node (node (lf 155655) (lf 94566321848327) (lf 6936804530807277813808) (lf 155655)) (node (lf 3825541157) (lf 102266258800686) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 124804502519828) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131109) (lf 1153022669206519822) (lf 8121131109) (lf 8121131109))) (node (node (lf 1006739467) (lf 131948912148487) (lf 140750239809598) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1116994970222805046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1549304248486510664) (lf 1044959919260631078) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153061709118619838) (lf 7969840197942238478356) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12013723795) (lf 15301640220) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 13825261646) (lf 1515577) (lf 1515577)) (node (lf 66527500755045) (lf 7969633027961332547596) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 1153029266813255702) (lf 3408183) (lf 3408183))) (node (node (lf 34636831121423) (lf 125354929586206) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044446) (lf 1026938369496268886) (lf 139650796044446) (lf 139650796044446)) (node (lf 8523751535) (lf 1153024868095590412) (lf 8523751535) (lf 8523751535)) (node (lf 3482023) (lf 828750298675085344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 136347495333895) (lf 140749300285488) (lf 1335443)) (node (lf 3154485291) (lf 9371873826633658515502) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418185) (lf 1044959918186889238) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 1153049057485979662) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 131950321729626) (lf 17180639312) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 1144027563506122806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885001) (lf 1044959920468590648) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 720660612841209878) (lf 3293449) (lf 3293449))) (node (node (lf 84023517438318590189256710) (lf 1026933971449659420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751533025091626) (lf 17046683738) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 136905372803273) (lf 6936651388628737638412) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 972865490777735200) (lf 3227973) (lf 3227973))) (node (node (lf 105014032031895) (lf 9150512888952648220702) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369576645) (lf 131949717749850) (lf 15369576645) (lf 15369576645)) (node (lf 62129856716849) (lf 666610815545278478) (lf 62129856716849) (lf 62129856716849)) (node (lf 3441021) (lf 1153029267484344352) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 139647037456438) (lf 891813887597920312) (lf 581639)) (node (lf 33538124849165) (lf 1026922976333217844) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777861) (lf 1022407286104293408) (lf 1777861) (lf 1777861)) (node (lf 141303956054201) (lf 972862191840198676) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 113810124955787) (lf 139647037456486) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030833297) (lf 125356808634426) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364353055) (lf 1022425980218163268) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 1080989262411497500) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 963883575726948428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614443) (lf 6493974566855176880140) (lf 614443) (lf 614443)) (node (lf 3359063) (lf 103364428546108) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 1080950780309930014) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1022418279878557708) (lf 5973286983) (lf 5973286983)) (node (lf 1153054011731837104) (lf 84671925452814) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3489890311) (lf 6789194542823244169252) (lf 3489890311) (lf 3489890311)))) (node (node (node (lf 1187975) (lf 16107044871) (lf 1153030368875036732) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1117005965339246644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038389123694614) (lf 1022413883442593828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756220) (lf 7010501419716539875348) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5436088337) (lf 426012) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1080966173472718906) (lf 33538930286613) (lf 33538930286613)) (node (lf 130307766132933) (lf 127558583386192) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 7231952421693516349462) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776331) (lf 1116979577059967006) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 8855401038958056620110) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 6936768482219049484300) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 6789149504627947126816) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 11543740460) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 2007267) (lf 6936723447322287325198) (lf 2007267) (lf 2007267)) (node (lf 1116979577932939294) (lf 8560081975002093977638) (lf 1116979577932939294) (lf 1116979577932939294))))) (node (node (node (node (lf 286731) (lf 963865986695086126) (lf 1153022671488221232) (lf 286731)) (node (lf 7046897705) (lf 11677564974) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644899552838074382) (lf 140752723279892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 8560136005003482988558) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624254603) (lf 1080977167783411719) (lf 1044942872669454404) (lf 13624254603)) (node (lf 105015240155303) (lf 14362001462) (lf 105015240155303) (lf 105015240155303)) (node (lf 1549304248486395928) (lf 1022424879364341808) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17249067257) (lf 855765298430066708) (lf 17249067257) (lf 17249067257))) (node (node (lf 7748434236364146507923) (lf 1015836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 139651802185806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 62129454243913) (lf 6051198665889813790732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 140747555340310) (lf 3178809) (lf 3178809))) (node (node (lf 52228882882575) (lf 10604216350) (lf 52228882882575) (lf 52228882882575)) (node (lf 4765294659) (lf 1144031961552732246) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 1153025967607234572) (lf 7449927759) (lf 7449927759)) (node (lf 3473779) (lf 846764696245076000) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1089541) (lf 8926101558) (lf 846777890384609336) (lf 1089541)) (node (lf 11745468587) (lf 95665833852974) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540187664) (lf 124805711085606) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130775) (lf 675621313334919188) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 125353251881060) (lf 140753058463838) (lf 79174300680324)) (node (lf 62125695688745) (lf 6845841462) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558312547588464714) (lf 1022424880169648188) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3162383) (lf 855768601662570518) (lf 3162383) (lf 3162383))) (node (node (lf 711652314142883974) (lf 117653784674332) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559979) (lf 15301836900) (lf 105016045559979) (lf 105016045559979)) (node (lf 1080992018976014504) (lf 1153003977374351372) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260743) (lf 140748629688358) (lf 3260743) (lf 3260743))) (node (node (lf 855771900802187414) (lf 963857188521689118) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 56630687948871) (lf 1117018059967348836) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992432) (lf 6124994650483552600078) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359103) (lf 87967239110688) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 622599) (lf 1044936275599687736) (lf 1630343)) (node (lf 103915460059301) (lf 13825065012) (lf 103915460059301) (lf 103915460059301)) (node (lf 1613973) (lf 1022420480244023328) (lf 1613973) (lf 1613973)) (node (lf 9445854497302812229816) (lf 6051252713483388846100) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600842263877932630150) (lf 10603446300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026328720) (lf 12483264570) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 17248755873) (lf 1044959921273897028) (lf 17248755873) (lf 17248755873)) (node (lf 3490079) (lf 738672808569372694) (lf 3490079) (lf 3490079))) (node (node (lf 10268893333) (lf 1117024657037197340) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 117653784674380) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056429) (lf 720652911562194956) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 140750240301118) (lf 3211609) (lf 3211609))) (node (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1022424876948422668) (lf 7047028805) (lf 7047028805)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563)) (node (lf 1105948) (lf 1153018272636338212) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1187973) (lf 1089660) (lf 972880879913992252) (lf 1187973)) (node (lf 8707709976289488437388) (lf 8322236468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804250415255) (lf 1022424878559035428) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 6789194534027151147028) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456911) (lf 131948911951900) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 13825065036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130307497435301) (lf 1044959922616074328) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 828744801116946454) (lf 3375405) (lf 3375405))) (node (node (lf 102265185853578) (lf 86867458834462) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705583) (lf 113256543502414) (lf 69823216705583) (lf 69823216705583)) (node (lf 7584194605) (lf 1153018271025725452) (lf 7584194605) (lf 7584194605)) (node (lf 3408231) (lf 6936768493214165762080) (lf 3408231) (lf 3408231))) (node (node (lf 88859811120682653817520134) (lf 7896134299634698403884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 124804099981326) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 747675609777618958) (lf 2023651) (lf 2023651)) (node (lf 94566925910060) (lf 7231952430489609371686) (lf 94566925910060) (lf 94566925910060))))) (node (node (node (node (lf 1138821) (lf 1116988374025961518) (lf 1153024870511509552) (lf 1138821)) (node (lf 15637749927) (lf 11677777966) (lf 15637749927) (lf 15637749927)) (node (lf 113813011087502) (lf 1022408384944848918) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 1153029266276384782) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1026938371845161046) (lf 1153049061109858372) (lf 11476885643)) (node (lf 96218744414351) (lf 16107044918) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384969) (lf 1130506872911527992) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 882786897133862932) (lf 3416479) (lf 3416479))) (node (node (lf 83417800140907063963435012) (lf 6040420380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513960) (lf 131955757547606) (lf 16644513960) (lf 16644513960)) (node (lf 66527500738601) (lf 7010429357724455305228) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 140747555454998) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613844549646) (lf 1080950779504328734) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14161600707) (lf 9372026971011221946454) (lf 14161600707) (lf 14161600707)) (node (lf 7449731119) (lf 76972122832908) (lf 7449731119) (lf 7449731119)) (node (lf 3424633) (lf 1153024869437767712) (lf 3424633) (lf 3424633)))) (node (node (node (lf 565253) (lf 8926216246) (lf 1153024871048380472) (lf 565253)) (node (lf 12550791339) (lf 9372062977818008420398) (lf 12550791339) (lf 12550791339)) (node (lf 6107586627) (lf 124807321698366) (lf 6107586627) (lf 6107586627)) (node (lf 66527500640313) (lf 1153003977911222292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 43433863553039) (lf 1117018060839911524) (lf 43433863553039) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 131949717749814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825364451415) (lf 138001326522428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 140747824349206) (lf 3293455) (lf 3293455))) (node (node (lf 963857191810515078) (lf 1117010363385823260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 1015910) (lf 103916399583387) (lf 103916399583387)) (node (lf 909421) (lf 828747003227209740) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 855785094605422648) (lf 3440975) (lf 3440975))) (node (node (lf 1318945) (lf 9371909846634584522782) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1144046255204171888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303419363505) (lf 7305586271203111387150) (lf 141303419363505) (lf 141303419363505)) (node (lf 3473791) (lf 8560262115688654241824) (lf 3473791) (lf 3473791)))) (node (node (node (lf 335879) (lf 14362001415) (lf 1044936275599802424) (lf 335879)) (node (lf 103915728511117) (lf 835636) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 1022425977802244128) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 7010483405318030360596) (lf 1024123) (lf 1024123))) (node (node (lf 1140973581) (lf 86867458637852) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 9150512904345811009594) (lf 3691421747) (lf 3691421747)) (node (lf 1876195) (lf 1022435875957178438) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 7969741119849947774998) (lf 3244321) (lf 3244321))) (node (node (lf 10805780629) (lf 94568603549726) (lf 10805780629) (lf 10805780629)) (node (lf 33538661785629) (lf 139646433181772) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056431) (lf 6789140486433576091660) (lf 2056431) (lf 2056431)) (node (lf 3342681) (lf 140751985131608) (lf 3342681) (lf 3342681))) (node (node (lf 88253503491431971867082756) (lf 927836086473228332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 124803965763596) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 720654011073822734) (lf 974931) (lf 974931)) (node (lf 8926216220) (lf 8560118002699601379364) (lf 8926216220) (lf 8926216220)))) (node (node (node (lf 1253521) (lf 17046683655) (lf 1153049060572987452) (lf 1253521)) (node (lf 26941189349391) (lf 131948912361524) (lf 26941189349391) (lf 26941189349391)) (node (lf 972895731106496662) (lf 140752723410980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544365527102) (lf 1153018271562596372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 792721505079378060) (lf 6845546524) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34638441930775) (lf 835660) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003056068993060733092) (lf 17181728862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 846759198686937110) (lf 3457327) (lf 3457327))) (node (node (lf 33537319477261) (lf 7600896314765679738910) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216672799) (lf 1144027563506221134) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389500973) (lf 828739303558807564) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 792721501656055840) (lf 3309929) (lf 3309929))) (node (node (lf 95668787273862) (lf 94566322225196) (lf 95668787273862) (lf 95668787273862)) (node (lf 42336231399437) (lf 124804905730068) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 792711606051405838) (lf 2056403) (lf 2056403)) (node (lf 963864887183458348) (lf 7969840207837843128358) (lf 963864887183458348) (lf 963864887183458348)))))) (node (node (node (node (node (lf 155653) (lf 1080958476085460999) (lf 1153030367398641702) (lf 155653)) (node (lf 3825541159) (lf 11677384750) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1022421578950361108) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 828740402130911246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1646761) (lf 125351037075463) (lf 140750239694910) (lf 1646761)) (node (lf 25841409253391) (lf 136347764326452) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 1153022669609173012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 13825064988) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 117661569302606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563297027211302) (lf 6493893502061884063756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 8560145016600784257046) (lf 3309873) (lf 3309873))) (node (node (lf 18144022421519) (lf 113260301500446) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551768223) (lf 1117005965608026190) (lf 140200551768223) (lf 140200551768223)) (node (lf 131957302001836) (lf 7969840193544191967244) (lf 131957302001836) (lf 131957302001836)) (node (lf 3375473) (lf 7231952427191074488352) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 117656670355508) (lf 1044931877553176624) (lf 1204363)) (node (lf 15637815465) (lf 7896134300734210031662) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 1022435872735952918) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 1153040261392826382) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 117656670666838) (lf 1153049061244076102) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 113255738097718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2040025) (lf 1022435875017654328) (lf 2040025) (lf 2040025)) (node (lf 3211529) (lf 1044916484390502420) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 139646433067036) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 16107044954) (lf 1531963) (lf 1531963)) (node (lf 132506789388489) (lf 1153002877862707212) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 846764701211131936) (lf 3522875) (lf 3522875))) (node (node (lf 105014166282391) (lf 927828390697353246) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953832472922519257092) (lf 1144039658134208602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 1153025968949411872) (lf 3375485) (lf 3375485)))) (node (node (node (lf 122887) (lf 131950321729590) (lf 1153029269094957112) (lf 122887)) (node (lf 33538393350181) (lf 136347495350324) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 15234973790) (lf 14430134419) (lf 14430134419)) (node (lf 141303956299961) (lf 846761402273595412) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81605370723245044590043142) (lf 136347495743493) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132503030849705) (lf 113262180548666) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364418639) (lf 124807321092158) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 7231844335302459260950) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 8322236444) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 16644014200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909355) (lf 84671791349772) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 855787293628678204) (lf 3260753) (lf 3260753))) (node (node (lf 10805829785) (lf 1144001175227154462) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 124804905664524) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837160) (lf 720660612304338958) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 94566925828124) (lf 7010510435711887654948) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 598041) (lf 1089638) (lf 882808886426894396) (lf 598041)) (node (lf 130303739076749) (lf 136347495530548) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 140752723378208) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 1153009475469443092) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 94563100622876) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 102262903619642) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076773038304280644) (lf 124809065988176) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 1153018271696814102) (lf 3227941) (lf 3227941))) (node (node (lf 14564139161) (lf 8855220868584682405918) (lf 14564139161) (lf 14564139161)) (node (lf 1548474) (lf 131949717749836) (lf 1548474) (lf 1548474)) (node (lf 2056395) (lf 6789149493632830849036) (lf 2056395) (lf 2056395)) (node (lf 3490139) (lf 6789140497428692369440) (lf 3490139) (lf 3490139))) (node (node (lf 8412490009117514285188) (lf 113261241024556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 111830139851395718072385586) (lf 738668410522861582) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 10604290078) (lf 140748494864420) (lf 10604290078) (lf 10604290078))))) (node (node (node (node (lf 286727) (lf 1144008871808172039) (lf 7969822198936891752496) (lf 286727)) (node (lf 7046766629) (lf 7600896323561772761134) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 1022435872601735188) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131061) (lf 846754800640425998) (lf 8121131061) (lf 8121131061))) (node (node (lf 9597722763) (lf 136348368306252) (lf 1153049060707205182) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 102262903357494) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549287205854838808) (lf 140752723427366) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153061709118554302) (lf 846758100114833428) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14161207443) (lf 835612) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 131955220676686) (lf 31339772813353) (lf 31339772813353)) (node (lf 57731273498697) (lf 1152999579327774732) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 891795195900248086) (lf 3424567) (lf 3424567))) (node (node (lf 52229017165839) (lf 10604036126) (lf 52229017165839) (lf 52229017165839)) (node (lf 1144019321196232862) (lf 1080981565830021206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584211023) (lf 855760900383555596) (lf 7584211023) (lf 7584211023)) (node (lf 3359091) (lf 8560118000500578123808) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 8926494772) (lf 1153049059767681072) (lf 1597587)) (node (lf 3959791659) (lf 963865983809404974) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418129) (lf 140754333909014) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098436) (lf 136348368306266) (lf 140753058463824) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 117653784674358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711884953) (lf 140752723574840) (lf 16711884953) (lf 16711884953)) (node (lf 3326217) (lf 792718206879268886) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 1080977167783411740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281258) (lf 15301656676) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 136905372803241) (lf 675616915288408076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 87971265757216) (lf 3260741) (lf 3260741))) (node (node (lf 105014032031887) (lf 927828392979054622) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 136347764326490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722695761) (lf 7969660050658608447502) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473789) (lf 891800692518862880) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1171591) (lf 12483338298) (lf 8560181064089500958776) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1080966172666970164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 2007257) (lf 1022408385615937568) (lf 2007257) (lf 2007257)) (node (lf 136904835801273) (lf 84672328220692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 113811198828687) (lf 1144046255204073479) (lf 113811198828687) (lf 113811198828687)) (node (lf 797232803100295312) (lf 12483084346) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 2105561) (lf 124807723745348) (lf 2105561) (lf 2105561)) (node (lf 3326231) (lf 1153009475603660822) (lf 3326231) (lf 3326231))) (node (node (lf 3825475609) (lf 1117018059967332380) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 113256543404108) (lf 1548349) (lf 1548349)) (node (lf 109412288176133264657432618) (lf 6789122472035066576908) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424599) (lf 1044938477978583100) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 9372026940224896368670) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1022420478901846028) (lf 7047028807) (lf 7047028807)) (node (lf 1153054011731804336) (lf 84671925567502) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 9060122652) (lf 6936768495413189017636) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1253511) (lf 16644087928) (lf 972880879511273532) (lf 1253511)) (node (lf 8707655931444491223180) (lf 117653784674356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748119) (lf 1022418281489170468) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065690684) (lf 7231862348601457147924) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5436219409) (lf 5100699676) (lf 5436219409) (lf 5436219409)) (node (lf 64325524332597) (lf 1116994970491748410) (lf 64325524332597) (lf 64325524332597)) (node (lf 130307766132901) (lf 17181728848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 7305739397988488773654) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 10603642910) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 9150548944137946316878) (lf 34638576148527) (lf 34638576148527)) (node (lf 7584194661) (lf 7010555458514021908492) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 6936723457217891975200) (lf 3424613) (lf 3424613))) (node (node (lf 56628540153895) (lf 139649520484396) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107537483) (lf 78071970005006) (lf 6107537483) (lf 6107537483)) (node (lf 2007251) (lf 7305658328797149446158) (lf 2007251) (lf 2007251)) (node (lf 86869740339205) (lf 1153018272770555942) (lf 86869740339205) (lf 86869740339205))))) (node (node (node (node (lf 548875) (lf 95666437832750) (lf 846773492338098224) (lf 548875)) (node (lf 11342766245) (lf 113261375242286) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 140754333892628) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 1153024868229808142) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403045515) (lf 1117005966212005966) (lf 972885277960503364) (lf 10403045515)) (node (lf 97318524477583) (lf 737334) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777879) (lf 140752723509296) (lf 1777879) (lf 1777879)) (node (lf 17249067249) (lf 855765299369590804) (lf 17249067249) (lf 17249067249))) (node (node (lf 1220629) (lf 17046683676) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 14362034262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 62129454243881) (lf 6493920523659648335884) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227961) (lf 972859989193064470) (lf 3227961) (lf 3227961))) (node (node (lf 52231030431767) (lf 139648580960286) (lf 52231030431767) (lf 52231030431767)) (node (lf 13356277955) (lf 1080981565830119510) (lf 13356277955) (lf 13356277955)) (node (lf 7449927727) (lf 891789697402585100) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 7969840204539308245024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106501) (lf 113258757996598) (lf 7969840217733447778360) (lf 106501)) (node (lf 11611234467) (lf 1144009971320176686) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226405969936) (lf 124806382174256) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114783959) (lf 7969669061156398088212) (lf 17114783959) (lf 17114783959))) (node (node (lf 94567463469188) (lf 1080989263820882020) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695688721) (lf 8322236470) (lf 62125695688721) (lf 62125695688721)) (node (lf 1558312547387064394) (lf 124807186874428) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211535) (lf 84672462323734) (lf 3211535) (lf 3211535))) (node (node (lf 7895918115861830975622) (lf 1026938369496236060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117020815994978472) (lf 720660612170121228) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342663) (lf 96767358779440) (lf 3342663) (lf 3342663))) (node (node (lf 855771900802187406) (lf 8855401012569777553438) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98530627489893313900199942) (lf 131949717749862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510795824) (lf 6493929531958414721038) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3383707) (lf 1044923081460154400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 57349) (lf 13825515598) (lf 140749837041720) (lf 57349)) (node (lf 103915460059277) (lf 14362001460) (lf 103915460059277) (lf 103915460059277)) (node (lf 2007189) (lf 1130506871300915232) (lf 2007189) (lf 2007189)) (node (lf 9187586568371679461560) (lf 6493974571253223391252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7600842271574581174406) (lf 86866519113756) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1080961229026295952) (lf 139650460008506) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 17181638816) (lf 140752723673156) (lf 17181638816) (lf 17181638816)) (node (lf 3522847) (lf 6789149499130388987926) (lf 3522847) (lf 3522847))) (node (node (lf 10805780631) (lf 131949717749788) (lf 10805780631) (lf 10805780631)) (node (lf 33539064438813) (lf 117656066375756) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941707) (lf 720652912501719052) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 140750642954308) (lf 3227993) (lf 3227993))) (node (node (lf 8338730055520019054755) (lf 7895990184446622285868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1022425976460066828) (lf 5973352521) (lf 5973352521)) (node (lf 958547) (lf 6789122473134578204686) (lf 958547) (lf 958547)) (node (lf 5100503047) (lf 6936804524210208047140) (lf 5100503047) (lf 5100503047)))) (node (node (node (lf 1253509) (lf 1015815) (lf 1153040264479834172) (lf 1253509)) (node (lf 1433647) (lf 125351171489844) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1022435873675477028) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 6936768486617095995412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805715085) (lf 139646432870428) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 14362001484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003074085041039229124) (lf 140752723837016) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 8560117995003019984918) (lf 3391789) (lf 3391789))) (node (node (lf 102264984453258) (lf 1116979577059983390) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705567) (lf 1080977167783510094) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389501029) (lf 6936804511016068513804) (lf 8389501029) (lf 8389501029)) (node (lf 3424615) (lf 7010555469509138186272) (lf 3424615) (lf 3424615))) (node (node (lf 783718705347707014) (lf 927836087278747692) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 113263322349706) (lf 1044959917650018318) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 1153012773601722382) (lf 2023635) (lf 2023635)) (node (lf 11543814188) (lf 8560118003799113007142) (lf 11543814188) (lf 11543814188))))) (node (node (node (node (lf 1204357) (lf 8925921332) (lf 1153025970023153712) (lf 1204357)) (node (lf 11879653541) (lf 131953073193006) (lf 11879653541) (lf 11879653541)) (node (lf 1071970524325265550) (lf 1022418280549646358) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523817079) (lf 1153030365788028942) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624369291) (lf 117656804704342) (lf 1044943972181082182) (lf 13624369291)) (node (lf 105015105904783) (lf 16643981366) (lf 105015105904783) (lf 105015105904783)) (node (lf 16711885015) (lf 1022421581366280248) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 1153029266679037972) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 125351037075484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644513944) (lf 136353804124246) (lf 16644513944) (lf 16644513944)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 1153049058022850582) (lf 3391803) (lf 3391803))) (node (node (lf 88521357615255) (lf 1116979577060163614) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161633475) (lf 1117010363654537302) (lf 14161633475) (lf 14161633475)) (node (lf 17114734831) (lf 140746884251660) (lf 17114734831) (lf 17114734831)) (node (lf 3449251) (lf 855771895499833376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 9060433974) (lf 855785090578890808) (lf 1155205)) (node (lf 11745452171) (lf 1144009971320455214) (lf 11745452171) (lf 11745452171)) (node (lf 1761491) (lf 124807724351556) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 720660612706992148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 43433863667727) (lf 1117018059967332359) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914660876304) (lf 1144046255204073526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232909938719) (lf 1044959920737026108) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326223) (lf 6125039690877872898070) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 117656066375708) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 17046683750) (lf 105015911276715) (lf 105015911276715)) (node (lf 893027) (lf 846761401736724492) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 101165405175864) (lf 3457359) (lf 3457359))) (node (node (lf 10625473221738958618640) (lf 86868264435742) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 927851487757353094) (lf 1144050653250683000) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 141303419347177) (lf 7969669057857863204878) (lf 141303419347177) (lf 141303419347177)) (node (lf 3506559) (lf 1044923081460269088) (lf 3506559) (lf 3506559)))) (node (node (node (lf 598023) (lf 737285) (lf 140749837156408) (lf 598023)) (node (lf 130304812916909) (lf 16107044916) (lf 130304812916909) (lf 130304812916909)) (node (lf 48934106587207) (lf 124805307826208) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 720657309608706068) (lf 1040507) (lf 1040507))) (node (node (lf 2214731791) (lf 86868263944220) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9371873833230728282170) (lf 3959857203) (lf 3959857203)) (node (lf 1859779) (lf 124807858077766) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 747680007824130070) (lf 3277089) (lf 3277089))) (node (node (lf 12416393365) (lf 7895981169550786134046) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 125351171489868) (lf 68723570810925) (lf 68723570810925)) (node (lf 1958091) (lf 6936714439023520940044) (lf 1958091) (lf 1958091)) (node (lf 3359067) (lf 127553684439134) (lf 3359067) (lf 3359067))) (node (node (lf 88255274414891845003001860) (lf 963864884029063212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 1044959917515800588) (lf 14564270279) (lf 14564270279)) (node (lf 974899) (lf 7969714093854136991758) (lf 974899) (lf 974899)) (node (lf 131948911755271) (lf 1153022670682914852) (lf 131948911755271) (lf 131948911755271)))) (node (node (node (lf 1384593) (lf 17046757502) (lf 1153029269497610302) (lf 1384593)) (node (lf 34637904994343) (lf 136347495743540) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270019068054) (lf 140754334023716) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457101795695841518534718) (lf 6936804515414115024916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1204243) (lf 136347495350300) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 16107044940) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003074083391570215076) (lf 17181925470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 7969840199041750106134) (lf 3178801) (lf 3178801))) (node (node (lf 33537050976269) (lf 837756398149779486) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216607263) (lf 1080977167783608398) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315497005) (lf 8560117989505461846028) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 8560081971703559094304) (lf 3359083) (lf 3359083))) (node (node (lf 95668720124038) (lf 95661135921198) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 1153018271159943182) (lf 2056371) (lf 2056371)) (node (lf 94566926204972) (lf 8560136018197622521894) (lf 94566926204972) (lf 94566926204972)))))) (node (node (node (node (node (lf 548869) (lf 1116987273641295879) (lf 1044926379995037734) (lf 548869)) (node (lf 7046766631) (lf 95663551856686) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 1022424877485293588) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007157) (lf 828740403070435342) (lf 2007157) (lf 2007157))) (node (node (lf 7379454317793767374980) (lf 8926314572) (lf 972881979425620030) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 1144050653250650164) (lf 34637770743823) (lf 34637770743823)) (node (lf 66526426882121) (lf 1022425978204897318) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153061709118619886) (lf 7010609506107596963860) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14161191059) (lf 14362001436) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 13825163342) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1908841) (lf 6789041407241773760524) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 1153025968278323222) (lf 3424565) (lf 3424565))) (node (node (lf 34636831121431) (lf 117658348077086) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015844126878) (lf 9372062995410194464846) (lf 105015844126878) (lf 105015844126878)) (node (lf 1957999) (lf 846753702068322316) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 828750297735561248) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 125353251864628) (lf 140749300170800) (lf 1335435)) (node (lf 15637881001) (lf 927837186790375470) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434569) (lf 124804636852246) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 1044913185855619086) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 1144031962157006934) (lf 1044953867785797712) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 1080977167783411766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777817) (lf 101161714303032) (lf 1777817) (lf 1777817)) (node (lf 3227913) (lf 140747421237268) (lf 3227913) (lf 3227913))) (node (node (lf 47832447049751) (lf 963883575726948380) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665770) (lf 16643981402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 132506789388457) (lf 5903633720499123699724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 855771900465889312) (lf 3350935) (lf 3350935))) (node (node (lf 105014166282383) (lf 927828391502659614) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940559313576148996) (lf 136347495743578) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040714415) (lf 6051198666989325418510) (lf 16040714415) (lf 16040714415)) (node (lf 3391869) (lf 882793493264105504) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 136348368306230) (lf 891813886658396216) (lf 188423)) (node (lf 26941055082509) (lf 12482723892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728709) (lf 127558583795816) (lf 1728709) (lf 1728709)) (node (lf 141303956283577) (lf 855768601528352788) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 113810124972175) (lf 136348368306278) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030849681) (lf 117660227125306) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641437727) (lf 138001460740158) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211543) (lf 720658409120333846) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 139646433181724) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 139654620758136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811083) (lf 1044919785341386764) (lf 811083) (lf 811083)) (node (lf 3293521) (lf 103364428431420) (lf 3293521) (lf 3293521))) (node (node (lf 10805829777) (lf 1080950779504541726) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464107210014896) (lf 846761401870942222) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 95666437472284) (lf 8560036937906308562980) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 79791760605869320014184452) (lf 835591) (lf 7969876248729490063420) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 113255738097716) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215151174) (lf 140754333990944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 6493992585651732906004) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957261) (lf 1080958476085461020) (lf 5435957261) (lf 5435957261)) (node (lf 102266595197074) (lf 1144016568389943354) (lf 102266595197074) (lf 102266595197074)) (node (lf 107598678076773038304280612) (lf 15234482256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 6936804516513626652694) (lf 3260709) (lf 3260709))) (node (node (lf 7969822190145161576596) (lf 86865042898974) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685099180) (lf 8412679181188222074958) (lf 12685099180) (lf 12685099180)) (node (lf 1663147) (lf 6936723446222775697420) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 6936714450018637217824) (lf 3539291) (lf 3539291))) (node (node (lf 1026913085091496068) (lf 117659287601196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1044953874296258756) (lf 1022408384407977998) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023669) (lf 1153011674090078222) (lf 2023669) (lf 2023669)) (node (lf 10604306462) (lf 972867685774458916) (lf 10604306462) (lf 10604306462))))) (node (node (node (node (lf 548871) (lf 95666437521454) (lf 828759094768107568) (lf 548871)) (node (lf 3825606697) (lf 9150422825756193669166) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 124804502634516) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 7969840194643703595022) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 8926494796) (lf 8560181070686570725444) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 622646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549304248486510616) (lf 140754334040102) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1148555360443678910) (lf 8560136008302017871892) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013756563) (lf 16107044892) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 136353267253326) (lf 31339772813337) (lf 31339772813337)) (node (lf 57731273498665) (lf 693635715870916620) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 1153030366324899862) (lf 3473719) (lf 3473719))) (node (node (lf 52231030448159) (lf 131951999451166) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650795946142) (lf 1117010363385856086) (lf 139650795946142) (lf 139650795946142)) (node (lf 7584210991) (lf 855760901323079692) (lf 7584210991) (lf 7584210991)) (node (lf 3391859) (lf 1153022670414479392) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 1089590) (lf 7010609525898806263864) (lf 1597603)) (node (lf 3959808043) (lf 8855401021365870575662) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 124805308432416) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 6789077440436839301140) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743115) (lf 8926494810) (lf 1044953867785846872) (lf 95117487743115)) (node (lf 1450033) (lf 117654589980726) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002698) (lf 140754334187576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 828747003898298390) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 113258019799068) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751532957909034) (lf 131956697071716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117024664621449416) (lf 675616916227932172) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342661) (lf 1044923084815794208) (lf 3342661) (lf 3342661))) (node (node (lf 105014031999119) (lf 9371873817837565493278) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1144050653250650202) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 1153002877996924942) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506557) (lf 7969885240535582031904) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 622597) (lf 1153030368606601272) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1116994970222805044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777813) (lf 1022413883174158368) (lf 1777813) (lf 1777813)) (node (lf 9445854497302812360920) (lf 1044919785878257684) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6420178585566483398790) (lf 136348368339064) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080961229026328744) (lf 131953878499386) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777825) (lf 1022435875822960708) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 6789140491931134230550) (lf 3391773) (lf 3391773))) (node (node (lf 5972959257) (lf 131948912361500) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 1080977167783411788) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958125) (lf 6936696424625011425292) (lf 1958125) (lf 1958125)) (node (lf 3473751) (lf 140750106083388) (lf 3473751) (lf 3473751))) (node (node (lf 12013838499) (lf 9372062969021915398174) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1130506869958737932) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011597586608) (lf 140747824283662) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 229381) (lf 792723700679311396) (lf 229381) (lf 229381)))) (node (node (node (lf 1384583) (lf 16643981319) (lf 103360401899580) (lf 1384583)) (node (lf 8707709976289488486540) (lf 117656066375732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415303) (lf 1022420480512458788) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 6936723450620822208532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9731956877) (lf 6040223772) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 9372062984415078187066) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705812644005) (lf 17181925456) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 828744800177422358) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 927828389891850270) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148511) (lf 963883578277150798) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389533805) (lf 792710505600253964) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 8560036935707285307424) (lf 3457381) (lf 3457381))) (node (node (lf 56628540203047) (lf 1116987273641558060) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 124804099866638) (lf 6107553867) (lf 6107553867)) (node (lf 2007219) (lf 747675608838094862) (lf 2007219) (lf 2007219)) (node (lf 783720902088310828) (lf 6936804525309719674918) (lf 783720902088310828) (lf 783720902088310828))))) (node (node (node (node (lf 286739) (lf 1026916381478387758) (lf 7969840213335401267248) (lf 286739)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 124804905746454) (lf 131405532684431) (lf 131405532684431)) (node (lf 2040053) (lf 855762000834707470) (lf 2040053) (lf 2040053))) (node (node (lf 11476787339) (lf 1144027564110495822) (lf 8560262135479863541828) (lf 11476787339)) (node (lf 105015240155279) (lf 15301640246) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564384969) (lf 140754334122032) (lf 14564384969) (lf 14564384969)) (node (lf 17249018097) (lf 8560145015501272629268) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004465171) (lf 113254932774940) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308765289616048152) (lf 125358687682646) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 1153040261929697302) (lf 3277113) (lf 3277113))) (node (node (lf 52231030431759) (lf 927828389892030494) (lf 52231030431759) (lf 52231030431759)) (node (lf 13624713411) (lf 117656066506838) (lf 13624713411) (lf 13624713411)) (node (lf 8523735119) (lf 7969885229540465754124) (lf 8523735119) (lf 8523735119)) (node (lf 3375481) (lf 846764697184600096) (lf 3375481) (lf 3375481)))) (node (node (node (lf 172037) (lf 117656670355510) (lf 846777891324133432) (lf 172037)) (node (lf 12550774955) (lf 1080959575597563950) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 124806919045176) (lf 1728595) (lf 1728595)) (node (lf 139654621749462) (lf 675621314274443284) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 94567664820356) (lf 1080989262411497479) (lf 94567664820356) (lf 94567664820356)) (node (lf 11215841098488869093392) (lf 139646433181750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696389844703002698) (lf 138001326407740) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 84672462438422) (lf 3244303) (lf 3244303))) (node (node (lf 963853893275631750) (lf 117654589980700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648939) (lf 16107044966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117024664621220008) (lf 747682209934393356) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375437) (lf 140749300777008) (lf 3375437) (lf 3375437))) (node (node (lf 855771900802154638) (lf 9150548917749667250206) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 1144046255204073574) (lf 118211393167559) (lf 118211393167559)) (node (lf 141303419363561) (lf 6789077437138304417806) (lf 141303419363561) (lf 141303419363561)) (node (lf 3408255) (lf 140748226428960) (lf 3408255) (lf 3408255)))) (node (node (node (lf 139271) (lf 14362001413) (lf 972878680890736696) (lf 139271)) (node (lf 103915728511141) (lf 737332) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443285653) (lf 1022421579755667488) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302006923448) (lf 6789122476433113088020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7600842271574514024582) (lf 927828389891653660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080961228892078224) (lf 7896134307331279798330) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 827491) (lf 140754334285892) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 6936723451720333836310) (lf 3178785) (lf 3178785))) (node (node (lf 12416393367) (lf 1144050653250650140) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 131948912263244) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941675) (lf 8560009903114404757516) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 10335535184) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 11543150636) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 124803965648908) (lf 7047094345) (lf 7047094345)) (node (lf 958515) (lf 6936696425724523053070) (lf 958515) (lf 958515)) (node (lf 113258757996572) (lf 7305739405685070168100) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1384581) (lf 17046683653) (lf 1044938474623057980) (lf 1384581)) (node (lf 26941189349415) (lf 1080989262411497524) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 124805576376356) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 7010555462912068419604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 442396) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 737356) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003074085041039229092) (lf 140754334449752) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 1153022669743390742) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 1144001175226859550) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307647519) (lf 1117005965339344974) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693613) (lf 828739302619283468) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 792721500716531744) (lf 3457383) (lf 3457383))) (node (node (lf 783718705347707014) (lf 963864884297777196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921925) (lf 140752723230734) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7305703364793423233038) (lf 2023603) (lf 2023603)) (node (lf 94566926090284) (lf 1153022670817132582) (lf 94566926090284) (lf 94566926090284))))) (node (node (node (node (lf 1335429) (lf 425989) (lf 1153029268558086192) (lf 1335429)) (node (lf 12416524453) (lf 136351119769646) (lf 12416524453) (lf 12416524453)) (node (lf 130855776895118) (lf 1022420479572934678) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147495) (lf 1044913185855504398) (lf 8121147495) (lf 8121147495))) (node (node (lf 7453250302387237781643) (lf 1080981567239487574) (lf 140750776565830) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1015862) (lf 105015105872015) (lf 105015105872015)) (node (lf 136903762043081) (lf 1022424879901212728) (lf 136903762043081) (lf 136903762043081)) (node (lf 3514795) (lf 81370169344020) (lf 3514795) (lf 3514795))) (node (node (lf 10182836929063844724740) (lf 131948912148508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858360472) (lf 14362312790) (lf 136351858360472) (lf 136351858360472)) (node (lf 66528037642281) (lf 666609716033650700) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 747685509408800800) (lf 3440955) (lf 3440955))) (node (node (lf 88521357615247) (lf 86869740716062) (lf 88521357615247) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 9372062999808240975958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194319) (lf 8560262104693537964044) (lf 16175194319) (lf 16175194319)) (node (lf 3473785) (lf 7969849211738563002400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1220741) (lf 125353251864630) (lf 8560145035292481929272) (lf 1220741)) (node (lf 12550758563) (lf 102258474139700) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 124807858569286) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164280) (lf 747682210471264276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81604190059559036492267526) (lf 125353252061284) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 1144050653250650166) (lf 97318524526761) (lf 97318524526761)) (node (lf 69825364451407) (lf 140752723607612) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 6493974572352735019030) (lf 3178773) (lf 3178773))) (node (node (lf 1677910037) (lf 1144031961552699420) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 136355548954736) (lf 105015911276699) (lf 105015911276699)) (node (lf 893003) (lf 855768600991481868) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 972878684917268536) (lf 3178833) (lf 3178833))) (node (node (lf 10625473221738958618640) (lf 1080950779504443422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 963880284776317062) (lf 124807724097604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057856689) (lf 675618015739559950) (lf 132507057856689) (lf 132507057856689)) (node (lf 3539327) (lf 140748226543648) (lf 3539327) (lf 3539327)))) (node (node (node (lf 204817) (lf 1089626) (lf 1153049060304551992) (lf 204817)) (node (lf 130304007577741) (lf 16643981364) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 1022435873407041568) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 7969714097152671875092) (lf 1007707) (lf 1007707))) (node (node (lf 3288473615) (lf 86869740339228) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 9150548933142830039098) (lf 3557187603) (lf 3557187603)) (node (lf 1859747) (lf 1044959921408114758) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 8560036930209727168534) (lf 3326241) (lf 3326241))) (node (node (lf 14563877013) (lf 9371720695450234617886) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810909) (lf 1080989262411497548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958059) (lf 7231862344203410636812) (lf 1958059) (lf 1958059)) (node (lf 3391835) (lf 17181130846) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 11543167020) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 140752723214348) (lf 15638012103) (lf 15638012103)) (node (lf 811091) (lf 8560009904213916385294) (lf 811091) (lf 811091)) (node (lf 136347495137287) (lf 846766896207855652) (lf 136347495137287) (lf 136347495137287)))) (node (node (node (lf 1646737) (lf 117656670355532) (lf 1153030369009254462) (lf 1646737)) (node (lf 26941189316623) (lf 1117024657037197364) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 1022418281623388198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953199) (lf 828743700665794580) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1543675923) (lf 139646432886812) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 16643981388) (lf 34638307680279) (lf 34638307680279)) (node (lf 57731273252903) (lf 140753059471464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 846759199626461206) (lf 3211569) (lf 3211569))) (node (node (lf 1279055281669775380) (lf 9150422816960100646942) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 105015911243935) (lf 1117005965339443278) (lf 105015911243935) (lf 105015911243935)) (node (lf 16175177957) (lf 1153022669072302092) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 1153018272367902752) (lf 3457387) (lf 3457387))) (node (node (lf 1384489) (lf 11677368366) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 1022407285298987028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 6936804512115580141582) (lf 1859795) (lf 1859795)) (node (lf 1026915281966759980) (lf 1153024869840420902) (lf 1026915281966759980) (lf 1026915281966759980)))))) (node (node (node (node (node (lf 90119) (lf 94566926483500) (lf 140748629196838) (lf 90119)) (node (lf 3288670245) (lf 1116988373153005614) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 1022425976996937748) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389599349) (lf 8560117990604973473806) (lf 8389599349) (lf 8389599349))) (node (node (lf 1138699) (lf 131950321729612) (lf 1153040264614051902) (lf 1138699)) (node (lf 34637770711055) (lf 12482723894) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526426882073) (lf 91266109538342) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445881521099734106302) (lf 846758099175309332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403111059) (lf 737308) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 125358150811726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 62129454243941) (lf 639588118269378572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 882787996645490710) (lf 3359031) (lf 3359031))) (node (node (lf 52229017165847) (lf 10603937822) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650796044462) (lf 1144027563506499662) (lf 139650796044462) (lf 139650796044462)) (node (lf 7584211047) (lf 8560136003903971360780) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 7969822190140798730272) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597579) (lf 136348368306228) (lf 1153040263674527792) (lf 1597579)) (node (lf 1400875) (lf 9150512897748741242926) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 137998776385558) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800631) (lf 140747018584078) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000833945388945089052676) (lf 125353251864666) (lf 140751984590928) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 1117005965339246646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711884953) (lf 124806918553656) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 1153049057888632852) (lf 3260681) (lf 3260681))) (node (node (lf 84022336846697872777953286) (lf 113255738097692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751533025091634) (lf 1015898) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 136904835899561) (lf 6789077436038792790028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 87971265642528) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 8855364983772758523934) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940561512800755716) (lf 139646433280090) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1974385) (lf 6789068429939049660430) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 8560172043696106668064) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 8926494774) (lf 7969885253729721565240) (lf 319495)) (node (lf 33538393350157) (lf 963872580610506804) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728661) (lf 17181728922) (lf 1728661) (lf 1728661)) (node (lf 141303956185273) (lf 84672328106004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 113811198713999) (lf 8926494822) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833321) (lf 12482986042) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364418591) (lf 140754334236734) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927))) (node (node (lf 3825410069) (lf 125351171489820) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 17046683772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811051) (lf 140747824267276) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 972880883940524092) (lf 3342673) (lf 3342673))) (node (node (lf 88521290481808) (lf 86869740929054) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 1085498367919587504) (lf 855768601125699598) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 8925904924) (lf 1153012775078117412) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 1106053) (lf 16107217008) (lf 1153029269363392572) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1080977167783411764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151126) (lf 1022408385884373028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 6936714443421567451156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288604689) (lf 11677319196) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 9371972912422530613306) (lf 33538930286629) (lf 33538930286629)) (node (lf 107598678076771388835266596) (lf 127550328954960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 7010591492808599076886) (lf 3309861) (lf 3309861))) (node (node (lf 102815008776339) (lf 10603626526) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548460) (lf 963883576800755790) (lf 1548460) (lf 1548460)) (node (lf 9224444023323630321834) (lf 8560036924712169029644) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 738678306127511584) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 11543461932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1130506870092955662) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 6789149494732342476814) (lf 2056437) (lf 2056437)) (node (lf 963857187447488517) (lf 6789194543922755797030) (lf 963857187447488517) (lf 963857187447488517))))) (node (node (node (node (lf 155659) (lf 11678031918) (lf 8560118009296671146032) (lf 155659)) (node (lf 7046832169) (lf 9371783754641110941742) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 1044959918052671508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566517) (lf 846754801579950094) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476770955) (lf 963883579015348302) (lf 972885277557784644) (lf 11476770955)) (node (lf 97318524510351) (lf 13825065014) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691900403601495359512) (lf 1022418282294476848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358969585) (lf 1153024868632461332) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14161240211) (lf 16643981340) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 13825441870) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642343) (lf 5903624713299868942348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 82469680971798) (lf 3522871) (lf 3522871))) (node (node (lf 34636696838159) (lf 136350046027806) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 117656066408534) (lf 1597507) (lf 1597507)) (node (lf 8523735143) (lf 8560145011103226118156) (lf 8523735143) (lf 8523735143)) (node (lf 3424627) (lf 7010609512704666730528) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 442375) (lf 7231970454783723536440) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 9150548926545760272430) (lf 3959775243) (lf 3959775243)) (node (lf 101553901283135817486237712) (lf 124805576867876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 6936651393026784149524) (lf 17114800375) (lf 17114800375))) (node (node (lf 774698310208405636) (lf 139646433181703) (lf 140751984640088) (lf 774698310208405636)) (node (lf 62125695688749) (lf 1080981565829988406) (lf 62125695688749) (lf 62125695688749)) (node (lf 1558312547588464722) (lf 1022421581634715708) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3244301) (lf 846761402407813142) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532435) (lf 1144027563506122780) (lf 118208171532435) (lf 118208171532435)) (node (lf 105016045559987) (lf 136354743648356) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117024664621449384) (lf 8559964867118130970636) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227975) (lf 140748227035168) (lf 3227975) (lf 3227975))) (node (node (lf 720663361889681550) (lf 963857187716382750) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 56630151028807) (lf 139646433460314) (lf 56630151028807) (lf 56630151028807)) (node (lf 13577312605488510992464) (lf 693636815516778510) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539325) (lf 972865486348484640) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 1089612) (lf 101161378644024) (lf 1368199)) (node (lf 103915728511147) (lf 622644) (lf 103915728511147) (lf 103915728511147)) (node (lf 2007237) (lf 1022418281220735008) (lf 2007237) (lf 2007237)) (node (lf 9445854497302812360888) (lf 140747824332820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600770206283894702214) (lf 86865042718748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8855234388183685070992) (lf 136351925076026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2105505) (lf 124807723860036) (lf 2105505) (lf 2105505)) (node (lf 3490077) (lf 6936714444521079078934) (lf 3490077) (lf 3490077))) (node (node (lf 5973155865) (lf 136347495743516) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 1144027563506122828) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941731) (lf 7010483400919983849484) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 104463940173886) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 1144001175227432990) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1022421578413490188) (lf 5973286981) (lf 5973286981)) (node (lf 974965) (lf 6125039686479826386958) (lf 974965) (lf 974965)) (node (lf 1089564) (lf 8560081973902582349860) (lf 1089564) (lf 1089564)))) (node (node (node (lf 1646727) (lf 1015813) (lf 140750105477180) (lf 1646727)) (node (lf 8707709974640019669132) (lf 136347495645236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7010510426915794632724) (lf 2089087) (lf 2089087))) (node (node (lf 10805715087) (lf 6845530140) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1144016568390221882) (lf 33538661720085) (lf 33538661720085)) (node (lf 128108474179749) (lf 124809066037336) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 7969822184643240591382) (lf 3309863) (lf 3309863))) (node (node (lf 102265185853586) (lf 963857187447685150) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216705591) (lf 9371909873022863589454) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584194637) (lf 792710506539778060) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 6789194540624220913696) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 94566322110508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 1022435872199081998) (lf 13893198019) (lf 13893198019)) (node (lf 2056439) (lf 7969741115451901263886) (lf 2056439) (lf 2056439)) (node (lf 94566925893676) (lf 7010591501604692099110) (lf 94566925893676) (lf 94566925893676))))) (node (node (node (node (lf 548883) (lf 1080959577006932014) (lf 846773493277622320) (lf 548883)) (node (lf 12416524455) (lf 11677679662) (lf 12416524455) (lf 12416524455)) (node (lf 130855776895174) (lf 1022405086409916438) (lf 130855776895174) (lf 130855776895174)) (node (lf 2007269) (lf 1153025967741452302) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 117656670388310) (lf 140750642462788) (lf 13624270987)) (node (lf 131404458762415) (lf 835638) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711885015) (lf 1022420481854636088) (lf 16711885015) (lf 16711885015)) (node (lf 141304291852528) (lf 1153025968144105492) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 29139004497941) (lf 117653516156956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416516248) (lf 14362132566) (lf 12416516248) (lf 12416516248)) (node (lf 62129454227529) (lf 6936642381429482881036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 1044917583902130198) (lf 3309881) (lf 3309881))) (node (node (lf 10551960982613844549654) (lf 963857187447865374) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13624729795) (lf 1080981566635507798) (lf 13624729795) (lf 13624729795)) (node (lf 8523735087) (lf 972854491232206860) (lf 8523735087) (lf 8523735087)) (node (lf 3408249) (lf 8560136014899087638560) (lf 3408249) (lf 3408249)))) (node (node (node (lf 303109) (lf 117656804573238) (lf 8560136028093227171896) (lf 303109)) (node (lf 11611234443) (lf 1080959576402952238) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 124807187480636) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 8559964871516177481748) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 1117018059967332357) (lf 1171471) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 1080989262411497526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909938767) (lf 1022435875286089788) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 1044919786012475414) (lf 3260687) (lf 3260687))) (node (node (lf 963857191877664902) (lf 1080981565829988380) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399648923) (lf 16643981414) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150666052578913616040) (lf 792718206208180236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457357) (lf 846777895350665272) (lf 3457357) (lf 3457357))) (node (node (lf 855771350710796430) (lf 963857189998084126) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118211393151171) (lf 136347764326502) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192074417) (lf 6936651389728249266190) (lf 132507192074417) (lf 132507192074417)) (node (lf 3441023) (lf 972865486751203360) (lf 3441023) (lf 3441023)))) (node (node (node (lf 204807) (lf 14362386518) (lf 1153040264211398712) (lf 204807)) (node (lf 97318390243469) (lf 15301640244) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070428668052) (lf 1022424878290599968) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445854496202495295672) (lf 6936696429023057936404) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187857) (lf 963857187447488540) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 927843783860142138) (lf 1466419) (lf 1466419)) (node (lf 843875) (lf 124807857963078) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553))) (node (node (lf 14563877015) (lf 139646433460252) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860061) (lf 8322236492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958115) (lf 1153009474932572172) (lf 1958115) (lf 1958115)) (node (lf 3293529) (lf 17181130832) (lf 3293529) (lf 3293529))) (node (node (lf 55528894341157) (lf 94563100688428) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1022435872064864268) (lf 7047159881) (lf 7047159881)) (node (lf 974947) (lf 7305631307199385174030) (lf 974947) (lf 974947)) (node (lf 117656804573212) (lf 828752497698340900) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1646725) (lf 17046741118) (lf 140750105591868) (lf 1646725)) (node (lf 34637904994347) (lf 1117018059967332404) (lf 34637904994347) (lf 34637904994347)) (node (lf 1108004270019068102) (lf 1044959919126413348) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902398014) (lf 792714904586289172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879587985) (lf 117653515976732) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 15301640268) (lf 34638441930791) (lf 34638441930791)) (node (lf 8707908163813707907236) (lf 127558583386206) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 7010609507207108591638) (lf 3408175) (lf 3408175))) (node (node (lf 33537319477269) (lf 102265185058846) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 113258019897422) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389501005) (lf 7969822179145682452492) (lf 8389501005) (lf 8389501005)) (node (lf 3539303) (lf 7969786161343779700768) (lf 3539303) (lf 3539303))) (node (node (lf 92370185240710) (lf 963864886579478572) (lf 92370185240710) (lf 92370185240710)) (node (lf 44535388921869) (lf 140754333843470) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 792711605111881742) (lf 2056419) (lf 2056419)) (node (lf 94563100622855) (lf 846767994779959334) (lf 94563100622855) (lf 94563100622855))))) (node (node (node (node (lf 1138823) (lf 1089588) (lf 891809488611885104) (lf 1138823)) (node (lf 15637749925) (lf 11677958190) (lf 15637749925) (lf 15637749925)) (node (lf 130855776862350) (lf 1022424877619511318) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147479) (lf 140747018469390) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 1117010364258517078) (lf 1153040265150922822) (lf 1155085)) (node (lf 131403384938639) (lf 17046683702) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043033) (lf 1022425979412856888) (lf 136903762043033) (lf 136903762043033)) (node (lf 3383707) (lf 140747421122580) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931263069331460) (lf 136347495530524) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136351858360472) (lf 139652339056726) (lf 136351858360472) (lf 136351858360472)) (node (lf 108807751488355205353373736) (lf 666609716973174796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 792721505682587680) (lf 3473723) (lf 3473723))) (node (node (lf 105014166282395) (lf 1144001175227039774) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 1144031961553010774) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 140746884366348) (lf 16175194287) (lf 16175194287)) (node (lf 3187075) (lf 855771896439357472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 8926314550) (lf 1153025970560024632) (lf 1351813)) (node (lf 12550758539) (lf 117653515976756) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 15234973776) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466033208) (lf 792718206745051156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81605370651179753903570950) (lf 131950321729638) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526737) (lf 139646433460278) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232909873183) (lf 140754334220348) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157))) (node (node (lf 2214797335) (lf 6845841436) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 16107143280) (lf 105015911211163) (lf 105015911211163)) (node (lf 892971) (lf 84671791235084) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 101165405290552) (lf 3211601) (lf 3211601))) (node (node (lf 1297054836638023696) (lf 1116979577060278302) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 963883583378350214) (lf 1022395190134030348) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 141303419347121) (lf 8559964868217642598414) (lf 141303419347121) (lf 141303419347121)) (node (lf 8926216199) (lf 1153049058693939232) (lf 8926216199) (lf 8926216199)))) (node (node (node (lf 335889) (lf 15301910628) (lf 8560145037491505184828) (lf 335889)) (node (lf 103915460010125) (lf 1015860) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775720983) (lf 124805307940896) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 720657310548230164) (lf 1007675) (lf 1007675))) (node (node (lf 5435957263) (lf 1144001175226662940) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 9371909862027747311674) (lf 3959873587) (lf 3959873587)) (node (lf 1876069) (lf 140752723689542) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153012774138593302) (lf 3178789) (lf 3178789))) (node (node (lf 12416458905) (lf 783713200071098398) (lf 12416458905) (lf 12416458905)) (node (lf 68723570745373) (lf 1117018059967332428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859787) (lf 738667311011233804) (lf 1859787) (lf 1859787)) (node (lf 3440987) (lf 140753058873448) (lf 3440987) (lf 3440987))) (node (node (lf 125905692598437) (lf 102266124582956) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 140754333827084) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 1153009475066789902) (lf 811059) (lf 811059)) (node (lf 8926494748) (lf 1153024869706203172) (lf 8926494748) (lf 8926494748)))) (node (node (node (lf 1384601) (lf 8926216268) (lf 104459913527358) (lf 1384601)) (node (lf 61026184060967) (lf 131949717749812) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108004270018969750) (lf 1022420480646676518) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358953151) (lf 7969822183543728963604) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10134659219) (lf 12482723868) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1015884) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563847118798918) (lf 5460875833932270125068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 1153024868766679062) (lf 3244337) (lf 3244337))) (node (node (lf 1279055281669775372) (lf 837756400431480862) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 140200551866543) (lf 1144027563506319438) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175177901) (lf 7010609501709550452748) (lf 16175177901) (lf 16175177901)) (node (lf 3539307) (lf 6936804522011184791584) (lf 3539307) (lf 3539307))) (node (node (lf 2751782949) (lf 1080959575597154350) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 1022418280415428628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 7010591488410552565774) (lf 1859763) (lf 1859763)) (node (lf 94566926303276) (lf 855775194034716710) (lf 94566926303276) (lf 94566926303276)))))))
set_option maxRecDepth 524288 in
private def p26674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134615474d8ac6012c2ac80510836013433085ef0bce19443a68c2b10660bec6564833809e32323a6c483109220ec42088330b1e12f424d8837086e0ec43a651cd80ca1a943c986ff057146ee8dd86c68f431d4435fc7a10d7d472e35686a2a3931b640e046b98e061d9c35c51c781fa04a28e2c1570261470e3cd870a8f1f1e6c3c785e2a3831e4c3a951bf8f3e1ac28dec75323771e4c36c51a5a37646945c751bb8972130c5bb51afa35e2b428dcd19d0e3d1d3631484650e9a13fa39fc73f0d5b1e8435651b782c246c607b8084a35f0dbc54e4ac98ab22b248d4c5210b8532fe2ac8af78a52170a564caf7197e46a43318ac8a3532cc41ab890895ef2bdc2f785e709461942253c4a70ca1468e37086a298f743043844af7a352198c57b91a3192a0d84160825518f607fc8748c8ca34708041038c8d222a31ea57bc55915ee172288cc06522321d5257bc663234646a48d691af0c9633d467685290c6e2f7c8d88af6a36746cc35251b58ea646ce3c98740a363039401983d307560e4c670804908a2304c0a486a780ca1a9c3c0875509212bde5ef8ced19aa0fec57b51af99da010401d8cd517be0fec44051ad8ab2170a8d5c04b05551b8e3c986e2a35317dc2ac86630bce14842e284f504aa0d823b1c163010905c631284b9086e12bc3b187690e421eec19485430cf505be0b8802302dd469e24d847aa34b12f45b651a384b20d92391c2c10b3e0a9a25ac3290e4612d28acc6610b464562391c7230e4e1d923a5c79b0e95437e32f90dea3431c9c391519f8e1a46763c48774a24f197c1b791268ceb1ec438c865b0cea176c192519ba1ae1e8a8ccc3b119bd44ae26b912aa32f188c2c78672a32b03c40675193876213fa8a0d16b228146461108320a31f1b6c8c6d11900c91c4e3c98712a317087c29a47178ece1c5a233c43708cd46262499174a30f198c1bf868a8eb716243ad51858d3e19ca8c1c5890ce546062cf85c88efb1df42a5517f8b361a123d2c6330d091a6634c87a4a1c3108c2d9469f8cba1ec43da869f0d321e8c3ae90e0a27319741f58577227145f611c82cca2f708e42b351798cc608e41bf85a30d1a17d41a45177819610723adc65d22d61d6c8a05175887611ea8b9c66304720dfc2d183410bea1a323adc75b0ce61a7c2e787a30cc945c63d9875aa283197425884af0a82450233cc65b0cf145be2cd868aa2db189c33b516b8cb21ec43da869f0d321e8c3ae84b1095e14f42e98664a2d3041c0b65167820e04e223fc43d087e00ba168c66307021a32166c2d100f60b3223cc47f0be611e28b2c5970cb6189c1bb8674a2c716742b3516187e20fbc017515f8cb61994205915d8cb6188c2c78674a2b7135c281515986fe1a1a8abc219042613d28aac4dd03e91dee34f877b0a95454e33691518a961e8c3d9877a8d3b1a743b1514f8aee453625e865b229619943d1869f0eb61ec4864514b897a0fb42ca865b0b9e174c33990d5095945263d3875ca1ab43543ae5147805605b21cdc09b0736043c01751458a0e14028a1d12f0f6d45062ec8672a27f136c26e802ea27b18942618672a2771eac39bc7890e6d1e163d287a70f0944e63da86990eba1ec434f87a30cca174c25651378b1244d632d8674a2673e8c74b81751b2144c60e881fa8e37032c11c837d054d1a6e26c85812211102e89087b0851b135c38d871f0d321a6c37b87710efa0a34281840b0a9544be3cd8772a25b08a41578288a2570ec4281474d8eea1e243a651298a961d843c4877ca1a3434433d512785be0c92892c22d05be0cb2339c65b0ce51cd63d887b30e69448e3ad91218f661e8a88fc7890df1447606a80d3004601e4099511b8076041409051198f021a9a88bc3930775445601f821303960792057c03b04b202ba889c6bf0f421b5a7dcc0e10375041608281030c053eb62fa860108ed3eae7d58fad078e3eba7d9cfb31f720f547d74fb387ae0f4c7d94fab87920f4c7d55111807a056c042510f87ba440a886c1cb03c53e9e10a821304d13e967d28fa7079a3eca885cc59078e316a7d2c3d507a23e92884c663046a159a881c04f2205441e1c285a307114416080815b0241440e0fb802d077944060af81c6a1ff01441ee8084a1fb3efc2d68fb4a1f7043c0b650f98202048287bc33302d543d607981c6a1e7191c2e0831f21e3020429a50ef807602ba370c7a10dc143ae02790eaa1db084c02781cb03ed0a4614890e8a1d707dc00e8084a1d3013c10a81f8a1cf196487184b1064e1d6c2ea90e58d3e1e8c33650e38cb21c64390869f0d3a1e8c3b190e1895e12c42e9853d0cd9437e19585e10965437607a80b0a1b7196c31383790cf514ee29d866d0f461a7c38c878b064a151c2f1453b8a7614fc2f183250f1e1e6c38e50d98b4a108224ec631093a11da86bc7b30e31435634c87b4a1a70edc01750d1a1860ca2273c4d50c2215d427350cf83620a540d750cd89b213ca865c6c70f261ad2864c65b0b2a0fb433985d90959431e32d837306a608ac19450c58c1e15e41ad8666a1871ed4860c7a70e3542fe16d832489cf075c27350bd87c214d218dc65b0eb61d7434f86990f461ed433285390ce50c6618d807f063142ee30385770ccd42e616f832aa16f0b840fb50b58f661ec2859c397078114be03c807f05a914b629680830a5d) (q (ReplayFast.packedGroup 6 0x1aa635480648d471a8c03246a18d420192868c3710b2e196c11690d0a28b161c26b9144a39f13041b983270bc2196c19485490bb6150c33d875d8f6a1e9c3ae84ac864b197c192432d8cbe0cb2193c65f064d0cae32f832a8ccb1964332466b8cb219aa85dc659217519ee32d867a8963197425844ad8cba12b2257c65d095d12ce32e84b289cb135427250db80a2436a737c57f1cdd471602691c486c319841b0519580964652391c2310e4545be330916ea2ff19848bf51878b46461a3d2c6610f4944c60279130815f03d4057515789b2455a88bc051222d1c6e2d2871aa2cf01348b3513d8b2a44f2886c2132219441601e9104a21f086488750f9807a43e20fac04f03e907de02781f683f7013c0fd43bd80a20ef21e0c05107810eee02883ba877301441dc43bf80a20efa859c05121651a2633086888d17198434546858cc21a12346c6610d1907e602781f883c700fc0f150b7809e42da1a4c663069102ce01d80b2816300ec05841d389ba074a1cec4db0739048601e812081a3012c06840d580960352099c04d026504d602681348273013409c4137809a04da069c04b01a5033602580cc819f012c06740b5807602d2098c04d026113d626c84f489f3136427c41e1807e07820f2c03f03c9079e01f81e6875701041d543418cc60d021a1c66306850d163318344868f198c1a350c58cb2431227bc4d909ed13ee26c84fa9f8719647e144f38afa13ca670c57f19c1455602791549ac3091c1218d60a39703ac1e38558a37b033404a91b3812e159a8d6cb3f143e0abc4f44399877a136c1cc8602a2b3158411f823d0c0643962208443005d43762c78500a1b70e5c1dd4fe18096013c1524fc78c2614843264fc38cba196c5d744a78c2a129a737c2c922412e5631186251729390e70b827d200134ee318847b0bd619425efc6310c2a125c3284af78876115a32bc61517bd195632a85e50cad21061f880c9013912a625488408f6319343278163062d1dd625584d28e33185422286028e172ce41d88b1c8df3007c010816c8deb167457b46878cb21c6233ac4d70b2618ac0f685008cdb196433a446b8bd611ac32846678c1a15cc281c6590ccd019e033881e86c318bc343428b9a76390a033c06719c221c402084f3007e217c3f9835b03ae0d84033828b10ee18bc8ac428b851601cc03a8067008213cc42f8ce10fe6075c18b882d00e200fc03b8fe11fb60bdc8758fc68517019c1be87e310e20104279885f19c21fcc416835b0ae6183c32c88630b1e437486d90e50f6107ce3c486f480cf207c438804109e601cc01e8067003a00fc03a81f3062e46b47e1870b10be203c416886306ee07b47378503105a203c43181ed06ee189c337806700ea00740f9838d034a0a2a281c03b007e0d2c1ad87f3046a09ba145c57309aa218c407860f007e46cc2cb8659007600fc11a826b055a19b43d587a30f121ecc37c87750f620a2c281867b075a10344298fef8b3a107a7e1c66f00e601d418b8067003a07cc01e803f070e203c425882d10c60dc40f68e6e8e1701cc03a831700ce00740f9803d007e217c407882d10c60ddc0f6870b1cdf3fbc73782ed1f851c2e416880f10c607b416c85730cde019c03a801d03e6183c01f838d0e1646ce3f981d71f8d1c2e1bb86270b2e196401d803f046a09ac13782ad06960ccc33687ab0f521e243cd86f90e160a2c18380b7024606ba334c6590cd142fe11690bea35b127c43b862f22fd468e1278566a24316742e450dd898221727f8c437097212ba33ac667224219d239dc7890e753f0625c86729b1f3a546c781751f4134ee7918cf582ea34ea38cd0e50e3133b632f822d06d60c921b0c3611fbd338601d803f058208c41354cd58aba1722663c1ff191133161478295069102ae03291cb015532fe2ce85c2995b0b041b346878b361a1a632c03f00823f047f984e11fe1304e24d864c89e7136427947738ee61e6c39c44f38c261484279449f9826127a615c49708ed304e01e80410bf2179c5ef476d8f121db25efc4a308ad2b263308663052a0e2a3a9c379150d1d362c784fe8dbb19843318295070d1a963c986a500c91ac63a381bd0e4a1b722acc4312366019224fc49f0bce17bc65f91ad0a5615642e48ac90e9a20cc2d38c650ea6192c3588840909301948d181d890771dac3cd87a88d6332b40a58ced01d203d407882c517be2fdc0448043107602fc358879f0daa06fa41dc6610cc606040c4838b198d1d4e67685e70bde20cc63280e90c6e33d41e9814d08621d043c987530921127e2f385ef197e46b429585590b922b243a688330b4e18dc2018ced18ca03a424f865119ea0f4c0a68cd5077e20ec67080f100921014042911102aa304c6158849198933566768cf507a6100c2fc85ef08b2123c3a987930e8210cc66a883b08fa03c467dc155010933561dd9117004e33541fd90dd17bd127e67691bd093e02140788bf7081233ea8decced08060efc670840519f546c60df91bd091d20ce8db88330ca1331607e8461091e04a4646c74f0d871e7c36148498cc2198c0c08389184e061466248418956021241bd19d0ec120ce0af91b08e9b156428284d50ac6012c028841b0e9a192c419883b106d1e363d3878d0bc520ee6768ce1080e2fda41bc5f9009a01442f7847d111e33d42308ce09067) (ReplayFast.packedGroup 6 0x55410b831ca5fb1b0c374812703de060413980cca5f700cc07286a088db11b41de52f981c200cc02280fd0d461afc97bc17502354b961f092e4a5eb192c9758f0b8afa14ca20fc4cb0b91106620c841e8e0701240228f0a8d531aa438182b6a52f01fc94b52f3824e00540f752f187ba0efa977c5a307061a2a78ac4631e291e060af8780a5db16b485852eb8c9614d2974c10723891c5e1e586a48ddf020c16946e78aa6159413441f18392017402f86ef0e2e1b9c0f883130a12076a973d19d0bc54b9627483aa821b043430152e381fa046a276c4ed03c94b8610981f4a5bf13bc29b52dd801e029296dc46f02694b6624d8134a5af023405852d5813205b2359c6ad0d654b4e04480c0a5a3022c07680cea59f44d4966d0c30649434e87292bb08ee04bc86952cb84360792964c3d301d21562963c38701960e22962c4b921a14b0e3b5863ca46312e491852c181ba036c7ba52bf81d2037c6e84e6b806a00e401b8e6a8ecf0f4c67447458ece1d1295ec08101060c7a95bc07b256d4aee872847aa573188c8ae91430e994ade03c831ea56b020418f50f387b243ca959c76b0f6d4ac60e481d8a55f095c0f1434da55e0d341a788e0a55f277c1ac88fea55b0a5407882caa5570d744705235868e48d41a152a98af219aa953c23506894a9607980b4a547054c09b52a181de034a362c6bf0d894a7e049816ca53b03b405a529b8b2e19ea94cc6070cd14a5e03c82d2a52b08e41a4440187d61002949c7bb0f0d1cfe39f80a8a52315dc335528f820e04ca181c2d906054a362ae8348a4d7186c935528b89621a743dd878715314a260eb861109c91e1e1bc8786a50f0b643c752858a920cb2941c37b0ced49fe1bd927ea5030d443cf527f8b2e19e293ec61d0f1d49ee118826ca4f308c415352778c5e49d6251864ca4e7168c1bf868ca4e30fb42cc8410a4df0cdc301526da2c2159a935c665081619da934c357249d45668ac8346a48f1a2434585f5248d499e2a284aca4cb18bc3445263811600ba51ac5971469485e3079216a3d715dc8f552618c1e0c6c8a0525f82a204c292ec62b03da19d48cfd19f0601496e8b58676a237166488d5259847e0d1292bc35d0c1e19a28c7c6ab0f4506ee8c781baa4ab448c8e952538aca09b2928c1250c5a119a927d0e3064d49360ab813695d3492c53f834f15d1492e1ae83571495492610b81f8a48f15741a0524580fa0eaa921d123096149060af831e9e270ccc0b74e219e26060c710523f82a604c291ec58109f548ee2d28566a4730ccc1c45237846a0d0291ac239071948ce34e87bb0ced48c630d8607244948be3da86990cc948b62b9860d0cc948ae04a80d4a45308f423fc23f08fd489e0af8084a44b0c6c256853d0a82199420586728e4f1c9c3a05223a16a12b42a0867285cb009417252218816140a90fc39307714876281919b064d486e10c81f4a4331eb4332521786ba140a90ac3a30e4a0192909c3db07ba1932908d0b90c76483e3a48794a41b08e4155520b812603323cbc6990f2d454e1f49152a413041c903c155026145b68b6920580560eea901c2250a61480630485090c7947fe1108316a3fb1aa437781eea3f711948fcc74b0ebd47de38186a8a3eb056c09051f384720d028f8d1eb096147be04980d4a3db041409050f7a1ee42c28f5d1230a0547a609586c30d4146560499194a3cf024c06751e58b46478e3178684a3c3168c3d251df8b461a2a8eec5770cc9476e8918668a3b3181c8ebc57723a6448c3324329a3360ca28eac5a10f49474e21b91d187d612b28a9c659045a0d5c8a951cb9bbe06146e051c787da12b28dec1070261464e3548703057545b623c8477088604c2896c2230a6944962d086848e731ce43a58464a23b03c4069511b84521df220cc55b083143de82d8639215d43ce1c983bc851b166414650df8092472a055c033015512d632f84b48a77196429d50dd809646f2864c3eb21bd05c632f8170a17f056488d50b98c52464a7f8c22121e533d625e90c8998b135c86e446b8be611aa3d9c66319891e9e0bb8cf48f3f197c85f479b808a471a3a6c4d70e991e6632d8ff08f27055418b47918b1a44b23c5c04d22391e261b591248f0f196c8b64781843a0c5a3bfc08d21ed1dbe04690fa8653197c19444e389aa138a08cc035023113fe26b84fe83b700dc0ed41d9806e07621d1c03907450e9601c83a4815300cc05440a580660292053c033014d04ae022812a825301140944127808a049a08ec035023902f602180bc8183010c06040bf808602fa061c043018507c602381f083df011c0f7411f806a047a1d3c039074d046e01a811a8ed3197c85c43b380920eca33bc65b0ced140626b85008de71e9c37946cd8f4e1b32355c7b30d551d263d9876e8e871ecc3a447078f661c1a395c7810e551bb63c086ec8dcb1e0437247018f021c0235bc7810d6d1cc63c087428e5f1e0439847298f261ca2375c7930dd51b1e3c986c68e4f1e4c397470f8e4e1c3a369c7270da51b463b486d08d9f1da4367477d8f121df23bcc7890f0d1dae3cd87988e0b1e6c382472d8f361daa392c7250e591d6639287588e8f1c943a347338e4a1cca3b3c7670ef11c0e3b387028ddf1d9c37746e78ece1b9a374c79f0dd1178e3c885e28d571e2c2f1454b8efe152a032c6ab00c9))) (q (q (ReplayFast.packedGroup 6 0x1ca4352800d074543be07a90eea7ff03c490552dd8aba1594210411b8236090496e411f85da047a9fec54d0aba09a2380c7010db54fee3188480a7f3026c04c8566a2af455c0fb52e183964b821fec57707d60ff263dc2df060e31ec19253f78d1e45fa9fac0f121b94fce1f483fca31f485c16c918e96df17ac2f9865088d711e4318846b08ed26b65b789b9135a12dc4e14b6fa7e62dbc25f8b90a7e7131425d8b78855305640e342a18552157415046d1a27e18541c9860305c200ba0ccc6d103314fc607791e68da31b443dd53ef869e0c9a877c08d21dd4b8e09e92e2a7db46343aa848ea7d7179422b53e98c2a042a087c24103cd0436087810ca7cf01fc03d81c6a7cb18e424853e382be0c5a138c181038d099e133855504e14f8627781e4a7bf13bc299535fa6be4f768dd81bea7b70f741de53d983c211540f253d781e602c29dac63327694a3e0cd928ea7ab15f42e253d3821604ca1b0c68f06c10ee61ed83b8a7a3041c09a46b1879a0fec0ba89190d6212dc48b53cf843e43fa9e6c42d0e821cf439491bf0746004c05f53cb8b421a2a38bc0490e2d4f261ca83aa820b048430a8104a78f18c41de53c5844a14ca9e1c18726bd023e04780910acd4f0601a81c10dae1b6435f86a50012046a9dfc4ef07554cfe204818b017d084e109933ea77b101c05f5393806a4e4a9ddc1ab24154ee604483fb015125462bf8950a76f055c947473f807603cc042442f879a037c1fd80890e7e10ba9dac5a10d194ece2be8cbea68f16849a3868aa763104c20a8566a1e301fc878538984064e229d7c3dd21b54b7e1f092dea227052408d87a109150a3e21d84970c2a115a04ac095051e0342686c1bd2226046a3d3c7a71a194eb661b817917854eae134826f275303d40584c2988c230a29d3c37d02d94e96049913ea7474e7c474539b8ac24e6a9d0c04b00d20aac169539f980231ac64b82ef17fd4e7606d8beca73709bc965826ca73316b462d538d8bfa17a41cf8456a7130bdc1884b2b8a1e2caa5b0c50716c129de26c8a7314ee143c53a4cc7a71233441e68ce898ef4e346638c76a5630bbc95853978b8214b29cac14d028a302a9c9d18d0d82046a9c8cc9702f22f229c7c03f007609ba965c4d909ba4b2a53dc3830d1925364a68a7a98034e3c60082e717f94e3e17482ed18d94ad626c8225256a14ca9c6c20b040a319a9c5c039006e31c29c4c3d507a2332a424c1c910914e1e61b817717f14e1607080e917a94e0e01a803918094e06078829505a52f065e08bcb02ea30025e0c17717814dfe00f806901614df69b18268a6f7056c8c84be5808e010c5f25379811603427d3cfa703ed2f060bc8bc08f9716b43e553778d9204a29bac77d0e3e0caa9b9c94b19f94dc60a9936f8346071a9b6c50716794dae0948c8d091529f62838b36928f143c28a8946929b141c53e494b929a252a395c1510e554da68df80bca6cf0c3c47a5365878e1a8a9b1c4d909ba4d2a9b0c023016130be61a8c2f05da2fe24a6c94d0a1e242a9afc13f02514d760b18320a6b701240228c20a6b3039c8c9535799fa33cc31c8caa929b13644a4c94d0a1225229aac0c508394b6e26c84dd043e07924a8c2c90b911f2e13e86a88f8f1f1c3e58084929f00f496d494b89b21c964a589510a0e253a1d3c0650e4a0e9a9a9c7b526a34304193534f89b201bc0368530a69b47dc15a52138be217a4909534b843a07929a4ccdb19de118461253478356108216ec2c10b89045608a82dd05e5437e20390dea5ff089418b52db8202023489f511989b2020403f8530a207162430d9134842f011410b8dc09bcb446424547278e4e10b25fbc54d0aaa0a9a414c72f0ea911d688a933f08ab16048664217808e37cc0248e1b17ee2fd410b81f70052074422a8473220604d222ac0491c36011c6f9821703ee00a445d8e2321da379430a861725fe382422a8e2907ba14ca22ac6170c2a11d431c8e19105211541768dac9177055c96d4217808e37cc8768de50092386c041807f042e388c23783bd005604d210bc0471be6085c70482191c5201fc24186390caa20a41768dad0e5703fc09044758c72138445d43a5801a015c02d848b074a1cac3aa447388e611d4301486d8c7221b29a2c6d9037d440e040807f22054d0e10b81f6a68303fc0a88134a67f072c0f0533d81ea43ba99dc2e1047a0d0299cc15902414cde27d821f21994cd629285c682bb057487c530b8c124c2a999cd851fba091480b533181de482a997c04d009606da996c627226947ae34e87bb227917368f591d28b9717342a685caa173135c85c532ba24612ca994c6652246471a993c5a105a11e5e33287970c75486634e856d243148462c584d70a1e4842992c7970c7d4c8e3a487a2a6431eac3bc85ae9f8318947e051c98d4a472298fc58104d94c7628a863aa63746843de9134a633038c15a80a50d5a1bf298bd1350a860c9298ac59b0f491bc63bd86f0a6270714269531185b21aaa987c3e1075511fe300930308fe0d1a986c5f5068d4b0e96187b6a617145427153098be6194a983c60f06a2140a3bbc67503da1c3e3bb870f060d1cce09a810b8216042430146bb811603b40584017802e003c20380bf07661ccc35d5305a5fa1a8208ec0fd02391ac607486b108594c0e170823d068d4c062c084f4a5ff) (ReplayFast.packedGroup 6 0x1d8aa7bc50f2171449e2618b128ec70b7c1b787630a06449ca7b550184620a92973c5530ab6171233ac4d725ce19d2a7fc48309a54c7e11a931ea9fb0eb423c54fb8176132470a4303861e0c0aa7cc235059553de3b19220a24f1e8c2a190d7224d53d62bf85c4a9e71a1c19254138b12504aa78c56d0cc90e761db839ca9df0c3ca2b471d83da1c748e18300a4cf1ea43d1878f22e2499aa76c10b027153ae8ee840b227953a62878789237219d2a73c589245d47e609284bb08ce47e425754e5843207e2a71c1ed2909538628784fea9bf1e6486a8fc0a9bb16247e054dba7f205caa34c353045615c4a3454d98a5a33f2a6bc08d27ad4d4e1b993532269535606585a522ee159415354d3816e0aaa3bdc59907d21deaa45c3ed2915534606581b4a99f157413654cd8afa4332a65c57f04d5487e90f81b2998b142466254c98afe09b2a63c58f22b553163d6925686530ca433454c3845a0caa3cfc3510f3d53062b5877ca6eb135c9ba54bfa0e641e431c9038a97b18cc30150cba19602faa17c151285d52ee1a494b98bea1a32a5bc7ad23b952d634c91dca967165c89a54b18b1215b4910540f836a06c404980d08f3f503c3cf517b8b3e45ea054c08901b202a2a12c59f284952be1ee8478a95b11ec23c8441077552ae1b19038a95318cc34446ef80fa1bbaa53d0771c26064477f5495a92a0d22a52c3390acd0b4631982d0a8f34fe4a3c4d3382f634ca988c6212621528e3198a7aa943010401f84faa93f18cc23b4a7b8b4629eaa4ec4d70b220fb43be527d89ae49f2a4dc59f0719526604780b2a92f0f5c9f65495846a0d9aa34d46906554b661b38344895712ac96c53098bd64c22a49c5a50839524611c837d068950de1be9436a91f17b42fa8652a91b0fa43be51538aee16648a9548b8b321df2376c1ef0d931bb436454558b0e5152a44c08303e9521e1d6915aa90b161c287861d0a01520e287861d0c79276621189d8a903162c2d8547189ae51c2a3fc07926c14fce21193f2a8fb02340b9547b833e071aa3cc10d02e551de21185aea8eb45c42595473896615143c754718c521e3aa37c123090151b67dd8ddd03223b22a35c027005605aaa34c5df0ef9519e2a985c6a50f18849434f8183163e02125c0a30af6092aa32c07f00f20b2aa31c2210595518676381911bb5517e6ea8ec103223e52a2ec39507e5516e7078efd1b6f062c6db4e0f830e060c7075415a82a3e2475f81911ba55056a0a8ef1031636d2a2cd45902f638ac72f81911b4551666a98d0103223492870c58b21c1515e0f6920ea8ab143c2d85453a20201ec920529586fe4a52244c4d70c5607b424454518c6211eaa27d297287d34860bb81791a4151361f584b2a8971acc9695449811e02c2a23c17702f234529d5d3ab011a09baa22c0f50169451e01391468e8f01943a3842ca88701f404081c6a88314bca1fc0f7038d411e11182d49ddf41547778463208d2e76026804b03692aee16c8aba970b2eb45c284b7173950f61709421069150ee99b85352199483e30e85870a1e1404907863ca873160412a84f509f60f848965437819606caa1ac4fb266e0782a19c2c10e3545de2d29176a19308e41be83488a970fac2a5877d23421d84864475d9f8210dc25c875ca23f0234059470d8afe1722144c1ed06020a2488f870ca863031420c542f81fe04ca272c5730c1a1392921c3eb248648b2a16c4c1228150ae2bf823504d150a6a109302a58714549619102a6eb08b42c9865f26e9467e0f6919f284f142433a5425846215fc2b35423898219e433b85430a82176425a46118c221454a0e41998b2e132405d81990cf55086012802902d947c61f591f08de30abc11486f1049508ce012823327554c1e05183591ab54ace1bb941d2566440a910d22122694a06983919b2501507e2838674a7df0b6c9f7541d861e188431e53c1828a4f028acc66322b148be2b6922ea82715b4a094d0d828a34329d0c06d274148463149210a5930534964439980a20e6298dc6272635500e1eb9402802f037c00b52f9827e4be292fc0ff24bd1dde3158776a837162499653e587ae4f9208fc147023d4ef606f93bca67f037c99f53b981be4ee2958c1ff25614bde0a292f6823b050c08e52f587c64bd2975c22525d54aae1ad92aaa403187490052778d2249da9efc21f27bd4f8610f93e089db087c27652df843e4b7a9dfc3e1277d4e6e10c81f6a6f318cc939530b8ad64c2a9b4c54f273542e62c890b888db0f8c23652d381b24b4a957c21b255d4b0606f92c0a57f03ac95f4cc58c4633123cdc13d0f351d36311874c8f13197c3c446fb81ba0ae49b486fa842f010c10b521f81da4de22a8c3d9243d127e2a8849ea8330f6488b510d807e4432a0bc5a501960aaa98dc36f2636449aa0ac183030e3812917d22f2659504e910932ca82305d473d527b858249eaa07d1a10f5e19a29fbc62f27ed4b3e25e84b08f1b435433d47638a7214fc967470984421d8a246c21b03c112263c687090601018e2448063091913e630b84f8a7bf0f849ef482988ba503c414848aa81f117420283b2a81b01140a186a4a817184c27a5409810601f42d291b38b3a0b4a04ac0f101a202548d9423b84760a7c8d954078b3a171ca02c5530839500e108814f0d4950062bf85c6a7cb053c9f2400d8072)) (q (ReplayFast.packedGroup 6 0x5666101918caacb136cab2559789b22ccc2838b3aab2b16b464955938be217a42518652ab23136426e82552b1f086c0f1539998c24e6462653a5820e4e92ac6c46f082d4a162cf9284ab173a5c73c82811b59450e2b6914c8def465c8a1934a8de71bcc37b5495a92a0d0aa02c54d280956265ee8c1102ea318a1adc35b06be1f1a918c4372461561e2bb86070a1e4c848ee55858a5214ac04255839c3e103484e554b8c0e552aac0d0a92142101c71355298b2a54a2abfc3ed0eb9534e1ed8416a79f0d74aba52858afe0b042e451d7807e4f3a119c58103ba08ca240c04d00a21202183c62303da45941bb87b90f6e46748e18307269506661bd8198906f11742308f188e1f02c405a857f011d19c60f494d28cdb20dc89545dd8e1e456a2bdc5970cd914e61aa869d06a60fac2bd944d096219c429c457b84560d4c32e944d0af617742a54d7f863240fa3dec1751afd150e30791d6865b12e421b87bd250a0cb43da85430cf555f63d19171289955ee21b91c6a25718a489555798c4619ea38ec62b0e39530625f84b0a2a31354a60468781e20b4a2ebc4d50ae64544333432b8d0e0caa29dc5dd0ba2175c2ef853aa8ef136429952cda8ee1e8a336c66d2af217549665579a26a173c336557786de506aabac56d0a054c5e313931686ab0d542bc822b0e421eb428185d5065555ce170823d069155c677f81831c2544ae2c8912aaadf10dc25c862524494b3e1f692ceaadb15dc90b52938d3a4a4aab5c08d005d48ce91984b08ee74d2c3b984108a7317842e985430a7253ca192d19b064955a628a85091669559e10382b50dfe1b8c352800b03b148761ab921ca84f162ca13556587ba0eea2bac4d50ae949ee2bf927aa7e306749f840a181422a7aab1c379153955861d6955f8a121d32aa3c3712a8d48060728430998b1eac3d4919d0ed6331417b9200aabb0de4549555ba2ca2a4aaa3c377150d51de85a9164a237446c8b254278a2a51da559c7631565488e8b89222a237450ca1350d5a1aa551a2bac5752235233e1bd8377119d282e2ca85971415556689c87869273189449c4a0d82de4b5c11a826c940f281c1b78a0caaaf03d496b548b845a522aaaac35721cd51be349917e860f0c1c1d6946e8bb70d5c91085db2439554e3138a9aaaa310dc994554f8976474aa0fcb37283e2872aa6c5bd0acd552e30e856d0a1e1e5aaa4c56d290a4c8c33255478b2a12f4339478d89721e343cc552f87da54baaa2c3810d11550e25186150ca15506040807f2a7f14c432a553d8a42172a8d4c59b235154ee2d08416aa73162426386250ce554de1ed83bcaa6b18c432951a98afa46a2a99c0f705a954c671381831e3154be2ca875caa5b18948c1552b896e475a7e3c6951f8d54a630d867289eb185c27a54b78d3219aaa55c3b50831469e21d91a6a64b00940148172a5e710741f793da909318bc34646eb83fe2122363c6c70dd64bca91dc089017947c612c90eea36703c49fa91b301a5326609b81310c62042a1efc3df0082012c078870890f3056487c483b85c60d22050c0a1168d20a603c81208f3f07b459d478f8b72023a367c3c91051028605089128c8312ec8eb44e586ba2982182c23924750c0621b944c85e31a74a5b417f886e12dc8e3411789ca20ec916411581664a74048841c814329841ae8607160215dc28187ab0f521eb439b86cf16520fac08b811501420ffc074817e822f0b643038659086e49f459d41158c421e3c3038a6116020d742bb85030f561cdc3d4876b05b21c1417982f1022e2ca43208115238621e443a879f1bca07fc18083052a22064c8f8479f8c421e3c3038a6116020d742bb93250a051906303879f0c820f541e883fc8f3f0f3c1e983fc864718dc191869729550c8e3b18913168e181ca9489eb06ae0b7c191863706321e3c53083630f3e325c64c8a21284a0b0437381d505e21c143d490bb160154a61ab85790a061e8c86b9528a9571d8c5a3891306ae0c8c3c794aaaa5308ac1a98768a9570c64a554003aa22000c6f25527896e17323cfc36b0ec6181c3cf8a60a72703f49c9552587d61df2a6cc35114c1430e1b990c2a98f1364a6c517b8cc645eaa1ec23d2879005e1e38016a697188ca6352898aea4a22975c3e325d549de30a9276839b07349a55523a1fe02140258418a60b011c982518f8c1e463a368c0510da1548603d8536aa3f503c07881b48e3b0b7c38e8cec8f1f0c3c53045478ebe1d943c791a10a8e0caa146c1ed0519441e34291070d11073e0e781faaa3b1a4c486551b8d262cfaa8cc693163129d6287850914e9545e16f836d064d54363499314aa170c3c4fe4ced85be33b2192c22d064943862b790e08ec754341b786210ec644d429c854305be542aa86c6070c16297aa85c32d23421ebc332950a8ec754343b1835106ae23a2a86c36f14be5434488551587260eaa942d0c122924a1222ac61708a90b762bf859f05b9544e06280f893df15bc4f7526d8b3a49b2a88c14326d5543e213840eaa1b1ed486093eea50b4a14256548d83964f82a11c57729195076305941ca63b182498e52f5844a4bd28e7c5a524f1430e8e790c32845542e1b7915d167154262638b8e8f7b46843de87210d3a10dc25c867b0a8212b2a83c43b092611e423d85e52a0b506422b55038aca0a923b1c6210c0e) (ReplayFast.packedGroup 6 0x333432593c4857308843c9416382aa320c0b1827b23fe32420b1cc830dfa058c6488201199603ac66982b9180713642d385ad19a2191c296416399a608840aa8c83008e00d47f88c0319a2058c1028ccd02921a8c66580e901ca037c62b8bd117d2068487a4cad999e33042f8855719a6320c2af85fd0ac2136432393c5272e332c1ee83e319220a8c664841708ee333413d845d080a288a375c201040a32443758cd0992f116426d845f08c63334a9b8cc890f721ec5f480f1052a4eec61d487b8322333a3cfc047040a1a8a375c4d919a6191c9cb41ef980a30c464181ef259607b463882ed11dd1b260f780f70d920bec60f81530f3e071a364c6eb1902334466986390d911e7e0d181a1198221ec5f446eb99a61bac18485f10bd256ec54d46eb81ee07bc139822319a6170416946c989a233320f7c1ef0d910c460238c71271607248fe41ef83de0bec17b8c1f1982497c0d48c3a83df0c242f885e9259607bc17d8c1f06220f0c3888c0319a256bc32895ab19960f1c664431199a60c4462b92cb03de0bdc6608c0518e20bb40a393830406011c26c89fd14ae296414a8be901b64634375871504820c543cf8c398a123342601c4d907861c446198cd08e230f0c95a83cb0dd356ac6644311a59607bc17b8cc105f6307c07b937083df30140a3820318e2072417681ef0dd21c4418846c984064b2c63881c903de1ba43888c0318ae1b2461c8c05028e0c4261cc72b259631c46018c570d92080c0e481ef0dd21c4460f814106211b2617686c902b23012601cccb01d2052c63881c92716080c02384d903de1ba435083c31872331a364d2cb18e20bb460281c901ee071c39581210302307c07d82fb0282300c3648126990318dc26c939719a531fe045933c815f022c0574c3999a630ce11185c10a613076ac8958f196209040bc80a49807080c17d81ee98030dbc504487b89ba09cc14381fb1905171642f92890fe50db6284936c861b300c186836910f617145108a9f0aae15842ff82a313260db45698c330681171643d830d06d228842e285570ac243b496582a28b8b564c54f830d0ac213642a784dd0b8a0bdc6008c6d18fe3e9c60e4c0198020d8a2e2d593180217141b18c96980321ec510887710e921ee54f830d06d215842ff836b06ea264c569887b10ee46641a447858b621e14aba430d861a2a7a3cfc5c1208d0c363cf8a21061a3004619c4d916662d1c2b982ad0696199c3d58779186632b45a04c339676565c8884c3189ba30be10a81f690eb21d402785570ac20df48d58874980732bc640430d861a298243ac5ff29b1142e07782a8861b15842ab939f1fc230042e2830d0a160a8c1538c3921da56f4601450b86fa0d8a186c5610aae4e7c7f08c010b8a136426e8c2f0e5630c415281f7195e01ec03f81fd21f230d45f08c33188a0c340218367038e565c59d8b33048230b4285887526b130c6ade8c39053a30c2adec03d09ba136c0498101005d30be9cf8c010aae158461790ed25b60a8c1b183332b7a3112617cc010b8a300c61795bf86660d8aadec5050b8a17c42f480a12b2e193cadcc6951681568624d8136a73f1e7c5105047ab3a411a657c4dd27353006ac98c01195d307653095a11665300653085c509ba300463f81f721da01fc9cf90f9186d30062e28c9709b2137417d8c1d2b7a56e403f815103ca3002adec107186d56e609881a9186d564e5308b4706ba244a888c5870b61320605085c52b2530c66188c1505f630d23cfc4dd04e607ec3cf8387222232023cfc2732b7213740fd879f186156ee2688652ab73137413981fb10f621dc3cf9199071a32029c8cc97189e05dc9c8894f17fd17162e284d909b60eacadbc08101060c5a27ec4fd18b11d9e3b383d707aa338a3b3c76719e113f662584fd18c1322e6458cfca56b0f441eb8ccc82c7058c324831e98f313749a145c598f2171444ac69501411716adb8c79112a17c42ab85fd0a9e17a42e2864d256a4642adbcc79112a058c2ab854f094646442e34c8b991613f466f54d9a332432295ac15b08ad31e69b18b412b2e225463c92b51976244c2b085ff0a9e23241a384cf18c24eac88f817917b54ad62fe85610a9e1a5c32b815b062e0d9c03d8221114a09aa63cc89509b233f46698c7909c22cca8ccc16702d244fa050c0a1168944463cf8a20912b089444a9119062d232656994d9168d22969b091f4912b4ad4323864b222217c42ab855f0bfa013402580511192106c23e889523322292888d2b50c8e137411281f719161e7c88892b50a5256e2888d5b7256a14a41129111058a2882adcc5fd09b2136c1d586568f3f1e7c54f55b7a56a191c2ab854f0b9132ce569836b153d20ce32382250be213642f49203106632caadac3e32b5d56ce61695b182ea2fe2ad7c22328ed563e26c84dd2b1d32ce2ab854f0b8e191c2e44bcb979632c41fd8cb2ab5b2f1462682451891326e60a8be1030630b2637c19b038d31a6104820d18d1300e6378c9b05da300aa60c3ed29810aee10680e7057556ae26d846f0779319e63384e1190556a60a981c6ab4f17f426c84db0bd2464495e816302b60eac22b55a58c5214025bfc5870b162dfaad1ccd719920fec5e955a183ae27aa649cc79192609145ee4cab98f232ac1768c10ab3f117c60d559d89b2566e03e807b0a61)))) (q (q (ReplayFast.packedGroup 6 0x136426d83ab07b211dc20b8cdf19d633cc67c84050a191ba64a68a768dcb0f641d546e199d2101c66e46c981121bea360cc8b11351ace2ab855f08391aa634a85c28c9304f49c9441b81e60aa218ac3150835138e67e959519d5106e00480b70836155c2af84e2883730fc05b8c3d080e30f42af80090aae106c2248c410be217f423b8c430a1b117458144e3883a506218ac315016e00242ab855f083a50642718311862233942038cda89c7002422494190bfa17c423b84e31606141e9a4850708ba117c610450799b2118c61144e382a64a3a18ac315008602dc00485f10aae157c2fe84d918be2fec01a841d18b6506406f840918b2442c2248c5d08ee052422e8b6516ce2db42b9860d245a1eac3b684e30a0e14342ac447d89b2136c046924501610fde02681070f3d0d8626c84db261d0c562288008862310242068cd684ff1acc052400984fe332c61d8009199d0b4e2f885fd009a014423e42b98096498a0f7c26b06cd02be14086fa815703fc89f4015809656f2004c0e9001230142268ccd029a0f4c00a81bf0db247040048c050e56307c64b848a802b0024602803d030e062c60f8be9009a4e92004c009198200541698c570156324407380af193a0ae45e881ef028e333c0c681bf0db2334c38984cb27120c546668c830c720c42004c01500120b4c62b8177196202ac64880e7015e327461d82b917a2051c1b0877f01f6041c6678c1f030e325c9af4361815632441698c5701ce02bc64e8c3b028e06040d481bf183e333c36a80fd192e1b0c9e1431385ee280a15cc015001205d413fc2d318ad02ae00a8009015e327426e80ab17a205d413f8c56815702bc64e84dd015609fe3648c2f190502ae00a800918ae30ec0bb91f1196100560578c9d041a082464892cb18e1002666580af193a051c0048c1f01fa02ac5e881ef02321b0400a86e50c9107be0578c9d09b2137417682e918e232c40edc25f03cd02ae0048c1f01fa011466580af193a051c01a8bbd0aae13642a784dd01ca005408c82ed05d231c4965911525b6079c6488c8319a2331c2e3824105f616b40558ab70d522ae41fb827f04ea175a00ac0fd008a332c0578c9d028e00d426d86bd0d821b0c8c683c3198e0f1c66483bd08b204ac17d8caf1905002666580af193a051c0898035009a0d8437487150d821c440048be900861a8c37082b918e20bb408c8c3b01f600540ec81db0f3e2f441228c9111de07bc1898c8118711e7e26e84db007655aa15ccccb0e220d840048be9015e4b2c6488043193a051c01a84d909ba445496d81e71906334412087ca801301340048c71007e4e9461d40098dd21b0415c8c9119961c441b0804d015e32740a3803505da046461d8009002a4e94351803b0dc22f4412281d8857301340578c9d028e4b2c63882ed023230ec07d82b927491c460578c9d01ae03ac06f80e501d232445f48bd118ae1b2404581a119060a4c06646e999961b94374864981d6037c3248c9117d2320c375c21505264552374c03519960d840578c9d028e46340238c83015e327426c911518e20bb43e4436187860f4c1e386e919990c466578cd0857301cc0d3813082c70a549dd40af987602bc6488c79190600d402381630dc2192410082d318ae051466582b906c23304188827d17d2012c13986bf09ba136c9dd809300e203b40178bd101f64bda188cccb06220ae48e643618402011c13d91cd0623300c66942d3899e334a0ffc15f28f5046e0779100815f046c62b80f7015e057ca3d8c3a815f046c62b80f7015e088463c85570ac2153c15582d3099e32b42e1411b815e2fa408d8bd10112058c3708c791906192402382b90d5a00d40a28c1d02ea31c40ff86a50db206f40c48cc1030221ec60f92091875046e08d91f11875046e26e84d9255e31c463c8c8302c61b8465892b104824cf40468c3a815f058c35f804b26c631c418f8c57028a046c01d808b227e03ec0578cb105de05dc08c411b806a31e464181630dc219249b18c7103fe0ae4023831f18ae051435286d90d7e1ab45e88175023631c40ff80f104420b2c95682d504e6330418882ff183e05548c88361061a0de47dc46499996136426e80eb01be03946488be917a202bc9578c7f196231c412092b082c731e401a8c83008e058c60f813d0dd60ae43518ccb01d603a46488c57063f08849f142b9878613647f08cca82c7058c15c8c9082c7320c02380350aae158426d82ad04020c7c152864902c601f406380ef0776315c6658cc9028a4d920b1c15502c633042b08557055a0c7c15281ad0262008c06781370c92320c1008047006a1c4466681490d460f4c66547118aae157cac6464981d6332a18fc16319820c7c06b80e301ce03745e88c5717d2022c0d180cc863f320c1008ff102c633040aa80470dfa00d418f86490e221a8c0a2814918ae33340d195a08e230ab40aa804d09b20f0c3888cd1044a480c32380850b4e00fc01d8c93056d19260b18cc11906011c01a84d90c921a8c1e18711278a3342324c155028a4dbc62b431f82aa01ec18f8c8302c633040aa80350aae411c66887110f3e05140a48c57199a068c32481370f4a0e32823c64719a53fc60b18cc102aa320c023803509b209cc15c8c91040209f45f481ad0262008c066807d01ae03bc62b8ccb028a1a8c7f0c3d3198e) (q (ReplayFast.packedGroup 6 0x1f6a029c05b00ae34b40238edb0e06443402c8ed11e2e073c45a888909c2014ca8a8f0680b7015c69680c7008e3b6c381857f0b02016478b805b00a63c3c0e7888880b7031c2c087032a2a3c1c7878703008e3b6c063857f0b02016478b80571a5a073c1fd888880af031c0238edb0e063c3c02b82630afe160476880591e2e073c14c88b480b308641ee853080af010c94e8dbc80a70f6478783fb1e0d002e0218dbd008e3b6c14990ed03b2002c35d82668017076406382651a5a1604120800b008e3b6c8768ed1008636f41498ee104e6014c003805500ae016c02c882f10d2559c98c886110ca21cc428862b2ada4c8c8a241d9808e3b6c8768ed1008636f41498ee103b2091494e8d2c83b3002c0218dbd008e3b6c14e80c70a9a1c0c400880303b2202c34688490c662014887850f1e2d076602380490ded002e0238edb21da3b440218dbd05263b8413980c70aa6002c003805500b2309c61285a7284a4a746968245056e202437f86fd0dc61ab40ec80a506ba0d9c77e429989c208ee78380cf87b25452063c0431b7a011c76d8703184e3094067807d04760a6414f80c721b6159a11dc0cf00f6011c0fc8eda839f13442d68ee0819f1c0c0238edb019e309c0218dbd047630940e793b084770344013802529120eea067c0431b7a011c76d8703184e309414c8293053e08ec9d88ee10ace033c9d78f170a1a171c38183e711221924859467582ce0b8c86446498086011c02494a31182232c2c887728a1b16b478744d18b4e011c76d80431b7a0a4c10a868688fb09f415a42b9a24a0efa0b1c66306c5017e315867480bb017c02e8009073e17f42f484cd08ad046612c836680bf017423e80d726c24ce202ec47d07ee017402f80d709b213742688c5b01be03ac5f18c4d057200549578163023113461fb8c2c857300ec26e84db057111f6286847d01ca0fdc62d84d119d511f628680d901ca00241cf85fd0bd22fb423e8c3e8a1b2f5406f8bbf07ee2f1428684d117b91436004839f0bfa17a45e1847d802a115a1c8d38d00110db631382df06590d861c883b2821f1bb409340098012112408741c987964632087c00906c2043a08fc0f102c5043e08f810f26c631e463b411f801211441b680091882047c23e8bd6823f0db40e48767272a302c67180e9021e047c35e80350d461afc6788cd90e2e1b640ba92f925ee06f461180fb0302481a1b6c10f00121d9c08f86bd06da07240a6830908a2143432486e51bca1ba4603845d18191ba635e814d06121b943538de50dd205d45e9845d17b11ba631b85570a9e252cad385c68c9300243b3810f023e136c26c84510a1a19241d5808100fa1af40e4814d08fa1aec0588023010e2fe401a86a51bca30f45f086b508b211849de8c15030204ca324c6bd039205343248c09006a3792372c03700661c5235ecc790dd519263898cd68a1b07241fbc0d70d7a4e1404580b0823f047c004436d8012136426d86e503920534004836d17b61dfc67480e90ece337402480330d4a1b640de81810d461afc08784511bca303c22c850d25ee055407d813286db337402481c9001233a4074814d0ece1144607803507ed043e00487670392136426d86e90f3e043c1b68cf119d22f6c0748451181e0eac01a83d919ba01241fbcde50a1a0fdc622436d80121e7c08781c90dd21d9c26c84db08a20db46518ca117922ffc074803507560f6464f80491bca118460d83f718690db6004845106da1e7c08781c90dd21d9c3e481c90f4a03a435e86bb17a90db62f885e90ca6155c26c854f006a192460592cb0c72171c1b647c98f3e043c2f885e90ca6010c4368bd70d762fba3d2c00900ca1d649f28bd708fa31023cfc56109b2153c26e81fd0f3e083c108820b040a323c6358c7d03c656447d3479f83fa1374654820303ee3222087c1c901c200243b3810f0efe11449e08c0e8eff0724004817508a2303a087c1c90012043c3bf817508a22ffa3bfc009021e072407080330dd21d9c08f8c9f00924722087c1c90dd200243b3810f0efe1144605477f83920384019800909b2136c31c86e508a21a9c0248c06821f072407080330be217a432986e900121d9c0ba811f021e18e43ee91c8821f043c66c411f89b2136c372410f842207240ba80e10066136426e80490e2e1a8c35786bf25ee047c0078c73021e02921b6c8c306da22da38acbc726c62f22389c45d19c902ae02680aa8e230f4c21691b509151bee0a6813f18451bae024804719091ba60a686df8296328a35ec0e92739192601a803717f914366788c2919b90f7e53b86e906da145453c41c98a1a133c0e4431589b230ca0e4c009062a2f8c26c84db261e11446308c5b07aa2fec35d8bc501ca19240e481470292313c1ef8c5c83931bec62486eb18960724630820b006e010461686eb189603c402584dd09b6024c9d2802f182e03ec98282ff02c63152324cc5b0d762f140728bfb18c20f5437d8c490416012c02085570ac2153c9cc85c72b5a09ac40186bd274a305c324817b06ce314235ecbc52b66239208ccc5518921bac62581c901f6022c0768bfb0bfa15842ff8c1702220bfc8f892fd18a20d0435e86df05de4ac408c835314791bee6309363189e17c42f4844918ba194c31c92cb0aae153c9cc85c71679143600484490aae00242f8855f0bfa) (ReplayFast.packedGroup 6 0x1de42d9807717d61dec13a81f51bd901de211856f0036007403a827904fa1dec0fa8c8680e7183ca784031806201cc43b403f807e219a039c03f10ce016c438881f003621ac407860f105a0c3ca2b886280cf182ca2b405b8c5e1a44892403f807e207a020c437096500fe03a807300b60c8426a886b007e01d403b84df0a6500fe01f885f0036203c00e807503ea218c416830f059d00fe01f8041018d016e4388615006221dc03a804109e61a3c31780670f6215fc28287f300b61712167c1ed18c90ace80c8d7104923f42158c1751a6d09de0f6912a849b19742a540539cea35ac0ba8f72807b0bbc1768d72806300c4438403b86e20c72018c84f007600c401e860529e100f6018803b0ada162401e846729e2181c30688ab114e014c3ec87fb06be19aa01ec4eb23ba183c41140318f4642d40188605056100c63d190b50f561de401d856d0b1200fc020803109f2185ca50850509d616042d8824d055e09dc3fc403180621e8c85a803d056313ac1269165106a09de01d91650b120bf2126c03b0b12006c4088467102500f63d190b50f561de43b6803b0ada162432d801b0c2a203441288270a2a4c2c88185b10b5e0fd413b9150806300f4126861705aa1ea43b587ab0ef200ec2b685890b4e006c018881311561efc16784d10c3611642d885af0c7618f415882b308520d6e0a78de485ab00f4126861705aa1e8c85a87a90ed600ec00d9165102a184440c42d580761624233824d0c2e17ac2f2803d0f56467441a849308ee0eb4422883d2abe20fa126c7a3216a00ec2c4801b09d60932167c7a3216a00ec2c4801b059d00f63d190b50076162400d803d00820a3c126c24d059f204c44b916505f909363d190b50076162400d84671022459441a403b8076006c40b824d113a13ac30b88b3245a1e8c85a91651085093600d803b102e165c42784671151016e39687a9218900ee16784f7109e006c02d880d0fda20540eb801b0fda203401d803f0f8a0d9c983405b89ee09343fe87ef00b6199c3d190b522ca1fc2126c24d05aa43143d190b522ca20f2126c07300e201d403b835b0452165c427865b00e601c403a80770cce175c3d5876d049a028c1fc84e70f8d093633387a3216a45943d581f3109e08a42bb824d03ae206a27bc84f0aee13dc13f85372502207a29bc57f0a6e0d2c9c78235109514de29b827f0b2e13dc42785772442186c3128627106a211401e8041051d14de306860f05a913de00d880f06ee20b226ac2cf10bd0c76116857a85ab0b3c412427f8036203a131c58906f248ba029c03f0082098a00dc05305aa006c020803d051e09fc41e883509e620c4421858908ce20e216ac05305aa217c00d804109e6219a16ac2d5063a217a16ac5a704fe189c020801b007a0a3c038807504820b5443884d5226e55dc1bc853910961c6c3f144d58f6a1a64862881e863b09fc2c4801b0c2a010401e828f007e13ec2c087f90fea119c3fd405380a6006c13f803d00820a3c91688ad114622341f5875d0b1e231a029c01b007a0104147831d0cae10d413f86270f46014c911885c80a709fc3d1805309aa12e442e44d5a2e2513444b431d8036010401e828f0f4642d413f883505fa163c41f42fd9f8220e2063c57d09ed016e1ae87c28037031c26a801b1056185c45e81d705fa1f7c0518073007600fc03a831d00b6356200dc01b05fa031c29b885c8a73214c89e88568a6f09fc3e785391095006e26a85ed018e09041b3801a8a1b07dc150401b8472006c00c91f3274e0d1a26ac4eb10ba09fc26a82fd10ae12e48ec887089d700f4020843b0926115a063c07500ee09fc26a85cd05fa031c67085370cde1a5c28684eb0a12145445f44eb9166143c45840c78b9a201c06387fd0c0e47743ff850909d6457a2e6c03f0082185c27d85810fe516f625c85cc89ab0bf413f865b007a010445588cd07d6453c2bb889309aa227c21d849308ae23142f2860509ae163c8af847723ba0da41d687ab0f4646743be91712696089ca1681e9282e1fa226ac625086e12e423392250b12183459e82cf1171119e1f5875c85fb222c01f804100ea01dc17e888109f20b3c29a42fd8c12135413f861b0b7a120c24982fd0f2a1e8c98e888719c21fd444690c510410bf643e827f0cb642d43a1887f00a610dc23386770d560bf441845bd8c1200f4020887f111a48c42b9866510fa1eac21d919d08ae1794442956108ed15e602291e88a1b00ec0208da121320fec85544eb8f5633143b687f12512206a268c8a90a2a229a167c03f0082185c2be84fa856f075c983427f84fe21da123c2471f990a4e2bb94b684ff0a4c3f1803d00824bbc13f8a7a852721c40c0807300e2006c00c81c70f9e0a4c425816b06ae0d8c01e803b05150a7e2b6866a85333d8c1778f7e852700f4020918724e609fe2f285f30996115a131c613247908ee0a58e7e83b3032c96e9416839f131487b40c78ae615e43fe405b908e20ac18788cc80af022406c827f2475014e43e84b910fd002e0638703001615f411d8f0f008e3b6c02d80c7001615f48868ed100ae34b41fd87f7110609142708ee10b7a3c5a005cf0f00163c5c0e781d88017014c02d80571a5a002c06380431b7a011c76d821909d213ac7838ed107f61fdc1228ee101e20b3a0ecc05b00ae34b440188890146))) (q (q (ReplayFast.packedGroup 6 0x224653d80d0911b3c6c0c18e289117062c0c18f169113062c0c18e34910f052409e8ec6910b04fc0a68e32839301240e448838352459a255c4ab0ca522061b482f70542280a43fc80114411b163cd86c525c521f61b78371140921ee02380431b9d21de43b887b041e08047f9487b90ee3f9c102900e90ef080c108820d1fd121d67fa8201202121c610282111ed121b67b682031f1521ae92c802e8f4f0a2c0bc87a684eb09d4a2a434d869a23a2434ceb11e4a060c6e3400f84fa003a433cdc31d5206447954865834a4a821d9c3c7080a0eca431d5810812101470d4773841208347e84007879a001a159c2b31ac21dca404d0251fc6414c404906e90c3088c3bf485f83da1bca42ec8f506d6239a42dc52d07ba5064a1d4857886e47ec0bf48538936134a347c68f2351214656887891539213e21b84bb095d2136118884b89b216042b34849a1ae42d416f836f262d211e31c93ec908b05240a6814f1ca9210e4c289930972261a41fc24f04b64ec204cc09301320a9a41ece451e4a05d469e41d183a207da26fc1ed09bd20e65b784568aeb189c311862515590fa61f485748f8b50c43e246ed87a612422d4c0f101090ffe1ff8d1d01d2343a1ffc0e501c2396a125c22d263507ce3b087650e6e07cc8d083ff049616a43764835809e0864042405f85b2017a419c15519310b96086860305ca05ca124c17b02f2397a123c0cf09a9090e9998247048609246b74247848e357a408c4b9097a24923dec7bd1a9e3e3c0bd8e588f7b1ef40bb881090630ddc473482f9b0a3a2c0ba8f94905b18c48d3482b9e6a3d5c2d68f5e904f064c75c48258c6252bc3264823904627ec1bd896490470ddc1bc895e904300e401b80331ab9207e87481d2903b051c0a78ea090373ad40c18dca8f7b1ef4742481980f20c5a22dc61f225e1dac93e84ff08b618ea1a1c2e302ce0d0a40bcd6302f23da240acd7502f23e12409ce8b05da3f72408ce5902f23462407c30f0c4218fa406c17b1a95202e78883fb1a61202612182e713a9201e2c7858914690876110821d04cd049e17c81bf2376049a094c143091e32340944805868e4c0c2ff82e30f85200e0d084789003551c6008a028e5f154c2ad808f27ad1b1e57d82af1421043e2e785d90e5d00462c0940a801f080436386b5017a003c008810e8fff102406147fd8702491a3fdc37125351fe62c795788fef0fac99591dc8feb1974a9247cd90de1f3442d47db8c62126c7e347cd8f9a21342bb87db0e6e1eac90b881c8fb715dc3ed47f38c2a128c348862f0ca11fc61c0916e8fdf15fc34a8e6f0f8e32fa3f6c65528c6172a3f4c1c3038a02123f1d50321b11f7e16c925c8fbb141427f45bd8c1e16f23edc033007210023ecc66b224605fa39cc1f903f6020c01683ba815718a41d88591096e0fb421b8739081d006600c80aa8f9f006443a47cb803246623e4c01910651f1e00c95848f8b0064a9147c3803249b2384c0190e111b4600c86d08f7f0064914447f803211fa3d8c01921a51e9600c91588f3f006495d4791803243921cdc019073512a600c84a88f1b00648db4783803245823bfc01921fd00be00c802e810b0064042477b8cc605ba3bac5970e051dce6c482451fbd1db62cd949a8ecf281c1bb83711511192604d83f28c13507432487948ae715cc304922d198a457a3a1c661297917ee00c85fb05c60b8411a926c855716748bb80cb0aca0a9c1558fef05860b141da90eb038604b40da472fa3b612ba396c36924b51c762fe85f30bf217aca76471583861dd2389d1cb031e062476541278282049a375c58d0dd50cb6312832c8ad715aca1347038c4a1e3237fc65d29151b9631686e4860b198c18246fd8c1e4f3a37bc4bb24a11bce30395488b9b0dac38e44418c1217321b0c3c506c101d61ed8074806318bc018439d88820e7227cc43b09f1002e022800a8de3067499846b1828a1ac2376c65f28d11bae2b886f08dd319648c746e5886e47e2371c65d24cd1af630592b28d6f18ac8cf46af8b16543a355c65928451a1e1bd94fa8c93182c98845d78c164a1a2e6c61b2585171602793a0814f15bc9f9400d8336497a003c3fb001a1abc0538007002601c22bdc25721dd0ece0c8813d01fa118c1d993768a97152c7d18fbd032a377a2a5c54b21120624713454b831a062c70b44eb89d60d7c1ae89d486530d5c1944539a59a477229bc3572a2d11f610091f708f913e6028804d27f50986191898e84a3098412893b089ef13dc6cb83c91b2513de1e383d31b2913ce0048bcf07f6330a275d2ab11d10ece35b872f017e004c1d941bd831606f2273c03301b21a8226fc229055e1e44379824a89ab10ec3188c2a89a301f403d853488df00642f9864d16de08949134429819616941be920c87f3186c3118ba487eb130c26489ae863b0f341ea908c85fb00d40198d0e85ab10dc25b9328859f18c430a8c12850b3a3c0ba8d8884ff009c01581728253050c09442798e42468434e87af096614f433540c7872e4f6a03bc019009a33ea03ac46f117600ac1de407180720fec1e69214807f33b48cd90ba80631a44aa240198032213a00ec4b724d10066018885304fe00fc00c8870803715bc140828521c21dec3c140198ade207c32c860f0cca108c2b7859900e200c400c801b01a2007403a87ab0f46) (ReplayFast.packedGroup 6 0x22a49e548c1918230f264fcc9f0896132c5ed8449099a128c97781810b4e56fca07868b2a3e01f4268854d187a50ec46086b18b4e14b4392909921563efc6d08ea70d6242c264fc4cb06c6321e1c095450d1617d4946480b993e321c1fd880b030e367a64fcd5707f63ea264ecd3102ea38e264bc1ab23dd2db661a888916d922a61c083629127224c454488991125164a2f4889992e05e40bb888919fd325e7078db7105d1a8e43886a311a20a14649c17902ee348a351c8b91aae1a8c3568fb51f524ee46ef4c91987e02aa5e9c423120522de75c81871eb9228e45188b702ea2f4a646c35306ae27a25f4d5711f310b9e1738be897a734ac0c18d069183312c0ba8c209167120c5e9488d987a223446085ad1165322e96d93a2990f38640c18f08990b039407580df1a05320e0ba8d70916722cc7da4c3b98763e6a611c1771e990ac61588f1e85cf308c73882e71cc9224e073889299033cbc72781751a8d31fe78d8ee30b5a3c42456c5ad2115227e456889e98f30bfc17d903e98e33c1476f82f71de92276793889d1b9131961018ffa98c340f482f82e91d29316614a911c98af02d41454c558242040c6034c4b9ae236842d68d9a98673cbc53c8c331c9d31262fa8110984339e475385ad1d3d23564c2898312ce261c4c789911302182ca9340ab91aa308446c88d70156236a61fcf2f1b9a060c75c4c3da1fa3df245ac16d0f0622d261dcd8b02ea3a4261acc3b186a344c0bc8e7298773dc46a4817b1ca530e653c88b087e34a742d0841d07e202ca55bc9111216552c487488b91162adc6df400f8282003a61ac17502ee35a2607c1a9276d22c660788b0986705d46a24c2f86ce45cc47388d106ce2444481890511c213ac26282af202d308646a842311a52f4e488890f12062414610890a92cb2f4c4b2486b9e4e391c0ba8d3e86874cec1a1886a9857238415788e69853181c16a4c27a70e30b2434c6bb10d13096373841c98472fa417782e91f9130863039210801f0bec00744fd98be313c62c8c17189613f423182fb1559307e2d094d3179d225e0228896956f061c71249fb90ee232c35248ef956e27ec4774c1d9cfa05d46ba4be181122f82477ceab030e3cca472c25b23451e9e47288ef1f92082c80746e18dc22fca145c7a7051634cc71d42b1856238fa60dcd3902ea390260ac8d1182725dc1ab8990981f34846c381751d192f0ead98bc52b622f0a606c02b0241302e2c0943a9813243c9b388e8869f0d3c1ae8ad0980f43e4a4a836284df153c2b0826e980b12dc8ec426d8a9e15841364b5b8aa6494a4a3c54d299d22c67cb8e6102f6355228ac5150a1e2d6a392c5a70e4921c645888708e4b251c3924c0387b60efa600cf270b5a3cb25ffc4a523212ff655b8f2c93b34f440da475386e61d4a4ebc9d913ad2dfe2c48b7e97f3185c9804beb8b460a925f4cfcb20120bb47394a759dca40b417f8fec94e7169c53a851514e52f8e9ec861703c91c2e3858b0e97c302f413e82811ffd0a6614c8e511caa0b9c72b4bdb82ae4f424f7c56d0ae227ba5eac56d2642183caba4bc78092011c0218dea96570954166451787c6462a1e2c035007200cc68d40e181c22f1a18ec517063a426c1e29090912f012444b487190e238ac0a08e5494f329e45958b2e97a7222c712818d030e3c0a5e8c1fd03f221da2d4c0f10b520af406680d3004e025c5e7c3bd2a75239647788e49793011c0228eba81c3039c0704bc781c203ac0718d50977f00d401b80331a212ef60c28e9297633dcc7bc81931d792e9619e860296db25841578958956f3adc0c38f5a93f716b44fd4a7d88320f6c51e48b581261072455c8b5115525966ee8ec9031e3e8218ec3c70639145e28b851b0a222ec2434c86912c922de45b8dd894f3145453e489181da022c44892d0918f01144634a77831636ba51ec5a1146b1074503c41907de0ef24fdcf55030e3aca465c045119527862069044915b039c45649659e4a370c0c78ea8913f227c45648bf830a061c7a748b1828a22c245ac8bf116a062c770495f8cc219fc4a6c32f0c05252e103820d1ec5227e075889e91df083c103820d08ea3f62472c8cd08eb07f423a8876919b08241088fce874f00dc27083d1074d139e27391bf25a5232e02480471dad231e02380431b61231602782150109230e4618ecd05de3b9214cc29905d20bb47b248c385d20bb476748c19efa37ec0c18ee2917f22d46d947138e26385c7d181831e0922f60a3814920ad08ee422823a90f7022499f46a39f4a21ec43686a290e3051c0a2813d1d7d21b6438886c8b53012c2d448bb81ae22e4025808490d321a40c481851b5d0f2e45d90ab0796427245dc3d5078e428a06cc0d901ca37da070c8bb01c203a46b648bb9a9203947ba48a99152374406c8d48917322e445d80e501be340245dcd5101b2376245cc0e101d2036c68341c9a046072480f48b79d8a06447d848b58306061c6fc48b39c3e060c78848b1829604fc71648ada5824afc6fb48ab9ba23af40c88f789153038406d8d02914f263c28a89888f0b15b4303878487c30f8488b48a39cb638c40c18da88b0713a42c14887828a221a44fc0dd1bb11b1e36389e10846278a363c5a7055e1b1c2118a1287b301441ec8084913b060c7594897808636e2449c0dd01c63402095c0fd0255)) (q (ReplayFast.packedGroup 6 0x1ebe8d087af053d204e409903499b7082c2ac4cd99b323a740ba8fb0905f20bc1248d5302ee347a4ecc9d90365333e3008cce89cf010c273400f81ba003a5fbc563083922165fb9180889722142258fd9040e403a454c8a92035335e79281931d51334e39788871cb93346101820d1fd520d61ee90f11069112e107844a999f1efc1a44ccd94f22cb4ab48b3c999700d40198d1683bf033c0ef83d8807b345c01e8d5a8a8726444c289871302150c4b345258bd217c432945238a4a148c042433ba6060cec11f8111005d328e51a8ca3280d156e2a9855b0b8d28d62ce8a34998b33147954cc9808e010c6f8427b84f608049a64cc79e9e06246e54cc5917e3ad4661c18d1d6133064a39400996715542ae85c68c8b01240218dd68c87190c322815527a532c684481851e3132b670a8f0103063e7a651c3dd0831328622f8c9f81fa544264ed093215a13847f24c918286053c75f4c8d850209ec6f748fd9bc63b440c18f66919f239c46788fc990716944264c8180fa548247ec8df06ea23f23c7c78f26793166303926a987f15541524373959a0dcc4c649e9a85e23324efc4eb122227a41ac8a5e869b0d3464689df06be2b421b6d1af06da2a7261ec627152130e62bf916298672ad41918ae4985f3a946cf81751f79303e59e8a99061e296a459c78311651c06118859f054a43b4135426192d609844bb42bb81422b1c54987631649039e15d80e70e01302e7958e4b02ea350a600c59b0e192fe66e0827d1dbd2ef65de8e3487c70f8c2e54beb8a12045a5c6ca8f061e2942577cbbb15de0c8c55f47c18042007c025804d02da2f0c64d87c0970b012c028841896db0b1c1b34b618f061072162c2c3058a0212164c22d06510b1e16382c901092d7e1b78a98957b0e04a544ab786e62b42149c2930f6929de2ce9467082d06d60da8333035d28e68a586690f4645c485a8cf48d930a0436449fb993a3b2a4ebc3b7005d25360b1894d06c51d6e2b6875a92cb181c537494b9c8609ec1408df2925f064c0ca8dc091ab3d446e6818f1d7121fe4008cb310fd1dde47388f50eee242a433cc831cf1206e433881b030e29da225c20b042221dc88a8fc885670acc22595308bf717fc2fd41bd81b606f2003c0e5000d2336a2d945e8477051411d48c18cba527245bc09b02e522ce2ce93548fff037c3ff43f5897a0fd2095c13d0255221610688cc8e5f051444245278ac61cba008c52700210e761f7839c8007050c001447d808e11f22edc3730bb501c60728070915b161cac346d18cc61b42454c8ad2105229e44e816e8d7306d45ce8107005d193e30985270c9d0ad614080dd01861ae415a47a7850e0c4a23ac4750f4d2276331926e911b198c19b87cb0c05222e85492ed205122262b281d30f05220682d8e27205242248038281110120464a58f6104123dba3b3c76710222bb41b58abc90231d9c51c45158a2a204449384c31261145649e8945096e24ba076c51501d9218e5c28863097a12e45b5486396ea130c5c647018e0206fa405cfbb1ef216b47d8480998023c7a0efc1df17f11b1e48986b1920e12e448246a3857e0af4042468b9cee3a8c2d68e9c8a2f405c83a85ad20d900460ef8010894b22dc79740ed96c22d7a055c44d099603b405593cb249a06b453e40ab81da055c055813500464ea425280ed02ae132c05584cd0a2e04d40118c0f0b4e1b1c4154517a3be49345ed921e894b03b40ab84cb0cc218bc8f181350aae4fa218eca7d0a2d03b6076831d0996169c25280ab01da03d496b868b063a132c2368c3f0d45112e0c581871b8103b634580ab09461ac426585a7101203b496b929d1056112422548098996169c61f888d011a1b1e26880b08d6302ac35186bb14f91a8e055831d25a2132c28bcc030d45112e28b852d089648f2351c5a913051a2e05580f302c20c740e345a990c6560cac044fb81be0eca22ac0df01d637ea18ec0ab0d7611242d384a3099a132c9778181015606bc53e92d7223e300c03d80d701ea134495b845503f2308461e8871063a00d44fd934485cf222ca3642b39d963ef40c88dde81570acc92685a709960acc05582e7094b4f2c53e8295059a1bbc94b85a885cf132c15980ab05ce11b662c91df22390b9e26584a30156169c250912d08921334159848308da05bc173845506ca0a2c48088d110162272236c5a70946133426580ab094244b42528449078a0acc241918721d24644166824108aa0b9c23683330d462224459446da48e0d2c236896511a911b62a588a685cf30cc64840ab899a0acc25184cb0906169c05591250b42179436385170a5a112427d923d0aa60d9c20b8ab708da451c14540ab8566133405584a30996120c2d382e709a2479c6408ab685cf132c15980ab105605bc8c391ee81570acc92684cb14fa133415984a30b4e02ac1f185350a5a0864224844b266e302c2a685550d162fac1c28c2f06ce2db2055c4cb099a230453e82b30906223405540e381c6039481240d981c60362159c5a70946132c17388a9089611243fe92ef0d620f8c89685170a5a4bac133943b04fe154ca9b934705651ac62d384a31152133422484cb25de060436382cd08aa30e43584285850a3e62363c4a30996133424188c1156d0b9e45484cd09460a2c2418ab685670acc40489d70d8e0b9a454c4cb193e) (ReplayFast.packedGroup 6 0xaec9188d2106de2a6a141c0cb280a2e1434a871519461bd41624171970a1c5425187ef26261f1c3f6403b80760e1c1ab81710b560aea0b8cb850d2a1c543f7836520ee418425c887c80770d5c50a803b0aee2bca05cc0b911922c7c5808171165102e605c8acd15320b7c1b78b23065a2c6205cc0b9158a16245638467158102e62c480b906ae21242b683570cd502e631294df050602e213ccac724622b3a126c22d0b260932118c7ab233a07662c3850f290a13fc0f483ad03b108be0658231282e10640f4948682e310dc68b944c81730d5c05c8b29160210dc3fb82790baa0c9a05cc3571a422c8c57a8293226d007600e80b90d2651bc977861902e22b4450f8b0f153a1c2c59c859903da456c3b890c10f1105c6349916f06d251bc30c92ef27ee05c4562835716062854146822f15e505c6349916f06d24bbc9fb82db065610dc1ab817107da12dcaaa853f09690b6e5638357160a285c54982db16410b76a5a877085b707b46818cec851b196454d8afd0aee0a320b8c35714262a3c5868af1045a0b7c3038d188173007405c8171168e2c9c58e8277a34a2c3c8f5957a82e3167c0b8827715ca2b7c56d817f0d3a1eb4464866716fe2b9c576857d0a421aa213bcac7158a54bc561417182e209dc58f889501420d5c588817f0d3a1eb41aa866713d60b6c5994277965205c61ab827702e22c0c2898a9082e30d5c0b892310f320dbc34e83551536277434a928485b7148416e4277960a2c4c261835706c609dc83b428386de2a4a13bc695057502e605c8ad1017209dc51d8b9f170e2ebc0bf876523421e2455f427784ee469458e8625161e05fc34e87bb0ff6287a13bd1a5171e28c43128d310ff502e605c827705062b9456f8adb15da23245bf4283958e0a0c56a8add097a0d6c1ae8a468507282c918957f15b109de13b8283163e0d5c5888b450c3e151c5304283975a09de1ab827714720a0c5b58a230c0e08b41b8832885070d5c31284b924624344513427786ae2c142a48a2b007615dc5a8424b86b62c9205cc01d0b4e18dc1258277141e2b9456f8adb0b3212dc1f6817f0ec21a7439d919d0f5a23243338acb09ae0ec485c912b24e2103c102828301721aac219427784962b141258a0b1a55092e1258b1f06ae119413b84b721c62884a6182db14c109de1ab8ab5146633b438f919d04ee2e9a232cb79145210dc232878915511196390869d289a2d3a125c35708ca2c0c2ca824b097a30f41ab90d11429092e515824b1555119623285ab0a93152450b45ab86ae20040b84549898618941ab90d08a2712f416f836f249d09362bb824c88cb0d5c3128b05258a284a213ca910ec62c6a1add52908164a62117c60706ae33d200ec22f003a2b441ad8b81172e2ea40bf87652342109c51b951b25dd109e3c48ab886b72c740c0886f06b50ebe3b291a110a10d6e5938b39017a2c3a00ec22f003a2b141d7835b167a109c516951925dd109e303822d155e0dac19443af8d224bbc58c83570ada2c4c58b8b03142a2a441f682df26e90d6e1ab8b170b0e2c5c5818b1b10aa21641ad401d845e00741d78acd0ada2b1c5678c2915850ebe34892ef06572b2c5438ac3141234b40f6866c803b08bc00e832b167a2c2c591835716fd0cae1ab856d075e181caba87ab233a109c58485870655109e3ec8425a9ee2c82195c3570c0e55d43d5919d0c3e15b45828b090656143caa5845d09fd0ebe2b68357161a1f64592428d961a287459b822d06d60a34676401d8d224bbc9328369075e2c2c54c82df003a2c8a1d7c69124ca0da41ab92770fe6141418483af084a42e466e8770884b0d5c21282df003a2c82212c56d0fb22ac21d7c35716122a3c2e68a12845f15241178b1e86b715b4303850f0c3a55d43c287ab0f5246743bc876b290a13fc2d794830c7608041d7842706b508be2a48b1d0a922b141178b190c460d5c691836f152108be1ab8b930aea2ab41b78d22817b0ec42c8862909ae10dc25b83ed02fe1d843af873b233a1d2c208840f0d5e42e423284690b561094289940d0dfe230435a822f017915265af8549168d2dfe0bf869d0f5a4a622a4cb5f168215245694769884622b22a4c3570ada34dc1ab8b79086e0a7c13c87a322e212cc2a4876915512d7e5af8b3f16be2dfc8d286251a652d7e5af8acd16be2b0c89e87b50d321bf45224b5f86ae30cc5918b5f02e130ce1ab8b7f186644f466e87b49867537c58248498f4621245484bad98662eb269bc7d9165134ce3398d318f6a4524587817f164d34ae69587b5229234b6561817f158d34ae7e0913d15ad348e2b68589226e48843da85d526a1348631284b924b534662bb94f28bc31e8c8b887a90cb210dca394547886e12dc2a3957a88b710dc25b8d19238d0bd6a4182f508b50cae28187a322e212c425785490bc20caa68dc5f50ca1346634e94c48a8b183c1ae85030dd21e8c2a294749a2f1a743d692909a270fb4894817e9a23135c3744d0f8c2e50d2683d0731dfe117c83b4d03a37244aa2a3c2db0c16197c2a34cfd88b61ea260dcc1b1e41212e9ec81e50b6a212a67dc675024133d629d915299e708e4a7c4ceb8c0e10dc3fb47459c9a05dc796451f81265012219c3d50a3e1d1421946a381961a8a670c60f2825337e38d8429009e0b12351c5a50d4649e266ec699053d))))) (q (q (q (ReplayFast.packedGroup 6 0xb64a0e880f061e382415685b305e6147428d814901be3792117c2c9045d0abe52a8a93061e2c92117ca5516262c8c312860f06021bf4a5887a306d242d415d41718142031e02f8171045e1094157832d00be007433182d50f9e08e41be80cb0e3610a42d285c5042a42dc8f9836711ca0afc2548715083247fc063865485ab09dc19582d5147d0abe11784b514aa2c4c37e87a3216a183c2c4856d003a0c0402f82af06d20aee1f6871b0852085485b91f30a7e0d9a13ad57d2ad908be00e805f02e208bc32c827515022e645da860f24ae10dc232427588662c7a117c4e5168209d41be871b0852085485b82bb174e2e448f987ab0c52161c1b3919d045d09d65308a2116821bf43d190b504e9109602f801d084a1a5c16184c30592144e1958a5d2462294a195c60f24ae55bc19542c986020b24161c37d28661c6c2148367058642dc8f944c38142109634a84c30d2a0074212837d00be169438d86630852085485b91f30f9e0d9c47283e70696032c289853f053e1e8c8b88a07083212cc04090f3086a315432b453f8aea162415d87ab233a08bc590451396520a7c3d1917100822c7a212c695084a130eadc84b596460cb61968b1888cb1ea455d9470884b109458f8a9105ab0b543da86990dfa294a212c42504ee2a4c1808a1706ee504c22dc60f14a9109654f8425165110ce54f8425886e15b43168b3b1a2229821f6c42522ca285a164c2c907da1096aad8a0487db285c59292cd25310cb6ab7860f14b50cae3d190b515220b568b28a1484ef1624233956f0c1e293a13ad55b1651017e13a8277003a0e04018805f14f64bbc2d182390c321a4c593832d163a197411c85a3086e0b545c08a7f17662ae41f684b70b22182c26b82d90656178a196cb9b167a2e0c5db843707da12dc2c5832b0ec212b202fc27504ee00741c08031065a45bc5938b1d1686197421b8a5f143e2cfc59c8a9d0c16143c02f432d84ea09dc00e8b27163a1a4c0188b43167e0b5621b865d14be2ce426b850f0c122a7213ac01d04ee09d48b9834b25de00c416a832d2a320a7c3d4876b1636181c208cb1714a62a441879482865b45cc1a592ef0d2629ec30c8031086e0cb459e8b7f08490cb621b856d053e116c3ec87a90c0e2e343b587f729062d2a16acb1306961a4c59184110cb229945ba8b711546183c37e85870a1e0b6467e4275803a09dc196838100620b543fe954522de0d2c30c843304ea2c62219c433167a2dfc58544338ada116c3ec843288b715b421b87d914d2151455342d5803a09dc196803105aa546413acb1b1606181ca7887ab0ef215b450a8b170de609d446042d58d2610dc16a842502fe1a743d6925714b510963498031167a19645bd8a6709ae495c3d485d715490b562b684250c0e0b54219c56d0c0e19943d5919d14262c24a718a8e884b15b421b8031084a0b54213c60f14b910962b6803114d22df426b86290dd22a9a196cb13070200c4582832d0ffa45bc1a58b2308232c9430395750f564674212432d80621a4c1808b230ada0cb43d585030dfa2592196d19d084a2c9213bc32d04ee2d1a16dc61524e909de1968b1d05b60cb413b440f943e0ddc54e43af8c5a15121c1c60729e10dc61ae835f13b50db686a92ce865b0b6c1968b1f14c2116c588432d85b60cb45818a3906ab0d74529432daa5e55bc3078a5085b70b6c593432b87621cec8ce84110ce244aa16dcb2906020b6a193d2a925324a444f6430186ba295216ed29924ae29ba16dcb05162644f4164c7b50d324a4457a42bb853e4a445aa42af8c4a4882149ca6d06b227da115c60704550a3639590f900f2503a115ca850c1e2eea0f9c0e50e8d07662b8822b06020fac05181f2807f43cc20c403b855e285200ec03b15a2007401f828d14f6179406592ef14fa133c0ec428d80762c7450f8b2715fe0ebc18042318b3a1c3c35d8bf680eb106403a81ae8173475c135403f803a00ec01f8aef01720db458e403f846200fc06591770832281c06384a3099e56dc32a424da6821ccc2f98456846300fc30a84a303b3032c8bb86b30832076487985f308ae4d040d78101116d07662d280cb22ee50142b194790ac6169406581af26821ccc03c836328920a2a05ccbab15662eba01fcb47163a287c59383710ee900ee00e803b007e51bc30c80b91596135c5628a8715822b1c2bb84370dd2291205cc03f0d2645bc1b4946f0c324bbc02d80b90c0e0d5c0ec92990f4608c486b8ced142908c616f83570f46178486b8ced142d07661648a0281730d5c50e8afd164a2cdc29d824c807f00fc02d80b9070629ec30c8acb159a2b3c56081d90c0e0b7205cc03f00b62b345438acf1582282430391dd0f564674a718aca807f0d5c02d803f070629ec30c80b91636181c58c8231162d02e653d86190706016c14680b8846308c4aba428d86ae0a3494887ab0f4646748b883011646076459040b986ae2cf414f87a322e22bf41808b24807f0d5c05c8b1b1522285401f8af2817302e43038357051a15dc28187a322e2435c1808a1719da2a4a146c61f0c0e0d5c57d8a8d15ea55d416f85e081732cf42b683570cb22bf450e8a9b164a0c04116858d06d60fac3b0853b0ef900ee01d801d017205c4050403b803a02e401d817104f309e456241718d2a0a0c0b8403b803a02e401d8283084e) (q (ReplayFast.packedGroup 6 0x175e8e086a50916011c0218dee8b570f4c2d545cd9eee18e47bd45c58296144c11d80431bca13941e79040847734146d381751ba5052e11d8845029515c60fd81f9004a01ec068455da7fa309229fc7910f6231240174517aa2237940238ed489f300d401b8e66895705346484301860206fc36c91c109160f4c2b143019a9a2f247bf8f971f6600cc42342e5805a00a41dd808102410aeea8383bb010243e214cc2991d81018e00d80630d2d09de07a8297289108ce2b88516815b0c04591406380be125c318843b02e20e4430a8063099e1aec9bf85c500c6017c26a8631087605c414783ad105a04b40978615092e18dc00d84cf0d7611640c08011223e02cc05a944513be0b940d98f45004a01ec06b83ed028a07d41b481e109563cdc2a285050f9a02b429f82bb04ee4ae459c8b3514b2338454b40ad9f2620441e986a680230e4c067937f002208cc1ec80ad005d0b9630a80b3016a02441f6917707c212aa062c08d0ab9018e00d8697099e017c318849b231210ec26a8615025e04b4395828f0722033c1728011062e0f6425584f907c2031403185c586c6253444681b280c7017c395828f025e018c145834f06b10b964ef836700c71cac1c8805f051e04bc30a843b0c6218dc22c84a9105e0a2c031834f034e1d3c17291bf179a314c65a887b17cd052e0a58f868b67207c135414b828e052c72e45499a1215246ed45ab879a0f5484a4591879e0f5c848427b84f640522c5c03500723a622b8c68b02ee202a2b1c3cf20c512a62548f928abb4c943cf812f02e515260ba8daa82932a745498a8f14722a7a0a2c1451cae05247c9454787a60f348324545808e010c6f4453f829606fc36a86d9237e470423290710ffe38320a2c14d028a3a221bbd0311df2404c1bb8e0a8a3b203472a42999c5e05d4694427ba0663bec706800f1ff109169a6827b050237a201ec299007a05d41228e66896b087c0f044a99d1205d46c14377801e3fda1b8cf2702ee391a1a7c497087618c423b81690da1006e02f950d00be006c319932706c60d3c2d093b5099e528c330843b23121a44240812f0e5606a40d6828b09960e441f8841d280a51241bb83710f0613441198a730e8a3d2a1a7c05f003618cc993834f0d220d8c2d093b5099e198421d918909261204097872b035206b41c8828b07e2501420e94490f06134411984b486e30dc4541437794fe0ddc59e443388765414a4f401b8866006c5288a5f14ba296c527876914b110467c481751af10c4e567830f150d05c6395844d08f5019e02480431c01006e0b8836300be18cc20884a903521a342ab81a70d220c64a51843b0926227423b86170e7214b40338ccd0cba0a1c60784df0a36108c70e900519ce420400d83128a372bf41878a8c850f40f48288e071fe6416414384091425144e7c38e7f02ea35da272c3d31bc9130e02380431bcd05c625484110986017c31981a90d1a15741a094a3226217b42a681a70e561a4418c84cb1f5a506442d90cd199a3184272835d143e2cfc59c8a9d02e22d0a272cffb206e1e9c70844c380be104425481a90e5604bc34884cf00be18cc34685570cc210ec17281730c2e02342968ccd116112a6208872b0d2212a426584c289bf2e3458644c38702017c21d949f06c60d3ca0c84570c2e14b425acccd1e9512a6267805f0c661a340d9855d11220a2c1b184cb069211f67d685ed0c025412232c3d3091d10ce02f863323121cac21244298346103a212c28f28321352208c05f081f18cc8c440dd81ba11f21f6c07b103104160ac810480cf019c50b437795d2292c4ff837714810dc659e8a4314020dc4526437799da466c94c437186ae1ebc6764359869e29141ab8a5e85270dc4149432da052401c82d8e27001e3c62195c4e5168d0c06582842315e90b5616a84bd09722c0a179c2cd0a5e33ea06cc0d9190a35d216ad12716090b266b994111efd0aee15d8a1680eb4a9494e911f00ea134a13bc65d1676298458089eb1682135c1ac8276857729545948b2313ce2a4c5908af506b20ddc26f4215a6761e0a033c2af14aa2c8c5498b2500ce2c8202fc0c700be00741c093cb00b60854141cb1d2a36297c54e8b2716722d0c21b850f0cba135c3044215818e017c00e838127961a4c15d84eb042a0a0c16442bb87024f2c34993270bea016c91b834b05060b2421481e905aa0aec57e8afb0de62be216ac45b055e2c8c592920f16410b264fe8a15142e284421b827485071a4c02d828305762a3457e8afb10be2be215dc3eb25221ea43d1876b22e2513402085d32a32104458d428388b60abc5918a93164a515c590427781460fac375422f8b3a045210ac37d01961c6c214852f042a54cc4ec41718c1653ba063c0c700be00740b8822f04ee0c6458e8a5f16862a741878b270972416a13bc69705860c6432d8b1d14be2d0c54e8b27143e0c3c21b84b922ca32942eb87b6845f031c5a34171818e017c5a3822f163a2cfc1418b39081e2c9c21b84b902e21fe2117c0c7163a031c5a38b2729ba10dc25c81718f6a45248e88afe818f031c212805f003a05c411782770586144a13bc01d00be08bc13b835500be007411782770576294a13bc27724622cf215dc01d00be08bc92b87a90ed61c143d587790c1e55bc18c851316322a4458d885510b2032c38d856d0b12) (ReplayFast.packedGroup 6 0x3241db8331047a08d4679802f13be12340fe80fb1e8e12ac22883d11042145ca8880551df24b2476041159002028207cca7505f20bdc76a40e786b2277c11a94c8806f0834364400588f617ac30087a480030014031801b00be1a5426784cb0632000401b80e70b3a2e14a8980f9025e04b40d381a9280e107420c94d523ae539445b878305c2222207cc4790c4605941ec80cf0afa4cd2073c03700be006c031800500021a5418c84cb099e541c09681a7035201c41a5836706c60ce40a4857f0e0209ac2d590ed018a03e4070845901ce50648eb8bd10b89039e21d8459030211dc2f2845727be2f440e440c5806a00cc68a4071863220bc2d58048806f133c02f801b00c6001400080e10d2a0c64265872b21f20404228918908f201fc035813b0bde17d42f88037080616741ce807102d20b0c01781f9047a074c062836704a206d2062c23d0b4e017c22c8181267653240d589df04f60ddc047c3d3091646d4218407182e6147ca6d403780be1cac8c486190bea17bc00290f900fe0204265847908a6114400d806300021a5418c84cf0576436c172836d071e09fc0fb803706ce0ce42bf884b04d500de87c813b00fe1cac01b91f3051900de0d5833f118e53244ef81e11fa635cc81790312012081c03840018876132c2678695223e4dfc35d92d7018a01f403d807921f20e44000859d280e1f1420e85330c2e115c9ef86e706c60cdc23981b480034b5c03c90f9072201ec9bf80c50afe090435d808d08761a5422c950708fa04bc0d4947d0e4648dc11a825f000216d42b38649072e51749f5847680030c640a5889f0b4e060427a844b008607e426181d30d720e3c00094191cd60f448c98de520150006261814b113e00dc1438001037e1b6438b85d707aa411201bcf891f0a00dc7c340498592511c28e4043814218ec1b64005899e018c0248043170a16ec002805f2a26023c096872b05160d9c1b182350bf609aca4a91d7035a3fba047c0050092038402181af003606c496386630192032c0318b850b7616d402f845903021a54265918908760c6423c85eb29ca17c41ee83b708264ec48848331067608f44ef8451286a12d40178f470a66208407d84ab03fa145c2a385628087012400284cf00c616ec2da801b00be023c60586950632010a047c72b089a06bc0d8847907ba55948ba85ef21b60eec2b3802700560a6c41480d08093133c02440678e56113499c920508f10126002806300be01240478695099616740658a770632171ca008bd1076a0edc2be836707560a2c3959189036217d4033408f80920014031801b0d2a0c64354806319661a5418c84cb000a017c395918908a2114c0d884790bea11d4172806706ce15fc1358be3010601fc60683ba80cf03840318cb30036017c22c818119820d1c4ef83871e8e0a74255830080930014031801b035e1cac60586950632501c021c5ab1835001608a836300be006c03181630d76133c0d9837d065e06d4395812f09960d9c12f826526fe0e4400285b5011e094c02194e51111010e1c8843b054a0fcc1cb8476800b045402f836300c6006c34a8319099e132c35d81b50e56052c0d9837d113e0d9c12f826506961164a0384f508960014a0c873907a239ac02184c31bca3cf2021c2af014216ac26f8cc91472379464e8b30800b017c08a836300c6006c34a831906ce097c13284f508961aeca03843b099e132c0da872b029609042d38459030211dc30c80050092010c322806701ce37d2002c3190296227c1b68f3b03ba3cf42728005006f139436780371fa907768068e0520923f5c01b90de822b133c02f86bb035e1cac0318695184e04bc0d984cb26fe006c10985b50b7613e420c8115046215741ee807b1166077429944f988760a9423b83dd2832173422b80b10c2e01ec29942a58bca17bc22b9499011e51748849425070d084e18c814b06e2227c2d39407196611f41a38359070e3cdc7a382730b3e0a9415780a10b56137c1e985c72802084c80b8a390afa112c27c887323991aae72081771e41052635580a1029229745928b430c4e4982355c3190142186c1b684111d01147628e8f7e818b198c2f780c482e310ec0b846a9983616ac605468b9e92179e2d58f368b9b0e4422b85e7011d16460a3868a815f359473681751ed5000601a80370002399473480af1b49152633194a485fb1cbc2c841c9978e224c0a581c905fa3eac3508de50b9a46fc2a4468b828238ba2f0c4a90c720b22221c5e11e39094e12982650acd0d1695c8b37152e2cd452c86bd1431044622182e302210d0e9978343068a0edc96e4671970a275c20c466d88f201443cf45eb8bca17ac23d4667804e0eea32dca032a16287231dc61b2aa50db615780a106da137a2d5c5ab055d18b6395882c8be70be42bc45ab89be12f40504591910e334c0a18e2a89ef18e4a4b43d18b56164485283d1211d08ee0df86d90d4a011c0228ed31dba3b6431c91b0839321dc5e3814b01c206fc36a86d90db646fc31686a50be613dc0e48be1047518b601a8033000233fc68e933f1a3d15262a48fb71f3a3ebc64687fe8c4710ec9f591888c1734bc0ba8e368c13134441a45cd9ede37447bb85cd00864fb211dc5490476500c70e45f387aa0f4c2a490ad10f636722f1ce4902ea35022f0ce3d02ea34d21b8c3711e89))) (q (q (ReplayFast.packedGroup 6 0x6d41ac81c300be000422c818120723bfc74785910f361b2c3ac80f708b2133423c907320de119443094be8043000c0da81b9000a017c089862d10f246240ac85f50c3218cc010834b06c6315486483690171008643c800100420d6410a402185e608d4a488347252e0b8c0904005800a000c0da805f0002133423c805100420ed43f482232766033c311402180be541c002c003036a03dc0e1805f000201c498a85a708b206048c48879024217d430c8493004203ec23c8451042600141b1836716da3154864824104b60f0c1ee83b500c60da42e1858500aa016403395111e79019e7768ee91a4e36d4204842e80b343dc82a81291de1015605082af0b56137c33d87b522924b3a002c1b503860484010805f092621e400180f7000201540b980050106088c2aa8cbf00cd01560da805f092611e40e1812101f600840008071262a000c0c0835900b20ed43f482c504460e1c02a405990f2116403383c30bce41c4a888efc801f3e240bb8e808007000402f81b5038607140018631093601c40d6846b0caa19440cd81a10346193c29580590bda52a4150949506c60d6443f90608007000c1b1836700be00040da84590302003c08a819b033e21e40ce80751afa03647418ef520b6414c704879b0112102486540758386071411a84cd08f201d42f584790876188c06893df03bd045600781b500060d8c1b3823500be000455e8115025e06840d1957302fb3d747a085ab108219c208ac00f036a1334001836306ce08d402f8001157a07140e1847900a201d40be8f5d1e8202842d5871b10820edc29f957306d204520bec05f0002000c1b18abd036a070c0e28367046a003c266847900ea0d2c0dc81132312315430c836906fa02e60508807226a1ed4366817c80eb15fc05c85ca801f06d4a6b81b50386084c001836704be133402f83630002071400781a10346525403a8f411f5a18042f681df8ee6116422b81df0c120a840f88035028e08c44a5865a8463085c6fd9025204e037c27241f1ab16196a03ac1b5099a017c0018363001e068ca4a8fad06ce55cc0e281a10386084c132825f00022af422c85cb224222140fd877f283207f4735807509863a0c82b9053117a115427240758b562202007c1b5099a000c1b1805f000201d40f881b7292a55cc045800e83e30d8c1b38abd0386084c266836906fa028408ac479075a03442828344815f4a6459e407580be06d4266847900060d9c132836300022af40c0870d0d7644842cf8739065a16ac7a04003836a000c0cd81a3036207c2001c003036a017c03a819f10f206740b48167267619c4a83407580be06d400184cd0002001411a89df1e99000e1ac8003036a017c0008459099a01d410a8ccb1e9a067c0ce903920323bfc05790731d1e41bc22a820d01fa0f4c08a421590f23d3203ac1c3038a133410984792a0e188c03a81df0a5a13bc35d855c8427048401193d683bb2d0c52f830f1539039e002819f02d24cec1a0800f8bea19b2002c47900a20012001c1dd01ce06d40008213033e06740c088850006003a109c1dd01ce07c60008f4c83bb06d40e2805f00021aec26684790b96000c1ee866701610726150887e836b017c0008094801f3bfc7099039203241dc00784df1ffa103439c906883630d6495389de835b11ac3bf865483573a1c6c081751f21069ea638cab07bd05966118f2e82830a146498d5702f6398a08ac1410be503e62f18f2881a311e4311931303bd02be74b8d9102f6418204ac49309a501c624b8d3a80c7048424a802308f20ed40684055a0c252fc3b3401b8aaa3352001c59d280a1722000c06300021a5418c4001899e017c001812d025e01342658063035a015400085bf0b8216e400d816306c62db41b38255049e05a419b87cb058244242d987c3005e51741cb83e48037015400181a9034e1cac02f812f009a018c34a81ad000216e400d87bd00e20aac20e82150229000e265805f08f2018c02a80010b7e16e40018165015e01440b1836316da0d9c0da87cb076a0b0404a40af8996000c0b2887100be11e402880630d2a06b402a80010b82006c22c8181009222c40388211076a0b1c16289df21d2332c25480af0bc20f5c023848f27da1d5c3a783ff117622e4361821b03561e6c7678ef7118603e40f840038996017c23c8063035a015400085bf0b8216e42d38459030243e4080817108a2020403f8079027617bc2f887cd07a2536c679856721b6100c16193b1059607e445c81b50482231c0d88003039207746f2855920d507761088c64839305e411d82110406359a0d8c86d1bca15647d74003800640c46fe902f085e35ca001c8c711720f4440b8815036205e46bb8d7b1a4e081400141b19a96374c2178f82835b0154aab800080ab133c02a417399e60016986800480ab015403180010b7e16e400d805f02e60a2c6058bc31836058c1b3836311ca0b0434a84cb035a013409781b1036652542fd8094836309541978291111216aa0d6c1af08f220fc04a417382e61aec0d9417380aa018c00085bf0b721a540d6866302e6046461341ad80c600042df801b070e0d8c1ac82c1184e3cdc117878f0b5632e20b9c0f52891015602f801b00c6000439590cf036206bc35d80f10096113423c85bf0b8216e42d3845903021b741c391890be202549d882910806) (ReplayFast.packedGroup 6 0x30c427e820504b5022e26e84db00ca04040178087000e17c42ab854f0116171c34b95bf0d19022e26d85fd0be211ec00a86b30782141c9ad9105028601740df800900724b6c1438de5195e096c62e4065837e001c26c808b272e4dec618824f040a31140a1805d001200e403287591882310c6f293e52b3d03fe6668c44811706fc2ab854f03ae022c2e38c45000e1364666408b8bfa17c423d814300ba002401c84db25b64f6c143935b0a0e3794620407589a60e444a78119000e08ec14781db050e0b1400c808b0d66006404380ff02a201d40df8007001200e42f885570a9e137492f818104a2171c34b813514f611640fd82c684a317f42f88007001200e426c852d195e55943498be508ee094428a81bb18bd0b1e5f2825b1bca3172162c1db000e08ec1438075058717f42f8847b028606fc004803909b61aec35981af10360f049ad85071bca26841888bee8577001c48f876709e50a960eb8291800e155c26c854f0b9214b42719357167909fe003855709b2153c08c85c90a5a138c59e935704774adc452423198ce3222003c4a3000e0b4c028804d046208ea003c4a3000e17a42f8829104fe133c003427f800e17c42f4864d04fe155c8f1855f000e1f249098417046207ba148c4cf0ca108460048c6d09c232ea102c2910422081463e42919952080c64441db89b213740ed423d81562432003c4a3000d07be28a8cf883af15842a7936303dd01d61fb8c5b01d63132003c23d00ea14942f485f10ca21a5488c800704624b6c14881d6847b001c03a85250462322a0a6c009007247246164075800e08f49b1807504de06fc1188637001200e426e84d30c8e4d0c63b82bb002a22e41528be50d4e050c0a6804d24be1f2c1a642bb84de00241cf82310ac217fc1a3834d18a22f2c65d8c6d029a0fdc3e983a683af09bc2b085ff21f2075c1a3834c83af09bc004839f09b22f2c636891b11d6075c4714075800e01d411e42a58d66002426c8ce318e633bc6788bef09c21024494414d98a2053465b4075a6c600241cf85570bfa15842a788a501ea01d413480b28537045c4c4423b8a0e1f5a003c23b0a4a4b6c147829109a60a6c18a83dd0012157c34882310aae17f424e84170a2a33945ec8ca718ea0824003429b84761494148829a850f0a1c634820718d50a6e2b0854f25b607ba11dc291047608f20a1c6fb02850a4611e84d30d221a5411885f10bfa0a6c292934f129e0a9400c829126810a962fe855f0be2155c26d847b27b6105c28a8c42851f0a3c36f8c5c85370fb445241bf80120f341e78ce28307060c0df423b8ac2153c0ad936304750a4604584770d6655920bcc17918b908ee1b391ff04d508c6251823b099e08c413fc5e90be2194432685fd05a609fc23b4231847617a42f884cf0ca2155c8f18230847708f4316823a851f053c0a68c4e8477134c348830d047a136c063942f0476005435983c10a0e0a3626d86b3078209ec581423b89a61a4434a823b0a9e08f42f8856109b617a411b828d0ca6056c9b18c5506ce09ac11093810d660f04128428d89a61a44186855f0aae136c9ed841705aa310a143cc69191d09fe90987c884631934063815f0aae153c11891008477128c11d427b86220fd45f8423b847608f49bf894e847708ec267823b047a1a4426d86bb0d66094431683c084b72f94004803907ee175c6f286b519de338c99f8bee84a30c342fe85f108ee031ca17881b0a0e26dc4d089af229e265a0a1cc5d0286305a127c047008a306211ec5fd00120e7c32b423b8be2155c2fe85e923c61934328822509a603cc0af877f08ee031c880417997ae05e465b4237a75a30b2118d43f0b925672111c001038d08562d287e2842703d438741f19b4605ec68041df86a60d7c4bf406f999a531a036c06f00da51da0bacc63182205d462391f117b9074e2cd80d8836f0fac91941ad8b6e5532010cc7105f200820c4cc1d1f0905f697285ca82e7084410182091f8905a6668887482cf3cbc0c48dcc82cb0c640948c1a825f251c1338b5b0d360792094c967131e0c3c4b54115822a188431389cc822b25cc30d897482272f045e28c5102f62fea02ac55b09da09aa029c0550af1009602985ad1b1d007e012801f004608dc3e14111a00231e478240fb82ca393a06cc5cb1e16172203ac02323ea1732033c63108f217ac23d8051104a11ba001c60b1d91000602f80010006019c4168075059d034614783e109a902e674981751f3d01d609692fe80e3059c1a7828e80cf0c64001400f801e40d2031c6ab1e6d016601a80391d35015681f802185fe3fd2002c51b149d000e000805f000600140268021093611ac32a822307ba1fa4429402180be00040108abd000a04bc00181b5033606840d194952ae6015408c833502f901560108005036a068c0d0819b00be000455e834303621a2a010c001000a00840cd835906c63d32010c05f00020014097872b06c60d647a6947d05090016000800500be01c4010800300aa0d9c12a8363034e06d40e1825b049e046407b84cd08f2014402c819f033a0cdc0b3816900c60ed435185b30ce1018e010950700bd016602f847900a2095412d824f00022af40b181111e823d742d593b1076a0edc42081b7118a00bc19781d280ab06d4002800300be015426680e7046a45f202ac0210006)) (q (ReplayFast.packedGroup 6 0x48e41c681df052e10744d640c197fa206c35d886b037e16b410882210561021e3488657086a185457b80f9284243ec3b7839b010e024c1e2871d11725084323814b0ada18dc4518237282a0f4c102834b053e1eac3d1877922e2030410194931359080e2578b28818312443a791bf0a0a486c46386a7041a080c10488ab0b625204595858d01823782102c32b119903e632386910cae185457b80f90e3a0e240df40f98cae180430a8af7199e1c740a5863710361aec1e280f910d6306c1e984910eaa0e3414e87b308860384023959881731aec9ed84188117195c04586570c2a2bdc38e408b8b1219bc30a8af7011609440ed82050ede20bc91c80b883b71304a84408b8c2a2bdc04541a7898204e62638b128117022c337816f071204e43a981da827319bc60a825c8117162430087bf011643ec3b78093034e096c1a581ef053e04e426084c70f462aac85a932c834f19bc0d383410696097642181ee834f0da40d387b5013a3372045c589199e11fc1b4834b053e1e8c85a808a84b720bc46684c706a907be14f81ef0f4642d48c1952d0c4e25ba128c9c1136e119c4ce424f8b0e538211bc237047751840c581871b7508de7108fb6846726d489e89a8830b134c3488b4082f305e441740039b1e000c0c981851f7508c6abb88fe8423206c9c088ef101100960128c3a840b01d460541f1a8120ef20f7c29f0f4642d4a9c87871521069e2c4941b034e44d20efc82f2aae08ca05cd56301710546003815080e7102c03941db90d220f201dc03b13c9076679181871d5d075e34b84d283834a644cd41bf998a335c45f8cc2834f18944b74179831a06540bc41838c3624e20bcc1f11ba905d65de8e5e82e7186c31289b482b305640b9818d032a370a0b9ccc71e5505660ac8f250316371a0acccc71f3d0546a22825d04ed053618c8129206a40bc8198e7b20623b941e68ca080c7018c03a812882870a7c48e4139898e0de4548413591a20de447a4127a26a457431388f882271e8c86b8537153d02e605c8d8c81ff16242ca892a81db17b468d409d93220d744b340758d7601d440d408b8aea44d203ac13728fe04e2037c13f030501b6249862280cb0d4c0ec4015827e005202ec57f0bf5013e048945c807344e48c185cf07d6176417884ac8033198c4024015830a049a006c4b710ad002630a8838800f0034266800d0012133c169800700da0144027804d0a0e1b02006c5570012012c2af8051084217f42f88481000e01b402684d9001a132c28388a11132226c44785090dc100362ab80090096157c02884210bfa17c4240868509a611345fa937f06221f0406387d48013002422680150aae002426584cd000e153c00695b50b86006408993728033132c00395b5099a155c2a785c3000e05d49b9400d802a155c00484cb099a153c20f958900190056004844d0012132c2a78557000e136426e8015255e56d42e181a7001200540038bfe802b002426585570a9e107c00384d900dd003600384d90a5a4dca004c009007200541c8800d0032157c2b0809d0342497a00ac0390012133c2f885fd08f60e440ac805d00ea0054359806509b617f42f8847b0d660f0428385570d0a0c3400385610bfe13642a7813506821f2c1b4943f04f617241488b6b16ca2da4184844080cb155c2f8868504da0194a1f40758012133c01c839100ba15842ff8347026a4da402ec1590bfa17c423d85570d0a001c2af85610bfe136c152937b287e031c03a91770d66105c37881a527b60d249ab82ba807300e402e4065818e01d202ec0090bfa17c423d805d0aae133c342855f0bfe17dc2a784db0bd20e4495280650836031c03a9177082e4f6c1cc85c30ddd01d62ab85f10d0a07ba032c5610a9e4df4148405d80120e44267827e8013002401cc72b0721002607f806500120e7c2f885fd09b2136c0a184d308f60e4401c808b002a1acc1e0850700ba245c49289332b460c441d08bef17da1b3c5f8405d89a6136c2fe85f108f60e4403280ff0072022c00a86b30782141c0a1805d037e05e40a680ed2b1e05449c88c3102e601d20a8c007063103b626d85fd0be211ec00a86b30782141c26e855709b2153c2e381e7052603b20a6c015000e13642968693061a031c146408b8ac217fc1a3834d186d00e62fe85f108f6050c02e81bf000e002401c856109b2153c26e84db04da09bc9cb93631f4e093c10286a10d4a46fc36c814d0202005401786b3010e0f0428384fd0382022c0bc84f72721053626c800704da4e5c2b0854f09ba3e9c102824f00ba08dc0a640ed800e00241cf84d91796084465d80ed16b903fe1c8872b09a60e444a78065000e158426c854f09ba01740a880ff272e075c7d382050585075e003937a81ff01941c8894f09a605442b0854f04d2075407f800709b2242c488890917d6243a07fc5610bfa17c423d85ff129e0d1c00e80070aae13642a781d70b8e03fa0ebc5fd0be211ec00385570abe136426d852d27b61a4c20b8507061a4b4414641518bfa17c423d85ff0ac20d1c26d929d19361acc0d783c10a0e256c46b81df186d04d61a68cbc80cb0e443958064811733a467b933f17e501d60048039073e379402382310749019626985fd0be211ec0a1839100ea06fc00384d909ba136c0328101002a441401786b3010e0f04283808b272e) (ReplayFast.packedGroup 6 0x2e4a03410f800e0da42298447285e180c30c86770f6a4524087822b133a26dc8e989c084571ed434c869f05b9043e1b486770f6a1a648a4810f05222c9a087c10f05b9080e5a3814d8456080c334400b8b3a0aec21f8101020e115c8a3800b0d76555c20c93db280d002e2a1800700160bf42c5859d0afe05bc88482350ef6508420185a7105e336402a8f1304aa0b042e093f500060f4445c8cdb11f9026601880eb013205bc1b2834d1e9205344d68863234a0fd430383270f4645c486b81e715ae27cc86389a2829b0d341b2816f045e0a2ca1781d910850266075809913be0a5c0a642a3936e12e44e04297834e210a0a6c2a3173e2ebc25d89ce813300c407584d30132277c1b38f488133198c88f814d01320a4e16a89ac83cf55bca1689a081330a5c88f82b102da277c0038fc3054a079c9fc85bf056e02640f5c9ab136e54bc4e04099812607ac789809905262ddc3438a30856f0c9c3d19171216a450415b89a3227a26ba15bc09324fe07ac7898099144a44f451541eb93d220ba0f3c5850b3e079c1288b95052619cc5ab8b77174227e451883e90f71079e19387a322e242d48a083f90ce50536a10859d052e0aec080810705620d9c0f389df054a05340f581db097226da0a6c3270f4645c40a6942d098e2d445c489f5056e29aa15dd42111690ac60808367105d0a965a382a384060c9a14bd4210afa343a13cc35704f1096e12d89ce85270a4434e87bb143e0dec3ba92830c362e6a12dc25b13850a46258879907d62d4a0f5cb57174229c415b89f881d700c4032c69509a500c6032803101d6134c000951c806300c40f58910806300c40f580eb052210ec487949f075a181ca7887ab233a053a148c907121e2404482860729e21eac8ce91d91216093eaa5845d049d09fe4919231122d07ae0008064808f181ca7887a90ed61eac3bc856d2a961bcc45694552906011c100842b04fd019603281eb17522d8c1f582911772546c26942919392130494541eb80ca07ac591428f8a6e2a620f5c03100ca03ac4c68b3d03d218cc8c4925f15ee185c0f5829115f62cf430391dd0fee1ea42ec91c3051d0a4625f8b0a851f18cc8c48123276a0da459e8a5b06062a620f5cafb24862cb20f4c1e909762c620f4cb1923b22bea075c03103ad019601880651222241c0eb890f11a2240430394f10f564674075843b293e0eb40a7c24f121503ae30394f10f4645c4aa7890480cb00c40a78b27029e26440eb8291029e2bfc032843b0c664624091925f08ae185c5988a9d14be527c1d686210c221e743ca919d0ef21c1c127856b051e2c3a032ca9d163a213c3af874b0ec2187c21b84bb024a1b942348485090e2ce43bc919d163a187c2b7887310de135c2c3850f2b4a5154a71870b0fea07ac2d781e9055a03ac50f934d0b42089c151806506fe2b42148cb43029f053c0eb8b250c0e53c43d5919d052210eca4f83ad049e2c82148cb1315262c84143c60729e21ea43b586590b0e143c17a86f2829f0a1c30394f10f5646742698697029e0a4421d949f075a093c4c54291829e26040a783eb0c0e53c43d19171008226120a7c60729e21eac8ce814f087618cca4f9189075a048c92f8af70c2e0a4457c824f8c3a093a148d49f075a181ca7887a322e253043d4876b23861eac8ce944d0bb2093c54b828f14a21844583428fa76a0da41818a58829f181ca7887a322e2213c579860729e21e8c8b8884f07d6513425885d908722c5c30394f10f521dac3d5919d2a9622b41279483029e1b3a146c84f298212c41f58b48850f134c34b898f050e18cc8c4925f15ee181430b94f10f46435c146816f06b20d8c7a48f23031a29749f78ace851b4de4a7887ab233a2a6ca0f8b2e850f2bf414384bb16350a1e1f584b10d3a1eb437e8a5c80db0404083806c82e317b42fa817115ed09fe0a784e484f713043ad4277939e1624128426fa432530212ed4f10dfa181c531425b939a267c8ec89b88443266c4cb89950c0e55420c2c437075d00c6018890d000218541108af7030a2cfc591825d15310886110825b04db09b454c410f998a043c396426d9682189c591825d13922d8c0ed8379036d097606384b9098226ca063c98d2ab22bea060c58f0e0500c601880c70c5a030412d89128073453401c8914818f00c412d8001018d096e30a86610c5e056c3f940c78062031c110c63124be4622063c0c70442084642182110b1226144c38467130108464dc89c3139e267c92a82108443096c0d38b29097608845cf425b84b6097459385892aba19e43da869924ae295212ec58929be1d6c58e425b968e088610182118ada485c530415b800e056c8f641eb83d61402102cd251d8a0fec76142038f4645c44c98b1f1652553c58040318062021e34884d28063185457b80870062031e48980c18b12022e483890108ce2412018c0c700620072043c657086a185457b808709a61a4406081f11226162409a808a83e3077c49e84bb1289077e26084c7126103e64a1892108ce24ea060c8d911a6237446b88df097200e2045c6790f6a45242578906810f022c2698691168e001c32b808b09a61a444c9843f087a18042fc84350c2a2bdc04393090c8603040b792d5284243ec3b7839b01260b9c45185ad115603e41a0834b053e1e8c8b88203135a10640f8841c81f3)))) (q (q (q (ReplayFast.packedGroup 6 0x50843e682bb0b4a10540fa8823007a1514122405d90860172041c9cb133e273c4ae89c313de0a7c051913b0801017602e89c9137a031c54c405d83de09da007c18100161144007816f009e1aec1c48158809f0d8c145400f800e002c227844508a2044c331800f010615fc11a805d011e167c160942528020e5402793bf04d5023e11a84d30302023c1c6834928323eb2047c6950302043c43189ad00aa008c09c405d800e08d42bf866309a61a540c0859d00ba30e4301949507de0e341609401277e18d413580990d7611cc7f74083800e198c047859f010602cc05a9499004e01f40a44099800e206c23c80cf0afa4ec2047c181011e0e340ac922b25b1023e117808386ce0a2a021c181052e2ca425d8b1e801f002c2278451022606048a380830afe08d4007859f058250049df826b04d21aec78982a6801f001c089800b08a2113c041857f0302451ca1084d30d2a023c32491ef221216d42dc9419113e003c22c847903f6041c8de8bc702da481c09d8043011a2f442898189018a1392007c181089e11142288293000e18d444e83190086003a047c007046a060433184d30d2a167415d805d021a041c1c68635246e023c18c825f0d76505415780a1098232b40ba88fd05da208a041c0070302451c331911f010602642cf8239011e541c32491bd22f602040a4c57d0755023e00384590b4e060420182bb020e11e417e80cf0afa4ec445c808e8133020c88f818109a61a541c6818523de05e41a58099014213042648b048133028404c8148830b001c22c911f0cc6169c0c084030b3a0aec083847905fa061406780e10afa076c19c93b1011f08dc04788a283b720bc3de89df03260a62041c007223e06048a3942109a61a540ed86490aa2084c8bd85bf0afa16ec07083ab00fa020404183c323ce46f40f182fd112e08dc17388ab177e4af410786a70c725052109c181223e47bc0c0838d06ce05e60bc87bc83b7001c0c086630b3a0aec08684d30d2a18d20c2c5a703021704a3293ff05ce464445c823711460f5ca0a8431236a4f92089c11315fe2c9c5a383eb098212c49498a9c80ab076c02a4113830a044c5918b41159a492c86141138ada044c13d8589158e0d5c2ed85cf0baa4d4a089cb0111922b4c0899290830b002c227818515262c8c594845b04c506160c281d6840b16b4762420387d615dc25887610d3a1cdc3d6840104924a420c2c20304f60614580420383022a645a084c1018d061600385770cc6060413d8a9f0656298414f818504ea1eac58f85d9233a135441683ad1932055459d95350b0e1f720d8c0070b361984109870f00fa01ec0e9403185161aec6e2400b801600c408cc69309a5007e88f801e8017002c48881b10062134c34a800b023204cc0f5c90f11fe0c8c47a4133826601b648789010c0e186c0368907229e240a036d1dd0f4642d447a806d0a720da415588e683bf181c8ee87a3216a465c4854133921e077c09941e79232130446941df91a213044834133826624020d8c00b122200c400584d30d2a05ce48980eb8d8e060c487860701d60c6c8ee87a3216a465c3398541096224fa0b8c913121e03ac099814d83be235c25c88d8826715dc09a8c5881d709fc48c40c1826a19da05cc907120a0304485400b8002002a036d15d226a01b42ca837d05562c22036d15d29662862005c133013a002c09980eb006201b41a58b47164e2d0c57f861b09820fac258869d0f764a0c50f923306d22adc0b891f280db0d5c0a680a100da008c563406d86be0d2c0b880b9000e198c91a914700da192496a8341071a45eca12856913ce45344f140b98696167405c9234829b0d7452e41338266002c0758031029a3f0c4c88981131e261c51c857725220fac30389830f56167405c898b09ae163c8af877d06d2089c1308171069105364c98133823203ac0998149964e2d0c57f84c107d6186cab19232826704cc57a8afd004713040114133a5221e8c8b890b5285a2c84aae915c823303ac05040b980da0aea04cc09904962c1204cc02314722c32011c61b0c0e0c6ca16401f8d7602cc05a881b004601e4099401992b20d7c4c8400b80160a4c01880eb09a60264005801f01720d2c00c8119182900662bf823500310466464827903b502e6075800b1086069c0a68055973e12ec5d7401f8526001c0b782350ef650842bf801f0f8643ec080810708ae185c421800702de08d43bd8c390b3a100ca1080550d764b5c95b9415055e13040504055800e0bf42bf85a700aa0f1416085c127ea0f4411d88b905ce228c21887412382122c24884c70976117c5d18b59115e081428c92c88017026401884d301d6002c05c810f02320d2c60a807504a9043e087834b013a06c41c6807524f5043e087825b03d605cc11582330c0e0d6c18d81e71345043e03a866318163d24a178cc5065e043c10140b9800e15fc0b79421228e1dec3248235221250942da85b901720d2c9d58a0d00f62f8a05cc00702de451c32491090b0a02e412d817304a246144d1835b137d02e68f780b9011a4b5c0b6807b00f2041c1908043282902e60b78235284209ac5f1807f21f20522005c0310132134c075800b01720d6408c4255981649eca17838b198904661b18f488173001c2ce857f0cc6017411a910906920d1c1f7834b0406043c60586bb0232) (ReplayFast.packedGroup 6 0x300420f85cb01720d941a692f5043e0764409824313a9030e92684a4817b05bc252409781a603340138097183d024604884a481730f8c0e940259226009448340b78946000a05ac6bb011d02ce8448fa3030e3c12006c3b1001901062bf8040815f025c01e40ad9202242c456890c814f451c32440a38c5e441a04fc43b293d026e4c5896b03da258204cc4bb1eb9024690582b2811f023491c8140811b30bc4fd81932265001e00381ac8117001c0824087800e0932041c0070a4d01fe003830480e7001c8d94071800e042a036c00721b9018e00390be8083001c884403d800e159a01cc0070c0500c600386630c2a2f7c419882c804b24348a18902804720c447a4019861e1f7a008c4c1004645ac3c38a9a80171b8c28140038022000c0058445004a134c4888691121e543400c949f075a181c33287ab233a053ca8e4025800600944888905120e243c6758900804b021c00840198ada15dc48e4011800600440f580110006244c48884d30d2a240447f890d120e23d41f5836f0462539c3da85d3229212ca008c0030062004400c8911122604cc0eb40199226060c0b98921128624ec07c84b9086e54bc2cb91d1125a239c34e94370f760302008c0070062198c005844f088a1144001839f007a134c34a801909aa18c4416810b025a244c2128911000e18c4368823f286e0324420880703660da44a6812700221ed427586990049006634a891300c6244c3638695003250dc47385970115006601c8919128224c449380192a5900e607f80390a7a15b43ae89368073453401c892a807b001c005844f088a00c433184510006134c34a803d09aa18c441680cf08e6042c90382e1291e1b44212878309d208fc18293b1071a056446840318016114400184d30062010434b8071122601b4488407180e203ac4884071927a255c491894519d62552020c69500e200f6020803d00c7254c2c480f8807b1b1c03189310c4a00f2031c75b1219010649e89571246251421b87f70c1e23ca01ec03d128223b40399182807b1d6c93088f08063002c0018031122604d4027804100c645743da869903ce00f44a184c111b900f601e890e80c7236c260893e809f186c31388fa808304d40208921036e250a020c135121e496c0ef8918807b181c8ee4031800e198c227844508a200c426a8631105a033c301810d0246481c16b816d0ca6109404d850509d20c144678776806318dc228800f22ce0bf40188913026a41fc74990851e020f4c24887a125c500c61b480b9122500969488142801f07c40a688de80070004005844f088a114400780030c66134c8c48025000e00c434087430212527c0678393026201fc03c803d000e0e1434087430cc2013c0e886bb016a0544a80403d85c20cbc017828b01221a6c05a4031808205ba012d3b50865000e001800f09a61a44349800b08a200c40b7802518260e7c031809f007a27044e4897f0fd6020a01ec03d0132023a031c16f009d00c60b78451004a304c8798419016e0d8c018402580ea013a001c00b001e1144222844f09a61a4c34880030d220a0a001c39f000645e40128063011a023c0b2809f013a00f404cc7ab0f461cdc8b8898d0ada028c200817f132d02360ac878b037d018e003895f05160c640314025800e19842d080250cfe257c301942905160b8c35d8b60804b1684a5d90f30aca54ea001c39f00060094047808d167a269c4d98c05133102362b6808d014612dc4da89970fce0262051c9a513522684143896c811b080c1104025800e0104330802524e6229c08691ef02da02340bc4025800e451c32486610bea19f4012801f04a648da012c67d228e19240518025167a07a45b984c5171500968b380251146029c25f84c508462d42012d19523ce134401240a78632137ca0a40a3800e3364417834b0a9215a433587a322e20a340564041800e198433f8ba48007001c33085a105760b8c086867f21e654ec20c855307ce15941a0834b000600f43d19171011e01044da89970fce26cc04cc0471361023e4d78971137626f414389be80070d041a586bb22ce023c1b3809922ce5084001826b27c20092001d16727fe0af4a1c90bd14f2000a04ccb3d03d22c8a012c003004a064c0c682051761023e35d839f02ea0c6420882af040612c434e87ad04ba02ba041c9b7135602f44e340198e6a029a007c00b08a200640078001013a264426986970b4e0e7c01e87ab0f521cdc3b5805d08b2045418c81290296264c4c786070c7a18fc1eb848b0eaa1cc44c08987147215dc1fe9201080101764c9805d130a48c44c3405d933625a44df85bd136900f694881c080330004005845109a61a5431b800f003205bc609899306c60dc40188f47028a1bb43a791bf01be0e247a1954706e6260421180c28033001c005844f088a11442698695001e198c00c809d1326017426a8631105a0eb406787191932042c16b82e102aa54d428280d10f06320c041803d1321020e54c89c5060e258a01ec29f0f5646743a6898a8033001c005844f0cc611442698695001e0e7c00c8083007a023c4168c9906ce01e462b408f8032017201ec00700160e7c00784d30d2a00640418445089e198c2289421223e017426a8631105a1c64086889d1932481c19e87bd00fe14bca9a81e101c230d40688049041a06ac25483d3028a)) (q (ReplayFast.packedGroup 6 0x11409a81ba82671334099413582621aec14241339f3204b477f818720ed04c67a68879089a000a096c131025a2f6c7a6412d825a0252098c003025b004c7a64127841240e2074c0e920dd045681d81911bfd044e015923e8153512c054410f98562432086c903021a2444489914f120d043608680971206185431787f324ee1a44001822523ca499443287930b5220b4062410d97a6242c48888ad121d042e0a98c6e81bf3a940bd8d9e80b3012c2d191e30216043c0868ae301be2b5c977897b098a116402c410f95a2042c06f92ef021e4764086410f896e12ec4bc410d8216037c5708aeb15b205fc34e87ad0225037e08580df021a2a244be8ae12a9e1d7c3a586f70906043a089c42723b9043e57080df02de043a086c0df02162b1c089816f0219044e56380df0216181c3208976821f11640018977150e4a8c25d81251d69043622c8a8b12fe049425d86e51d6a120c9518002821747845624077844a01da084c3d307ae426a025c4cf0996000a00fc04b003d000e0258002816f012c05b41078096148a082c04b0fdd03fe02587c6810b012c384406b80961cfa034c04b0f1900be025802e809b0214025c0ff0fca012c035806904e1012e0c0804d00961be440d40ff80021f4207cd0af106e4282078c12517f1038e841840720f903567908ead030e3cfa067c0d527ee033c07140eba6ba134a071c00106320d8c07180c92071038e487830f11d10386000890c81ab035401e40df807a1a4c97740d58d26038a01ec03d01aa033c5668b3f14362cd42c98a9906d60b7c02d80e1163218cc249843b2312527c09183ad01bd038659e86071646286c59a8a9906d60b7c32f8437181e122206ac03d2946017c486403d80b6038406a803d1686244459c805f294653a450f403d81aa0384075803d166e243c50e862b00be0d5c116836b03da18cc63d8123231100f607080eb01aa0b7c0788a1912160dac01e40f18c0e0384075856d01aa0b7c07c93b506d2487407840f981c20354075805f01e353a447340eba946017c482890f050e242a070c0d5153a2a6c30380e129464ed45018369045a0ca447a40e3a3aa038602f88f481bf18ac0f685dc81ab016c06a80cf159e2b2c0678a8711fe017ca5186f303da282206ac0cf15a103465298a91061e2c6a067c38127961a4c1c080d1019e133c9e540d18b420b4402f823c819f0e045ce8002819b0d64064c91106b20324063c35911d1031660192f10c99030e68b954e817f0fec0f9407f965e295c1878a9480e30b34007405180e211c4926403d8ada181c1ab83250a05005e1e992fa802b072c9cd400f802a409c2498015204e003c771815727a23cd200ac00f1dc6013424180031e6a004e083819b247d003e8128013204e0f4c00a8dfb001e3df4062800300a2408423080172a21004e2268012802b012c009800f089a000a009c00f1efa03a40628e7901fa004c4338d0c802739e400990270d76003c79a80fd1efa03a40628d0d001e40a403f84632042116407e8f7d01d205dc80c803d0666406c00a92d72022128c95b403d803a51ac01e83b880ff003c7be80e9027e03149ee879a802753fc007cf35001e37ec009901d204a13342289029204e39e40c8845f07a6327a007d02500fe40841e3819d0de203bc1548e7901fa1aec6b88123099a05bc814902708f2461c231800f2a2205ec0c990190666406a03fc19d0de203bc1548e79027a325435d8d7101c64fc42d280c70026407481280450726104c81480cf109a13340b7902700fe117c272817d0b0613c4815820b1fa1004e0668e79027a409406880d500261aec6b880e3099a40a406190268027409406a80d1079a37ec22a842d0e821cf439491bf0746004c05f81912051035620193f11bf6102481440cda052409406883cd019a37ec22a819108124f32068c3fb29ae35c2066c101033a4a7a064c35111fd03160628ee3030e40a2063c0330d7635c2062c1812052062c0c68dfb1e6a406c92f80c5020e481c0498e79202205ac199901905d223a2062d25f0d76219a061c45f0e2102f605e8e05209e101c82440bd817a38042028e02817b10244f0407580ea3bba05ac12920b502be8a78a61015e54344b38a53097e54ac8ec860d14ba1a3c52b40af800223a2056c7db0c621a5424f9543048e1854318849b02b62bda053cc0b1e2620ba038c0712389025e24d80aa81230f1c1fd872706c1023e91580af01a900e63188615087600e2046c00111cd01d6230845f20910176303879680b32b1c56291d91581010e0218842807b54dc20c401f800602dc224844d00ea007c01e80c502e20844136403da49a00f40559187167a12941598059012250848a386bb27fe47bc06b92b709a207eca9b8403279621c40b483cb11963c4c2ac8141015900f60b884a5016a0aca00fc0750006128405b801f007a461c046831c807b007c05b8171013a017200fc0750cc6000c250924d016e007c2cd916f230e023453e881b014e3c4c19f803d119a15fc275408d812e01ec07881d2803f000c226924d016e007c1c6817105661aec046401f817a000c226924d016e4a1400f808f02e102f6061800280eb000c92680b700ea02f413080c58156263203ac16f089a01d4130916f03620e1494283650516234203ac16f089a49340df807510360e243b68385052a) (ReplayFast.packedGroup 6 0x26444c087e100661164023898a8067264401987ab233a26142a1824f131500ce1c189908057027446840298d2a019432a402795924ab49c082950afe01ca004c029099e009c0048001038e510c9f3806b00c250fc077800f006a00ac741811520a638246be84cd117a0d9cadf905b20ae090481f840907a60a0405484e707f605a4107820720864174a468fda805700d400780ef042e035c106807d006600ac71384cd215e018c854881d07a60d9cadf8241007e4222015c0d701de01f4019800f041a085c00093e72886018c1b183672b7e0ce4120802b1b5a387c0a384cd1c460f4c8c985a70b5a14d4714402b80c60d9c1a5800f000200ac8418195006e13344c9898f12ce26442c490a70c722f52015c241001e083407782170812014c74b814700560f4c2669086805700cc06b8559017e169c454802b20f5014e106805280fb003c6cd8d0b1b3e102403e806380c6005203ec20d06ce56fc1208d9100a7065415a403f85024d3201acf41001e08347ab80ef042e035c7278dcd1a8e00d40bd8147002a0d8c1b384cd046a3d747ac840907a6156405f85a710563d4c015cc8125be16041354029899e0024000806110f200a40948f4080530004267872b10f2071c0778eb91b9a06447ae4027899e13340048001287e071ca2193e703a614d403080ef01ae01ac014802710f220aa014c009000250fc0e3944327ce074c29a806100fa03bc01c806b167a00a41a5802a8073475451e402b81d600ac04f840f02260eea015c3bf016202f45c089a716d2030c5a6402980c652fa013c1d30a6a01f4000882b004e30841b195bf230e52a49e5813703f22f441df8c7f005204a426f819301c500a609e80fd006a02f4096807516ce1444029400980c21fcc00081c701de510c9f3806b00c250fc251800910f21cac0908103005600a40418163011600e49e381f706c60d9c6038235071a00fc10a826b0526133c32a93e1212e367c85485a901f2024485040838052000491a838906b207dc0e48f4280130004a2193e700d650fc004806300ff133c00a406393be00b41ac4009899e01842518001287e510c9f381c700d60d8c1b38235001254f494294cb03ca0e34a1e40098caa566c2c0826b09de002201fc54d187d009e6108c4b02f60052012c4cd046a020c03f81a301ce069408b800107020d1c2f6802d0cc617d4031860108ae4f5c01384cf007e145406e942b004a043206ec781277e03b42e5807c81630abc20c80bd1609020e01680f300fe440411a8117068e17b42fa81c702c2133c32880830c020b8c91f847b0276510c33186bb00c60904058802708ae0eac2c0869b04d21db487693bf077a01f420c80eb1d06415c084803501b904b68288e071de613ec82540dd801e3fd406e8e08822f535c01640eb8252137c25f82ae80ff00b4a6b92a680fb43dc4458b3c805b01f4251802c80fb000c03e8235263e099c0e68341068e0fb40ff407d805a01fc03e800280ff099c99d9237025e087ca47407d809600b411a826729924c7c32a80ed043e0d1c0cf94430a6100b698f8235299201f4296802d00fe33340754115802a35f40bd8e8281d71a5c82e407f84ce4c7c11a94c903aa33340ee811700fd026e3928949167901f610e9241046a5324016821d0d2e03aa016c26703aa08d4a648b5b128e4c7c08a8381026217d431786330cfe0d1c441802d00fa0874920407da2e61bc429684cd083a333403e888b18fe04b40c88e2880fb2cf458c8b0b039e2632016c1310c5e251c08a867f005a0874075402d928e045409882350bea0d1c31988830c5e0e04133917325c253245ad931f0136482c03e807b005a04ba03ed20b23de01f45e7409b8a5a3334173812901363fca098c94700961a12096c29b13210456a5c923680ab015415189ce81ff0454773406580ca04b434a815f01fe0c7c2e5412d80ca1a5407b85cb02be4bfa071c0e31c2d049e3478a5c821b248408689528247261c5498125162504462bb83eb21cd03960af8110807700ec58c409181ca024203ac12300e903ee30b80fa813b000404e41098792042208ec65d1a2504460b0954081f70ea408394cc8043008408840f5a07e421c31c908a802f1b0c00b40e98936019a042c0ef034256a2037c15f00c30fb4111401580de0214030801520e604b477f81311d1e03f409e8d07294e4daa042c6bb00de3624072906e80df00540968d0700de0054839812d1dfe04c474780fd010a03a407d81fd2a2203d49f18be881eb04d409680f51dfd03ee042801520e604b477f81311d1e04f401a80451bc903d683b94a7032603bc7a681ff20c103a6042801520e604b477f81311d1e04f401a80451bca40e400a9073025a3bfc0988e8f027a122c3a787510d861afc095830b0239021600a808520e501be037801520e604b477f81311d1e03f4889808587a641ba037c015025a341a00ac12d1dfe04c474780fd099a3e6407481331a1a01bc00a906880df1334098907720de0a147cc80e9025a3bfc74783b30d76384a00ac131099a03ec142806f07b600542bd80f5010a049c7ef401580de003c100820f040e3ff483c80151fbd01be2668f9901d204b477f81311d1e04f401a80450272384c837813f0d4a1b640374139827241bc09fc3cd0892419a09cc133099a3e64074812d1dfe04c4747813d006a))) (q (q (ReplayFast.packedGroup 6 0x19400c8099000602bc0078035001a02cc19980248167510c18c809900660ae47ab80630b5216b426f905c815f00cc0558065289e000a054c06500550296019827323aa2af4006807b013e00ac028c051094a325c15940518cc6014402e860506323d0415784df04de077204fc07b0005020604080fa8137012c977409980964492048c04b23c1023e0578a5e806724340198099011e2c8c59f809b159a438c147403381222d040348033013e023c59184bb097e2da204fc08f030202640258015001a3c4c7ae40998132243204dc08f164612ec0488b4100662c6204ccb3f06ba296a048c08f1532189c1bc8b230982496c59f408f81c200aa032c0192a8901560c080650331007e00f8054811302947a08089023e3822016c11f0059021e926800280d3012c034407da112389c0c78f1880f7026c006407582c20022032c1b9003d001e032852b0a52148424f84a3016e2dbc07b8cf30552001c9e4865680cb192c032406180c202ca039c09322d1019e077806680e3184c00180e527ce510c18b953e80670034249803280db0d9c00a406980324492024c0bf0c0e049a020c9050077012c01d88d102de0264483403b809601f201cc00d093600ca018c04b00e900761c0800d8096477c02594a900621a24006916f0072007448640318056012ca5480cf00621334048854a8073012ca5480ab019e198401c86890006179400681c3003a241447f885d2112421c22e845f20fa3c142a88086807300ac02594a9015600c602580cf030200d4a548689006200340b74035a542000a019c09b0005006600683810c66012c00c80030156007c59f800d0702012c3198019003e2444025800d06fe0e043198019003e1984341803300d60fc4001862f063207742268367009100ce0068381009618cc00c801f000649341bf862f180600cc18c81dd282a02f44d5403388da034c03d80b8803300341c0837f0d06012c00c862f0c664a8c01993e7288600d4920803b0de228d41df85a909be00e201dc06901b100ce019800d06fe00d43788333070218cc951804b003200549f3944f03f2003c08b8071021e0d7c4e880f113b900d601a80338066003201ac00d070218cc951804b00323ae404c8122801b012c8c38633006a00ec8b3802b0096033c8f78713001a0c248b793e7289e07e400780211296280a01dc00d0c5e011a006c035019e012c00c862f0c66030c01d87f10082000c24180ab166a2c2c0068b22808300ec0e2810b06323bd482d845f08c6415c601904c8077459c8f7802b0e26514c81f8e09031e3bd201ac0cf009618cc2fa866f252a321c04f8035006300c495188d48033012c8c38633142a18cc025803b070201cc330868300322794036857f011e010485980a9019237cc8019007081a2c0a064c5a916ce07b455040a9a9ca43a4973406d8c6618bc0368633142901ce3198a150cc218cc025803b0d060e04317801913ca01ac036cb1d15222c5c58d885f163101ae2bf895100da01aa01dc63300760324025862f0c660c64068903e807700ec025862f0c660c6406880011fea23dc47381ed126900ee067804b003218bc31985e524924b84a7280a90fe200ec98080d1000201ca054c5710c66032405440cf80964f2a064c985142a0dd454840a9a1d25394924862f0c66385c05480f50156033c06b80bb12b603244d940d793a6032451640cf93e22da4064c59b29e902a64da8a2f01762daa04fc0a923de0d2200cc6330c5e0904061803b0b362a4458b8a15009608a43f8802b06ea2c6c54880d114a60b6400c809f0d6e141415693d51629030e1bf804b23bd00ee025803a817f183c3068a48816b0d9c4ef801481633ae40c88dcc80e346b403840a9847248aa04fc5930c560a2204ec2e3005d026e2148493009647543199443013652b403c916d247d026ea219371295902463c591ef037d002e21b8599096e04742e885df0015022e0258f5c810712641da8803295500f6067803c80fb000403ac3630192005201dc2cd007501ce04d905c80d732fc9798fee8087010c00086c6801b18a40064063a8864f9c29a406180c232c47de406183260634765405d802600da029c49b28a100ee01d800e808f0004604403f8926000a01cc0751dde3bc422e8eea806f4ba40014033870200aa011c023122500c60b38f508057261c018898d006a00cc01b899100561a7c01c40378cde02b40214033806a19bc0198031131a261c4c7861b007e12f40218983006e264400189891316181c2be858f130247743d5919d009632fc8908505287e13fc0a994fc807f012c18c80b48073465c4c54037806226344c88035130e1834ab78985015a263c4c5857312d500d64c98991006a260c018898d130e4fdc4c786072a1a2614a958980806b00cc018898d00b61a4c08c916f28864f9c01c802703a500ce018898d130e120c24984a3132226144c7861f0c0e00cc4c98693130215dca95805d1306262c28293b30a122622019c9910946263c3038493130a55bc4c34031932200c44c3849309462614055898f2462264a018c0310f4626442b6802b0cd500c685a91710066263c4c38031130a53740bf899300b6260a018c033131e26442b68987006a260c8a689930d224784a548031070900d6019898f0c6210ec3a4805b08ee264c4c583ad0e9a141402582da8067) (ReplayFast.packedGroup 6 0xe0da800d000611340258f1300221aec053803f003d00460da8023016e0054006805d0056277c466400d80020032004c04b00020044004802b001a451ca108101005e024c43c82b280230024000925e80130024000801680130024000802b001a0174008833300c90046000800d00ba00ac0308009800200348a380250de2024c01c800923e600b405a4009801a0094004806f228e004ca2193e7099a3c4c1b3801500ce129c9e38011006e00845484025801a004c01580251e2600ca012c00900f20034009802b006a009404f807f002a0cac07481a70101009601280b4802350f40fb400b9222009c00580410062005402d80110cc6026c01e805900d500c6483800b11c20044021814d006200ea01ec043002200ac473837b00160124312877500aa249a01dc00b120900460218027002200ec47088e90c1e0114024803d123253ac49340498016010c4988af3229e2492022c05b0e2a01c201ec8e90c1e55bc021403b8016010400a88e0802300440058905120e00c648091d30d3a1eb401d401180161ac4021400b920e00c401e8043002212f448180271216016404e890f11ea124c00181c50386020c00580971212446c4734011808600c4013809d002a19bc1b3831913be004481a403d8086009c04e804f0062009c04e801511c2010c01584c1007a0302021c0270032244a013c911004e0104474860f120a00d4489956f120d009e013804b08762f7c16795b707da01dc029403d8f6a1a6401dd0c511d100de01e80f91e1a117c84f403380fa24bc70b81911e09009e0238015009602d2011c16f0045006600c804b006601b402f8040803300ec00bc16f0019003e81a902d03263b92006c08b004600ac025800d001e01ec95180b0801f0034025802b001e02c401193e725461e4c5ef400f8096008c9f3924100223d02006c04b00464f9c35d80ef010a142c08d81c702760584006802b006e005c013800e802f00ac75c80371e820bec1c6829d1e61003601193e72886003400c802701460264031882a801f3d640078eb91a8e3d047ab8e4f08be0114095820d002d00de4138f50804700fc043802b0096129200ec05b002b001418c8015006e000400e808d0046024401b801d000200540c08319000a090413986750096382402b8d7d008601248e782bf25ad012600081810a2a116404a81c302423a0c00986c51de9010e0028015004601a40258319006e00040c082730482382402b8d7d046a4a9c1a4957304b209942f6850d054208648ab80488047024401b801d0002013404280430046032c039404d806e00740008015063200140268089011b008c025903e8113024401b801d002a0004a688073807e1452026c091006e00740008015046a06741a485f50086008c06591890a29010e00a804c806f00540488037009a001418c802b0326012c77a4037846a02440028319002a010c0158085006e06340398f20806f08d40488005063200540218085006e3ce2021c02b008602240468f811bfd02360ca818d1ba50226009883b247d010e07f8195032636d200ac319000a0054395804300560224285802d01a90226021802b002a1cac18c8005282a21e4044404386320014021819f0111010e02180150e5606bc0ae80028087024400e81a50006124c0214015802a0c64002808980963d0200ac02d2b7e0c64050819f035221c41be808d014a02444748319000a09040258f8d1d06382400a82ef01b606f47ed86d725c21ab47fa827d001e095c0448d7c8143012c05040a580020c64002804b1e8202860158319000a0244016805d1c12064477a409180960c64002905a810321e4a6b80de805b0ccc35d802c80cb050435d82b2809b012c0028d7e80931c9482e4019803200d4032404786c6012c0668014807b0eb441b8f1501f1002e04080490122013427a821b00790016157801100160012008c1dd0142011c0948011055d00d62d3803480671fc40194007800e00ca035c06b0065018e2d38062805300a40194081810200ca04fc5a728810276056803281374a14019409983a600ca00dc01b0065025e66f80328123041c019408faa7a00ca038c105006501b6a86803280d31c8c0194065a2fe00ca02dc695006501662ce803280a315fc01940498afa00ca01ec5c7006500ee00c946f0069002e0ee800b006a01a4a8684df01a20144a9582eb011d002e01e803b2a1a002c068403b807a00341b481dd009214ec0258577006600ec14f91d501221eac26f86ff0cb501260068059008e0e1201ec1dd018e0d44189400b809600340ee857700b6026c01e946f0cb6137c30c800b2a4e08b4307804880b70da40ee8129070a12ec08880588077012c068803b06c60d6400a405183ba15dc8a7866b01421e8ca86917102fe034201cc2e1013900d6006806906fe00d4473803300b615b4028801d005600e434e87ad242e27f201cc03500660604a60884f1446012c01c800c80a300d450b40398072014202dc035143d014603d8051013d00d6025806500b649941c08035151e00e402d8b0300560494019809724ca0da458284bb109e1d9436981970372000a01ac06524ca0e0402d82730066025c01a8039003201c406285a880cb02a400c809900660294055827300ca00d418c806d03ba382405d8b0e80db02bc275806c815f09cc01980a50156)) (q (ReplayFast.packedGroup 2 0x3c0238009000250fc0b08007005100160068009000a535c007808f00024f9c00d806f008e01d4076834106ce0144135943d03c90016000802b001a004c02380150009003e000800d0026011c004802b003a016c00240038006002400c4003801a012c0da802b00ba000c030400586ce0c6400289df001d) (ReplayFast.packedGroup 1 0xb00060014023800d0002067c0048019071a007404d4001808e000400a800586ce277c03f4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26674 : (runProg 6 (evenMask 217) (s26674,get4 s26674 0) p26674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h91 h96 h104 h106 h110 h111 h112 h115
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u126 := (R u112 (R u110 (R u106 Z2386 106) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4171 u115 115),(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z5205 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z6130,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),Z6985,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4490 u102 102),(R Z7785 u104 104),(R u68 Z172 68)⟩,⟨Z1137,(R Z5414 u90 90),Z1137,Z1137⟩,⟨(R Z2241 u111 111),Z6414,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3246,(R Z7125 u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1363,Z1363⟩,⟨Z2635,Z6716,Z2635,Z2635⟩,⟨Z3548,(R Z7262 u111 111),Z3548,Z3548⟩⟩,⟨⟨Z705,(R (R (R Z4979 u32 32) u96 96) u102 102),Z705,Z705⟩,⟨Z1595,(R Z5748 u126 126),Z1595,Z1595⟩,⟨(R u117 Z2786 117),(R Z6842 u104 104),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3823,Z7435,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4266 u90 90) u102 102),(R Z7672 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2029 u111 111),Z6206,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3003 57),(R Z7028 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z243,Z4612,(R (R Z7831 u64 64) u111 111),Z243⟩,⟨Z1176,(R Z5455 u91 91),Z1176,Z1176⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6510 u104 104),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3351,(R Z7164 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4847 u78 78) u102 102) u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2703,Z6746,Z2703,Z2703⟩,⟨Z3595,(R Z7296 u13 13),Z3595,Z3595⟩⟩,⟨⟨Z736,Z5003,Z736,Z736⟩,⟨Z1718,(R (R Z5826 u109 109) u126 126),Z1718,Z1718⟩,⟨(R u117 Z2846 117),(R Z6883 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3868,Z7459,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4352 u91 91) u115 115),(R Z7706 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5323 u90 90) u91 91),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z6274 u13 13),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3076,(R Z7057 u13 13),Z3076,Z3076⟩⟩,⟨⟨Z304,(R Z4695 u115 115),Z304,Z304⟩,⟨Z1212,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1212,Z1212⟩,⟨Z2417,Z6570,Z2417,Z2417⟩,⟨Z3417,Z7192,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4879 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5649 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u53 Z2728 53),(R Z6774 u13 13),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R (R Z7352 u13 13) u64 64),Z3691,Z3691⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z5034 u109 109) u126 126),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1817 u115 115),Z5958,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2903,(R Z6916 u64 64),Z2903,Z2903⟩,⟨(R Z3976 u78 78),Z7490,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4447 u32 32) u96 96),(R Z7740 u64 64),(R u4 Z154 4)⟩,⟨Z1120,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1120,Z1120⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7080,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5563 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2576,(R Z6652 u64 64),Z2576,Z2576⟩,⟨Z3489,(R Z7235 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4924 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z5699 u102 102) u115 115),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u117 Z2748 117),(R Z6805 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3738,Z7399,Z3738,Z3738⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1860 68),(R Z6038 u13 13),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2928 57),Z6946,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4069 u32 32) u96 96),(R Z7538 u64 64),(R (R Z4069 u32 32) u96 96),(R (R Z4069 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4183 u126 126),Z7633,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R Z5222 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,(R Z6146 u104 104),Z1986,Z1986⟩,⟨(R u57 Z2948 57),(R Z6991 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4499 u102 102),(R (R Z7795 u64 64) u111 111),(R u1 Z176 1)⟩,⟨Z1151,(R Z5428 u91 91),Z1151,Z1151⟩,⟨(R (R Z2263 u42 42) u48 48),Z6442,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3260 u111 111),Z7132,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1394,Z1394⟩,⟨Z2668,Z6726,Z2668,Z2668⟩,⟨Z3574,(R Z7271 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z713,(R (R Z4985 u32 32) u96 96),Z713,Z713⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5790 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2808 53),(R Z6847 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3830,(R Z7441 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4303 u90 90),(R (R Z7686 u64 64) u111 111),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z5267,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2042,Z6226,Z2042,Z2042⟩,⟨(R u57 Z3013 57),(R Z7036 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z251,(R Z4634 u109 109),(R (R (R Z7841 u64 64) u104 104) u111 111),Z251⟩,⟨Z1180,(R Z5463 u91 91),Z1180,Z1180⟩,⟨(R u112 Z2285 112),Z6526,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3357,(R Z7173 u13 13),Z3357,Z3357⟩⟩,⟨⟨Z515,(R Z4853 u78 78),Z515,Z515⟩,⟨(R Z1471 u13 13),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2709,Z6754,Z2709,Z2709⟩,⟨Z3635,(R Z7302 u13 13),Z3635,Z3635⟩⟩,⟨⟨Z743,Z5009,Z743,Z743⟩,⟨(R u106 Z1752 106),(R (R Z5833 u109 109) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2869,(R Z6895 u104 104),Z2869,Z2869⟩,⟨Z3876,(R Z7467 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4368 u91 91),(R Z7715 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z5334 u90 90),Z1093,Z1093⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6294,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3097,(R Z7063 u13 13),Z3097,Z3097⟩⟩,⟨⟨Z322,(R Z4708 u115 115),Z322,Z322⟩,⟨Z1224,(R (R Z5515 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2421,Z6602,Z2421,Z2421⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z561 4),(R Z4890 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R Z5654 u102 102),Z1499,Z1499⟩,⟨(R u53 Z2735 53),Z6781,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3716,(R (R Z7359 u13 13) u111 111),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),(R Z5052 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z5986,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2909 u104 104),(R (R Z6926 u13 13) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨(R (R Z3987 u78 78) u90 90),Z7501,(R (R Z3987 u78 78) u90 90),(R (R Z3987 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4455 u32 32) u96 96),(R Z7753 u64 64),(R u68 Z160 68)⟩,⟨Z1124,(R Z5370 u90 90),Z1124,Z1124⟩,⟨Z2215,Z6354,Z2215,Z2215⟩,⟨(R (R Z3181 u46 46) u64 64),Z7086,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5582 u126 126),Z1300,Z1300⟩,⟨Z2598,(R Z6666 u104 104),Z2598,Z2598⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩,⟨⟨Z639,(R Z4949 u90 90),Z639,Z639⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨Z2753,Z6819,Z2753,Z2753⟩,⟨Z3763,Z7412,Z3763,Z3763⟩⟩,⟨⟨Z917,(R (R (R Z5125 u32 32) u96 96) u126 126),Z917,Z917⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2932 121),Z6961,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4110,Z7576,Z4110,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4218,(R Z7642 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2003,(R Z6166 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2955 57),Z6999,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4539,(R Z7806 u104 104),(R u65 Z208 65)⟩,⟨Z1160,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1160,Z1160⟩,⟨(R (R Z2268 u42 42) u48 48),Z6462,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u112 Z3296 112),(R Z7139 u104 104),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z436,(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),Z436,Z436⟩,⟨(R Z1415 u32 32),(R (R Z5607 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2672,Z6734,Z2672,Z2672⟩,⟨Z3581,(R (R Z7282 u64 64) u104 104),Z3581,Z3581⟩⟩,⟨⟨Z723,(R (R (R Z4989 u32 32) u96 96) u126 126),Z723,Z723⟩,⟨(R u1 Z1663 1),(R Z5795 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2818 53),(R Z6855 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3839,(R Z7447 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4322 u91 91) u102 102),(R Z7691 u104 104),Z35⟩,⟨(R u117 Z1053 117),(R (R Z5290 u109 109) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2055 u48 48),(R Z6242 u13 13),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3028 121),(R Z7047 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4674 u115 115),(R (R Z7852 u64 64) u111 111),(R (R Z276 u78 78) u102 102)⟩,⟨Z1189,(R (R (R Z5483 u91 91) u109 109) u115 115),Z1189,Z1189⟩,⟨(R (R Z2319 u13 13) u46 46),Z6538,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3382,(R Z7179 u13 13),Z3382,Z3382⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4868 u78 78) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1475,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1475,Z1475⟩,⟨(R Z2715 u115 115),(R Z6763 u64 64),(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3647,(R (R Z7331 u13 13) u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z754 u111 111),(R Z5024 u115 115),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1782,(R Z5854 u115 115),Z1782,Z1782⟩,⟨(R Z2881 u64 64),Z6904,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3880,(R (R Z7476 u104 104) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z7721 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1107,Z1107⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6310,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3101,Z7068,Z3101,Z3101⟩⟩,⟨⟨Z330,(R (R (R Z4738 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨(R Z1232 u96 96),(R (R (R Z5519 u32 32) u96 96) u126 126),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2499 112),Z6622,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3465,(R Z7212 u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z574 68),(R Z4898 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R (R Z5672 u102 102) u109 109),Z1507,Z1507⟩,⟨(R u117 Z2739 117),(R Z6787 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R (R Z7369 u13 13) u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5060 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z5998,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7511 u64 64),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4462 u32 32) u96 96) u126 126),(R Z7760 u111 111),(R u68 Z164 68)⟩,⟨Z1128,(R (R (R Z5395 u90 90) u109 109) u126 126),Z1128,Z1128⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,⟨Z3231,Z7107,Z3231,Z3231⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4795 u78 78) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1310,Z1310⟩,⟨Z2605,Z6682,Z2605,Z2605⟩,⟨Z3527,(R Z7245 u111 111),Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4958 u91 91) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1568,(R (R Z5727 u109 109) u115 115),Z1568,Z1568⟩,⟨(R u53 Z2757 53),(R Z6828 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3786,Z7424,Z3786,Z3786⟩⟩,⟨⟨Z941,Z5139,Z941,Z941⟩,⟨(R u117 Z1913 117),(R Z6090 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),(R Z6968 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4130 u91 91),Z7580,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4242,(R Z7651 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6182,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2999,(R Z7015 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z218 65),Z4600,(R Z7817 u64 64),(R u65 Z218 65)⟩,⟨Z1167,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1167,Z1167⟩,⟨(R u112 Z2273 112),Z6496,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R Z7149 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z461,(R (R (R Z4841 u78 78) u102 102) u109 109),Z461,Z461⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5621 u32 32) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2681,Z6739,Z2681,Z2681⟩,⟨Z3589,(R (R Z7291 u64 64) u111 111),Z3589,Z3589⟩⟩,⟨⟨(R Z729 u13 13),(R Z4998 u102 102),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R u65 Z1700 65),Z5813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2822 53),(R (R Z6871 u104 104) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3860,(R Z7452 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4338 u91 91) u109 109),(R Z7696 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z5311,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2100 57),(R Z6258 u13 13),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3072,(R Z7052 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z291,Z4682,Z291,Z291⟩,⟨(R Z1207 u32 32),(R (R Z5504 u91 91) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2413,(R Z6560 u111 111),Z2413,Z2413⟩,⟨Z3388,(R (R Z7187 u13 13) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z545 u91 91),(R Z4873 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u126 126),Z1481,Z1481⟩,⟨(R u53 Z2721 53),(R Z6768 u13 13),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,(R Z7344 u13 13),Z3683,Z3683⟩⟩,⟨⟨Z758,Z5028,Z758,Z758⟩,⟨Z1813,(R Z5871 u126 126),Z1813,Z1813⟩,⟨Z2894,Z6910,Z2894,Z2894⟩,⟨Z3884,Z7481,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4435 u32 32) u96 96),(R Z7730 u111 111),(R u4 Z146 4)⟩,⟨Z1116,(R (R (R (R Z5347 u32 32) u90 90) u96 96) u115 115),Z1116,Z1116⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7073,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4743 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z5539,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,Z7222,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4908 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1517,(R (R Z5686 u102 102) u109 109),Z1517,Z1517⟩,⟨(R u117 Z2743 117),Z6795,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3732,(R (R Z7391 u13 13) u64 64),Z3732,Z3732⟩⟩,⟨⟨Z885,(R Z5077 u90 90),Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z6018 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2921 57),(R Z6940 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4018 u78 78) u109 109),Z7520,(R (R Z4018 u78 78) u109 109),(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4467 u32 32) u96 96),(R Z7768 u64 64),(R u68 Z168 68)⟩,⟨Z1132,(R (R Z5408 u90 90) u115 115),Z1132,Z1132⟩,⟨(R Z2237 u111 111),(R Z6398 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3235 u64 64),(R Z7117 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4808 u78 78) u91 91) u115 115),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1347,(R (R (R (R Z5593 u32 32) u96 96) u102 102) u115 115),Z1347,Z1347⟩,⟨Z2610,(R (R Z6706 u64 64) u111 111),Z2610,Z2610⟩,⟨Z3540,(R Z7251 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z666,Z4968,Z666,Z666⟩,⟨Z1572,(R Z5731 u109 109),Z1572,Z1572⟩,⟨(R u53 Z2762 53),(R Z6836 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,(R Z7431 u111 111),Z3799,Z3799⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z5170 u109 109) u126 126),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1931,(R Z6106 u13 13),Z1931,Z1931⟩,⟨(R u121 Z2940 121),(R Z6979 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z4154,Z7592,Z4154,Z4154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4175,(R Z7617 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u121 Z2945 121),(R Z6986 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4491 u102 102),(R (R Z7786 u64 64) u104 104),(R u68 Z173 68)⟩,⟨Z1141,(R (R Z5415 u90 90) u126 126),Z1141,Z1141⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3255,(R Z7127 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5599 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2639,Z6719,Z2639,Z2639⟩,⟨Z3550,Z7263,Z3550,Z3550⟩⟩,⟨⟨Z710,(R (R Z4980 u32 32) u96 96),Z710,Z710⟩,⟨Z1599,(R Z5750 u126 126),Z1599,Z1599⟩,⟨(R (R Z2805 u102 102) u126 126),Z6843,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3826,Z7436,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u90 90),(R Z7676 u104 104),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z5259,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,Z6214,Z2033,Z2033⟩,⟨(R u57 Z3010 57),(R Z7030 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z248,(R Z4614 u126 126),(R Z7832 u64 64),Z248⟩,⟨Z1177,(R (R Z5456 u91 91) u109 109),Z1177,Z1177⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6514,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3352,(R Z7170 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R Z4848 u78 78) u102 102),Z493,Z493⟩,⟨Z1447,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1447,Z1447⟩,⟨Z2704,(R Z6747 u64 64),Z2704,Z2704⟩,⟨Z3596,(R Z7297 u13 13),Z3596,Z3596⟩⟩,⟨⟨Z737,(R Z5004 u109 109),Z737,Z737⟩,⟨(R Z1734 u42 42),(R Z5827 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3873,(R Z7460 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4354 u91 91),(R Z7711 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z5324 u90 90) u91 91),Z1087,Z1087⟩,⟨(R u121 Z2125 121),(R (R Z6282 u13 13) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3085,(R Z7058 u13 13),Z3085,Z3085⟩⟩,⟨⟨Z306,(R Z4697 u115 115),Z306,Z306⟩,⟨Z1215,(R (R Z5510 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2418,(R Z6578 u104 104),Z2418,Z2418⟩,⟨Z3422,Z7194,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1496,Z1496⟩,⟨(R u53 Z2729 53),(R (R Z6776 u13 13) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R Z7353 u13 13),Z3692,Z3692⟩⟩,⟨⟨(R u112 Z791 112),(R Z5035 u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1818,(R Z5966 u13 13),Z1818,Z1818⟩,⟨(R Z2906 u104 104),(R Z6917 u13 13),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨(R Z3978 u78 78),Z7492,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7742 u104 104),(R u4 Z156 4)⟩,⟨Z1121,(R (R Z5360 u90 90) u102 102),Z1121,Z1121⟩,⟨Z2207,(R Z6346 u64 64),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4756 u78 78) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z5564 u109 109) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2581,(R Z6654 u104 104),Z2581,Z2581⟩,⟨Z3491,(R Z7237 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z592 68),Z4933,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z5703 u102 102) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u117 Z2749 117),Z6807,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3739,Z7400,Z3739,Z3739⟩⟩,⟨⟨Z913,(R (R Z5116 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2929 57),(R Z6956 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4070 u32 32) u96 96),(R (R Z7556 u64 64) u104 104),(R (R Z4070 u32 32) u96 96),(R (R Z4070 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4187,Z7638,(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z5224,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,Z6150,Z1990,Z1990⟩,⟨(R u57 Z2950 57),(R Z6995 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4502 u102 102),(R Z7796 u64 64),(R u65 Z202 65)⟩,⟨Z1154,(R (R Z5429 u91 91) u126 126),Z1154,Z1154⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6446 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3261 u111 111),(R Z7134 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R (R Z5604 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2669,(R Z6730 u64 64),Z2669,Z2669⟩,⟨Z3575,(R Z7275 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z714,(R (R (R Z4986 u32 32) u96 96) u115 115),Z714,Z714⟩,⟨(R Z1603 u96 96),(R Z5792 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2809 53),(R Z6850 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3833,Z7442,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4306 u90 90) u126 126),(R Z7687 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z5277 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2046,(R Z6232 u64 64),Z2046,Z2046⟩,⟨(R u57 Z3014 57),Z7038,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z254,(R Z4638 u109 109),(R (R Z7842 u64 64) u104 104),Z254⟩,⟨Z1181,(R (R Z5473 u91 91) u109 109),Z1181,Z1181⟩,⟨(R u112 Z2287 112),(R Z6530 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3359,(R Z7176 u13 13),Z3359,Z3359⟩⟩,⟨⟨Z517,(R Z4855 u78 78),Z517,Z517⟩,⟨(R Z1472 u13 13),(R (R (R Z5638 u32 32) u96 96) u115 115),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2710,(R Z6758 u104 104),Z2710,Z2710⟩,⟨Z3637,(R (R Z7304 u13 13) u111 111),Z3637,Z3637⟩⟩,⟨⟨Z745,(R Z5010 u126 126),Z745,Z745⟩,⟨(R Z1761 u102 102),(R (R Z5835 u109 109) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2871,Z6896,Z2871,Z2871⟩,⟨Z3877,(R Z7468 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4370 u32 32) u96 96),Z7716,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z5336 u90 90),Z1100,Z1100⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6298,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3098,(R (R Z7065 u13 13) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z327,Z4719,Z327,Z327⟩,⟨(R Z1229 u96 96),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6606 u104 104),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3430,(R Z7201 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z563 4),(R Z4891 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,(R (R Z5658 u102 102) u115 115),Z1500,Z1500⟩,⟨(R u53 Z2736 53),Z6782,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3719,(R Z7360 u13 13),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),Z5053,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),Z5990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2910 u104 104),(R (R Z6929 u13 13) u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩,⟨(R (R Z3988 u78 78) u90 90),Z7502,(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4458 u32 32) u96 96),(R Z7754 u104 104),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z5382 u90 90) u109 109),Z1125,Z1125⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R (R Z3182 u46 46) u64 64),Z7087,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4787 u78 78) u90 90) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1301,(R Z5584 u126 126),Z1301,Z1301⟩,⟨Z2599,(R (R Z6670 u64 64) u104 104),Z2599,Z2599⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1564,Z5722,Z1564,Z1564⟩,⟨(R u53 Z2754 53),Z6820,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,Z7413,Z3778,Z3778⟩⟩,⟨⟨Z926,(R (R Z5126 u32 32) u96 96),Z926,Z926⟩,⟨(R u53 Z1879 53),(R Z6077 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2933 121),Z6964,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4113 u126 126),(R Z7577 u64 64),(R Z4113 u126 126),(R Z4113 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4222 u109 109),(R Z7646 u104 104),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z5236 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2016,(R Z6168 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2974 121),(R Z7000 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4542,(R Z7809 u111 111),(R u65 Z212 65)⟩,⟨Z1161,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1161,Z1161⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6490 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u112 Z3298 112),(R Z7142 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z440,(R (R (R Z4837 u32 32) u78 78) u96 96),Z440,Z440⟩,⟨Z1418,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1418,Z1418⟩,⟨Z2673,Z6736,Z2673,Z2673⟩,⟨Z3583,(R Z7284 u111 111),Z3583,Z3583⟩⟩,⟨⟨Z724,(R (R Z4990 u32 32) u96 96),Z724,Z724⟩,⟨(R u65 Z1689 65),(R Z5807 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2819 53),(R Z6863 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3854,Z7448,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4328 u91 91),Z7692,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5291 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2056 u48 48),(R Z6246 u13 13),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3037 121),Z7048,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4678,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1192,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1192,Z1192⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6546 u104 104),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3384,(R (R Z7182 u13 13) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z541,(R Z4870 u78 78),Z541,Z541⟩,⟨Z1476,(R (R Z5642 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2716 u115 115),(R Z6764 u13 13),(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3651,(R (R Z7340 u13 13) u111 111),Z3651,Z3651⟩⟩,⟨⟨(R Z755 u111 111),Z5025,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1787,(R (R Z5864 u115 115) u126 126),Z1787,Z1787⟩,⟨(R Z2883 u64 64),Z6905,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3881,(R Z7477 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4426 u32 32) u96 96),(R (R Z7722 u64 64) u104 104),(R u4 Z143 4)⟩,⟨Z1110,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1110,Z1110⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6312,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3102,Z7070,Z3102,Z3102⟩⟩,⟨⟨Z332,(R (R Z4739 u78 78) u102 102),Z332,Z332⟩,⟨(R Z1233 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6626 u64 64),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3467,Z7216,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4899 u78 78) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1508,(R (R Z5678 u102 102) u126 126),Z1508,Z1508⟩,⟨(R u117 Z2740 117),(R Z6790 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,(R (R Z7376 u13 13) u64 64),Z3727,Z3727⟩⟩,⟨⟨Z859,Z5064,Z859,Z859⟩,⟨(R u4 Z1836 4),Z6002,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2917 57),Z6935,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4003 u78 78) u102 102),Z7512,(R (R Z4003 u78 78) u102 102),(R (R Z4003 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7762 u64 64),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z5403 u90 90) u115 115),Z1129,Z1129⟩,⟨Z2230,Z6382,Z2230,Z2230⟩,⟨(R Z3232 u64 64),Z7108,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4798 u78 78) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1311,Z1311⟩,⟨Z2607,(R Z6686 u64 64),Z2607,Z2607⟩,⟨Z3528,Z7246,Z3528,Z3528⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4963 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1569,(R Z5728 u109 109),Z1569,Z1569⟩,⟨(R u53 Z2758 53),Z6829,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3787,Z7425,Z3787,Z3787⟩⟩,⟨⟨(R Z964 u91 91),(R Z5140 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6094,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2937 121),(R Z6970 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4138 u32 32) u96 96),Z7586,(R (R Z4138 u32 32) u96 96),(R (R Z4138 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4254 u90 90) u91 91),(R Z7659 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2026 u104 104),Z6190,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3000 57),(R Z7021 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4604 u115 115),(R Z7821 u104 104),(R u65 Z219 65)⟩,⟨Z1169,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨(R u112 Z2274 112),Z6498,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,(R Z7151 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4843 u78 78) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5622 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2683,Z6740,Z2683,Z2683⟩,⟨Z3591,(R Z7292 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z732,(R Z4999 u102 102),Z732,Z732⟩,⟨(R u65 Z1703 65),(R Z5814 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2834 117),(R (R Z6873 u64 64) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3861,(R Z7455 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4340 u91 91) u109 109),(R Z7702 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5312 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6262 u13 13),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3073 u64 64),(R Z7053 u13 13),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z301,Z4683,Z301,Z301⟩,⟨(R Z1208 u32 32),(R Z5505 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2414,Z6562,Z2414,Z2414⟩,⟨Z3390,Z7189,Z3390,Z3390⟩⟩,⟨⟨Z546,(R (R Z4874 u78 78) u126 126),Z546,Z546⟩,⟨Z1484,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1484,Z1484⟩,⟨(R u53 Z2722 53),(R Z6769 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,(R (R Z7347 u13 13) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5031 u109 109) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u115 115),(R Z5872 u126 126),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2896,Z6912,Z2896,Z2896⟩,⟨Z3885,(R Z7486 u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z7731 u64 64) u111 111),(R u4 Z147 4)⟩,⟨Z1117,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1117,Z1117⟩,⟨Z2191,(R Z6326 u104 104),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7076 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4746 u78 78) u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5541,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7224 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z586 68),Z4912,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1518,(R (R Z5693 u102 102) u115 115),Z1518,Z1518⟩,⟨(R u117 Z2744 117),Z6796,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3733,(R (R Z7395 u13 13) u111 111),Z3733,Z3733⟩⟩,⟨⟨Z888,(R Z5079 u90 90),Z888,Z888⟩,⟨(R u68 Z1853 68),Z6022,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2922 57),Z6941,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4035 u78 78),(R Z7521 u64 64),(R Z4035 u78 78),(R Z4035 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4468 u32 32) u96 96),(R Z7775 u64 64),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z5409 u90 90) u115 115),Z1134,Z1134⟩,⟨(R Z2238 u111 111),(R Z6400 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3237,Z7118,Z3237,Z3237⟩⟩,⟨⟨Z387,(R (R Z4810 u78 78) u91 91),Z387,Z387⟩,⟨Z1349,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1349,Z1349⟩,⟨Z2611,(R (R Z6708 u64 64) u111 111),Z2611,Z2611⟩,⟨Z3545,Z7252,Z3545,Z3545⟩⟩,⟨⟨Z669,(R Z4971 u109 109),Z669,Z669⟩,⟨Z1573,(R Z5743 u115 115),Z1573,Z1573⟩,⟨(R u53 Z2763 53),Z6837,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3801,Z7432,Z3801,Z3801⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5193 u90 90) u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u121 Z2941 121),(R Z6981 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4158 u109 109),Z7595,(R Z4158 u109 109),(R Z4158 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4179,(R Z7621 u104 104),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R (R Z5214 u91 91) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,Z6138,Z1982,Z1982⟩,⟨Z2946,(R Z6989 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4494 u102 102) u115 115),(R Z7788 u111 111),(R u68 Z174 68)⟩,⟨Z1143,(R Z5416 u90 90),Z1143,Z1143⟩,⟨Z2250,Z6422,Z2250,Z2250⟩,⟨(R Z3258 u111 111),Z7128,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1365,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1365,Z1365⟩,⟨Z2666,Z6720,Z2666,Z2666⟩,⟨Z3566,(R Z7264 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z711,(R (R Z4982 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1600 u91 91) u96 96),Z5751,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2806,(R Z6845 u111 111),Z2806,Z2806⟩,⟨Z3827,(R Z7438 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4290 u90 90),(R (R Z7677 u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5260 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2036,(R Z6222 u111 111),Z2036,Z2036⟩,⟨(R u57 Z3011 57),(R Z7034 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z249,Z4620,(R Z7835 u104 104),Z249⟩,⟨Z1178,(R Z5460 u91 91),Z1178,Z1178⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6521 u111 111),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3353,(R (R Z7171 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z512,(R Z4850 u78 78),Z512,Z512⟩,⟨Z1469,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨Z2705,Z6749,Z2705,Z2705⟩,⟨Z3613,(R Z7298 u13 13),Z3613,Z3613⟩⟩,⟨⟨Z739,(R Z5007 u115 115),Z739,Z739⟩,⟨(R Z1736 u42 42),(R (R Z5829 u109 109) u115 115),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2848 117),Z6887,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3874,(R Z7462 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4358 u91 91),(R Z7712 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1088,Z1088⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6286 u13 13),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3091,(R Z7059 u13 13),Z3091,Z3091⟩⟩,⟨⟨Z316,(R Z4698 u115 115),Z316,Z316⟩,⟨Z1218,(R (R Z5512 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2419,(R Z6592 u111 111),Z2419,Z2419⟩,⟨Z3424,(R Z7196 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4882 u78 78) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1497,(R (R Z5651 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u53 Z2731 53),(R Z6777 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3694,(R (R Z7356 u13 13) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u112 Z793 112),(R Z5047 u115 115),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2907,(R Z6922 u13 13),Z2907,Z2907⟩,⟨(R Z3982 u78 78),Z7499,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4451 u32 32) u96 96) u115 115),Z7743,(R u4 Z158 4)⟩,⟨Z1122,(R (R Z5365 u90 90) u109 109),Z1122,Z1122⟩,⟨Z2210,(R Z6348 u64 64),Z2210,Z2210⟩,⟨(R (R Z3179 u46 46) u64 64),Z7083,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4764 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5565 u109 109),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2582,(R (R Z6662 u104 104) u111 111),Z2582,Z2582⟩,⟨Z3493,Z7238,Z3493,Z3493⟩⟩,⟨⟨Z595,(R (R Z4937 u90 90) u91 91),Z595,Z595⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5719,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u117 Z2751 117),Z6808,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,Z7401,Z3741,Z3741⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5118 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1865 u104 104),Z6050,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2930 121),(R Z6958 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4072 u32 32) u96 96),(R Z7558 u111 111),(R (R Z4072 u32 32) u96 96),(R (R Z4072 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4190 u90 90),(R Z7640 u111 111),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z5232,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,(R Z6158 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2951 57),Z6996,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4506 u102 102) u126 126),Z7801,(R u65 Z206 65)⟩,⟨Z1155,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1155,Z1155⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6448 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3263 u111 111),Z7135,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R (R Z5605 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2670,(R Z6732 u13 13),Z2670,Z2670⟩,⟨Z3577,(R Z7277 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z715,(R (R Z4987 u32 32) u96 96),Z715,Z715⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5793 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2810 53),(R Z6853 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3835,(R Z7443 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7688,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5281,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u48 48),(R Z6234 u13 13),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3015 57),Z7042,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z257,(R (R Z4642 u109 109) u126 126),(R Z7846 u111 111),Z257⟩,⟨Z1182,(R (R Z5476 u91 91) u115 115),Z1182,Z1182⟩,⟨(R Z2316 u46 46),(R Z6532 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z7177 u13 13),Z3373,Z3373⟩⟩,⟨⟨Z526,(R (R Z4857 u78 78) u126 126),Z526,Z526⟩,⟨(R Z1473 u13 13),(R (R Z5639 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2713 u115 115),(R Z6761 u111 111),(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3641,(R Z7305 u13 13),Z3641,Z3641⟩⟩,⟨⟨Z748,Z5011,Z748,Z748⟩,⟨Z1765,(R Z5836 u109 109),Z1765,Z1765⟩,⟨Z2878,(R Z6900 u64 64),Z2878,Z2878⟩,⟨Z3878,Z7469,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7717 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5337 u90 90),Z1101,Z1101⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6302,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3099,(R Z7066 u13 13),Z3099,Z3099⟩⟩,⟨⟨Z328,(R Z4722 u126 126),Z328,Z328⟩,⟨(R Z1230 u96 96),(R (R Z5517 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6610,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3452,Z7204,Z3452,Z3452⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4894 u78 78) u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R Z5659 u102 102),Z1505,Z1505⟩,⟨(R u117 Z2737 117),Z6783,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3721,(R (R Z7361 u13 13) u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z845 65),Z5055,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z5992,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2911 u104 104),(R (R Z6931 u13 13) u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩,⟨(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7509 u111 111),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4459 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),(R u68 Z162 68)⟩,⟨Z1126,(R (R Z5388 u90 90) u126 126),Z1126,Z1126⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R Z3183 u46 46),Z7097,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,Z5585,Z1302,Z1302⟩,⟨Z2601,(R (R Z6672 u64 64) u104 104),Z2601,Z2601⟩,⟨Z3503,(R Z7242 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4955 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1565,(R Z5723 u126 126),Z1565,Z1565⟩,⟨(R u53 Z2755 53),(R Z6823 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,Z7421,Z3780,Z3780⟩⟩,⟨⟨Z935,(R Z5135 u102 102),Z935,Z935⟩,⟨(R u53 Z1885 53),(R Z6078 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2934 121),(R Z6965 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4122,Z7578,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,Z7647,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2022,(R Z6170 u13 13),Z2022,Z2022⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7006 u111 111),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4552,Z7810,(R u65 Z213 65)⟩,⟨Z1163,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1163,Z1163⟩,⟨(R u106 Z2270 106),(R Z6492 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u112 Z3307 112),Z7143,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z446,(R (R Z4838 u78 78) u102 102),Z446,Z446⟩,⟨(R Z1420 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2677,Z6737,Z2677,Z2677⟩,⟨Z3585,(R Z7286 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z725,(R Z4991 u102 102),Z725,Z725⟩,⟨(R u65 Z1692 65),(R (R Z5809 u115 115) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2820 53),Z6864,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3858,(R Z7450 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4334 u91 91),(R Z7694 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5303 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,(R Z6250 u13 13),Z2083,Z2083⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z7050 u111 111),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4679,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1203 u32 32),(R (R Z5487 u91 91) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2321 u13 13),(R Z6548 u104 104),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3385,(R (R Z7185 u13 13) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4871 u78 78) u115 115),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1478,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1478,Z1478⟩,⟨(R Z2717 u115 115),(R Z6766 u13 13),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3671,(R (R Z7342 u13 13) u64 64),Z3671,Z3671⟩⟩,⟨⟨(R Z756 u111 111),Z5026,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1796,(R Z5865 u115 115),Z1796,Z1796⟩,⟨Z2890,Z6906,Z2890,Z2890⟩,⟨Z3882,(R (R Z7478 u64 64) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4433 u32 32) u96 96),(R Z7724 u111 111),(R u4 Z144 4)⟩,⟨Z1113,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),Z1113,Z1113⟩,⟨(R u106 Z2182 106),Z6314,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3103,Z7071,Z3103,Z3103⟩⟩,⟨⟨Z333,(R Z4740 u78 78),Z333,Z333⟩,⟨(R Z1234 u96 96),Z5533,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,Z7217,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z580 68),(R Z4902 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R (R Z5683 u102 102) u109 109),Z1509,Z1509⟩,⟨(R u117 Z2741 117),Z6791,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R (R (R Z7385 u13 13) u104 104) u111 111),Z3729,Z3729⟩⟩,⟨⟨Z864,(R (R (R Z5075 u32 32) u90 90) u96 96),Z864,Z864⟩,⟨(R u4 Z1837 4),(R Z6006 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2918 57),Z6936,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4008 u78 78),Z7515,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4465 u32 32) u96 96),(R Z7766 u111 111),(R u68 Z166 68)⟩,⟨Z1130,(R Z5404 u90 90),Z1130,Z1130⟩,⟨Z2235,(R Z6390 u111 111),Z2235,Z2235⟩,⟨(R Z3233 u64 64),Z7109,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z1343,Z1343⟩,⟨Z2608,(R Z6688 u64 64),Z2608,Z2608⟩,⟨Z3531,(R Z7247 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z663,(R Z4965 u91 91),Z663,Z663⟩,⟨Z1570,(R Z5729 u109 109),Z1570,Z1570⟩,⟨(R u53 Z2760 53),(R Z6833 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R Z7428 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R Z966 u115 115),(R Z5157 u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1925,(R Z6098 u64 64),Z1925,Z1925⟩,⟨(R u121 Z2938 121),Z6975,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4142 u102 102),(R Z7587 u64 64),(R Z4142 u102 102),(R Z4142 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7666 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6194,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z3001 57),(R Z7025 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z225,Z4606,(R (R Z7822 u64 64) u104 104),Z225⟩,⟨Z1172,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1172,Z1172⟩,⟨Z2276,Z6502,Z2276,Z2276⟩,⟨Z3337,(R (R Z7160 u104 104) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4845 u78 78) u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R (R Z5623 u32 32) u96 96) u126 126),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2684,(R Z6742 u104 104),Z2684,Z2684⟩,⟨Z3593,(R Z7294 u13 13),Z3593,Z3593⟩⟩,⟨⟨Z733,(R (R Z5000 u102 102) u126 126),Z733,Z733⟩,⟨Z1706,Z5815,Z1706,Z1706⟩,⟨(R u117 Z2835 117),Z6876,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3862,Z7456,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4346 u91 91),Z7703,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5313 u90 90) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6266 u13 13),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3074 u64 64),(R Z7055 u13 13),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z302,(R Z4686 u126 126),Z302,Z302⟩,⟨Z1209,(R Z5507 u91 91),Z1209,Z1209⟩,⟨Z2415,(R Z6566 u64 64),Z2415,Z2415⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z548 4),(R Z4875 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R (R Z5647 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u53 Z2724 53),(R Z6770 u13 13),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R Z7348 u13 13),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u48 48),(R Z5032 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1815 u115 115),Z5923,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2898,(R Z6914 u111 111),Z2898,Z2898⟩,⟨Z3886,(R (R Z7487 u64 64) u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7732 u64 64),(R u4 Z152 4)⟩,⟨Z1118,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1118,Z1118⟩,⟨Z2194,Z6330,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7077,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4749 u78 78) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z5556,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z7225,Z3475,Z3475⟩⟩,⟨⟨(R u68 Z587 68),Z4920,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1519,(R Z5694 u102 102),Z1519,Z1519⟩,⟨(R u117 Z2745 117),Z6798,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3735,(R (R (R Z7396 u13 13) u64 64) u111 111),Z3735,Z3735⟩⟩,⟨⟨Z897,(R (R (R Z5089 u32 32) u91 91) u96 96),Z897,Z897⟩,⟨(R u68 Z1854 68),(R Z6026 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2926 57),Z6944,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4039 u78 78),(R Z7528 u111 111),(R Z4039 u78 78),(R Z4039 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4478 u102 102),(R Z7781 u64 64),(R u68 Z170 68)⟩,⟨Z1135,(R Z5412 u90 90),Z1135,Z1135⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨Z3242,(R Z7122 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4812 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1353,Z1353⟩,⟨Z2623,(R Z6710 u64 64),Z2623,Z2623⟩,⟨Z3546,(R Z7254 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z4976,(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1593,(R Z5744 u115 115),Z1593,Z1593⟩,⟨(R u117 Z2780 117),(R Z6838 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3806,(R Z7433 u64 64),Z3806,Z3806⟩⟩,⟨⟨Z970,(R (R (R Z5195 u32 32) u90 90) u96 96),Z970,Z970⟩,⟨(R Z1945 u46 46),Z6114,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),Z6982,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z4166,(R Z7596 u64 64),Z4166,Z4166⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4182 u126 126),(R (R Z7631 u64 64) u111 111),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z5219 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z6142,Z1984,Z1984⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z175,(R Z4498 u102 102),(R Z7790 u64 64),Z175⟩,⟨Z1146,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2252,(R Z6425 u104 104),Z2252,Z2252⟩,⟨Z3259,(R Z7131 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R Z5602 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2667,(R Z6725 u104 104),Z2667,Z2667⟩,⟨Z3572,(R Z7269 u111 111),Z3572,Z3572⟩⟩,⟨⟨Z712,(R (R (R Z4983 u32 32) u96 96) u109 109),Z712,Z712⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5752 u126 126),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2807 53),Z6846,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3829,Z7439,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4302 u90 90),(R Z7681 u64 64),(R u65 Z30 65)⟩,⟨Z1023,Z5265,Z1023,Z1023⟩,⟨Z2040,(R Z6224 u111 111),Z2040,Z2040⟩,⟨(R u57 Z3012 57),(R (R Z7035 u64 64) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z250,(R Z4626 u109 109),(R (R Z7836 u64 64) u104 104),Z250⟩,⟨Z1179,(R Z5461 u91 91),Z1179,Z1179⟩,⟨(R u106 Z2284 106),(R Z6522 u111 111),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3355,(R Z7172 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z514,(R (R Z4851 u78 78) u109 109),Z514,Z514⟩,⟨(R Z1470 u13 13),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2707,Z6753,Z2707,Z2707⟩,⟨Z3620,(R (R Z7301 u13 13) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z742,Z5008,Z742,Z742⟩,⟨(R Z1738 u42 42),(R (R Z5831 u109 109) u115 115),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩,⟨Z3875,Z7466,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4362 u91 91) u126 126),Z7713,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R Z5331 u90 90),Z1090,Z1090⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z6290 u13 13) u64 64),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3096,(R (R Z7062 u13 13) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z317,(R (R Z4702 u115 115) u126 126),Z317,Z317⟩,⟨Z1221,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1221,Z1221⟩,⟨Z2420,(R Z6600 u64 64),Z2420,Z2420⟩,⟨Z3425,Z7197,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4889 u78 78) u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1498,Z1498⟩,⟨(R u53 Z2732 53),(R (R Z6778 u13 13) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,(R Z7357 u13 13),Z3696,Z3696⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5049 u115 115) u126 126),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2908 u104 104),(R Z6923 u13 13),(R Z2908 u104 104),(R Z2908 u104 104)⟩,⟨(R (R Z3986 u78 78) u90 90),(R Z7500 u64 64),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4454 u32 32) u96 96),(R Z7747 u64 64),(R u68 Z159 68)⟩,⟨Z1123,(R Z5369 u90 90),Z1123,Z1123⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨(R Z3180 u64 64),Z7085,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨Z2585,(R Z6665 u104 104),Z2585,Z2585⟩,⟨Z3495,Z7239,Z3495,Z3495⟩⟩,⟨⟨Z637,(R (R (R Z4939 u32 32) u90 90) u96 96),Z637,Z637⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R Z5720 u115 115),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u117 Z2752 117),Z6816,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,(R Z7408 u111 111),Z3756,Z3756⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u121 Z2931 121),Z6960,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4085,Z7567,Z4085,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4202 u32 32) u96 96),Z7641,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5234,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,Z6162,Z1998,Z1998⟩,⟨(R u57 Z2953 57),(R Z6998 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4520,(R Z7803 u104 104),(R u65 Z207 65)⟩,⟨Z1158,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1158,Z1158⟩,⟨(R Z2267 u48 48),Z6450,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3295,(R Z7136 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1398,Z1398⟩,⟨Z2671,Z6733,Z2671,Z2671⟩,⟨Z3579,(R (R Z7280 u104 104) u111 111),Z3579,Z3579⟩⟩,⟨⟨Z722,(R (R Z4988 u32 32) u96 96),Z722,Z722⟩,⟨Z1659,(R (R Z5794 u109 109) u126 126),Z1659,Z1659⟩,⟨(R u53 Z2817 53),Z6854,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3837,Z7444,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4319 u32 32) u91 91) u96 96),Z7689,(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5282,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2053,(R Z6238 u13 13),Z2053,Z2053⟩,⟨(R u121 Z3026 121),Z7043,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4647 u109 109),(R (R Z7847 u64 64) u111 111),(R Z275 u78 78)⟩,⟨Z1186,(R Z5477 u91 91),Z1186,Z1186⟩,⟨(R (R Z2318 u13 13) u46 46),Z6534,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3375,(R Z7178 u13 13),Z3375,Z3375⟩⟩,⟨⟨Z532,(R Z4858 u78 78),Z532,Z532⟩,⟨Z1474,(R (R Z5640 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2714 u115 115),Z6762,(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3645,(R (R Z7306 u13 13) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R Z753 u111 111),(R Z5021 u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1771,(R (R Z5837 u109 109) u126 126),Z1771,Z1771⟩,⟨(R Z2880 u64 64),(R Z6901 u13 13),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3879,(R Z7474 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7720 u104 104) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u102 102),Z1104,Z1104⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6306,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3100,(R (R Z7067 u13 13) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z329,(R (R Z4736 u78 78) u91 91),Z329,Z329⟩,⟨Z1231,(R (R Z5518 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z6618 u111 111),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3456,Z7205,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4895 u78 78) u115 115),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1506,(R Z5662 u102 102),Z1506,Z1506⟩,⟨(R u117 Z2738 117),Z6784,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,(R (R Z7367 u13 13) u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R Z5056 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z5994,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2914 57),Z6933,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R (R Z3998 u32 32) u78 78) u96 96),Z7510,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4461 u32 32) u96 96) u126 126),(R (R Z7758 u64 64) u104 104),(R u68 Z163 68)⟩,⟨Z1127,(R (R Z5394 u90 90) u109 109),Z1127,Z1127⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨Z3211,Z7098,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4794 u78 78) u90 90) u115 115),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R Z5586 u126 126),Z1305,Z1305⟩,⟨Z2602,(R Z6678 u111 111),Z2602,Z2602⟩,⟨Z3505,Z7243,Z3505,Z3505⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4957 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1566,Z5724,Z1566,Z1566⟩,⟨(R u53 Z2756 53),(R Z6826 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3784,Z7423,Z3784,Z3784⟩⟩,⟨⟨Z938,(R (R Z5136 u102 102) u126 126),Z938,Z938⟩,⟨(R u117 Z1909 117),Z6082,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2935 121),Z6966,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4126 u90 90),Z7579,(R Z4126 u90 90),(R Z4126 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4238,(R Z7649 u111 111),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6174,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7008 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4590 u109 109),(R (R Z7816 u64 64) u111 111),(R u65 Z214 65)⟩,⟨Z1164,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1164,Z1164⟩,⟨(R u106 Z2271 106),Z6494,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7144 u64 64),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z452,(R (R Z4840 u78 78) u102 102),Z452,Z452⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z5620 u32 32) u96 96) u115 115),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2678,Z6738,Z2678,Z2678⟩,⟨Z3586,(R Z7290 u111 111),Z3586,Z3586⟩⟩,⟨⟨(R Z728 u13 13),(R Z4993 u102 102),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R u65 Z1698 65),(R Z5812 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2821 53),(R Z6869 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3859,Z7451,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4336 u91 91),Z7695,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5308 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R Z6254 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3052,Z7051,Z3052,Z3052⟩⟩,⟨⟨Z281,Z4681,Z281,Z281⟩,⟨Z1205,(R Z5495 u91 91),Z1205,Z1205⟩,⟨Z2412,Z6550,Z2412,Z2412⟩,⟨Z3386,(R Z7186 u13 13),Z3386,Z3386⟩⟩,⟨⟨(R Z544 u91 91),(R Z4872 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1479,(R (R (R Z5644 u32 32) u96 96) u115 115),Z1479,Z1479⟩,⟨Z2718,(R Z6767 u13 13),Z2718,Z2718⟩,⟨Z3675,(R Z7343 u13 13),Z3675,Z3675⟩⟩,⟨⟨(R Z757 u111 111),(R Z5027 u126 126),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1802,(R (R Z5866 u115 115) u126 126),Z1802,Z1802⟩,⟨Z2892,Z6907,Z2892,Z2892⟩,⟨Z3883,(R Z7480 u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4434 u32 32) u96 96),(R Z7726 u64 64),(R u4 Z145 4)⟩,⟨Z1114,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨(R u106 Z2186 106),Z6318,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3104,Z7072,Z3104,Z3104⟩⟩,⟨⟨Z334,(R Z4742 u78 78),Z334,Z334⟩,⟨Z1235,(R Z5534 u109 109),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6630 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,Z7220,Z3470,Z3470⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4903 u78 78) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1510,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1510,Z1510⟩,⟨(R u117 Z2742 117),(R Z6792 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3730,(R (R (R Z7387 u13 13) u64 64) u104 104),Z3730,Z3730⟩⟩,⟨⟨Z882,(R (R Z5076 u90 90) u102 102),Z882,Z882⟩,⟨(R u4 Z1838 4),Z6010,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2920 57),Z6939,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4016 u78 78),(R Z7519 u111 111),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4466 u32 32) u96 96),(R (R Z7767 u64 64) u111 111),(R u68 Z167 68)⟩,⟨Z1131,(R Z5405 u90 90),Z1131,Z1131⟩,⟨(R Z2236 u111 111),Z6394,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3234 u64 64),(R Z7115 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4804 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1346,Z1346⟩,⟨Z2609,(R Z6702 u111 111),Z2609,Z2609⟩,⟨Z3538,Z7248,Z3538,Z3538⟩⟩,⟨⟨Z664,(R (R Z4966 u32 32) u96 96),Z664,Z664⟩,⟨Z1571,(R (R Z5730 u109 109) u126 126),Z1571,Z1571⟩,⟨(R u53 Z2761 53),Z6834,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3792,Z7429,Z3792,Z3792⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5163 u126 126),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1928,(R Z6100 u64 64),Z1928,Z1928⟩,⟨(R u121 Z2939 121),(R Z6976 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4143 u102 102),(R Z7591 u104 104),(R Z4143 u102 102),(R Z4143 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7667 u104 104),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6202,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z7026 u64 64) u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z228,Z4610,(R Z7826 u64 64),Z228⟩,⟨Z1174,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨Z2278,Z6506,Z2278,Z2278⟩,⟨Z3341,(R (R Z7162 u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4846 u78 78) u102 102),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5624 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2692,(R Z6745 u111 111),Z2692,Z2692⟩,⟨Z3594,(R Z7295 u13 13),Z3594,Z3594⟩⟩,⟨⟨Z734,(R Z5001 u102 102),Z734,Z734⟩,⟨Z1712,(R Z5816 u126 126),Z1712,Z1712⟩,⟨(R u117 Z2836 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3866,(R Z7458 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4350 u91 91) u115 115),(R Z7704 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5318 u90 90) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6270 u13 13) u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3075 u64 64),(R Z7056 u13 13),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z303,(R Z4694 u115 115),Z303,Z303⟩,⟨Z1211,(R (R Z5508 u91 91) u126 126),Z1211,Z1211⟩,⟨Z2416,(R Z6568 u64 64),Z2416,Z2416⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4878 u78 78) u109 109) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R (R (R Z5648 u32 32) u96 96) u126 126),Z1487,Z1487⟩,⟨(R u53 Z2725 53),(R (R Z6773 u13 13) u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,(R (R Z7350 u13 13) u111 111),Z3690,Z3690⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5033 u109 109),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1816 u115 115),Z5954,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2900,Z6915,Z2900,Z2900⟩,⟨(R Z3943 u109 109),(R Z7488 u64 64),(R Z3943 u109 109),(R Z3943 u109 109)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4446 u32 32) u96 96),Z7739,(R u4 Z153 4)⟩,⟨Z1119,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),Z1119,Z1119⟩,⟨Z2196,(R Z6338 u111 111),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7079 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4750 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5558,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2560,(R Z6650 u64 64),Z2560,Z2560⟩,⟨Z3488,(R Z7226 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z589 68),(R Z4921 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1520,(R Z5695 u102 102),Z1520,Z1520⟩,⟨(R u117 Z2747 117),(R Z6803 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3737,(R (R Z7397 u13 13) u64 64),Z3737,Z3737⟩⟩,⟨⟨Z903,(R (R Z5102 u32 32) u96 96),Z903,Z903⟩,⟨(R u68 Z1859 68),(R Z6028 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2927 57),(R Z6945 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4042 u78 78) u126 126),(R Z7530 u64 64),(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4482 u102 102) u109 109),(R (R Z7784 u104 104) u111 111),(R u68 Z171 68)⟩,⟨Z1136,(R (R Z5413 u90 90) u126 126),Z1136,Z1136⟩,⟨(R Z2240 u111 111),Z6410,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3244,Z7123,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1358,Z1358⟩,⟨Z2634,Z6713,Z2634,Z2634⟩,⟨Z3547,(R Z7256 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4977 u126 126),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1594,(R Z5746 u115 115),Z1594,Z1594⟩,⟨(R u117 Z2783 117),Z6839,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3809,Z7434,Z3809,Z3809⟩⟩,⟨⟨(R u4 Z973 4),(R Z5204 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),Z6126,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4170 u115 115),(R Z7599 u104 104),(R Z4170 u115 115),(R Z4170 u115 115)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26674 ok26674)
