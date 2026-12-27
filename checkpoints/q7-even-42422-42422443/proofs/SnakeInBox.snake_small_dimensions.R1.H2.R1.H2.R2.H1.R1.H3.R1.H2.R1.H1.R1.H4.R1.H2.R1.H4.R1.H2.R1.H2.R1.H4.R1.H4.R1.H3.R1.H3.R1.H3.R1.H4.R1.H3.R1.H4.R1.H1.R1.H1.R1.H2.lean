import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 990879889287249952) (lf 90117)) (node (lf 15637749925) (lf 1135024762163740677) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688581) (lf 8486529194683838267446) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751535) (lf 6936642381429482881036) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646745) (lf 131950455947292) (lf 6936768495413189017636) (lf 1646745)) (node (lf 11215841098488869093392) (lf 95662746484764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787605) (lf 8855419057754612645974) (lf 14832787605) (lf 14832787605)) (node (lf 8523800631) (lf 7674692288364302270476) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1080959577141149742) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 16577388695) (lf 1144039658134208540) (lf 16577388695) (lf 16577388695)) (node (lf 52232909938767) (lf 1022439171136667668) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 8191147080333092323342) (lf 3211535) (lf 3211535))) (node (node (lf 2214780943) (lf 981886982274367546) (lf 2214780943) (lf 2214780943)) (node (lf 1548449) (lf 1035923578652573742) (lf 1548449) (lf 1548449)) (node (lf 132506789404901) (lf 1022438072832983078) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 720660612841209878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3408255) (lf 891816090647707708) (lf 1204363)) (node (lf 12550758539) (lf 1135026961925505114) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 8117243009348296425484) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 918828890909671468) (lf 8560118003799113007142) (lf 24740957921293)) (node (lf 3691421747) (lf 1080962874132037660) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 9298240003512342544486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2015416) (lf 693635716005134350) (lf 2015416) (lf 2015416))) (node (node (lf 5838675991) (lf 963869285229969460) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 7527091331768779194412) (lf 12416622761) (lf 12416622761)) (node (lf 14967087265) (lf 124805308432416) (lf 14967087265) (lf 14967087265)) (node (lf 3277089) (lf 990869989521817614) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 963882476215304197) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 9297978767246163886132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893027) (lf 1022439173552586808) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 6125057705276382412822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122887) (lf 138547525812229) (lf 1044956070164627548) (lf 122887)) (node (lf 97318390243469) (lf 1080990363466727526) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364581849158054887438) (lf 9372026955618059157562) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8892402629997261095088) (lf 7305631306099873546252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5301985295) (lf 1080958477495304236) (lf 891809489148756016) (lf 5301985295)) (node (lf 33538661720085) (lf 1035930175722176540) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 1022424876948422668) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852565098911132447113276) (lf 8191029986742780477454) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972893717) (lf 918834384642424837) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 8043699245025388494892) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 124809469182046) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 999883789604470804) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113556504708) (lf 1135019265344110668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8412679166894570913844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1022431477910601798) (lf 2056431) (lf 2056431)) (node (lf 3195229) (lf 8560081966206000955414) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598041) (lf 112159246352412) (lf 828750298272432160) (lf 598041)) (node (lf 11142328842871013457958) (lf 810742494416699420) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16174948497) (lf 9298239989218691383372) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 6789194529629104635916) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 918829990421299246) (lf 936849883469054008) (lf 5436088337)) (node (lf 31339772698647) (lf 131948912164892) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1022424877082640398) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 6789140487533087719438) (lf 3514795) (lf 3514795))) (node (node (lf 119859250946186) (lf 1080963973643681799) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399665325) (lf 6862999539014284247086) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 747687706351681572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 8191147083631627206676) (lf 3522871) (lf 3522871))) (node (node (lf 2751782949) (lf 131950455947342) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 9297996782744185028662) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 693632417335984140) (lf 7315693613) (lf 7315693613)) (node (lf 3539303) (lf 936831191771381782) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 990882088310505508) (lf 286731)) (node (lf 1400875) (lf 1144031962022789206) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8855473083357955145782) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 8117234002149041668108) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 139646903238684) (lf 7674674287159932289060) (lf 1006739467)) (node (lf 11879702701) (lf 1035923578652311580) (lf 11879702701) (lf 11879702701)) (node (lf 14094467220) (lf 8855473100950141190230) (lf 14094467220) (lf 14094467220)) (node (lf 2089207) (lf 8560136003903971360780) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 1144009971319816197) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1135039055815114780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087631) (lf 1022408384944848918) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 7674674275065304383502) (lf 3162391) (lf 3162391))) (node (node (lf 157236471267350) (lf 1035930177802911802) (lf 157236471267350) (lf 157236471267350)) (node (lf 12685090993) (lf 9298122879135705120814) (lf 12685090993) (lf 12685090993)) (node (lf 132506789404841) (lf 1130506872374657072) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 846761402407813142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3539327) (lf 999902481704796220) (lf 1597587)) (node (lf 33538393350157) (lf 1035953267547095140) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 8486466146488078221370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 828747003227209740) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 963864884028997637) (lf 999890383050309670) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 918834384642424860) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 124807858315334) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 7674512145478718750734) (lf 1040507) (lf 1040507))) (node (node (lf 819738705199775878) (lf 1026919680013271092) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 8412535047308448284716) (lf 1531963) (lf 1531963)) (node (lf 122060556337312) (lf 124806382174256) (lf 122060556337312) (lf 122060556337312)) (node (lf 3211559) (lf 6051207677487115059220) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 981896878013235276) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 8043618184630142189620) (lf 125907840344261) (lf 125907840344261)) (node (lf 909387) (lf 1130517868296405052) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 8191093041535610290198) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 6936714450018637217824) (lf 1171591)) (node (lf 130304812884133) (lf 1144040757645852677) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1080976068271784012) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8191075021639542636556) (lf 974965) (lf 974965))) (node (node (lf 783705509597364358) (lf 1135001673158066220) (lf 8117504237917893689392) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 112155421147164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844770185298) (lf 1022438071088152588) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1139548160517701820) (lf 792718206342397966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893333) (lf 100064618463286) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 8412679162496524402732) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678058756990325784612) (lf 1022408385615937568) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260721) (lf 6936696429023057936404) (lf 3260721) (lf 3260721))) (node (node (lf 56628540153895) (lf 117653516173317) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 9298140896832749518900) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 1044959921408114758) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 8191183113528157863958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 117656670355484) (lf 8117414157129253093408) (lf 1187975)) (node (lf 97318524510375) (lf 94563234840604) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151171) (lf 1035945568885194830) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 963865986695086126) (lf 7674737350748855124028) (lf 11879456911)) (node (lf 11437512781245968597014) (lf 1026938369496236060) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718491165) (lf 1022438071222370318) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 7674584203072756809742) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 1135007170716205110) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091061) (lf 9371756733043346669614) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 1022424878559035428) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 8117396136133673811988) (lf 3309881) (lf 3309881))) (node (node (lf 3288670245) (lf 139646433083397) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 6493893502061884063756) (lf 16175177957) (lf 16175177957)) (node (lf 3342697) (lf 999881586957287446) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 846773497304154160) (lf 1138821)) (node (lf 3959775267) (lf 1026940570868416602) (lf 3959775267) (lf 3959775267)) (node (lf 100344827885064449117683724) (lf 9372080996614564446262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 6051207673089068548108) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 810742499852582956) (lf 7674737337554715590692) (lf 13624254603)) (node (lf 132503030833321) (lf 819754091852234780) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587159) (lf 9372081014206750490710) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 891789697939456012) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 837768490630152197) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 1022425977131155478) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 8560117990604973473806) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 1135009369000722437) (lf 2214830105) (lf 2214830105)) (node (lf 103366442483872) (lf 9298194936729743179822) (lf 103366442483872) (lf 103366442483872)) (node (lf 132506789388489) (lf 124806381633584) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 990876590483931158) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106501) (lf 95666571689989) (lf 990900780008177734) (lf 106501)) (node (lf 90673421184014633310388236) (lf 1080989262411497479) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 8855419042361449857082) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 990876589812842508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112711552868493) (lf 981879285827190828) (lf 8117396151526836600880) (lf 112711552868493)) (node (lf 12282388627) (lf 1026920777309929500) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 124804905664524) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211))) (node (node (lf 963870385950048390) (lf 1080962874132037637) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281258) (lf 9371765739143089799212) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 138001327013948) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 8117243013746342936596) (lf 3375405) (lf 3375405))) (node (node (lf 125906229436579) (lf 1035940071326973957) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9297996781644673400884) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 1022439173821022268) (lf 614443) (lf 614443)) (node (lf 3293529) (lf 7674593214670058078230) (lf 3293529) (lf 3293529)))) (node (node (node (lf 139269) (lf 98965106622492) (lf 6789149504627947126816) (lf 139269)) (node (lf 8707709976289488486564) (lf 1135039056419192944) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 8412679180088710447180) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 6936714439023520940044) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 810743593928343557) (lf 7305757431078695960632) (lf 1140973581)) (node (lf 101716973625493) (lf 1035940071326973980) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 1022399588314824718) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114718431) (lf 891797398144729102) (lf 17114718431) (lf 17114718431))) (node (node (lf 12416393365) (lf 981884783385329718) (lf 12416393365) (lf 12416393365)) (node (lf 33538661785629) (lf 9371927868729675431980) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474179749) (lf 1022424878290599968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 8191075026037589147668) (lf 3391797) (lf 3391797))) (node (node (lf 127005875314855) (lf 119855693643854) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 9298239976024551850036) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 846759199223808022) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187973) (lf 125351036682245) (lf 8191246169420499304480) (lf 1187973)) (node (lf 11745452199) (lf 1035922479140667420) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 1080983764853276750) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 8560081960708442816524) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 981880385338818606) (lf 8117504244514963456060) (lf 14026940557)) (node (lf 12416639143) (lf 1144031961552699420) (lf 12416639143) (lf 12416639143)) (node (lf 16980353243) (lf 1022405086275698708) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 6936723447322287325198) (lf 3326217) (lf 3326217))) (node (node (lf 51131384602653) (lf 918836583665713157) (lf 51131384602653) (lf 51131384602653)) (node (lf 1532079) (lf 7527109347266800336942) (lf 1532079) (lf 1532079)) (node (lf 8781695141208057757862) (lf 1022439172210409508) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 8191201126827155750932) (lf 3473723) (lf 3473723))) (node (node (lf 7046832169) (lf 981902375571374166) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 8412679167994082541622) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 7674485122781442850828) (lf 16980484325) (lf 16980484325)) (node (lf 3457387) (lf 747685509408800800) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1044931880908816432) (lf 1138823)) (node (lf 12550774955) (lf 1080983766262743130) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 8412634134196832010298) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 6936651388628737638412) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 837764092583575557) (lf 8191147093527231856678) (lf 11476885643)) (node (lf 16174686377) (lf 963869282075574300) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470535) (lf 9372026973210245202010) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 8560226075896518934540) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 918833288956182580) (lf 12147925139) (lf 12147925139)) (node (lf 12416639129) (lf 8412526040109193527340) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 1130524462816133142) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8117459183229922230286) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 6863008549512073887796) (lf 13624713411) (lf 13624713411)) (node (lf 16175145161) (lf 1130506872911527992) (lf 16175145161) (lf 16175145161)) (node (lf 3440975) (lf 6789122477532624715798) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1155205) (lf 9060335621) (lf 1044949473094860880) (lf 1155205)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534087) (lf 8855473085556978401338) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057660081) (lf 6125039685380314759180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891447050372) (lf 1026915282100977708) (lf 846773492874969136) (lf 918828891447050372)) (node (lf 1482805) (lf 918836583665713180) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 792710506875322380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566557) (lf 6936651389728249266190) (lf 8389566557) (lf 8389566557))) (node (node (lf 3825410071) (lf 1135006071204577332) (lf 3825410071) (lf 3825410071)) (node (lf 103916399583387) (lf 8855274919476792344620) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 138002669191248) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 828747003764080660) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 1080976069681348684) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 9371864822732938641460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 124807723810884) (lf 2056429) (lf 2056429)) (node (lf 3440987) (lf 7305703369191469744150) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204817) (lf 102263507337244) (lf 8117360113933724549152) (lf 204817)) (node (lf 8707709976289488437388) (lf 1144052852273938437) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948557) (lf 9371909871923351961676) (lf 16174948557) (lf 16174948557)) (node (lf 811059) (lf 6936723446222775697420) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 819750798753185838) (lf 7674737348549831868472) (lf 2214731789)) (node (lf 828761849185206420) (lf 117653516173340) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 1022413881966198798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 25770836080) (lf 6051252710184853962766) (lf 25770836080) (lf 25770836080))) (node (node (lf 120409073868939) (lf 1035927976698888197) (lf 120409073868939) (lf 120409073868939)) (node (lf 11658617006051033448476) (lf 9371972904725949218860) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1044961022799544484) (lf 1022438072430329888) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031))) (node (node (lf 8486322021408760414342) (lf 126450682937349) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 8043618185729653817398) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1022439175968505948) (lf 7584194637) (lf 7584194637)) (node (lf 3408231) (lf 8191237156723686408214) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253521) (lf 126452897726492) (lf 8560280130087163756576) (lf 1253521)) (node (lf 8781442908838841073806) (lf 810743593928343580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1135033558256894030) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 828739303156154380) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 1035923578652311557) (lf 8560280145480326545468) (lf 1204243)) (node (lf 135802102669463) (lf 1135026961187029020) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072797) (lf 1022424877485293588) (lf 2072797) (lf 2072797)) (node (lf 3260685) (lf 6936768483318561112078) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569869) (lf 963872580610506757) (lf 51131384569869) (lf 51131384569869)) (node (lf 2089135) (lf 8855274920576303972398) (lf 2089135) (lf 2089135)) (node (lf 62129454243941) (lf 1022424878693253158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 8117459186528457113620) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 8412697182392592056374) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 5903624713299868942348) (lf 16980484269) (lf 16980484269)) (node (lf 3539313) (lf 882793498230161440) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 999887088542007328) (lf 155653)) (node (lf 12416589993) (lf 1135024762768031830) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 8855464076158700388406) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646761) (lf 138547391594524) (lf 792723700276658212) (lf 1646761)) (node (lf 11216124826914795126824) (lf 963865983540641820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832672917) (lf 9298140915524447191126) (lf 14832672917) (lf 14832672917)) (node (lf 7986798679) (lf 846753701665669132) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1135002771930857477) (lf 999907975236354118) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1080990361923141660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1044959918052671508) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 8560081961807954444302) (lf 3293455) (lf 3293455))) (node (node (lf 6375612439) (lf 1026922976333217797) (lf 6375612439) (lf 6375612439)) (node (lf 1515697) (lf 1135002771931119662) (lf 1515697) (lf 1515697)) (node (lf 15638257893) (lf 1044959919260631078) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 747682210605482006) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3441023) (lf 936852086921494588) (lf 1335435)) (node (lf 1417261) (lf 1144034160575987717) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1035930175722340410) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211025) (lf 8191029985643268849676) (lf 7584211025) (lf 7584211025))) (node (node (lf 42334217805837) (lf 918828887084204039) (lf 7231970444888118886438) (lf 42334217805837)) (node (lf 3959857203) (lf 1135006070465789980) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 9372026979807314968678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510681272) (lf 5903624714399380570126) (lf 16510681272) (lf 16510681272))) (node (node (lf 5838921751) (lf 981883680853491717) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 819749695416352812) (lf 12416622745) (lf 12416622745)) (node (lf 14966988961) (lf 137999447965728) (lf 14966988961) (lf 14966988961)) (node (lf 3195173) (lf 999877188910776334) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 963882479369502796) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9371765743541136310324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 1022424880169648188) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 6493992586751244533782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 139647037456389) (lf 6125057710773940551712) (lf 188423)) (node (lf 103915728511117) (lf 1135033558256893957) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919390896) (lf 7674566187574735667212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723237347941498886) (lf 1080958476085460999) (lf 8117459201921619902512) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 1080966172666970140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 189121973256216) (lf 1022425976460066828) (lf 189121973256216) (lf 189121973256216)) (node (lf 139105000063196) (lf 720660612304338958) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 3825475609) (lf 918834388467810358) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 8412634126500250615852) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 138003608715358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 1044919785878257684) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113757855876) (lf 1144026463994478597) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789254) (lf 8855401024664405458996) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 124807858028614) (lf 1958091) (lf 1958091)) (node (lf 3244381) (lf 7674674279463350894614) (lf 3244381) (lf 3244381)))) (node (node (node (lf 598057) (lf 5234720773) (lf 8117396142730743578656) (lf 598057)) (node (lf 11142328842871013457934) (lf 819749693805658140) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1080978823225868432) (lf 9372026965513663807564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023635) (lf 6936768482219049484300) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 95662746484741) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 30239992635415) (lf 138546787237916) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605901) (lf 1022425976594284558) (lf 68725718605901) (lf 68725718605901)) (node (lf 3547567) (lf 6936714440123032567822) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 1080963975187660854) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 8412526041208705155118) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 1022413883442593828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178809) (lf 8560081965106489327636) (lf 3178809) (lf 3178809))) (node (node (lf 3288670247) (lf 138546787237893) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 9371783759039157452854) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 5903597691702104670220) (lf 8389501005) (lf 8389501005)) (node (lf 3228009) (lf 8117504223624242528278) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 999889287565262884) (lf 286739)) (node (lf 3154485291) (lf 1144031962157006934) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 9371981917422762115126) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 8191020978444014092300) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 139647037456412) (lf 7231970443788607258660) (lf 9597722763)) (node (lf 132503030849709) (lf 1080959575597105180) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960373522580) (lf 9298194958719975735382) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445291048) (lf 1144046255204073500) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8523604059) (lf 1022418280549646358) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 828740402667782158) (lf 3211543) (lf 3211543))) (node (node (lf 157236471267342) (lf 1035930177937129530) (lf 157236471267342) (lf 157236471267342)) (node (lf 12685090977) (lf 8855419035764380090414) (lf 12685090977) (lf 12685090977)) (node (lf 15638257865) (lf 1022424879364341808) (lf 15638257865) (lf 15638257865)) (node (lf 3375437) (lf 882790199426842646) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 3211649) (lf 1044938477978583100) (lf 1597603)) (node (lf 33538124849165) (lf 1035953267681312868) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 8855401027962940342330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583965233) (lf 846761401736724492) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000834017453136398098436) (lf 963864887183458348) (lf 6936804530807277813808) (lf 81000834017453136398098436)) (node (lf 12148170915) (lf 100060793061404) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 8117234003248553295886) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 1026919680147488820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281258) (lf 8486322023603420708908) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14899970208) (lf 138000521707568) (lf 14899970208) (lf 14899970208)) (node (lf 3227943) (lf 6789077440436839301140) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015237) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 8412553066105004310580) (lf 15369609413) (lf 15369609413)) (node (lf 909355) (lf 124807186939964) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 6789149499130388987926) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1237127) (lf 95666571690012) (lf 7305649331493499338784) (lf 1237127)) (node (lf 130303739076749) (lf 1144040758115811430) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 1135019264605536332) (lf 44535523156041) (lf 44535523156041)) (node (lf 958563) (lf 8560009903114404757516) (lf 958563) (lf 958563))) (node (node (lf 95667176464518) (lf 1144008871808172037) (lf 8191291214212866113584) (lf 95667176464518)) (node (lf 101716973740181) (lf 963882476215304220) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844770185290) (lf 1022439170599796748) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2089087) (lf 828747003361427470) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 963870381587218437) (lf 10805780631) (lf 10805780631)) (node (lf 33539064438813) (lf 9298122878036193493036) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 1022413883174158368) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 117656670355534) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 9371927873127721943092) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 124808529117264) (lf 2056395) (lf 2056395)) (node (lf 3375461) (lf 8560117995003019984918) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 8191201133424225517600) (lf 1253511)) (node (lf 11879702695) (lf 963864884028997660) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1080981565829988430) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 792710506137124876) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 963865986829303854) (lf 891816086218522684) (lf 14026940559)) (node (lf 11437512780695877238806) (lf 1035945568885194780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1567303803656044572) (lf 1044959917650018318) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3227913) (lf 8117306060842591354894) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521685) (lf 1144014369366392837) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091053) (lf 8412535048407959912494) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 1022431475628900388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 7674692292762348781588) (lf 3359035) (lf 3359035))) (node (node (lf 3825541157) (lf 139646903238734) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 9371864823832450269238) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 6789041407241773760524) (lf 16980517101) (lf 16980517101)) (node (lf 3359083) (lf 8191345243114743496726) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 936845489851727920) (lf 1204357)) (node (lf 3959775243) (lf 1035947767908483077) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 918836583800078394) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 6124994649384040972300) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 810742499986800684) (lf 6789194543922755797030) (lf 10403045515)) (node (lf 11879686289) (lf 837768490630152220) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 8855473103149164445786) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 8117459182130410602508) (lf 17114783959) (lf 17114783959))) (node (node (lf 83417800140907063963435012) (lf 837768495663366196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639157) (lf 8412499018511429255212) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 1022431474689376278) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 7674692289463813898254) (lf 3490077) (lf 3490077))) (node (node (lf 1297054836503805968) (lf 1135009369605242938) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1597507) (lf 9298239972726016966702) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1022438073504071728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 999883789738688534) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 98965106622469) (lf 999907979262935110) (lf 172037)) (node (lf 90673421238059478307651596) (lf 1135032459349426276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784583) (lf 9298140900131284402234) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 999883789067599884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 1026915279751708677) (lf 8191183127821809025072) (lf 774698310208405636)) (node (lf 12550824099) (lf 1080963973643681820) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 1022405085738827788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056411) (lf 6124994650483552600078) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 1080962875541815348) (lf 1253401) (lf 1253401)) (node (lf 1414197357163462698) (lf 7527109346167288709164) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 843875) (lf 124807724351556) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 720660612706992148) (lf 3391789) (lf 3391789))) (node (node (lf 99517413531813) (lf 1035940073407561804) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 8117315072439892623382) (lf 3342681) (lf 3342681)))) (node (node (node (lf 204805) (lf 100064484048924) (lf 6789194540624220913696) (lf 204805)) (node (lf 8707655931444491223180) (lf 1144046255204073477) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 8486466156383682871372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 7674584201973245181964) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 810743599364210734) (lf 7674692312553558081592) (lf 2214731791)) (node (lf 103915996881045) (lf 1080976068271767580) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 1022405085873045518) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678942) (lf 936833394418515982) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416458905) (lf 1026920777309929477) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 8486529189186280128556) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062977070778040516) (lf 1022425977802244128) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298467) (lf 119855827861582) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 9372026952319524274228) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 124809334456408) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 8117414151631694954518) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253509) (lf 125353386082332) (lf 8117504229121800667168) (lf 1253509)) (node (lf 11745452175) (lf 1080958476085461020) (lf 11745452175) (lf 11745452175)) (node (lf 1728659) (lf 1135026961187029070) (lf 1728659) (lf 1728659)) (node (lf 1126035161941164210) (lf 6936804511016068513804) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879587985) (lf 1026916379263352837) (lf 8560226102284798001212) (lf 11879587985)) (node (lf 12416639127) (lf 1026940568519524380) (lf 12416639127) (lf 12416639127)) (node (lf 14832853197) (lf 1130493676355878932) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 7231871352502177021966) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 918836587491065914) (lf 33537050976269) (lf 33537050976269)) (node (lf 2089147) (lf 837765193437495342) (lf 2089147) (lf 2089147)) (node (lf 9076843046387410583718) (lf 1044959919126413348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 7305793440084505690132) (lf 3506491) (lf 3506491))) (node (node (lf 7046897705) (lf 1026938369496236037) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 8486466144289054965814) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 639588118806249484) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 792721505682587680) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 846777895350665272) (lf 1204359)) (node (lf 11611234443) (lf 1080983766396960858) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7305586270103599759372) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 837764097616855084) (lf 8560081975002093977638) (lf 13624369291)) (node (lf 16174686353) (lf 981883680853491740) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 9372081016405773746266) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577798329) (lf 990868890010189836) (lf 16577798329) (lf 16577798329))) (node (node (lf 12147957909) (lf 98961281417221) (lf 12147957909) (lf 12147957909)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 1022439171270885398) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522847) (lf 8191246159524894654478) (lf 3522847) (lf 3522847))) (node (node (lf 2886000675) (lf 112155421147141) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8043600170231632674868) (lf 13624729795) (lf 13624729795)) (node (lf 16175145129) (lf 1022424879901212728) (lf 16175145129) (lf 16175145129)) (node (lf 3457359) (lf 720658409657204758) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1220741) (lf 117656804573189) (lf 120956614574168) (lf 1220741)) (node (lf 103915460059301) (lf 1144039658738401380) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 9298194943326812946490) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789224625) (lf 6493974566855176880140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 918828891648401540) (lf 1035922479140667397) (lf 8117414165925346115632) (lf 918828891648401540)) (node (lf 33538930286629) (lf 102259816349724) (lf 33538930286629) (lf 33538930286629)) (node (lf 189121973370952) (lf 1022413881831981068) (lf 189121973370952) (lf 189121973370952)) (node (lf 8389566525) (lf 7305586271203111387150) (lf 8389566525) (lf 8389566525))) (node (node (lf 5972893719) (lf 1144013269854748677) (lf 5972893719) (lf 5972893719)) (node (lf 12550824107) (lf 9297996777246626889772) (lf 12550824107) (lf 12550824107)) (node (lf 1859779) (lf 15234973784) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 846761402273595412) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 1080976068271767559) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1080962874132250676) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 1022438074846249028) (lf 1941707) (lf 1941707)) (node (lf 3473755) (lf 7674638250666331865110) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335889) (lf 102263641554972) (lf 8191147090228696973344) (lf 335889)) (node (lf 1433647) (lf 1144052852743716988) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 8855419052257054507084) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 7231871351402665394188) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 837765192095219717) (lf 891813887195267128) (lf 3288473613)) (node (lf 846776247694688404) (lf 119852807864348) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029609626) (lf 1022418280012775438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 6493974567954688507918) (lf 3326211) (lf 3326211))) (node (node (lf 102264984453258) (lf 1035927978779656246) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107381) (lf 9298239971626505338924) (lf 12685107381) (lf 12685107381)) (node (lf 1062975421309026468) (lf 1022439171941974048) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408183) (lf 6936768486617095995412) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707362447494) (lf 126452763508814) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047159881) (lf 8412553067204515938358) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 1044959922884509788) (lf 7584194605) (lf 7584194605)) (node (lf 3424615) (lf 7674737329858134196246) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384593) (lf 131948911755269) (lf 6789149506826970382372) (lf 1384593)) (node (lf 1450033) (lf 819750793317302300) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1135039055815114830) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 8117396131735627300876) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1035923580733145134) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 12282388631) (lf 1144034160575987740) (lf 12282388631) (lf 12282388631)) (node (lf 16980353229) (lf 1022425976996937748) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 7305703364793423233038) (lf 3293453) (lf 3293453))) (node (node (lf 10478164998020239958036) (lf 963872583764852794) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139650460467374) (lf 9297996778346138517550) (lf 139650460467374) (lf 139650460467374)) (node (lf 57731273498697) (lf 1022425978204897318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3547567) (lf 8560226080294565445652) (lf 3547567) (lf 3547567))) (node (node (lf 15637749927) (lf 1080981565829988357) (lf 15637749927) (lf 15637749927)) (node (lf 981896882577490058) (lf 8855419040162426601526) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 891800697484918816) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 1044923084815794208) (lf 548869)) (node (lf 15637815465) (lf 1135024762902249558) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688525) (lf 9298185933928534933558) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 7305577262904345001996) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454317793767374980) (lf 138547525812252) (lf 8191147092427720228900) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 981880382318559260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14765670596) (lf 9371927891819419615318) (lf 14765670596) (lf 14765670596)) (node (lf 7986798647) (lf 8117414146134136815628) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1135002772535476270) (lf 999913472794493008) (lf 10403111059)) (node (lf 1515577) (lf 1135033558256893980) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 124804905746454) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 6936804512115580141582) (lf 3195157) (lf 3195157))) (node (node (lf 6375612431) (lf 1026922978548154426) (lf 6375612431) (lf 6375612431)) (node (lf 1515681) (lf 1144009971320078382) (lf 1515681) (lf 1515681)) (node (lf 16175145191) (lf 1022418282294476848) (lf 16175145191) (lf 16175145191)) (node (lf 3227975) (lf 792718206879268886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3473791) (lf 103364428496956) (lf 1597579)) (node (lf 33538393350181) (lf 1144034161046044762) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1080966172667134010) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161873) (lf 720660612170121228) (lf 7584161873) (lf 7584161873))) (node (node (lf 80999653353768227677749252) (lf 94563234840581) (lf 7305757421183091310630) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1144013269854748700) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 9372081023002843512934) (lf 122609976631495) (lf 122609976631495)) (node (lf 1900728) (lf 6051198666989325418510) (lf 1900728) (lf 1900728))) (node (node (lf 84023517546404981246148614) (lf 981883683739484212) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515689) (lf 7896026213243641315372) (lf 1515689) (lf 1515689)) (node (lf 14832771233) (lf 124805576867876) (lf 14832771233) (lf 14832771233)) (node (lf 3227941) (lf 8191345238716696985614) (lf 3227941) (lf 3227941))) (node (node (lf 29140078370853) (lf 963882479503720524) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931139) (lf 7527109350565335220276) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 1130512370738184252) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 6936714444521079078934) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 94560953008133) (lf 6493992592248802672672) (lf 319495)) (node (lf 130304007577741) (lf 1135033558861054054) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 963882476215320652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367650955440) (lf 720652912099065868) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 783705509597364358) (lf 1135001672419213317) (lf 8191246178216592326704) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1135009369000722460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 1022431474018287628) (lf 1794139) (lf 1794139)) (node (lf 139105000063164) (lf 738675010813853710) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 5972959257) (lf 100060793061381) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 963864884029276204) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 127558583795816) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 6493974571253223391252) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 1022438074980466758) (lf 1958059) (lf 1958059)) (node (lf 3277149) (lf 828744800714293270) (lf 3277149) (lf 3277149)))) (node (node (node (lf 79791760605869320014184452) (lf 9060335644) (lf 8560118000500578123808) (lf 79791760605869320014184452)) (node (lf 11142328842871013425166) (lf 837764092583575580) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 981902372551442510) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 95666571952174) (lf 990893079266000952) (lf 9731956877)) (node (lf 11437512781245968695334) (lf 139646433083420) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133398229021) (lf 1022431474152505358) (lf 51133398229021) (lf 51133398229021)) (node (lf 3383707) (lf 7231862345302922264590) (lf 3383707) (lf 3383707))) (node (node (lf 981886983751221386) (lf 1135007169977434117) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 8855247898978539700270) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 1022420480512458788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227961) (lf 6936804515414115024916) (lf 3227961) (lf 3227961))) (node (node (lf 3825541159) (lf 138547391594574) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 7896125297933001785398) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 6051171644292049518604) (lf 8389500973) (lf 8389500973)) (node (lf 3260777) (lf 8191291199919214952470) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 990883187822133286) (lf 548883)) (node (lf 3959791659) (lf 1026940568519524357) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 9298239977124063477814) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 693636815382560780) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 7674692301558441803812) (lf 10403029131)) (node (lf 16174686383) (lf 1135002771930857500) (lf 16174686383) (lf 16174686383)) (node (lf 14765555860) (lf 9298239994716249522262) (lf 14765555860) (lf 14765555860)) (node (lf 2023639) (lf 8117450174931155845132) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 1144009971924451374) (lf 14161240211) (lf 14161240211)) (node (lf 1405154423445192728) (lf 1144052852273938460) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 69825364418639) (lf 1130506870629826582) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 8117396132835138928654) (lf 3277079) (lf 3277079))) (node (node (lf 157236471185422) (lf 1080966172666970117) (lf 157236471185422) (lf 157236471185422)) (node (lf 12685025441) (lf 9298140893534214635566) (lf 12685025441) (lf 12685025441)) (node (lf 15638257833) (lf 1022425978875985968) (lf 15638257833) (lf 15638257833)) (node (lf 3391821) (lf 891797398681600022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 3244417) (lf 990899680496549956) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1080989262411497477) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225344864161882050265136) (lf 936833394284298252) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 95117487743115) (lf 963864887317676076) (lf 7305739412282139934768) (lf 95117487743115)) (node (lf 12148170899) (lf 963870381587218460) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 1022398488668962828) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 693636815516778510) (lf 1007675) (lf 1007675))) (node (node (lf 7896026202252887867526) (lf 1035926877187244037) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414197357230645298) (lf 8855256905078282829868) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 14899871904) (lf 124806919045176) (lf 14899871904) (lf 14899871904)) (node (lf 3260711) (lf 6936651393026784149524) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499043) (lf 1026932874152804428) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 8486340042399976734772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 138001326473276) (lf 811083) (lf 811083)) (node (lf 3227993) (lf 6936723451720333836310) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 98959536390149) (lf 738678305724858400) (lf 1368199)) (node (lf 130304812884109) (lf 1144040758250029158) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 1144026463994495052) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 6125057699778824273932) (lf 958547) (lf 958547))) (node (node (lf 95667109314694) (lf 1144008872278605868) (lf 999895880608448560) (lf 95667109314694)) (node (lf 103916265447589) (lf 981896874993221660) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191374922) (lf 1044959917515800588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093884496544902529118) (lf 846761401870942222) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393367) (lf 963870384875814966) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 8412697176895033917484) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 1022418281220735008) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326257) (lf 720657310145576980) (lf 3326257) (lf 3326257))) (node (node (lf 88858040197222780681601030) (lf 117656804573262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 9298185932829023305780) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 1022439175163199568) (lf 2056363) (lf 2056363)) (node (lf 3391845) (lf 7305757412386998288406) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384583) (lf 119855693643804) (lf 8560136014899087638560) (lf 1384583)) (node (lf 97318524477583) (lf 981879282806915100) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1135024762163740750) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 8117360102938608271372) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 981880382318559237) (lf 8117459208518689669180) (lf 10805715085)) (node (lf 12416639155) (lf 1080981565829988380) (lf 12416639155) (lf 12416639155)) (node (lf 1810651) (lf 124804905730068) (lf 1810651) (lf 1810651)) (node (lf 3260681) (lf 6494001589552452780046) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477261) (lf 1144014369836744758) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429913260) (lf 8855256906177794457646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 124805576327204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 846758099712180244) (lf 3391803) (lf 3391803))) (node (node (lf 7046766629) (lf 139647037456462) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1026920777310126134) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 6936615359831718608908) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 8560280124589605617686) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 990888685380272176) (lf 1335429)) (node (lf 11745468587) (lf 1035947770123173978) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 7896125300132025040954) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 6493929530858903093260) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 819749693805658117) (lf 7305703377987562766374) (lf 11476787339)) (node (lf 16174686381) (lf 918833285130780700) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 9298194960918998990938) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 8191246158425383026700) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 837768495797583924) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515703) (lf 6862999537914772619308) (lf 1515703) (lf 1515703)) (node (lf 14967070935) (lf 124804636803094) (lf 14967070935) (lf 14967070935)) (node (lf 3522845) (lf 8117414147233648443406) (lf 3522845) (lf 3522845))) (node (node (lf 1319065) (lf 1135009369739460666) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 9372026949020989390894) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1022439173015715888) (lf 15638241481) (lf 15638241481)) (node (lf 3359055) (lf 6051252714582900473878) (lf 3359055) (lf 3359055)))) (node (node (node (lf 303109) (lf 100064618266629) (lf 990906277566316624) (lf 303109)) (node (lf 90673421238057828838834188) (lf 1135032459483644004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9371927876426256826426) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 1044919785341386764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 918813498284261508) (lf 1026915281966759980) (lf 8560118009296671146032) (lf 918813498284261508)) (node (lf 12550824083) (lf 1135007169977434140) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 1022407284762116108) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056379) (lf 6493929531958414721038) (lf 2056379) (lf 2056379))) (node (node (lf 1677910037) (lf 1135006070465789957) (lf 1677910037) (lf 1677910037)) (node (lf 12685107371) (lf 8412553061706957799468) (lf 12685107371) (lf 12685107371)) (node (lf 811075) (lf 124807858569286) (lf 811075) (lf 811075)) (node (lf 3440941) (lf 747682210471264276) (lf 3440941) (lf 3440941))) (node (node (lf 125905692598437) (lf 1035940073541779532) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 8191102048734865047574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335877) (lf 100064618266652) (lf 6936768493214165762080) (lf 335877)) (node (lf 8707709976289488486540) (lf 1144046255673950320) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 8855401037858544992332) (lf 14027432137) (lf 14027432137)) (node (lf 974899) (lf 738667310608580620) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 819750793317302277) (lf 8117414170323392626744) (lf 3288473615)) (node (lf 846777897163571364) (lf 1135019264605519900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 1022407284896333838) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523849841) (lf 990876589947060238) (lf 8523849841) (lf 8523849841))) (node (node (lf 828750302635278484) (lf 1026920779524898870) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570810909) (lf 8855464070661142249516) (lf 68723570810909) (lf 68723570810909)) (node (lf 1062977070778040484) (lf 1022431475360464928) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473717) (lf 6936714443421567451156) (lf 3473717) (lf 3473717))) (node (node (lf 6715398561535624495238) (lf 125351037091845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 124809468690520) (lf 7584194661) (lf 7584194661)) (node (lf 3539301) (lf 8191201127926667378710) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384581) (lf 126450682527749) (lf 990879885126467616) (lf 1384581)) (node (lf 11745419407) (lf 1135001672419213340) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 1144034160575987790) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 7305739392490930634764) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1026916381478387758) (lf 999902477678215228) (lf 14027071633)) (node (lf 16577405111) (lf 1035947767908483100) (lf 16577405111) (lf 16577405111)) (node (lf 16980353243) (lf 1022408384810631188) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 7305658328797149446158) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 102259816349701) (lf 51129237020685) (lf 51129237020685)) (node (lf 1499311) (lf 7896044228741662457902) (lf 1499311) (lf 1499311)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8117450179329202356244) (lf 3522875) (lf 3522875))) (node (node (lf 11342766245) (lf 1026938371710943318) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 8117206980551277395980) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 828750302701617184) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 990893083426783288) (lf 1335431)) (node (lf 12550791339) (lf 1135026961187028997) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 8855355991966666555450) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 7674521151578461880332) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 837764097751072812) (lf 7305739406784581795878) (lf 7453250302387237781643)) (node (lf 8855234388183685070992) (lf 1026919677798285340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 2015464) (lf 8191345237617185357836) (lf 2015464) (lf 2015464))) (node (node (lf 810731505810817156) (lf 98964972617780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 139652943790294) (lf 1130525562327777302) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211553) (lf 8560181040999756775438) (lf 3211553) (lf 3211553))) (node (node (lf 3422871587) (lf 112159112151116) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 8412535051706494795828) (lf 14161600707) (lf 14161600707)) (node (lf 8855486620552901755048) (lf 124806918504504) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490127) (lf 8117288050842128351254) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1351813) (lf 126452897726469) (lf 122056126218328) (lf 1351813)) (node (lf 103915460059277) (lf 1080990361923141637) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 9371981919621785370682) (lf 52232104501263) (lf 52232104501263)) (node (lf 1085498367919587536) (lf 6789122472035066576908) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 1035922481221517356) (lf 8560136023695180660784) (lf 1171471)) (node (lf 33538930286613) (lf 963872580610506780) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549287205854838808) (lf 1022418279878557708) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389501021) (lf 675618015336906766) (lf 8389501021) (lf 8389501021))) (node (node (lf 2214797333) (lf 1144013270325116980) (lf 2214797333) (lf 2214797333)) (node (lf 12550824091) (lf 9371783753541599313964) (lf 12550824091) (lf 12550824091)) (node (lf 1859747) (lf 124809334964316) (lf 1859747) (lf 1859747)) (node (lf 3440943) (lf 936833394821169172) (lf 3440943) (lf 3440943))) (node (node (lf 8412490009117514285188) (lf 1135019264605519877) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 1135006070466002996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675)) (node (lf 3490139) (lf 8117360108436166410262) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598033) (lf 112155286536197) (lf 8560081971703559094304) (lf 598033)) (node (lf 26941189316623) (lf 1144052852877934716) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 9371927886321861476428) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 7305658327697637818380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 8117459206319666413624) (lf 5435957261)) (node (lf 846777897163456660) (lf 125351037091868) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224362949183415074970) (lf 1130506870092955662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 8117288046444081840142) (lf 3416479) (lf 3416479))) (node (node (lf 119857170497674) (lf 1080963973643681797) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 1044959918857977888) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7674638249566820237332) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 131948912164869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 8486340043499488362550) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 5460875833932270125068) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 8117459187627968741398) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646737) (lf 131950321729564) (lf 6936723459416915230756) (lf 1646737)) (node (lf 26941189365777) (lf 837765192095219740) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698569875) (lf 1144046255204073550) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8191183108030599725068) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1080959575597105157) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 12282290327) (lf 1080989262411497500) (lf 12282290327) (lf 12282290327)) (node (lf 16980353229) (lf 1022431474555158548) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 7674638246268285353998) (lf 3326221) (lf 3326221))) (node (node (lf 10478164998020239958028) (lf 963872583899070522) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 7896125293534955274286) (lf 1548473) (lf 1548473)) (node (lf 57731273498665) (lf 1022431475763118118) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 990873288056700948) (lf 3195205) (lf 3195205))) (node (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 9298140897932261146678) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 936836693758705696) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 846766900234387492) (lf 155659)) (node (lf 15637881001) (lf 1144031961552699397) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 9371972910223507357750) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 666609716570521612) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 139646432673797) (lf 6936804524210208047140) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1026916379263352860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14765670548) (lf 8855464093750886432854) (lf 14765670548) (lf 14765670548)) (node (lf 7986667575) (lf 8191201122429109239820) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 8560280156475442823248) (lf 12013723795)) (node (lf 31339772813353) (lf 1144040757645852700) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451407) (lf 1022405086409916438) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 7305739393590442262542) (lf 3277077) (lf 3277077))) (node (node (lf 6375530511) (lf 1026922978682372154) (lf 6375530511) (lf 6375530511)) (node (lf 1450145) (lf 8855401021365870575662) (lf 1450145) (lf 1450145)) (node (lf 132506789404873) (lf 1022420481317765168) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260743) (lf 828747003898298390) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 3506559) (lf 990895282450038844) (lf 1335443)) (node (lf 26941055082509) (lf 1035953265466703877) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1135009369000886330) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161841) (lf 792718206208180236) (lf 7584161841) (lf 7584161841))) (node (node (lf 81000833945388945089052676) (lf 94566926106668) (lf 7674692302657953431590) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 837769590141796380) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 6936642382528994508814) (lf 1024123) (lf 1024123))) (node (node (lf 118209782161559) (lf 1026919677798285317) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515673) (lf 8043600165833586163756) (lf 1515673) (lf 1515673)) (node (lf 14899970256) (lf 124805711085606) (lf 14899970256) (lf 14899970256)) (node (lf 3162407) (lf 5903633724897170210836) (lf 3162407) (lf 3162407))) (node (node (lf 55528357437477) (lf 981896877879017548) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758963909) (lf 837768491972378676) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 1022431477239513148) (lf 909411) (lf 909411)) (node (lf 3473751) (lf 8117306065240637866006) (lf 3473751) (lf 3473751)))) (node (node (node (lf 581639) (lf 94566925828124) (lf 6789140497428692369440) (lf 581639)) (node (lf 103915460010125) (lf 1135033558995271782) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 981896874993238092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085497268139327664) (lf 8117288045344570212364) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 79174434898054) (lf 1135001673023848492) (lf 936845485422542896) (lf 79174434898054)) (node (lf 93091568007182266614972436) (lf 1144016568389681180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608357357961290) (lf 124803965714444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104999932092) (lf 747682210068611086) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 5973155865) (lf 100064484245558) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 1026915279751987244) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598382910851810972958756) (lf 1022407286104293408) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244337) (lf 6789122476433113088020) (lf 3244337) (lf 3244337))) (node (node (lf 56628003282983) (lf 1144026464598868044) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 8855419039062914973748) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 1022439174492110918) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 8117396137233185439766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1106053) (lf 117653515763717) (lf 7674692299359418548256) (lf 1106053)) (node (lf 11142328842320922066958) (lf 918828887084204060) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107619411) (lf 1026938369496236110) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7305703363693911605260) (lf 2056419) (lf 2056419))) (node (node (lf 10805715087) (lf 963865983540641797) (lf 999900278654959672) (lf 10805715087)) (node (lf 11437512781245968695318) (lf 981902372551442460) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605853) (lf 124804099932174) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 7305649321597894688782) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1135007170581987382) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 1130506871569350692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 7674674278363839266836) (lf 3277113) (lf 3277113))) (node (node (lf 7046766631) (lf 138547525812302) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 8412634131997808754742) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 6124958620587021942796) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 990874387568328726) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 999890387076890662) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1026940570734198874) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 9372026953419035902006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 5903633720499123699724) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 810742494416699397) (lf 846766895805202468) (lf 11476770955)) (node (lf 11879686313) (lf 1144009971319816220) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 7674737324360576057356) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 819754097153851444) (lf 1220629) (lf 1220629)) (node (lf 1405154423310975000) (lf 6641611587432091074604) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6376054863) (lf 1022424877619511318) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 8191183109130111352846) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1080966174076698682) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 8855473078959908634670) (lf 12416589985) (lf 12416589985)) (node (lf 16175145189) (lf 1022431476434206768) (lf 16175145189) (lf 16175145189)) (node (lf 3440973) (lf 936833394955386902) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 3277185) (lf 999906879751307332) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1080989263820882020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8486484160886587736122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074449) (lf 84671791300620) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552835723) (lf 981879282806915077) (lf 7674674293757002055728) (lf 112711552835723)) (node (lf 12550856883) (lf 981884780365135900) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951430) (lf 1022399588180606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 5903633721598635327502) (lf 2072827) (lf 2072827))) (node (node (lf 963870386017198214) (lf 1035926879268028468) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414197357230645290) (lf 9297978762848117375020) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 14765654176) (lf 124807187480636) (lf 14765654176) (lf 14765654176)) (node (lf 3309863) (lf 675621313871790100) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565667) (lf 1026932871938015239) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 8855274923874838855732) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 1022438074309378108) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 7305658333195195957270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 98964972404764) (lf 6494001599448057430048) (lf 1630343)) (node (lf 6936768500368374268044) (lf 1135039055815114757) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 8043744298613848326220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 6493992581253686394892) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 8560280138883256778800) (lf 1187857)) (node (lf 103916265447573) (lf 1026932871938015260) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002698) (lf 1022398488803180558) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783967) (lf 882790198889971726) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805780629) (lf 981884780365135877) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 9298140892434703007788) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 1022420480244023328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375413) (lf 8117288049742616723476) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952419553286) (lf 119852807864325) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 9371972909123995729972) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1130525566220091472) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 7674692293861860409366) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646727) (lf 119855827861532) (lf 8117459193125526880288) (lf 1646727)) (node (lf 11879702671) (lf 1026915279751708700) (lf 11879702671) (lf 11879702671)) (node (lf 1794259) (lf 1144031961552699470) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 8191147079233580695564) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 981880385204600878) (lf 8191246184813662093372) (lf 11879456909)) (node (lf 101717107957911) (lf 1135024762163740700) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 137999045263380) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 6789149494732342476814) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521677) (lf 1144014369970962486) (lf 51129505521677) (lf 51129505521677)) (node (lf 1532087) (lf 9297978763947629002798) (lf 1532087) (lf 1532087)) (node (lf 9076870068535266394278) (lf 1022438072698765348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8117414150532183326740) (lf 3440955) (lf 3440955))) (node (node (lf 3825606697) (lf 981902372551442437) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1080963973643878454) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 7305550241306580729868) (lf 16175177901) (lf 16175177901)) (node (lf 3441003) (lf 8560289131788860375062) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 999895884635029552) (lf 1597573)) (node (lf 11611234467) (lf 1080983764853276677) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194287) (lf 6789077436038792790028) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 819749699107340332) (lf 7674638259462424887334) (lf 13624270987)) (node (lf 132503030833297) (lf 98961281417244) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 9298239996915272777818) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 8117504218126684389388) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 918833285130780677) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 7896017206044386557996) (lf 12416639145) (lf 12416639145)) (node (lf 17114587355) (lf 1022438071759241238) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 7674737325460087685134) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 1144016568389681157) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 9372080992216517935150) (lf 13356277955) (lf 13356277955)) (node (lf 15638241449) (lf 1044959919931719728) (lf 15638241449) (lf 15638241449)) (node (lf 3408207) (lf 6493974572352735019030) (lf 3408207) (lf 3408207)))) (node (node (node (lf 565253) (lf 100064484048903) (lf 999913476821074000) (lf 565253)) (node (lf 90673421238059478307602444) (lf 1144039658134208517) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784527) (lf 8486529196882861523002) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856689) (lf 6051252709085342334988) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046280383705464964) (lf 1026915279751708679) (lf 7674692308155511570480) (lf 7527046280383705464964)) (node (lf 6863008549520194945170) (lf 1144014369366392860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 1022408384273760268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 6789077437138304417806) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 2214797335) (lf 2214797335)) (node (lf 12685107355) (lf 8486340038001930223660) (lf 12685107355) (lf 12685107355)) (node (lf 1876195) (lf 124808529657936) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 792718206745051156) (lf 3457325) (lf 3457325))) (node (node (lf 125906229469349) (lf 1080976068271767557) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 9298077846437966217268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 6936768487716607623190) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598021) (lf 102258473926661) (lf 7674638256163890004000) (lf 598021)) (node (lf 8707709974640019669132) (lf 1144046255808168048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 9298122895628379537484) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 8191093036038052151308) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 819750798618968110) (lf 8191237175415384080440) (lf 5435957263)) (node (lf 846777897163571348) (lf 1144026463994478620) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956933029675210) (lf 1022408384407977998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 211114689265776) (lf 999883789201817614) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 120409073868947) (lf 1026920779659116598) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570745373) (lf 9298185928430976794668) (lf 68723570745373) (lf 68723570745373)) (node (lf 8707908163813707907236) (lf 124805307891744) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 7674584206371291693076) (lf 3522869) (lf 3522869))) (node (node (lf 8486285992611741450374) (lf 125353251864654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 7527109351664846848054) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 127558583386200) (lf 8389533805) (lf 8389533805)) (node (lf 3359079) (lf 8117450180428713984022) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646725) (lf 126452763508764) (lf 8191345248612301635616) (lf 1646725)) (node (lf 16040452239) (lf 1144008871808172060) (lf 16040452239) (lf 16040452239)) (node (lf 14430134467) (lf 1080990361923141710) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 7674674273965792755724) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202705) (lf 1026916381612605486) (lf 8191345264005464424508) (lf 14027202705)) (node (lf 101717107859607) (lf 1080983764853276700) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 1022413882368851988) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 6789194530728616263694) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 102263507501114) (lf 51131384569877) (lf 51131384569877)) (node (lf 2089143) (lf 8043618181331607306286) (lf 2089143) (lf 2089143)) (node (lf 1908841) (lf 1130506871703568422) (lf 1908841) (lf 1908841)) (node (lf 3309885) (lf 8560172037099036901396) (lf 3309885) (lf 3309885))) (node (node (lf 11879653543) (lf 1035945568885194757) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 9298122883533751631926) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 693635715870916620) (lf 16980484301) (lf 16980484301)) (node (lf 3482023) (lf 846764701211131936) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 999900282681540664) (lf 1597575)) (node (lf 12550758563) (lf 1135026961791287386) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 9298077849736501100602) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788341934) (lf 675616915825278988) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1155085) (lf 918828887084204037) (lf 7674674288259443916838) (lf 1155085)) (node (lf 1466419) (lf 1035926877187244060) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9372081021903331885156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510681272) (lf 8560280119092047478796) (lf 16510681272) (lf 16510681272))) (node (node (lf 1237015) (lf 963869282075574277) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 6863008545114027376684) (lf 1515701) (lf 1515701)) (node (lf 14967087313) (lf 1044959918186889238) (lf 14967087313) (lf 14967087313)) (node (lf 3244321) (lf 8191291195521168441358) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 112159246368844) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1022438074040942648) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 8191075027137100775446) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1613957) (lf 131950455947269) (lf 999920073890840668) (lf 1613957)) (node (lf 103915728511141) (lf 1080990363332509798) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 9298239979323086733370) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587504) (lf 6936696424625011425292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3154255887) (lf 1080958476085460997) (lf 7674737344151785357360) (lf 3154255887)) (node (lf 31339638464533) (lf 1026922976333217820) (lf 31339638464533) (lf 31339638464533)) (node (lf 189121973370904) (lf 1022420478901846028) (lf 189121973370904) (lf 189121973370904)) (node (lf 8389369917) (lf 8117243010447808053262) (lf 8389369917) (lf 8389369917))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 12550758555) (lf 7896125292435443646508) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 138003474497628) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 990876590349713428) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 1144013269854961716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 8191147084731138834454) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335897) (lf 112159112134684) (lf 7305739403486046912544) (lf 335897)) (node (lf 61026184060943) (lf 783720896249823260) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174948553) (lf 9371981929517390020684) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 747674509863337996) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 918829986595848197) (lf 8191246182614638837816) (lf 3288604689)) (node (lf 1499191) (lf 126450682937372) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 882783598934523918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 6125057700878335901710) (lf 3482023) (lf 3482023))) (node (node (lf 119859250946194) (lf 1080963975053443126) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 1022408385884373028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 8117360107336654782484) (lf 3473719) (lf 3473719))) (node (node (lf 1384489) (lf 131950321729614) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8855274924974350483510) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 5534662810227242549260) (lf 7315693645) (lf 7315693645)) (node (lf 3506535) (lf 8191246163922941165590) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1384601) (lf 131948911755271) (lf 7305658340891777351716) (lf 1384601)) (node (lf 62125695688749) (lf 918829986595848220) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787653) (lf 1144052852273938510) (lf 14832787653) (lf 14832787653)) (node (lf 8523800663) (lf 7305757406889440149516) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 8117504250012521594950) (lf 10403094675)) (node (lf 16577388711) (lf 1135032458745249820) (lf 16577388711) (lf 16577388711)) (node (lf 1826911) (lf 124804502585364) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8117360104038119899150) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038557708) (lf 981886979388424197) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548465) (lf 9371864819434403758126) (lf 1548465) (lf 1548465)) (node (lf 13282160193960214593576) (lf 124805710544934) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260741) (lf 8191345242015231868948) (lf 3260741) (lf 3260741))) (node (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 9371927874227233570870) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 6789068428839538032652) (lf 7584211047) (lf 7584211047)) (node (lf 3424627) (lf 87971265708064) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p29602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36b61a4834d11253626334804b0cbe013c25a85c1009a173402482791b5a33746bb8d891b4a488c68652278cbe48968a286a0a447097424b88ea8f571eac382c80d0e0948861f58410a41b48340c94b3d963a0d2459e521f87a6130a90ec065014a481e8a986e89acf1c7c0c94a119ace28428c3c7650e8d1bd68c386f49acf255c2e092070c86166c47b853f1256173418f83271ace48748a2801d037e0df4128521d8b82190c2e680f106fa09526b3c53f0386484435a8995119224e41a281a906fa359a90dc2e72433208c90bc8090eb9485633c921390121ffc32e475190261d423d6c8070f591bfe40586fea41b1eb4403871ea41719f430384b5096613fc1d786cd23721582903c65f07061a828fdd1eb0ee1454e40686f4979b2f3428191fa979b320c2868c7297570b848c74a3581e602124abc5c112ae18fa4c3c34d069222424abc65f07061a7a47bc92b0cce197c2e0920d11ee163c31f863d0aa61a7c2aa820301ee00fc042801d04060c7c14a81ba91ef24ac2e08a1111ee080c2cd863e9257197c2cc869c91ef28441c18a11241a481c2e685c10d6a190c31f8585146a23dc49580f104aa0c7c4ab920b1755255e1a48bcc92570c7c4959145130a0d24494492b930e0d2449548f78b9a170418a846122a635dc90980491456255c13c81cb11ed484e334914522fa00fc2444a35946628d4908c4610109483e07a8084979b2f341a78a9ca41b0c9c508520b86a62cd2904c63b0721481e1be8a118cbe1a82507ca11141e0212902c7230dd11bb626180650dda1eba8ffd1ff0dd5480e22992018f5a47fe403879e8e4b201c39251fd947228ec04247bd8d661ad40af41618cfe140c23384c90f7a1f243b98827065e16ac366415f82c200840af51fb8a0e31b28fcc29b053202128fbc39d072e12128fac6ab054a0ccc26491f38eea1dec3df51e38d0e478a8d1c6b32345468635791a08f4b20243d251f18f921e72198c6ad09ca0cc2899c5bb0b7213c489951ef8ef61dd28f6c75f23d71fdc3ee51a78b66469c3b851e9a26e203a8f3c2a523cb1ab41954795903e1e528d5c5332355478e09182eaa3c30ecc2b051df856612141d2802ca3bb17ac36251db87ca02128ddc39f090944361f9846f09e61372885c6b522160d0488682b3056a46ea8ecc6ed00c9442e35a85cf043e088488551d78e3e1d9640387648f631ec43b4c7c70ed147560c781888dcb1b9439851d38c2e190a8e8c7f10b65473e30a86d287eb1ad433882b3056a0fd426f481187ae463a36ec6dd1021087610e85d0a39b11b425947b5903e1ed28e5c6b5044205641a0518d80ca463418751c9820a04c225bc47108e600b2258c4b70cc612c28e3c5330ac9471634986d2a38707ec0fa8554a36b17ac8da51c18a7214f40eb47eb8dca1fac2d951bf8f7a443c8a146e18dc21ef28dec8130f6d46ee1fc83f587ee00b21f8c3f507e200b2898d1310f6d46e68d888228f2314ec29e802c8d931fdc3c844fb89f61b228dbc5fb22e146d635a835f0d8946ce29b85f522e1466e8cd881ca2eb0d748ba47418a6616cc3f686dd0e761f6441082670aca10f436646df8a661db43b886dd0dbe1cec3ec87f104ce159421d85b28dc71b8c3a0473d8ac61cf48d8c8090fb546be1078260a35b082c13f8260a227444c2d951ab876615928d4c6cd232a09828d3c7f70fe1469610782a50665468e27a86c2a34313e4361519f898e104c3da881f0f1546763da919b903e203a8ccc7f70e7d465e354820f04ce1b348cac73f0fee20928c9c04d03aa186c8aa51918d1e0c54351518f861a01948c6c7670ddb1fd4376518b872e0efa8c4c03d03ea067c0df426b809a07dc13581d4816700e412180b2a30f203438e410388ea1362080c103020219ca8c2c1290d3204aa158c03b054e0ac408e518387be118a8c0c6650ce212ba8bfc5230c8545f601d8151010945ee29c856b0ba145e60cf81bc8737013c1cd83bca2ef14dc29d83aca2eb07dc0fa8250a2e744241e183dd07be10a28b8c6b504321742004c1e303d2410a000c009000208940d5516f809a07e4042516d81fe04728b5c1ef061145a60ad815d067e459e26a85d0a2cb03fc0a8811ca2c70fcc2e844a9895212943395161809e0f84042515f821a11bc0ae4247848e455a8aec0ff05a204728add157016a45662fd8250a2af00e40594723901a1c8a8a9c04d22a545560fa804d033e07628a9c1d9002a02123c1c80b0f05454622a8084a29f0ccc0c6876d10261c5a8a6c6a72296132c19687b50c9e1b9440786c0a2971a9c3b587730dca1b8440787bd0992132c32685a30d814526060818a86630cc432d84cca28f1abc2f886c4a28b0c941938084a2871aa434086cca2830f9c042513f8ffe20243b7513d89da14aa89dc6a92252447436651398e6a1e3c88c85b1082944de40f876aa26b1acc899c46f09ad44c636e882088fb11f426f51198bce446288ac5310cf2178488a512f8d5e17e41b586c485b70aa416d512d8a6e154a895c6b307e61372364c5f70d9144a6354834b041a0cba893c31f05ad44960918188a24706cc04251218372447e29b83ab0ab54476410911b90261db288cc0a30469445e151832aa22b06a42a5511390261fb2888c81f1039443e3708826a21b13743388340a217137423ec47b08fa00b2884c39b0789) (q (ReplayFast.packedGroup 6 0x14c49174ee1896623a22b2c6750bba1a04008807100ce031491d86a7007600f401f888d112222f430781cb248e1594752c6c109c212322b2c2a10a62205c40a87f710121f743ae85650ac60b941d785770a820afc7ac4de5807a00e4922801300e6019c094801100e2031403a801503aa00ec0178017007e01dc4aa8837121e235c44b895b06a606a492381c7128e0efc0608ee31dca3ac47738ea507020df409a83c91bca463c7705249830e1b324b6c01300e6019c094801100e2031403a801503aa00f4485893d147225b44668a4b06a606a40e59246a47714e491d5247a0fa3e8476f83810302410a922c2950432094a6b0cd611e75490e29887cb0e621514117857704f618fa843d0871f4a0b8483e52418fee1cda91fc039007e11642184165925e004c0088067002e01dc28b851902ca0f04490891d01820ecc7685117841e445a91ec12307663eba91dc5850d1647fa91cc42f11c148de2c286130c7d48c62ee85310cee1a9c4858999041e0a8c195876b103e48be3e5874f0a8a0b0c2bb83050d3d3dde0b388489aef119c28184c88f371fdc3cd4d619fee28460b38e2a8ffb177429886770d4e00e401f89990ffa242c10782a306560fa43b5881f0f96203c2a186c109c2100421789c48ffb2664485820f05460cac30591a68edb00ec01e8a108abb15742bb803f0aa628cc01d803d1aee1db47b988c71eee1ff491c89368ffb17842988679245d1db66bb855d0b0a29142bb803f0aa628cc298803b00ce005401e8075120a075c305876d2462259c34281cb1ac2158c3ec88130ffa48dc91cc31f07020b7291bc585148a259c342803f0aa628cc298803b126e19e4150865d08ca1222919c2b70ce548c6918873d126d48c6482807500ce15742c2801503ae1db4482807100720044033803d070e0dbc1c0899304b20314463834520fa420412e8ee28edb15742c28a450c1615dc01f8553146614c401d803d2462259c34281cb0ac61f64409876d246624dc18f82dd05b20aa41a1829f132648d6356820f065548ce01c803d03520a84463829504a609641048219068647944c94f77870a3dda918c03f0aa628cc18a8f77807600e401e83870702096416e88c7035224da6bbc55d0b0a29142bb803f0aa628cc2988d771ee6231c2f0837914b619f43038f77126e19e40d4922f8a8a1f2c40f876b245b0dd41b88967132608341a291e69eef0de452d803b007a0c7c16e835b1326220c7bb913aa40b0b0c89fc7d10fee1d527b9c039007a0a2c10a82529aef15742c28a45007600e40338015007a01d448281d7227e48b42ae8585148a00ec01c803d1ee600fc2a98a330cf215742c28a450aee14c418a922f1aee0e44463834306ee0dbc2f0820b14b6264c2a286a9054648143ea522f8cf214c413d8295118e178410585450f9e202439a822f068a0dbc4c9522d926e1cf47b9c96703963d4c7268f73208548ae3e788090e6944fe2ae8585148a24143058577007e154c5198531007600f49158937063e1cf416e82d912ce0d0c1b3835b053e1a140e588c71326158c10586ad227d48ae2ae8585148a182c2bb803f0aa628cc2988039007a06a4463829504a6096410482190686264c35682a31aee259c34281cb240f158c89fd1fb065535de305837714b619f46bb8f778a26279276cc5c50c8536a68cc8770925744fc32e473d807600f4153892a84cb182c34281cb0e7a09922aecd99007a157476c8539148a019c00a8075120a075c6af81cb1b513b662ae85bf0c7e00fc2a98ed914653dce0b388829db3198434f8ed9052a231a76cc1a9063e24da71bc1e11b0502ae03292070155379671b8039007a379406c8ed89c6f00e401e8e369eb300ec01f8f591ee6157c7bb5229903e1dac1955227807200f431f85c504a538de06980d11c6d10ee10585e1035210ea911c1a920f948168f7832aa3ff184c2b7455d8aba296c34486150d3e0e0c31f455d8aba27926d6c6a90d9915762ae850d14063696346869c8abb15746ccc617051a18fa2aec60d0aba46444b38681052a35da2aec03f0aa628cc033801500ea231c2ae8a450d16184c2b7869f062a07522aec5e10022019c03880c9120a005403a855d03ae36646d28da9a322259a6d2c077002e019c2ae83bf0cfa082c30686a9007200f40e5843b235208941138e589b3301d403380150aba075c03b8017077e19f42f089050416004403880c90c1a1aa401e83432322259c0e5843b0dbe06a48f3893706b6264a21dc67d0c1a1aa40e58edf20fe10ec3a045538a6e154a6bbc039007a09641a18367126e094c35482090432264c36682a31042446c19547db8fb620243cc45538b1e154a508c31f05b1255e3fb87d08b83170401d803f0cd21222495c31505b1245630385608dd7201c375806488a311448ff806491ef019490281aa8cd7053404245c191ee255c50889150cd61704321892b0cbe0a6c9124d0d946a1a82384c80b0e1128d60a98a348cd71704321837f0cd53376304868523c21f64171889d90261ff432e466b8092013c026804b0b3614fc335865f07060c0c44e8da91b3233746bb8da51a1a0b8421a8948913b007433586b5052a06f416a889c9b1310d424b89cc922b23dc50889570b3614fc495865f0b9a1ad431d86a108c2489c00e831f037e0df41288d89113b36b444e83531229) (ReplayFast.packedGroup 6 0xec2ae806706e203241a1873f08730c7c16e40c981920cae6f2876c8193019c6cc858506e215dc1bc855d0d4e00fc2a980c90bca1594195898512aa28a451c820d0d0a479c29986070ee21dd43fb877b0fba1fc441489150b661b3421c89d686570dc433a85e51b3216142bb861706f21a9c3e8820d0656243c8f3876b103e203c3a047d18cea14c42f289131312266449f81a90c0e15144bb87cb0a261cf640f881d228515961ba8066887744443e5432b841a06a41519229248503260338d990b0a0dc42bb83791ee615743538891117a226c46686770a660a8c33e86070192205c40a880f0fee202440f87dd0ffe207448a865d0d9a0ebc24c846509fe22ac13ec68d095d032601f8553087622d2033c55d007e154c01d8067002a00f403a856501920c7c3b6873d05ba0a7c332867103aa0d0c1b3869f247615dc353803b007e1d742f2827d041a0cac3b58771103e1fdc40787dd0fda1f4447a47ed8fda255451485638a66158a3f6c6a7007600fc3e8c6750d82138424545638c161a144fc427d8bca1a9c01c803f130a237449f89890a6219d410581cb0c161a142b187d70fb2207c40987cb101e1fb413e85428ebb22f444b888d113614cc30586850396083c9034741807e154c494867508771774353883684fb1b042d984e107d210042178972819315742b2873f0d4e00fc2a98067002a01d413e82df03aa48ec06488d31252244c49785dd041e0a9419581cb0d0a182c36f891c8193019c03a80150b8215742b2873f04fa0b7c0ea923b0d4e00fc2a987410bca032447a89851452082c88b81cb0d0a182c36f89d6819315742e085650e7e09f43a085e5054219dc0338075002a0b7c0ea923b0d4e00ec01f85310192237447d820d06561a143b5876f103e202440787ff0eb903262e0855d0aca1cfc13e8741035214c400a80110bca19dc033807505be075491d86a700e200e400b803d007e01dc10587d1222e1dac40f87cb0e62203c921854b046a1b042e1861509c2103406483bf085e26cc4ce843b13891f460d482232476157439f803d1312072c1b6907c8e83019c03a801505be075491d85650d4e00fc2a9874111ea261445a8a29222e0a5429981cb0d0a182c3b892270fee15dc3ee85628e830a8433b85650d4e00e401e803f0bba1d0444688dd052a094c10485cf10920cac3b5881f101e1b0427084e924711d062ee867700ce01d400a82df03aa48ec2b286a7007200f43e887fd1d620a5412982090b8a190c22c897b0c1e1a044c4897312ee072c1f5874093f3072c2b147d18bba19dc0338075002a0b7c0ea923b0aca1a9c34491cf0a321f444bdd1170ed6207c40788379dc21b023e8c06700ee005c1e082df002601cc094898912f625dc0e5923c8e7f00e401e83430e6e261c489835311351cde14a825884fb1594353803f0aa600ec39f85e504fa24a448789130cea0ddc49e8ea52252213a13ec5e50d4e00fc2a9802f0cee1cdc49f8955106e235c10782a3222e14c40d4876b103e1f2c398874f0a8a152c11782c3059207c41ea827d027e463a39bc6770bca1a9c01f855300761cdc47a89851d4a445a39bc68f0cee179435381a90e6e2374151820d1c260caa39bc1a90a6200fc2a9868f06ee27e433b85e50d4e183c1058ee10d82205c40787f7103e1f4439b87f10ed615142a5822f046a16cc88b8577080625cc22c827b0c8d3b862708edf807600fc2464e138ed6207c77246e58dca1daa4fcca39035248c239fc5650d4e00fc2a98039007a27e439f88d31252224448985dd0cea0a5410782530b8a190c427832f08b21dac48c881f1c251cfe2b286a7007e154c01c803d0cee3ac414a922704a615dc1048e5b127e255446b91170a621774307876b0ee2207c3fb87cb101e1fc42a186c10b66100439f4eb18cee1a9c01f85530076223444d88b5222e1774752c76b103e203c7524e5b862a3842709c80f09d21b02708c68f0d41379601d803f0ce212224fcc9f9127a0ddc48749f98d4e00fc2a986770ffa0ddc49f895511ae445c2ee876b103e203c42986c109d21cfe270873e8ffb00fc2a98a39119a0a5491392370aee1ff452545658aca25b6154876c8ebb1b0432e84e108ca122a39fd23f128515960338075002a01cc1b781d5247600f401c92450d4e00fc2a98071002600441b980c5025225b46f286810aca1cfc1a988d3125e183c10581cb0eba3e8476f8e4d030e08a48d4475d8416183c112822b2352384c0c38de68e7f22441aa88468acb00fc2a98075002a019c1b7803d007249140ea923b06e625b4353803b0aca23d449488b51452082c33b82a10bca072c752860f0d02205c40a880f0fee202440f873f0eba2074133924905d5159601f855300ea0054033807306de00f401c924503aa48ec1b9896d0d02004c094801100e20314353803b0bba19d42b289f911a624bc30781cb248e38443fb88171d4938461058531007200fc39f87dd04c2158c11385411cb527e6340801100e2019c062803d054206a49238e1111f6183c770868d13f2048c7d28eb106fe09747d14ee18cea177429886a71dca207c3fd881d0cba1b3423284ff0a2212cc4fc4e1185421a0401d8039007a181c0e58ee10d1a23a40918fa51c223ca41c08f771f293b8633a85dd0a621a9c772881f0ff6207432e86cd08ca13fc2888ee09dcb))) (q (q (ReplayFast.packedGroup 6 0x303c3ff8c8aa4871b048ce87f299172fd460486830c0e2fbc1d98c8b1b5948fe30e86890da517de2338dad104246f488b85f717d20fb491ec4c709ca2aca918cc090ffe2fd434184ff0a662fbc30492310a2e303c3528577103e48e68d888231b59322e341882523d6322c3fd523197ea2fbc1d986090d0613fc5fd846707de133c3dd91eb19161582917c4f3226948a630e910ea44f17742a1520b8be60eac89651ad97ea303c88786930b8646b28a3c35f228d481e2f891a0a3ff0a8c90951e181d6032a8d6c475235a137a8efc5f709fa1b0a8eec46709c647461f684c68d9b2024412879b0cfa182c06086cd088a0fa41f783eb07662fec5f48bf50a2a11d48e7c4ef09ad472627684d6a38b07bc8c751c3840a1672149c3ef098d0a3e149828f010947062898beea35b12cc08281288fbb1ffc3ee51a987da132a8cfc6e90e960a1a8cbc4b1095e11e409451958a2a11d426b51938bba1b028a7d14f17e945d61078332a2e703a4065515d84161f3a3eecde50fb9456e1cb83c0a29f143c5f747dd96da303c60487dd17ea144440488250d521a0c3058533222e174c2fb85f917d22cb410587cf07d62fba88bc6c506be0dac5598ee597be44ec596449b8cfe126a709c6791dc933762998cdc9aef1aa49054a35856a477a36fc6110dbd27e602389f8815700c40554a118d56467a4cec6ad229d2456024899c903b14dc40e433187da0cc20b0c6ad02c111f6359847c906f00e48ad42658a66099240fc68323c1204e3079196901b013c8b9480b8d52384a404c6a9106d201e33186a08acb1acc2b2476b82d61daa401c1691421200635691168ff714cc48a47378bde1cda3fbc5ef24891fd61018a348fe71aa46bb47e98c0a46b23f2c21922e900060f480008fc705448ae432f8d5a0cba2a1c5310a85044e01981128ac314cc2b041ab806a06aa1d0c03707410e8e01b83a2815300c405440a580620292053c031014d049602181248187010406141cd808a07320e7c045039d04560198114876f011c1db43b5808e0ed21dcc04707711cce40987328f1b204c3c647cd90261f32378c81f0de11f5e40f87d68eff1fd43bf472d8fea1cb237cc7f50df11f263fa87e48e931fd43a447a18fea1e823c3c7f50f0d1e1640387e28e57201c395477b900e1e123b0c77b0ec11d5e3bd87568e731dec39c471b8ef61c6a38ac77b0e291e4e3e487928e331f2438c47138f921c4a3e7c7f723a11d4e40487528f0320243e747798ef21e023f3c7790fd11ece3bc87b28f471de43d147898ef21e223e3c7c70fcd1dde3e387768e971f1c3a5472f8f8e1cba3e0c80d0f811df6406877c8e4f202c393465d900619723f7c8010cb91bc63fd865c8b671fcc2d946ef8fde16ca032c6f100c91ba637780648dcf1ba403246db8dce0192007c6db001d1dd63ba877b105236b28c5c50b065a196c354832f0b6219542d58dad230b20843dbc8130f6e133a199c6ad06650cb6356832c8d831a9c36044cb8d56132a267c6ab099d131e35584c689931aac26444cd8d5613322a2c5310a89152629885488a8f14c42a3454b8a62152a8bcc53923fd45de2f6923e8b831abc2e0516d8d5e47728b2c6b1239d443e35891c4a21b012c8c2510983ea464a059c0ef016540e629b91c2a033013c8c550138096472227dc6af09f5040e35981029f4707d48bc4f95807645927bbc03b22d9091e046824683ab01340ea41d7809a075a0ecc04d03b1077602681dc8783013c1e043c5809e0f121dfc04f077d0ef602783bc8787013c1e14f73809e4422369c6b10da5076e02681da837b00f40de44db8d66136a26cc6b309b1137e35984de89af1acc26b44dd8d661372363c6af0d8d02e601c80b8816b00e405a411d80760472066c049019915d629c85748257012c095412d809604b2098c04b026104be025812e8197012406540c580920312063c049018d02de01c80b6817700e405d4129809604a22aac5370aa9156629b85588ae714e42b945718a7215c22b7c5390add15b629c856c837700f40dd41c3807a070a0dfc03d037d070601e81c0875b00fc1d643418d6a0d022abc5370aad156e29b855a8d8b1abc36246c38d5e1b0a402c0491009237635388dc9eb31acc886455d807a15722a9c5e90aa53ca62f78f729dcf01348e04eb1807e45da3eecc0d1bca1f725c8c20f06e62f7a3eecc0917ea2db43538c0f1c2620943fb87dd0c16322c341853317213a961b9815e9c27144441b4de58d121a82645c5770d492e468f08bee93f30f2c22849d793ae4064312901293af189c3159038933b031404a80970ba11e76268815e873b0f0429d839d0ce502762e485c7013a1e421fdc02900420fea366c6a90c1a110c366910f0f39201607588049333198434e4805812e031a3acc049009a09e224dc2a10d5219e40d482c30eae1d3c3bd881f105220143ac86cd0cba126c173497b8c1e144c0609143232a099a497c5130a2231b2487c58f0d3908be2f081a9045d237635586a919351fc63f8804f096120de305867d0d99207629e85c9037e094a18cc67d0cfe322a18bc319062d1ffe34686a08ffb183c3038b908fe31a3425884b3073a0efa3f6c46d09111f461d684888ed7059c7184741829a1a8239fc47f0ce515962378672862f0c5c042455d80da00740df40c98032006c0ae4067807a) (ReplayFast.packedGroup 6 0x1dc8a7515d8c224572949c4cb09920fb42338c54a5230fbc1f68c48a51f0d3c93b528d84f64a1a945c2a5069e0cb2944c20d069a479a943c0c10c22098a933c2a524cd4a16378880ea5071ed4265526b8d4e0d3c9355281854a478a93fc2a1175d499e8fa84c90b5e499a93ec5cf04a949ee1f780c10c22110a93cc2a5065949de8a5832ca4eb49cc5e88347187d49ce1aa834f175d49ae8a591a4a4d32bb45458ac308ce083c8fa525583f2076a923c07d075948f62368486a39f0e942425187a30e0a1a8e0c2a905ad46b619b815e849309242e85039829604a2772c5f50ab528d62378f5909e6056451a4c0f855219ca5fac5370ce52fbe04a80cc97d3088425b4bdf811e455a5cfc1ad04a12e460a9808486770fcc8e7412182420cec3bd8c0f2382048419d877b181e2e446068b9f23be2fa41f684f90d8e491c3b98ab30dc213942654b9fa2662fea5c8c1210676258c4af868b07762e445fd913d24c61a822b9c68b0ae52e46090833b17de1a2c1dd896312be0fbc34e86a10b060c7c9318c03173e14ac2ee867509c22acc1aa92568ef71a4430c86d28bef1dec3cf45738b0615b42b985b50c3640e42fb81d4894b11bc242433b97de1294607860d067613fc5c88c0d0a2a13c45fa86c70d8619fc7724b9182421a2c19d8bef0a72258c4af83bb09da11bc2b2869d0d421214243829f0aee160c182831f228a498c1cf810f18062e7c29785dd0cea150c224845b0fa61f545f487930eae0fac20786bf05892db634586cd8b061a722fbc19f0aa912a61d78574894b145c19d4363872e0ef219dc121067614743488bfb07761a445fa846717de0fbc27f84a5180612a460691a109f2477c34e86a10ba617e43638be90aee2cb491e83430f761efc4ab91ef0bee193c33c8b9f06c60cb45ef45f78a8a150c0d4839f173e0b3c24644a9894a300c1bc8bf508ce2fbc1f78b6d095249ac26344a98bba14c41f786ab0f7618445c887ce894b186434885830d3e15b42b781f9077a00ac1bc81d48677048434a833b0777162c34e433b97de2fec19d81210d2a1a742c186a10a32303c30683ef09fe14e48d68c0d0d5e17dc1dd84a50d9a12a22fbc6af02421a5429c846d0bed46b618f8371173e2f7c92a83490ca6133c8f9918a867714645fd84ff067543b61d684848677048434a869d0b0616343508bef181e18344b1895f06f60df48a2831f07060cec6068c0989f21b1a19dcc030d6a2fbc5b680c10a62048434a83ef0d5614e44b1895f0bba11b433985f706760ad415983af077606fc01684470f2e444c1058b2d015a093a3eec1fb03a91b368ef83ad09120544165c101059604722fbc673096a127e08387dc824317dc876812101022fbc24f850f0a2646b224fcc0917de49a45fa83b30242020409785f721da49cc607849f181a13c436385270a560f9c1c586a4893f048460483b30d0618242fb90ed0a6649d422483df07ce1b347ef91030d4a2db4248831f173e19dc24f527589da149a939c12117de43b403e923f16da032c0608f1b07be0f842969261870a1a922fbc5f717f5496692e87f28bef2fbc2848c090c1243b4090926917ea1a0c92c8c0f24c217dc60652618c1214243419259181e49845f48455222d49c61aa86c08ef30e843bc8064a4df17c4361526d88de0e9c2798484a4d7139c5595261a3ba497637088271b590ea62f983a9225943b66049261181e19f430384ff24d2147492e8c0917de49a45fa83b324c2147409084ed08de12141f183e507ba0e9c29786a517d20e2c18f8ab3173e13a41aa90eca4d304844af914f8d1a020c040807d08da1a748b083e5096a453c2445261981214649308bf4a4cf1b8432e5197812603128a7c0fd025141c60608f1a824341c4090511789ee149a838d197229d1f760a68128824330248cb9267181e181c5fa868302421f745f783c30766445c4b1895f063e0c9c9318b9f025e41c47ef81811e3640cc1be925121de0dc41a48bdea4cf2fd40908c09247e2fbc1e18b6d0766030478d92512065465e09087dd0fe31a343f8814d0252465c01483bea4cb0df43625263832e4512930c4ff0a2e2fec92c8beea4bf081c2ce52598d12182429991ff103e15dc34e51ff87de119c3db87d8a22f303427c9116824330243ee925917ea257c4b19145019e04845f791ff0a39497660684f1222f445c3638ee5956617e41af8ee4a3ff302492c8bf50766257c4b19145019e04846078607032e1a0c27f84ed0a5e112422d8be907d610fc3cd88251b5925863a586e8893f1aa41b88dad17be47fc41141218d0613fc299895d12c21b2c28b83790db22fec5f78b6d105a119c1f786090766030422387990f4a46c424f84a3103e471c1ed812103ce1baa92cc4ff0a3214545f78c0f24b22fea92dc151023949663468c090cfa18244b1895f063e45141928b9f032e496460691170d3a17c42ce525987de19f4304925516da1b344048449104214bc8de84e10995495e8ce84ca8eeb1dd48c5525586e236b45ef88210692446c8c552539ff6125c7ff525181260332927c10102394936374874b0509491e1a1835f248d492e27b852ea33b4674360524988de13cc1d58484a48f462c5ef524589ee0eac918c46d0909322e04980c68fbb48c43ee923f181e322c28887ff17e944ce27891330d85322e3ee9231247e)) (q (ReplayFast.packedGroup 6 0x212886c109020e19ca158c149025244341588672a537056c1b880c488634a6c2ce442b886216ec21552f58566087c1a052f38a9a107c1d652f181b200c402180fb0dce1c1497652ef8c6a18bc2e852ed82ce0452031c06300be016c90684bca5c30f942f692e0a5d7011c0218fde8017002c0e652e987c20f0a917c3f3245d4b9e3318486a5cb0f3c37552e38b76173c1284425882e10942e852e18a9a0eb217cc0fb0229001e089800701490bbe17c82ef0ce54b7e1d5859ca5bb023405a52db8112030a96cc08b01ca031a96bc66f0cc20c0a96ac08f01e202d2969c1fd037d476e0ff81bc8f1300fc8ed400da3b201943868789024a00341da4cf3806600d4679445187ae038422852d188ea12ca0e7c1e3039d4b3e1eb8dd0a59b370c6bf855f1bad4b2e179812e8f8f1ba43e3857ea2b70f748ad41ab833206aa964c24103794b1e0e5897a832313b40c852c581da02ea961c14b025d0ad607380ca832313e415a8190a583183c6d652bf8ea60b120c8cc9706de064295ec3ed08294aee8ec87af098135063478d40a573041409552b782460b9a157c2af0ce50ad627c82b4a55b06a433c8544a55316c419952a1a2360cca94cc2a705ad499e32a8dac8b430d2440042b5898a0ad42d08bf50a39168693382df098a13e42d0527386d21b12933c3770241350618986a098c30d3c1a48aa097eb0c543ff4b8f842a095224fc6890d390ad627081210322325c15a8c3f054a127c653881b099616c42d48333223a450a40dc2a52541127e0c882b50242325c61f86ab09c20de45c991a50ee61b8426583ef18f50ad6090819106e6329c64b84e109ee31841f684cb0dc2209c8a1860f06e22e4a0c8c4e10b42127c15a81908fa3072c8f1465d81820fac13386e30b6506460908c31054a2bdc0af834f20520cb41bf838106fa1dc43b791ef202e400c80f9199242e206c41480df032207bc32e8c9906f6450c12d859f050a49c439ec7470eca0c3a32ec2a506f21dec5c58c93041e1a1430581cb05d6060413342b5893e168457b812106e6326415a873d1901127e32e85a1171e048435384e102be350c6a08bf5093e49cc3e8449f88da1a343ff84b3093e19ca5fac6a725664a4c6449266971f197435385a102420ad45c747d18d4e2bb49568aa0856b13dc35a846d0d1a1ffc257869d09660c9c1f081290052004c15a80fd17ea1f42941c82124ef1b74938465d89c2048432e928318820a9493b834f16154a0e32e929917a619dc27084f72552318c40783ed25054ad62d684c6a52f19dc2f29296a5330aa41ad831f05ae0b5432e8371172a168418f81210ffe046c6479293025e048c651915503963ed232ec5a102421dec32e87f18ffe453c3f8527f811600b28fac1671c65169e2a8859c8b431384090927f0b4e168464b8ca7191a119c94c86e1104e450c2d5860f23ea2e4c1b88c3ea5371a2c2ba529989c21fca2d0c5a724fe04842d08c9919022bdc39ec1230d02138494c8bc705424a6c90b82e7060a13dc62d86a10bc61a2c9388c93101e181c39e529b902a208c938859f22854a66949831f19261a9430385772286209441091eb2236158c5c58371251630c22d0d27f0b4e237409085a1171f13845c79267191249cc949c68b254d49ce939926b2296462c6158baf08ce1fcc33b929a99131a049498467191230ac303834f0ee94a4e26486e1104e450c2d5860723ea30e2933c68115da2b0c23381610d76499a5c7d29909c22e3c27b92930dc2206441391430b3e183c9388b6586e22d925c7c4e1254e1a2c1b884f725261b8441391430c1e181c5c7529995da4ab494c8aa0a55b119c15086772536477427b8ad2a5334a9c18f868b0d4a2c0c2bb83710c0e2a2c94c91428b43323c233868709c22c2c26487b90f7e1b848f788190b424ab4270846709921eec8f592a7063e1a2c3528ca30aee0dc42b18b948b4f49fc09085a71932325c63886cd10421b7457b84e1256a178c27b8c5aa56b49c45e392b38d1a4a9a938c67724e1169e93f84e10242169c6538c7b0d9a0fbc958c821237a132a957d14b23154ab69458c408b4f49fc27081210b4e1934270868d254e4ab437084f72522132a956c4e11032209c95491430d9a167c570927117754aa62708b0b17a60d5427b86c10bc6318a2d3c8dd024213243dc86e11032209c2d3464988da12d22d3c68d254e19242d091430d9a169c5dd82a10cee484a2d0cb0b17a60a8433b83550b42484a366c60d2285192632486810d0a2c2c5e98ca306aa1b042ee86cd193949fe27081210a3249fc64b8c8d18f6048c343846707de131c3dc92170f4a128c1d783b319421a4430c857506e6071461f82a505d549fe090927f190231c4091837325514aae34492a6a55330c41528af7069e0cb43b98719031a03041bc8b8aa4ff1974090526b854a49fa32ec4e10d120de4953865d0c9a119c5768bc309ee0d5462a929324d3178c8ce465d8d4e13243df86e123de20641b9926924e64aa493582a10cee19742d0c5a10d8149ae5d7926b16c94aa632a8687065a30aa953c31f0d414a960a48128a5470aa41a052a18f7e1b848f7882706664a7e2d59142a37f47d426485ab237d4a760dc8554a5371a043dc86e12426209c2d39142a53346e42b151ed8d0a072c2b191ed05c94a5e1a986c0a52b14cc3429212a29f) (ReplayFast.packedGroup 6 0x98e3028262a7ff4ffc892540785520d6c89353ff8e3620a48a1442b885610a20c5d3ff031550160738c8aa807042495c84dca80311d428d84d6a7ff1c6441353fd804a00a423d815b09b94fee1a3832ca7f303b4882c08d22ad440e7919105086a440a215c5fb22ae10aa9fbc6630d394fd60d4908085f304d417c53f3829a0bcc09453ef81124fba9f8c0d11cc5447e2f9911ea7df034405353ed833207329f5c42501694fa63bf83a2a73703c49cd53e7857e0c3a22ec45d0759096607580c6849f093c2de8258a6074c0c0df53e582ce4f8e0c980070e391dfe3bf84bca7c30f7c1de53df884e02d29eec0ed01694f6e0769156a7b3081c04253d788de13729eac58f0bd218fa180c2fb060219ca9e9c08b01ca02d29e8c42101694f3e07e812a85db0bd41768672a79b4b7407f808d245e05728b0c20122c14f2e23784d8a793023441b52e5808e4b929e3c013003602129e2c01100320212003d153000d0e661cc83aca7870b3c92d53c1859e3e52047c08f012217429dfc4c30f631ec418753bd8aa20eb29a3c1f5268d0456019814107ae045214bc5ef052d4eee0729156a77300e40768084816f03c420b8091016d08de11380a8845b08b42d28236a76f0114253c6e90ed20c22084c4a7021204aa3c3c20703fe1552002c78723b200141da436387ba0d8a9dac0f722814ece13681d700460312401c8031bed4ec6697816d19614ebe128825701de02d29d6c4971a3d4eae2a293a98f9a1f629d3c0930f2138de2e48e36a74b0c4c9c352d78096013496b52d381a6339271bc25725a609526b9c66d073e12226afcd5f1c6e35ca9d1c2c103551c1e0a2813d19fd04568ec87070229365e0728d96a74300f401c8256a5a714dc29e92d2a73f038c06a8ce4a73b04e48cf539b884602d26afc1ed03ce357a47bc19911ed4e6606c80e11989001e3828006a72f006403480b4a72b0b449c35393808a010466b4d97811603126c1d3931b2e078c6c1539383e2079c6ba53918c76497a9c7c62124bd4e3609b813d1a2a4e2467f538b8a4a1b0a0bdc32d02f61c4e3898772a713052407e811ca70f14dc29e9360a70b44dc3a75383804202d29c0c5411aa14dfe06f919ea6fb011c0218d10a6f702d4010811ca6f3198433685390a760efc25a5377a3ca4dd62d884cca6e714dc29e9371840206fa758c46709910a5e14b864290a3477c758484f909e2144042441d883a4dbe1f183aca6db0a44103863ea6b700ec9ad536b9042446c19653698a6e14e4037806d0b394d9e4b08280a6cb19849b1c3e70d394d860ff81bea6bf371c6ea84971a354d76145863ea6b703fc0468790a6b314dc29c9357810201fc2ce53558f7e47bc1965353861a1ec426045f78bee113a9a8c7870f5d1dfe3bf87aea69f07e40ec5347833e06ea99ec0ef22ad2d8e33b867516c51f762ba87dd0ad94cee2ad820122594c5e2fd8256946b005c51a522581ce465a26dc6390c6617421fac3f309de136a110c67107e9087e2e7821f044211f2424c467099d191e9128a830c8e4cec5459347262e2a34985884910964d34230845f228a49a454086a5032a15dc2c2863b0a560e4454484e10686182440f933d0d814896323933b151621244259225269b14b40ca819724d21664999c645071e1a92934d145010a166c35252259092212c230845f228a1ffa709c68d1c26118422f92249c27170c2dd852d0c8618f40ca926894bf04a425846478c8e2a0c9598373151e1aa43238a8309fe4cec545930b14f24c5c28a8a8d150a2a041f7860d268e1a349a48a870a624d3453d868105421b3441288232222255c3e79213041211947098a5f0bde0d7414a87ff266609441928027037d384e0d483531c254d363238bf515054d2e30985850c794d26346890ea68b12242138486a4d316648fc5239a3ba138c9344647891e191c9a283730a39191e1b98647091e1472323c4ff26762a2c28b8a8f150219fc9a486a50aee16145449239103d191632385b50c894d2633f8305062a0c7c53d8a7902461b34150921aa68f4c5c54685d30bba178c2f28a8714fe297c2c78459052a191a9a2c517151e1834540481f8a66207a9a1c14b02554d06312843ea67f0534097533d8fae203a99dd33906e62a3a1fac4df07f20fd299cd3170daa2a3299bc475095d359e3758d66855f1a3c15753358bea0952999c6a10d3a496c2bb848926630e7c2a1532f8b0a4642157c6b5055d040e28a8102a65b145419d532ba62e2a32994c0db05020294993d1530e894c962f591a0a647185488753218fd61cc298fc5170da54c7610081c2a62f477c35784f923421b1c2db85d30bf217c41a18a5f150e4c4c53c81a9262e4c6e242848d0cc611cc98cd25b0d414c5e543930b073e4c442a584870faa043c3ab82c9053e0a84339868f14f54c2e9858a870cea19e45468a79262b13e4989c3690d8d4c4633184710d3a4c3e1f283aca6174c2c9038a8ca61b17a42c7855505a21a92985c67714f24c2c54592ff8b1e4bfa985c67714f24aac36a8a8ea61308348f25307833e07525f4c67125ea2fa41a051218bf64482982c66505a94c0e2a88488a60306e42fa8250a5ff0c7c35252fd8876150a97dc5f3085210bc89680f10b2e165404252f984b209540d6821b00594a762fa929c8ec3158c0e587e10ec20baa97bc59b00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x36b2a72d4550c7e162490854dd8c1e5372a71c60f27fd538610a827896cf0d1c5b3461ba7a609e22b7c6950c3615baa6fc5ed23a553763068b82a9b70854a3a85ef0c2e474c6cc82510eb25366100921084d709ac1c854d788b219122b8c6130ae153568f58562a93f0a341bd533584324cd2a00c149025908ce1a8820b04fe08ca372d401293d176e107834b014609fc8f286e50bb5534e10794caa9a3082c13f8230a99f44dc400547d854a0cca9bac2a50d5648aca3e9374a99b17bc31f54cba3ca47a68f486c0a90f184ca4342c38ea60b0aa64c20322f9531e03c829ca98b00fc01c842ea57f4afc40a530185124c029b6c1ff28364db2a61c02702b54ad640a880f24261ed495a5457a21a04c23d3d4570f4d47ee8d291fb0ac552e610592c6a90f17a4a5c5301842a4c02a38c51b290d4dd69ba833292570faca3845ad8b6216b44958332a4570a94a3b422f8baa09fc956922b045d530604693dca27f06a495682c9a27e0b229b5c60d0a264dac6d65385854608340d491e5270a0b22a25c4492895474e14691d28e271c4c0bf54bf8132056a8a0c20701ea4502a5ed1370f9552ee3dd827b0f36190c224927aa973160431f54b78c220fac3f5548d87de5232a5ac5f5231152ce2e28254a96317bc129544988f6512426b54af8bde09529d9c1f7276552b60fb829ca957462413c54a9a5b209e29d0c5cf07ee0fe49d0802ca803170ca0054a78d2619caa52c5eb0d85500623a851b09bd45e6a0085c3293d1a5e34b9178a94744c4149421d8c2e0872a21c617288552861f084b088ef12cc2588477077d527e28d910e86730ce42e8549d82e63892a4dc03f007a156aa4cc693095d525e22c85ed09de52561f9842c8173023c05c549387b64aeaa48c2ad0ce54b4634692d0a56f1a1c95b456d8d1615b2a47c3eb0f9d523630887ce8aeb01340278574a917020c0eb5489833e075aa43c693266d51ee299947aa90b01e49c15233805200ac919540f889a503aa41c3f907ee0ab401681ad05a9520623a8672a8ff145499b53778f6a44dc9bb547d8ede13342d69212a8f71a0c90954798c321a442b754778d5a1ee43df921323de16bc19951ffa3fe207aa3ac03d0072093aa39c0250052056a8b1c5ed22c53bfe82c8eff03023ef2119c0a30bce08ca834c3eb08293a167b78e8502ce41a2a38c5e70f9d51be08293f2a8db05cc0ba9068a0ef3b747ce818720ed51ae10c82a906c20d02110c1851d69087e10f8221068151a63ad82e6a8cf0fb42665465811e02d2a31d32d02b94ebe9d7808d04ad518607780baa8bf405479b816b1fe551763d1844ea20b03c4882545b8136023421645db8bb608caa2cc609076647fc8e3533b8ab64cec0dd5457a3d6471a198c3ed0b661f3c8f787bb0661515614a94538bde190aa28d1990ebd2e7e10b8b9ea89f4b2c097814905ad51361528467125649e2914c5192451512e13d86448a8b177433a8544a3970aa48e5815708ea1e44607544987f200b223dc47b07ee135a8dbc3f3236d454622d9150a88f17bc10c8250a5eb510497a54458bbe14c40d4820b06a21fac3989118a88708542f785d08317183c28980c1031636b2996c47526595106011802702b9495e1f684e324ad4c8613f820b264208caa1fc0a306a239429d5c5d50af24eaca1f521188be4842a1fc5790ac512a63cd91990c0a030494382670c5607142548444a85f0a8c9fd465d8c22197224dc53109354c0e1039302a77f051c9df5353828e4d4a97bc59925ed000e02180029aef14cc6bb43a187a60e82002c047000911460a28450a3ff14248ff439d809e0e72508c3ed142112ee1e684baa85b0f6ca1653ff8a224ffa892c51122494bc609b92f0856303f415847618d0a1d82947c4e7251d46fe28591be8eeb142c3ba481d8b6e2072984c2a52611505630c9414a8530f6ca14477f80961dfa11bc0db046d4ff61fb93fca74707849d1538d828a4e329d9c0e927654db62f7936ca5db04f4976419189fe064240dc50b10354f3e100942ea5e70f9c97953bd82924f3a9ddc3e5277906ae0f081aa9c6f16dc71b481f8c12207a96dc0d125b54b260fe92c8a597053496546cd8a261b323fdc67d0ff5469635691a48fc700ec3f14a7d8c8e29f2983c08b277517060fa93068b7316e42e05109833e442280cc3dd20313e8e01e8fa2a82b1a443ee42ad855a5052a1ec28b171d49ee284927aa2cb1a248b2543b8b220ea2a1cc507099550de92e84caa86b163c8c853e9818218442898dad104a46643cd82670b62111a25fc66309b912ee09d8395092e4fa2030c4bb00c212fa9a8c0f101751c361ef83c2801b4d4425e4003801a0014001870d024950ce021813b0dd550c60758c8aa85f15440df542d83e650ae0a386eaa853051c261542781de4412a12c0e9232d508e3108286a8434fbc37ac6f50325507e078842325b950763108462a83716d42e282508e431d2439054198d1a12e29dac2052769026604d80990ba1505e07b82050c760a729e8c0f127a15056155802ca41f00ac0de440f8bc60fb4271840e8eff052c90743a18efe0e82607c6b5181d504e2d885ab0f3647ac21f86250ac150460748914a81f0fac2075285a4e20a84942540d8d1a201c257540b8a7614e43368661095e50261ef83be98df5024637850919095026287850518e9) (ReplayFast.packedGroup 6 0x8ba399c7330e75074e01581d3077d558e4418351126d55861a98357109d4afe95f86c0aabf1a2498f555d8b32166c042555b82be056c23780232891556640f82c4aaaf0ecc16245758c321a442ba55558cfe554e23394a28adb16142b65161807a4582aa8c1f903a9553e08f92d0aa9b27844ef802caa9714442898c6aaa935524647552188de4f2c2769521090d55262878c7caa8f028c63153cb89da4f2aa90d32d27123ddca9084b100f2460aaa2c7910ac9550e2e191c8aa8302d405d85ef011d4a9607e92a4a98b173c2de94c4a8cf0d7c27d5451a3c651441334c37854a30da957c34f09ce4aba6d4c60b1b51179e106834b0d56519c2f38657066153be1af8c08a0e3143c83852a98a06119ca7792a906662084a9fc5ab1b5954f633f85111b5954ee2bb881ea3571a0c8d554918d66171c1fc9490aa7319f46d65537a23a539aa9ac509099554ce107832ea9b3205c4ab92ac84c318142b181cb0c4e09826d4d4d9039636a41305531840206f2a97c7b52222132c26485a90ca636b28d5c609235550e61f79438a90313a42f19270a683023401651138d6652021b5c36b0d8d1bbe30483b30a661bbc88991b10f2e4d0440f552d86ee30328acc21906c2456247bc04511ed53e635691e8a9cb539426751e98a120fbc8f487710f7653e28a4c3ef22921c5c8de911b29f3133c32d9174a9cb1efc38d818ca91b53543dd547787c20efa8aec53122b950f62f7943ca7d30fcc2778428a5fb0dc43234b6fa2864b045b7515d8bc2457292cc1c524b130f61078c3ca3af03fc0ad43098286064c8eb8308a4cf184c2f7947529c949661d793e8a48713fc8a1522789be148426e51e9841e52328a0c5ef052a0d9ca7c5133a8ee133a887c4e7069e453261ec6a90c1a0fac3e78771104a499c8f24c3b869e47a23d3c7a7094530e62bc881e986f048c4ce4c2f81ee118a614c50523b9308e31b85d09837185498f4bdd8a0649625c2c6030c0a2e125d6d22b099d2cde22c82950b1e1912560c689121d262e049815a93130a54a5742c5a266443c61d8ac11312262c5d68677166e30f436a8c391cb62f741508c1b185e145423784ed1852308c242848729ce0e7c08788251046255c3a982c5060a1a942bb858f244e30da60dc68109fe139c61183ef256253a259bd10f1876262c5d686771582262489984ff0a32145c6148c2f02be308c27392392a2e306c37084f71032409c360836d0bae542461c498b958226248878c3b255630f436a8c3925660c7c3528e5b1852201c2bb858f17ba30dc33a85dd131630bc2768c23090a1b341cf92fc9317139c9214989a266443c61d834306aa0d5c5d68b371312262c9558c3c93171b2c959851c931344cc8878c3b1312262c28b846f09da30f436a8c39052a0c7c3528391090a0f942cd8195032e0212899d133187a26244c5952d093e1a2429585270d42054c8a053d987ce4f62a96c4ed185e54b42848c22aa5b13b461784f718360fb48878c3b0bc62b042709133187a132c370881924e24aac5d65133a266138427684f7185e306c28583ed09961b844138e5b17ba1b346115133a21e30ec89986d5187144ce4c4898b0a56149c0ca819708be49a2887c4f9264a46848ef85b50bf2306ca969133185e443c61e850b185e2b040af84e5207d443e6178c39221e30a42828467166e306c56080a3185e057c272952f1c6218aca309014aa5b13fc8d085f9166e477c60d9325187254b461e85192a2230a46178c2308ce1134560952f89ca54baa96c6cb234217e459b84f924de30dc604834323be16ec9898bad2a6254b428e553188de4ff426e84871eee0204876552f8bce028c50851c988de4722a96c6790d1a1ffc5fa869d060a2f742bb82a1240954ae011802702c509a60fb81a104d20752a94c79b088d23de0f088f6aa4f08fc9a35525825e04a4346910ca3b30f348ec55238486509aa90c4ed279614a4a8fc14f1eed547671e81751e8d44e605185e72271546e010951980f20472161d29706a606a41618814aa2f119c2808292aa2b0f4c1eb840ea57b139495e461b8c2e0854145861b04a954362f6950ca6db0fb43e7429185224db210ec6b5043951b60b3946ca2c71acc8b14a35803e28d2980c3672601539e33f94e6aa2714dc60752d18a2a4b42956c5e1255949ce2f59272a50b19dc94253b7806a4edaa79c28929e548162f092ad035248128f4d1e924f1544627886c30a2e16d42dd950fa63e198c26b51a7841e469ca6c54f98722190c18d94f8aa1b1164321550b8a2e0ceaa82c0812a09542622c95078c2a51522f8c5f12935155e2c08556aa0b01e423154d9854a48d2794c5ef28860854794828b0eb218fc32194d925c54c8e28c9322aa070e5c1d652a9a23646f4954535d8bde185c9ae55018c1a24aa993d32705012b3e2f185dd159d4cc62bb9330a9fb121424383a729f94e860b48f30835b094412a81ad005a4e8404684dca5534aa4267548f8bc6523aa51d4e90a0e528aa7fc123190553f608d8084a9f70a941068332a9f30c7490854f18bde53c2a7bc4ff1b5953d688d91a4a9e30a54127941b29e153ce10a8250a9e3094496a9454a9df47bc41487730dc2119c2818dad0b52133aa6fc45929bd1a562598695203153b69b58c7aa9d74064244546789ca519aa74c60d0a0e36b2a73c60d0a1a)) (q (ReplayFast.packedGroup 6 0xf8c1d684590a5613fca0585c70cda138426b86610b7e16dc9c586d305362f3427384ab0daa31c2255c6610b7e13fc369829b0a1a1b54640423f89fe138429341c7886e10f46e04007873a34cc0e38d510a4236f40038cf90b8e03fc1798ce12392057c11f81871a1d08fe0a7836f0251071e29c853b1b72071c1e383cd0e15073e92f86a0838f34cc0e38db70a3e073c6de41c79a6608fc224800719f20bcc67080d31b72063c29681c70e5a343a0e3c00719f20bcc67080410a7214f4025814925724d6c24784ab198201846da80310f5210d495d87830dfe0ee496d81df04b6071c0eb8d789ad31984336804b009e12d259ec04924fd1cb60038cf90302565a333c13905c25634186872d0ecd0e76336848485e701249c8423f828a36e20e7c00719f200ec0c181851a1e338402593a6800f001caca8d9a822714f429d8039268103ee1379424816707dc1368ee6800f073c8a980b3000e362c1c28d5101f6037c08985b705e6499411f42f3839e454c05980071b160e146a880fb01be044c6df8d8b0b7e16dc31f8627110221f49b29144847f16fc2e4853907ce4e0c18a91452ada1d6443c88551af2072c425411381e203ac6608ce10cce02240524007800e566407dcd330166059c0b58cc1283e36ea003cd33039e1c1429b853d000e330401c808d2592548c6b48da305820e3c6a8813d022603e407d87910096343a003c1cf22a62cf40038ce10112029411181fd05e635a2003cb3d073a073c11f8d69071e354409e800705e708ac1794b3d81b25662394c26f232d0e7615c93871ad20b0417940b39a660e0c6c5956d1af200cc02281cf0e4602cc0f183851aa204f41ce825d19c2096c928439d9b6e18ac1ce924c8ccf14dc29e8223044e476c6b442f38712368a11fc0490406073c29b853d007a4e1c0de92c9059a0ae41118cc11b4605cc00381351a664e9c68740b39b6e14dc29e80e301ae03746c58ce1198202cc964933d1b4635a411193a2839f55b46bc81cf1a1e04d411f8033008a199c373838305e6362a385c3bf1b69199e1e386610cde199c29c8db9079a4de4ac7439d873a36da0e7c1cf0706362a0e7c1cf05e7037c38541cf9af2078c0e780450e8a00cc17987290dcd0bce29b8539078e2cf41798dbe8e5304f4385c3851aa1073e0a681cf1af20114019825b0706362c0f1825d19c204a401080c5019e039c0758d511b6e04f4373839d87ae36e2179d38f0509073e17981ce847f14dc29e805b03c2078c6b48d8b047e4b24acd8cc0839f0b7c6bc80450e521c2c01986610cde199c29c8d0f026a03ec092848f0706362c0f1959f00fa033cac9839d0dce33846da825d0762073aacfd59f070a33840c08d50ab27198433786670a7201f406780eb073a564c373559f991634caacec04503ce1b9aacdcda302e61c740c99599871e3542acbcce100924e446995595860a559aac9cdb7079636d2ac8c26f0116033c062533d81164cf2059c08b0165563e1ce8db4ab1b079417081ccaaf70bf49c0557981a6037c66c4451886a1142ab7c5bf0b6e55ecab795750c7d55be330956d0d3e0dd49c0556d862a28ea9c1c077270555a629c853d03ee07629c8c03b0a7a14ec04980ff00594e0e29b85b70a7201d4033859ca70314e429e935983f607625b4c37116d14b3e6d38bd517660d3c5524da79b4e0d541a38c429b4f2c341a48ac69a3f342468f855f1a210a6e14d95669b0f096c1bd4d6bab1a29da14dc29b1331327e64f8d529acb080c2e3866d0b6e10b424380ef22f9358e6b183db07b2372a6b1d2cf1bad33761e783cd1bad107629b853b083932a66e8855f1af9327e6a4855f1ab92cf61ea83db1b7128ee29c853d269d25be9c08d5c8daf496c27b938285370df414d44918b6e468214dc383063e4dcc29b85390536497c1f393692ae6081c9ac87890b9216dc362825109221b5c6c38da71aca18ac64e956d17a51b5e29b8c9f167a35ac6b1862b194d124618f866d0b9219bc1a08f7709110a6e29c95690a7a081c0ec85770b6e1884ab7939109220c9c14d95852af11246ab486610cda14dc29c804b0092013c421896f1476293425a89ed14160ecc6548dc11af6338c6e18d1107ae072406b84912866337441686750dad55be2cc85392ad214f410381d92ade563cac895690a72012c4b78a4d121a4de40e58a0b1afe342424b8d7aab2314dc29d85990b7e54341d685b70c861184103866d22fa1222ac7c5bf0b6e190c23085c90eb20c9c1be9578a72314dc29c83e7272155e636292f69a1b081c33085370a72497c6869578ab1b56346218357158d56361a6834b1619562e39c8234a78b4f148ab55899a42561e0b38cec83fb14dc29e81fcab0b16fc2db83890c85327e59e8c9f17a92cf659e8353069a2ecaac1d345075956060fd81d6aaff34946948227196155f60f581ef1ac555ee29c853d05320a340eb55798b7e16dc321553587de54d297cc36707210c2e8c3830aa24710841d640ad8f2216dc29d92f9015a448a22ec03f0a6e14ec1f1845d062d55de27b83aca7034e046a34c9f993e06a45af46f58dea029a8ddc4e1237555d60fd8ee6aae714dc29c957180fa01ec2ce556f8a7214eca3b423f8a6e14f411f81fd83fa06f2ab6c1a916b955ae3368486a74f04149d35569862a559e33086a0aacb198434f422f8416) (ReplayFast.packedGroup 6 0x148c3924205875e198433682050922052c29184ae8da7043c2434491847e32bc1f18cc726f21c2a102c23f1961030e1f280c301a20354102823f199632ea061c5370a760f941d683fd01861bdc9f78d17040b14dc29d83e5075a02f4662842719c221949dc820503f612446c7825d1af9030e29d853707ca0eb405e8d110da6030c0448d170921030e05e86d31a2214dc29d83e5075a0ff402080c30e061c043a59153014e124411f8cbb1a521884142956f03c632da694c53707ca14e42ce925f03be080465e8cb5006a343c6634d178cc214dc29c8459039d124629b853b07ca0eb42df85c9198a109c4328ce1150212449dc4d1184b655d46808d7d04ba1b4c6c74ccb8a6e14e46654d018a6e14ec1f283ad08b23402687c3cd2855340629b83e50cc214e40e747f58a6e14e429d8d5507c6107411f83ad19660ff4018808901a2029c37b86f30dfe030c12d87f52aea352412e8d4b199718ec8e147f59aba069c6ab41ab85ee28ea0d3c3cf008219b4a1684871a9a4e546a381ed2866341c07e93f2822b000c22481ab022a001c6ac83af0a6e14ec3fa81a7188f0f94abb47f59aae0ebc330866d1a0e12d4385c49715b1069e29c8adf0a6e2b7433085bf0b6e357464f857915c2190435182f72ad104560d58003000e04540d38ccb1bb20ebc330866d1ba612bc2498ad8834f120c3858998822b001c00181ab075e112408a81a70a421c96330866d095e052c2afcc6715b1069e29c8adf0a6e2b742df85c70b6e14ec21683ad07ca1bf46ed4115817a001c432803f013a1c94ab58007017a1124432803f013a1c942af80f901ae010469d852114d214dc56e83af0cc219b429e84af15b2124c680811503be069c0de8d708e4b0ebc330866d01fa12d456c84831ba6125c68b455f90ca001c01f809d0a6e2b748978ae30bba19d42af87250f0220543608343023238da392c53715ba44bc57186750bba14e456f85bf0b6e1c922afc53715ba44bc57186750bba14e456f85bf0b6e157c1a186c1102e255c392c5430aee1bf22afc5c90cde16dc71b8255071e0b5a0d5c3cb0006157c27085c70b7e112400385370b6e14e429d8add15be06ac21683ad15920f942058ccd0dfb15e431e8ae08357001c27085c70796035c020866d01da1bf426e8adb0e4a338443288630cda121c0d58d3a8e4b2b2405d84e3225e2b8a0d5c0ed007e0ff41d3844f27721e7c0ef87250dd650cc0a38d051a5a4e249ca87f522de0ae41678d251a52349c69782250355157e690855f0dfb21949ad84e12ad5157e06b8cb30112102c053945d0df912460fd82788007000c2488d20897314e480c44918006124465880070972120c67681730abd12e629c9019188e0f8c2db85c7085a1b0c33685c709ba34d469b8d3d086a12e2623c539203219b402080bd007e121c623806d03be027407e8d3b196234d468283cd0062034467cc13b19e3125c95d4c478cda121c2db85c70a6e14ec1d6842d01ea14e480c803f0efe33c4623494d85c22532678c0411a7632c469a8d3d1a0a0f3401880d102f204ec24b8d2f059e0b4c6968d2503d64aea670c03f0cda14dc29d808100fe01ac03c8ce1075912462488ccb000d3386a7e8c4699972664636c6610b7e14dc2db853907ca1b4c8bf81ce988f19b41d38487029e4f1c08e44b98972312c2738c46897313942748c728923001c11f84910971157e1c08d2e89731984003870b0d3912462418526847f14dc29d83e32245000e0038539047e000c2af8491011a4f4480c8ccb0cc21244396866d0a72001c80c84b918d24fe48978c6d0a72001c80c8c6698db171c33684d718ca31b42738dd9030e345a248c66d090e001c29c841d20321244665c1c7168b373421a8dc68923001c29c90190cda1984257814b18ce13842488b4498cf33049af4b458b9216dc6368c6706ae0d0c5a2838704a933066608493092a3442660cdc3093a34520a5c14b2571319e29b8c6718da177433a86c1102e255c2a185771331157e001823f000e33c42af852c98d314dc29d808d084e491c9ef472d80960414089455f8a6e14ec1f1841d075a3564210855e800708fc003866d00061074243455f82ea32ca001c23f000619b42af46d38cc20e3c350455f8a42121a001cd551aae0f5c11f8cf102821b4c06b80070cc219b429b85392032354c21a855f0226041425a8d07092e319c634870b1aba327c2be80030d460b7c51d470b8cda14dc29d83e52b05157e003823f19e214dc29d8cb302ea3564abb829b87ca266211fc007007e198429b85b70a7603fc241823f0536157c6ac86d30f224d6ca2d8cb3075a05e41f28d4f27821a8a369cd551aae012c0278d691a0e36246a9455f8cc2053c255d2a71eed0a6e24180410a6e14e429d83e3075a0ff42109019053637546ec8ccb1ab6371c018808901a205e40a783cd1b623ddc9e082d31b4235c40a381eb0dd61bdc11b838d1b290a6e3308523196635640bc8d4f27821a8211fc007090608fc6ac84ab0a6e14ec1f183ad09fe374c29c90192816371421e84930cc216fc2db938b08b21b4c6368c6b0daa0a6a255c4830a7240640e3866d09fe198429c9019095e03fc01f85370b6e14f429d8d591ba637140a784931eee31a44e6879128b60eb404183e51bb6157c6c081d90626559211fc4ff09c2001c29b853b047e))) (q (q (ReplayFast.packedGroup 6 0x3512056c007090602ae055866d090e000c056803101b205bc0b68dd31a7a36bc0a282f3278233a46cf80410292376c1ed81f30dd9052600180ab02de19b4003870307c6121c69e82f319d202240b68daf2782367c06c85370a760eb41fe8ccb033a071c6c98d812afa35bc12e8227264e08da056c0ab0cda001c38183e3090e08fc0018539198e33240a28171196232fc17993c1195632f402080d32aca332c0e382052afa1bb41e69019198502ae381800707c602ac29b86610a72073c00383e30a6e14ec22c83ac815714dc29d80070e060f8c1d6845b029219840558a3b0d4502ae0fe866d000e1c0c1f184870a6e14ec1d6823f015632ec260819a8157360c001823f0de6052405681450a6e14ec003870307c60eb41fe866d090e00fc29c853d00624a949bc915b0da6124437380ab22a6088c05393ef010e080c3c8811901fe0704abf42038a6e14f40368049037a12ba0fec149015a08fc29b85392ad2080c025804f1ad221e4439886b1a3e027424b857d03fa330a101c66d000e1c0c1f184870cc2532435141fd829255a400180ad028a14dc29d80070e060f8c1d683fd0cda121c11f853900620364952937922b61b4c24886e70156454c11193ef03fa12bc179877e8293001c38183e30a6e14ec1d6803f0292080c22d8256840705243368703090e012c00d806b25ae080c9ca82f084af198418b86a283f31984ab686a2833717242df827b04f214dc29c8ccd195632dc12e8a87151215e422c8a8a8293000c056866d000e1c0c1f18487047e19842df85c919961bcc0ce81f904f2052465b8cab19760974425845d0d4105269c9800707c6332c29b853b075a0ff429c8031033635d466c93ef02921bdc22e8d8503ca343c80c8d8c83f30dd48f0419d809a095a0cdc003028a14dc29d800707c60eb41fe819b2842335a0cdc5c90b7e001c1f18ccb04f215dc16f85370a760eb41fe81e303f24fbc12e86f7150e29f4985872b039a06640cd819d066652f42a441f985be14dc29d800707c60eb400186610cde052422e8cdb06064e2415c8308829311649b440ad8a6e14ec003870307c60eb41fe866d090e08fc00185bf0b92331c42886f70df61d943a581f91996364417e8ce7029202b40268759109609746bf41498302052217ec66d05fa121a14dc2070f1105269528d14815b1c0c00383e31996364412b8d7f03c6000c11f8cc701b219b4243803f0cc219bc29b853d05be117414d83030e024e2407e81492a62071c0564257a7021174ab341f98cda001c38183e3090e14dc29d83ad07fa08fc663800301b221448a984b90062375c0fc86d3259a35fc12b959c90a34fbc4284257998e17242db8539271a0a6c167939504ae36ac6b6822b14e107e6381823f198e12e46eb8dc3000614dc29d800707c60eb41fe866d090e07e4428cce705fb0bcc69d41f981b200c429c853d27de1bdc0fc81d903020bf468a41f983be07e414d92e4897312e400347038e06000a3faccb5272a32f23bfcd450a7234ec6928d05006a07b402192bb091e125c8ad8d348e4b19e489f472187ae113c90084bc8e07063c297423f800e000c0c7823f0a5d11761f285370a72117492f47019ada089c380830d1b391c0629b85392846497a375c1930e420a02178c00301a614e400383e326f2456c369855f26fa08fc10282f1199a331c6578cc3196a125c0f692ba85e3001c11f82050006034c29b853b07c60eb41fe803f0a7214f49f786f70dd6077c6af804d03b2021407b81812afa0bc468546fd995613061798cb0840714e400383e326f2456c369937d0a6e14ec1d683fd0cda121c11f8003007e14f49ca8205095e012407582f3005a45f404381df04061304379c0df01b232ea260c55f09811b4e66e8dc307b637222afc145026e3452260c6e722a6029c65844af840a4df46758ce719aa32ac6688ce307b605140f680d919e1124602380451af50a6e0a281431b39081601a80311969045607092d2813b375c9d68dc88007000c003809d19a6045420e866d090e0bcc69041dd840e45f20e3c2d326e504564cc85370a760f941d683fd10a2355402486610b7e16dc29c8d570d420f5c92f86210c8603a46b292f7084e04cc65984c301ba480a061c5370a76311a04ec0071332340414d85370a760eb427b81dd0a4d000e0038003013a030c0038115053614e480c81c7168a07760ee86610a6e14e40e7899883bb16dc2df8c6d0c79069e0f1822904ba4ca208ac0070a6e14ec08a40c38a72406429b853b1aa610d46aa83e3083a08fc1d68cb307fa4fbc37b87ad2ad6355c1e680c31a0e125c09d84c081871cac65980d1006201040d392a51aba0b7c665957b1a96352412e81e3039a343c0cc8d4d272a351a04ec003000e027406184b91aa5030e00385370a76030c08ac3e3075a345c4cc40c3800e030c1f2803f0cc2219468686a0818712e46e485bf0a6e16dc29c81dc813b000c00385bf0a6e16dc29c81150fea030c04e8dd103bb2b7c37e8adc813b02740ee8385070e36120eec09d040a14dc29d83e3075a0ff49f786f701a200c41d7803f03ba1dfc25741dd8082077c68783871b21027610285370a760f8c1d683fd27de1bcc37f92db04b602f412e841d075e19b4369823f007e14e429e8491095e012c04e80fd19ea0bf40ee44af87c64de4291855e8923) (ReplayFast.packedGroup 6 0x45da0fbc03d007e17a42ad41c188de00ec01f81c083af14c490a41d386f200fc01d87ed14123b7c24484e109da13dc27c8671111228944e28a5b0bc630a4370881924e21db449e41cf845242120e0c4f5091506ae01d80391ac106762f1925683370fb48a6412ba6aa1322089c351270903a62f9949a81cb1a64153911281870a24a3a409d8bd6468a032c5110a26273202ec04500824bac7da8ec1013a01940958e230336030c2f685f31f46044c7d48fef01ca3efc11388c3116e01742a08fe5083e3f62072c0e92959030e04e92eb01ca17a4061819d1fca01147da819b013a03942f48fa31f5204ac7118409114626bc11385411f7e18dc7f7419d808a3ed40cd809d01ca17a47d18fa90256388c97583df0c7218d4a818fbf1fde3f641138541116d03960208ec125d603947f280eb230503960728fef00ba0672072c0e5033604ac7118065013a010476080451f6a07ec2a6854f1fb23ea420488a3044e3efc074829c833b066c0958e23118626ec051887e81cb066c0958e23008a3ed49758fa302263ea47f7805d146226ec2a080e52a063f620cdc12b1c4602740228fb525d617ec2f785f502263fbc0cd83df01ca3f9402e89ba833702742fa85ef0bf6010476092eb2a063f640cd8fe501d6118a0cdd2eb008a3ed404e85ef0bea044c7f785fb0256388c02e8409137504ae03280411b2e3b02089c1fb07c215a42ce40e587be0f747f284091fb1030e7ec80ad87ba540a04ec0411d8201147da827500823b0404e80eb1fca039471180e91f7e01ec0228fb525d602b40ea81db0b8206842b585691f52094c7f78641044e017446140ad80823b0404e807b00fa01147da92eb1a3a02b40e981d722f602ce04b80cc815b01045f78ec0813b4bac0208ec11a3a01147da80650139017602e86291f7d027606280250046025404b917b29160efa032c0411d82011413a8fb480bb010476080451f6a4bac68e8d1b00ba18840228fb500823b0413681f701d20a7497585fb0c4a460c7f2405d84da4ecc2b5941080b7097414040598c520f64926400d8daa2b0a002c003073e19b400281ab022a0014006805b0b6e171c001839f019e016401080b509ee10a202cc14f0cde14dc29e8059023a0174964838d05a9016e002800d00b601641c7805da73e336406b8d8e80b74e54002800d019e1724010838b071e20da002c05d001a0014001839f0a6e14e429e809d1aaa01940898059009a013c66980d51a964b2402d896f193e28aa032c003000a003404e8d55283e03fc1cf8064813b001406780d701c6334c3948d4a80bb00146904059807214f429d8b3c801b030c06e800500060e7c330866d001a12d4259805f02563552006c0c301b603440028003073e19b40cd819d00b2017400681ab1a0d017600185391aae339c6c885230a4a016c0598c671ba64b342068c5280b3000c1cf85c70b6e10bc292809d1a95003606d80d1000a016402e8003015a334c6a58d5300b602cc1ca8497193e00341db41ab8a4a12120cec0c301a2037467280cf191634da0cdc5390a760f120a4c003073e19b4095c5210909030e06181159ae6000a07cc4970741030e0618cc501ae1bf2061c005196602b629280ab80060e7c1ce400581b202ac00280d319564e6413791e0815702ac0029591022902ae002809d80b62662032c66d0915018e34082a52551017e29c853b2811016e1f38cca800f0e541da40058de64b64abc4003800e02ac0619565000a000c6eb806503ce35fc9d28a3a80070014ab280032ada14dc29e8d832592357a001c00500c6079c0569565000607e402d8d831a12349c0c080fb19ad016e02f805b03be14dc29e81ab19ea32dc6af9387037a0ae411193e480c702b4002805f00b6077cab280030a6e14f468180f9270e06f415c82cd044636cc0b4806327c63332031c0ad1a06000c0559565000a001c07c9387059a36cc0b485370a7a14ec21392c9075a360c1ee8a3b00c60bdc04e40f9aada357a032cdd703da35b2002c0070156120c0028007015634ec0328c69198d01960028003000e02ac20e8d630e0e33fc6e580e12aca12e40ce80330dce1c1497892ed1a2a03e49f94005aaca001c055841d1ac612e4001800507fa0194095819d028a0c140e086ec825702ac003841d1ac6559425c853b0a6e00141fe848300ca0eb4040807d033a000c0a28c69016a00846768033257634d4247849702563412032c007083a000c08a93d32731001600380ab083a000c0cd80ab000e10746b19565029212e4002819d0006051418281cf03fa070403287a30406120c67d4203883a120c67e8ced08a610d43148ccf01f633da0fec007083a120c2138cfd19f610d49e98cce839f02ac003841d1ac6559425c819d0006051401986ec838300cc01a80310fea32b20cec49103564df2002c003028a001c20e8005033a0704227879f038f1eb426141c1891e001c20e8dc1092e344c0a692b91a6d0676003841d0006066e06781152732022c9ef4005828a12f43d48783000a038406f81151b82363c1dc80b31951001625e87af0e4200146e04149800e14e480c8003028a001c055841d029233346e880e11ac6372402380310dce1c14ab284832576340c247809d25da053407c812a829337240238003000e02ac20e8dd101c205146b184831a0600cc95d809d0e5a)) (q (ReplayFast.packedGroup 6 0x175c938888882c7119c9ba4067825a24f40748067093d01ce03b801701d20efc039801306ee146452f40e98186005400b807706ee058ca0a40678186234c0178933123a03040088071018a01d403b859d035603a414e82371232118c2268efc805f080c096807300e200fc03a807702ca154c03385ed0bde00bc16f83770352296c46691fd138a1a9c10583330c164cbc525402f8406019c2f785ed007e154c0b2802f025a030c0398071002a01d403b81d524760db41b9890b14b623348fe89c5047e292a0d4c12d0186242c1bb88d682cb04b449e837700ea030c00a81d511a601c4008916506e60592017c12d018601c4008801500ea00bc49e88d306ee45941b981d502cb48ec0628164805f080c03385ed007e154c01c803d0e6e04b40d4802f04de296c4638373068a264a137c12d05ee0d4c44d8373119906a601c803d0e6e04b41bb88cd147227140d4943f111100be10180670bda00fc2a98039007a1cdc061801500ea075491d802f12ce235c44b89551286256c11fc6a70416182c199402f80ea030c00a81d5247600fc2a98039007a1cdc101802f120a231c5198a450396488a017c2a100ea030c00a81d5247600fc2a98039007a1cdc310812d0d4e00bc466888d047e22d41b981cb0eba41f42a090a2805f01d4061801503aa00fc2a9812d00e601c401c803d00ee00bc8fe826f11ea0dcc0e589851cb241f411381f8805f00f403a80c3002a07540d4907d008a00e4728803f211600ec7aa8677054201cc038802f0026004406281291dc6421c7d280d1060a0e1409a9205058641241ea81e702ea359a0fec1671c4d07e61078da883ef072c8d541c18d560cc20b1c77b0a320ef2096c12d02c600ec01f81c10fda280a0e0c163025a27940e089bf03fa29440fb8a330bbe07e40618905007200f4286829f118e1cdc3fb8343187a264a14fc163025a27940e089bf03fa29440fc80c3120a183c354820b125608ce41294e683f314c42998a3305e629120e0c12d02c607f40fc8a5082c707f40b19325225e23020b1c5f10382058c9928a2e8383477c99289b882c7178429881c10466082c30786a900e601c403a807702c621f4436927322da0fb4427834306be1f3c42c87711001058e2f08531038208cc105860f0d52058c14f83ed0f9e1eec2f382cd126646d448942cda4e625b44c7429f943249cc4924163a3be0704105860f0d5206a4a22835122320fb439894cf02c508ce061932511fd07f609680c303fa080c48241fd840607f401d803f09120e0c40341fd825a18043548039007a08cc4df80e9146614c42ea82cd06860a7c463836703fa17ec49b899304a6200410794c50ee213bc3e78a1f07de279214fc12d046626fc0748a33059a088c13f829e859b00e401e824f118e09fc166896d126e558c9fa42cd9106004c00889930696056c808429f825a0a7c1958936853f0ae41b6812d11060cdc1c0803b09ee517a119c12d053e24dc2ec86010d5208cc46381ab28ea28cc1a1835d0a62264c10788010ee21f3c1f589e4846704b444189370bb218043548039007a00fc13f95630466028c39c8e4f1972399499087f903520ffc3168a330aee156214fc12d007600f44b6876d063e264c14f888305ba0d9c2ed88c6846f24cc13f8890825b1b5409641fd807200f410c835d262d04b601d803f025a07f419589330cee0bf42448edf054208dc43e846509c22864166948083fb0cac09680c3007600fc18481f7071a07f4469888d06a61fb411b8306871b1adc2f7806683fb01cc038803b007e01d403b838d11221fb411b89212ac207f4492438d8bc61aa401d803f071a22d429887ed1dbe122445584e11cb6211c232867f250a225a1c6c60f0d5201cc038803b007e01d403b820b06a60ccc3f6823713ea07f4507433386a6178c29881a9071a44541ce9297102e490419987ce873b1004206958b0b650e361a985e30f961f543c087eb0e72205411a8405252d0cce2018234861319d433b8332860f23a40fe88ee85e3184c2b6412d825a1adc18382f100cd04b61958309025a0c1e4dc84f71dbd04b603a80c3002a0b7c0ea86b700e600ec01c8013002e00f401f80772476154c03385ed11c224644d689b30fda183c1a981a9039604b44d183c11c9a3e847a9907d093641fc1c0830707624bc4821433383ee24a2184c6b705fa019c2f68e5b12850bf672d895e85e717a417942f7807600f41a18439130d0bce01e803f0aad0bc62f685ef11410b3603a80c3002a0b7c0ea86810d52205495a929503ae141c4ef826f807e154c91d8a2884db0a840eb41d381d226e20d5c03d007e3b920b1c039007a269c4c0835f287d030e137803f00761fb41ba81d31dbe1224101823709ee138423286710eda058c4b38a03126e287c4df82a107da140c26387bf23de06ac46380c306ba4fec4c941ab8eda48b449b4163807e00ec24486710eda201c11b826f002600441b8837d070a058c0d5835704d909be01f803b0fda0dd40e986a900e601c403a807710a621a476f8489040608dc27b84e108ca19c4331888310da217c3b6869d0daa0fb4281884f10fa131c15086770b0a1ee494a887684db0d0c06189871135095e34585850d3908fe460923b117908de01d803f08de13b4245420588de13b426e4203807e00ec27c848c83fb140c91c41f989ee) (ReplayFast.packedGroup 6 0x4401640858022021220ec60f07490ee65348a7123fe29b2185c6650d41080e06094e480e30e0403880a9a24e19949534071870a0e1c1c080ff029e1ffc20e815b02ba0dbc1b88373067a0b540548071040619140cb8011031e55744f6894911ca538c4e640a981fe10740ad837106de0e041c2833d05aa0dcc0ae8387057202a4038d4c109e601c206bc1cb080502a62e092250ffe052c0a782030c8a02a402380d707720f2c21a8eb51dee37a4776830b03ca0c3c20fc76903550ee602390af1f76425c7348efd03ca04e4170803101a2431c1e6918e81af188406b83b9084e107c06a80db1be1109e0f181ef213d107e310841f1cee434c0188229050e43843a383cd2865107e008858f0c4204e418787670e920a1c1119531003a065caae43b99f8638747e781ef0062036c11482871fc20ee43a340d7808e038c1e5843501ae10bc2138eb71bbe107c0a38ebc885f078c0f78eee884f0c2c023841f1bce37ac1708df3092e4d4a20fc0310452467a185c13b02723c2a06bceb91e0a37b477881ef027200c45d540a98b8248ec3ff82030c8a16641e192250296188406b84270616038c0548fcd1cfe4294868804300620b8409c881121d50c2e87484271e2e3f6c06a830a8407053c07f82030d490c2e74790d9045204e439e8286840700442c780f50c6a557420f801d2a6102a691d86210892038c322859907860c2c21b80a91fbe386c7d784d104ba3f740bc86468153109c02080e3015239d472e813905c2097410188d5249902a611480a8884f078c0f7909c81530224018804101c60a1c3a3874522a602a42259433233e04e486d430b9dea3c1c6f78ebb03c60b84114830a81af48ec3ff814b089e19142178599084e0f0c06b8efa889f00443ff814b029e03d429186a52aba4584862806514163ee424a90c0885f191485f85990785109e91d84490c8a16641e190ad212a3ee473381e5008a0b8409c80311022430220ec385070e0e04011808d083a17a42f7842f084d10e611482251ca510bea9886a4883b008c07f841f084e10743524427a60a1a8220fc255043608640ad441d8b1e54c220cc6752325101635894a6880746ac200d1b929cd0ffe0ed925503f61a921efc5310cf20a8444e43dd8cda198c334945687ab052c158c46d05610f0614a926680b7035402d41138cf2044a00ac2a300290ee60238d0e876f079433343b58a2a54821d8c03511ed0e9633f8bdc858719dc16143a18bde186a1cec5e10e4901ce2268072800f0f24003439b83c24fb21c6c601170909a6236826880bb010c02e433382a21a92198c29506ba511a195c1e9276d026604c916886130a2ca6d43078d52540217ec5d9281d0bde169952685e70dc40ad42ef8482509a166c35706a62a9214fc011075611cc25b83f1015e10ba14ec61723a60a342de875884fb078c4b0805a84df048c1d98fde84d3013c025868d096908fe027804b08ea506211bcfdf086a3f92084c14d02120bbc094812f095a4432101c3cb07ae3a4201dc5ed05e248ec29c85b9246e4d2c01d82690736136a045c08b27b907f6008914483f300449ec41d38baa175c60241ad872a0f241d141ab8062037437441a9a7a24e6c2464165a6a202d4122808e825b0234268815c81d311b413e40c58ac21f6c21f40c38022198c34e8807040e2e4203bc46f279601d6a8f848680e70fac301843e80e30044046915f27f203b496e85fb031e121c24280ff029e0e7c1d383a508320eac897815b02ba0474001821906e245c41ae82af265a303c154831f05aa4aac2fe83870cf61a2c0d181b30d4a06b42bb807100e629748fe8a4d13da282c2a293a9103d01ce0c5894903164ffc4e64071921a23ac9ff88d880cf0234a3192dc807f17a42c78554807b0044025866a807717b430984570b0e18f201ccff303fa3cda008c32b002100be0518e25002f38340c08de0802b19dc01f401180ce0044150812d06e600e4017820300ea01dc0748073093e3b7c276859d09ee269c01e89bf12e6268c42f8501251d004e1a485a103f21dc431394d4802304b41b983770022019c10180c312ce235c49f86770bae0a8c1a4820f1dc2532a008c12d005e0ddc4af80c3005e23fc09680710aee031451f81cb0d0a080c528803b145e177435380150022004c00b954d00ce0dcc4c7820f0dbe1682062c0c3002a01d4a3c837703a901c6017812d01d228fc03a803b00ee167400b83bf002a0044009954d018623fc03880c500e627f41d980c11e3900fe1a494d2807700e401781d2807300e409680e9007600f6033820313ca04b407481ab114e0d4c4ed85330cee1a9c00a803f0d124cec03985b513960dcc98f868306ee25dc4e8944d128d00ee017812d00ea01dc2ce849e807301c403b802f07fa118c09680c30072005c01e8075007623fc2268165053a223403980e9077a23a447d83b31d1e424411390be82cb05946f2812c82cb00e401e837d0706093a01dc07100ee00bc1fe84630022030c0628067007600f40b280c11dd23aa416082bf1e260df47844165818200bc101844d14a2178c03386770d4e184400880710186031401f8165131e0a8c1a4820f0b42532c3b8840719be523a0b2c373025b04b44f58165101e1ed4096803b007e3b7c27084ed144a545c3f68a0882cb04b40178a5500ce3b84101812d14b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c481837914b21ffc22087fa859300d40198305063e156449a41f782fe044c0fb89bd05920d941d3837512c90e9e164837914b2537c52785790baa13343e587d70ff619f43ea87572222255c30386a90a6636b41d389352566110650083b313c50e9e1d78035006619e415087ef058e1264182940d14010d9608982c929be293c1bc8a590cfa175426687cb2222181ca7b42c992060d9450e82c909fe0e9c52c8441149e175426687cb22222022220c45912060d9450e82c9074e296433e84ff258220944f18957143a1aac01a803707de14748ae92b3118a24d414a86790c8a15dc2a443a78a32278c500868328b2072c1bb89648593240c1b28a1d0d5614cc1648a5922ca278c1b98a4f132217548f442c99206210401a82c914024acc49a867917ea25949d58a4f08b212ba164c2c912050d962b48a59265a2804164c80b104a47ac4f18403103e072c2bb919112c907de16483650bba15b43e587d702fe00dc00184f71cb60e9c22084590a5e065c0ca849b04d220ec418883503ee20e2220c0370006177433a856d0f9613dc1d387d50eae1f5c29f8441106223f427e86a10d121b5448443a781020e9c242848d0cd2198c953924e8883396c01a803308821a94182831f09fa20cc41a855985420b1a27ec327064a117425e852e888305fc2bb925f0ac61a844ae86890daa25aa1b2c2c911be17742b687cb0fae44440bf8e5b1282158c2bb849f1b4a270c40589a0859305fc16483791386181c33e85dd0ada1f2c8888dad0a26266a164c3790bba15b43c088150f9605fca6f82c90af2294c2208a1706ca13f420c4365a9be0d92220d4df265a27ec88894e713b90b26a6f83790bba15b43e587d70882294c164855914464cb45038c3913d10b2616488868ab317742b68781102a106427388868883537c2ee856d0f0220543e587d70daa0d9420c8441142e13f6273887a88834cb44fd881f13b90d9643d834f06c90e761a6836586e22632164c34f03830dc44cb41138592044c0e09207141907060898365225e14cc27c932523423024a77926f0ba60d0c4c188b3145a21c410685ff03810d968ef92071355044e89791df0226177c2f0889e82270b248978031006e044c1b28845115e4af43c78781264a4c542ac436582260b240198c0906860da41af844106ca248c4bf932505460e7450b4365806a00dc27291390f020d942a584fd1221110629f93250b49044e89791df10ba227c604803306d20d7c48b811312e10b2689791df006613c4a88926f2626529436186c70b76174c1a1835f232a0b242208971122e26ac2be89b6859300d4019888f1166226433c82a305920d92220c0330b4a16cc2ad84411276294c2be8a368b6700cc4bc89f3123e15f44fd439d8af20e722d2c03310f6215c42688710afb15e4151839c8ab7181c3548533006a110410691190e6a1cc43c087eb07d627542acc3651262133601a80370af2151a220c911130626341b285790f961f5c40f897482ff1104521817f142621d42668a4909e2529436386c3147a16ec2fc8601232a22ec4fb867f239213fc89d835f058913360bf8a1308825444521417f8882290c0bf887509ca477c4d8417f82fe21d21b2c035006e19e42a5417f8882290c0bf8247868630220bfc0310066091c2d285a306ca0b140bf870f0f6a44dc266865b23c90d9612383651176110452185e1228e289a1b2c2470ba6110452183650d8913f6327864d006200cc0bf93770e1d091e123864d006200dc27e89b107da10543c587b5099913f622091df1485091e2208a43006200d401b803302fe1c444ab86c90a964af451389b109f613f41d5911f1d1a3dd481682d31eee01e4123444193b200c401b8559147a175c30186d514920de447c80c10ab626c422683eb08221e2c3ca8443088249ec28783af142651c44fb455b8ab228f436a8a4906f2156c43a84e7142615a628b922e8ab723e42b488750ab600c401987132a6515a643a834f0ab70dcc16245598b6615f42ad85f113b2179c2f58a270ab222ec2b494548be700c401b90688bd7179c41e8031006a17a42c781b523a617ac45d88f904f6082c118455b8b661e3c2ad878a8be316cc2fe457d8b6615f42fe8031006a17cc45d8235041623e4a6f85f1136117f639a87310ab71e042ad45f389c2276441e85ef052a06d4513856d0fa61e4c2f585e728aa170c2f889b1085a02c400881950a5d17c627488748bcf00c401b844908b2179a2f5c031006e1914a6b84490bcf48844d841b5852a00fc2c781b50c8a12dc2edc3270d4916ce2ee85e50bc6289c45d8b37136115f62be8817101e255c2add1110ada289c4ec8ac1149250d42ad457d8d82106433b8a2725fe24b22b6c035006e19d42a5456b806200d4a6845698c2a29244ec8035006e177433a854b0f96444443a834f058a0dbc2adc6cd12b115661ab88748aaf43fc2048e9280230044aae4555802255122a6c01129211506008955a8a7700448a044f5802253f210fc011043d13ce008944889830044a4144bd8022454225cc011239512de0089210855b004415644af80224d32256c0112769126e008926889230044709448b80222fa223ec01125f51176008926288af004440e428f80220a3a18bc011062d113e00891f88897004488543f180220fc2217c011096d109e008847c805b) (ReplayFast.packedGroup 6 0xb1c133820316a5099e1bb826716510b9606680cb004601ec0ea42c78a2e2d32133c60b03960dcc5a38b350182083c13394f50e7502fe1bc8b1306e62cd43bd80bf16a5080e3bd8b4709fe14641f78b4908ce0ddc594812306f2080c589424794de142c12392af16ad091e8ef8b4307da139426586e1048e0b1a130c3f70a9902fe305820f116622dc1bb8b290d0a072c15291750ee21dbc8cc91eb242e099c8d7856304c2471c17282eb017e07c41e7939c880338540c08de887770d7c36343a789e24c4a1cec201040e0b621c7c2a303ad023e04793ea86cb18ac071845286c316ec2e1841b011e4f7202cc1f100b10cb634583ba858f209c3b9832d0cb60b1a197c6072a710b1e095832f0caa54fa0fac1f5291107460e885890d2d0a7e227864283730d840dc42858d564db20dcc1b9224208642fa93af28d506be0d7829f090908d6190917c84630f8c0fbc0f108c5076e046815a83830f8c231417f89da145c03bc0772279044e3448c1a80af0ecc838405182fe044c028805714b20de4344890325561a7435089350aee0c1418a828512c9015e0bf811300a2015c50086070cfa076c8c886a512ca0c1418f81c11269076e02b8a010aee076c350868f12ca181c24c882523d60d920edc6070cfa0c1418f8315126a25940e0c2a10246486c24c40578d1a4acc6d286a1126a15dc182831512ca015c41186cd13c5015e150867d242e0b9c08f846d1aed01460fb8051046205fc02b849f146e07046d28a068383175c8c8896b0382482c35289c3046a1d543cd89e90766143c03941c183820a84484893b03964a74465856b0e661fa202bc23102fe15dc02b8a3713aa076c4f991ff141a099628b95432abd076e1bc88f325660ddc493895306e6004c4c1405780ae27a42cb85770bae05fc2ff8e5b12d61a140ed81c104ca207c2b08a07075e1ffc1f49245046a288c4e187550d921102132c7d90fbe1d448f882350ffe281c1d991ff0a1e288c03992491385076e4b589e90aee05fc2ff8621006e242430f81db0182072c2b182650fc209ec13f86e31196099c2fa8209041e265c8d9835d25c609542a892d91de508d601a8033060a0c7c49d8677058d070615281c080af16542bb817f006e000c11a83c3073a015c1bc88e30d124aac3508305062a100202bc5170d120de42bb92ab0d420c5418283a7071e207c8ff87d9129e1d4402b43a791ce47fc476439d8aee175c1b983770d120de495586a1060a0e14295852d09c247841d3839d08032514142891a874f00cc46a88d111b619dc1508349257d0e76060838f0766143c78d438f9296247c142c2a123d908d634486b1071d08c60bf8533006e000c11886b106f21a2424f8577046a16542c789dd11fa0304142838f86ee146423b87412a490a164ee817f00620f0c4fd83b30a1e47fc50b85171d2a4b6478d423593aa28b49918c1b13e647fc50642318d4e00c401a8037146e210c529858f0bd206d46cc8285119627a448489c30bca082c1f594b70e621e2c118944b082101460fb805113aa08d428889c90d1a243c1c7423582fe07dc02889d50c0e19f441c823513360a141c7c6d513b90a162c794d72876176c2274235907200c401a85e30daa27742c785e9036a366445288e3041636b44129241046a0d5c4314057806a00cc182831f00ae248a116c1fd0ffd01460fb817f00a2144c1168e5b12a6181c33e8dad104a208c8f585610aee0a143528677063e249a142c6070cfa00d40198753236215842bb86a5060a0c7c2ac8926845b396c01b8003075e0ecc4f9868d25661ffc2368da5064e12d40949525254a009c9818cf280af19dc2ac405182fe0e3c36a8051107e50d42c785e91b3220d406b883080a305fc1c780510aee100440f40539046539a028c6d502fe0e3c0fb919100a6257402888bf253a24c433b82a1006a00cca7388230ea60b1c02ac3050d49014636a80d711fa0ecc303867d00a2015c02a8031006a0e74a738825248247ac1168561050a15fc3f3874c80a7464436a817f071e07dc0da85e91b32014a171c4670a1a0ecc33e86a729ce100ca5188230d721e9494a82e30945014e286867d00a64b0436688d480a714341d986070cfa14cc028805700aa2094411879b23d61e942b0857f0f0a1f243cf87af00a6048c44a88d50416030418384530889014e0298057098612821c7c38f10761b544fd9435036a163c2f4894b11523664a5c88e6871f1a3495986a1121e0c1418a86d5006a00cc4ae89310cee0a84163874f22221b32164c78b0f6a30a20fbc1f70bbe0ff429f817f059219d42b687d30faa1e4c3ab8e5b08820e3c1d384ed094a02b41f489c90be613a443343e98d1a51fa1d3c035006627bc4a792b30ffe248c1828558871f177c2b687d30f261f2c3eb817f006200dc1d383eb0be630e440f841109c213a42bb84490d4a14bc1c7864510f50e9e4a285df0ada1f4c0bf83a70f2611043e59111006200dc4e789e90c0e13341f4841509d2218a266d243239112662889142888300c401b83ed09c610521d3c5df0ada1f2c3eb87b50cea00d41bc8689074e25144718c292756273c60d89dc874f207c2bb849e8593177c0898035006e396c4b282c90cf224d418f92b30d4a28042bb85470f961f5c1b2c81f13c50b262ef8037006a152c3ea875705921f2c3eb86a50aee)) (q (ReplayFast.packedGroup 6 0x9523a6c31f05a918de31b8ffc82f3390c0bc90668d2f517c315874c8cd71c4c80045ff8d2e189c2ff45fd8cd6189c2fe47518ea61d42371c6e31ff11d3e2ac87550c6e1d3a3a6c74d1ff91d5e12194608ea718ac3a9474d8e9a40d23aac62b0ab11d4e31290ce8ea3432431391068e9f18ac7fe472b8e5640023a6c16b1e7916362c680848e8b05ac0b88f3a8e631d143a681710e611d3671d817920b11d1685d905502de398a390c7450e4237f40b68f5a8e8b415471d81731e891c860b381691cc51c4e3898721204d1d060bc8e248e2705c4389473582e205bc74046f78dee1cd40b7816b1bf91cf67a181671c691ce60b38e2c8dfb1bf475547359cda059c7af4733a0e643c40b68e968e6305b473642ad855a0b5a07ec0fd280118b6021862c8ad715ac7c8472d9f0a060c80b472b8ed63cfa2abc5571ac252747994729868e0d545f04725ab1232ccac38cb08e4305bc715471382da38c2388c16702d63a4a37bd0590dee3d12387d0cb1dfa061c7dd470782864632122c239048a1742382c01902b51c0e38187051d1205c474f470582da05bc87c47039c9641b40bc9078885710ac05a47018b7649f2357c5b5296519b6380866d0d5e37e40bc8f4e8e031c040b6816902e23822380ce8502d605bc70046af82ee51b4723466d9c7e51b47a442498cda1aba11dc23b04911bf60b3816b1be91bde0ba8e3a857f1bf437b8f6b057e423237ec6f7057a0aec7ab46f7a1123d9c16090d2808f011c02280411de91bce01980370062380a342c6850de518b6023862c8d5f1abc79381391e8d1a1606f86848de71a1407180db1c851bbe0198035006237ea375c1ef03c64142362c0430d891b8e76781811f150f660c28eac81c303841ec8d668d8f010c363443d887a436236fc0df0dd519b609e866c8da707a40f790468d8f011c0228fae8d8b01140208eb28c1f010c30746c380823afa218c3e5015a10c2307c0411d5d07ce0f9860e8d5f04fc09e81351f3110062008e3a87470f441d146ab83325632351c1b306360b7234bce710c4a39a2342c68501b2038473446859c76037482b40d381a63b6c0688e3a8cf306040c18f008cdb050c09b8f2a8cd73d8c3128f5c8ccf0f6c26146559db63e5c0c3905a81a703640698de8872f0f941cb80ad0b060efa327c2e1094d19360f7813f0c81186e09e861a8c831cf414046379da606047c743b1879a0ec2316c0411d7518a606a80db1bc5187e0218cf88c37050409a8f9a8c2304dc0a28f2e8c1f0f6c8c645ff8c563a622fec62b1ef517e62fa912c8be700dc3bc45f1870a1a820f3c5f103ce07c40f190a083cf17c484981e7216917c60f281f303de426a2f5c1eb27cd155e6b0816d1005102e7618f81030e400a203c449080e155c87e44078816101c74545e795be158c54045b38396143c1d985b28bc31b5456345df8a56149c0a9c15301ea07e2264c4670a0a13222edc5370bea17422eac5cf0b8a145ca8745b3818218448f194510ebe16c4a9445a58aa2483c9dd42b185624ef22c4c3e708c515fe88693428afb01fca6343b9877229aa2accec91fe606047c2438ba85e4474a9e4369a8261bba15bc023056d0d7e604836923be481c27c855906be4c4435284870716496c297802926dd15b67ca84868ad740040c08ed48ad30a8c1528ba28ac3201c244455b8d0219f433f8bf28ab313e498d435fa3be30241b4835f264a1abc903930f262200a42ac84f90d42121c34593570239156618a869b0a9515361eb84c28a970e7c987800324650ade01082b68a9301340fd80848387070c98e83250d4911de3409436887310e423b454782e605b47a841cf839e08941158e6e839f073c72b44f18a16144c56d44e58a06141c56c44df9d0e3dc40b3906a899b1a2c2ce44b98d1a473223bd08d044e3a02229c2271d05113e34694a10d391106344841b86fa1a82208c3cd2575100e7c981811dad0eee3068dad29ce0cbc3408bf2876f2f5c1508ba4874f2ea41508bd885d72f8c1508bb284e706641db424784e620142e84203873e119424240bf88b2492a01dc0bf16b2080c59a83a716ae00ec5a6837106de2c4c594850b0d024b0441091bd14de139ca1c8b468077091c58c8203166a29bc1d38b57017e2d641b78b2900762d0ca40880f22220baa01dc203166a02fc5ac83a716ae0dbc594837116261b545aa932d169200ec5a380d716a5091e1018b35048e0cdc45c83bb16921a3425c43bb84062cd405f8b590cfe14441b8836f16262ca49608123104e1c640c680c1168d0e9e10194ef1669091e05f8b5904062cd41b88b130c1e0dbc5948247169a142c8a18821237a20943cd8b4724f611241d3852f09c250e21d3c0bf16b2080c59a836f16521a041b88b13031e062a123c203166a02fc5ac88b9048e2d5c36a8b5506e20dbc5898b290d020e9c5a48b4701ae2d4c91d925905e10e9e23a85150922137a175c6cd168d091e1018b3509e20eea101c24704064c945ab4203848e0ca405f88b904ce080c1a1834916320c7c1c8828d058f35041bd4203858e02fc5ac8681054a080a123cb5505d6208488d80bf16b21b545ab8a6f048e50bc5a683a716310bae05f8b5905d6144c5a342eb817e2d643009143058f396c5944267832e065424d801108be4cca101c0bf16b24dac5a340bf817e0de458940bf817e) (ReplayFast.packedGroup 6 0xbfc138837a908b050c42248db85c23e0246bc42f090d23563599166903b18ac40e47518ea205dc2fe48d38d5e093c38091b3037d02ce05985d0908b04e40a38f9a8137026c26a815c8edb2d3c13f8b8c8e231db483246fd8dfa211438847e7a3be1f9a468c55709a219b2466c1811d99232e066951b01951dae3b5903a8eab1d5479d48518bda5252382c8510e0a3d2c0ba8e40903b40447f981691e6d1f9e93790ec88a7207422987e720c1231e01180272a3202d2462c07b00fe4dea45cc0ff03b520de1c388b88ed738bc0b78ffe83ab085441b419f833e0752227c76b21e6189c85b40c38d1a12c4259804f089e030a461c4b91b4a03a41f0803c91831fb41cb80e8917f0df42ab48bda03a406c0bb8f38917708645ef41679ed63a040b3906691730dfc2ab48b788da53ac8c0473d8e7a401245ac68d100e12d2459c5bd1db122ae830816f1cf122967c0816d1c1921b67b28e7302ea435242ecf7f02e63a72422c16f02d63772047c0f1011d1fe69c484b88e8319c425a461b83d207bc0f1907a86731ad419c413d827a186a004c009209e078482245c78b8e2112389c85d0ff22292335c66b0e261d047fb4843908605c40b58f2c90874e847e9461b8c36210c09d8f268faf22ac811435190da0d443eb481d828a20722c6c3cd07a643ea0f8c1f12925162e02180411d7106862c5858c833f067c0d048af840206ea455cffd02d23cf2426c84d205522a623694eb2931229e1eb92ba914b21745de427d81aa09f2451d0f5092e3f520a0c1411e59228672281751e99227e7be907502ce3a6a448c46702551f5e1a787d68f2b1e541aa834f16c1220e97a81be90e7220c439486d86a221b45d8435186a20d1c1aa8b3a90eb22445a8449d90ea0b341aa8b1c875316541d44493892612747e8489d913a141c2818c6a913b31c42868c8091373984829816f216122667f9901502de389a44bd01d1fea05bc7144895912a3da483181671cf52256a8e816b02de37fa448c0a318b9223e341868718152236343826c911347dc1e2436987660da2443c1e10dd9220e1aa8357162d10b622c85ed085921f6a0b86a490ef178c3c741af89ee447c1d581ae90eb2f541a88b5e90e72f141a88b4a90e315dcaac486d868e0d2c58d4869846a1a82147c367051e1e0a433c68b0d39218e986936e8bf343bc87584951f9915ce2c185f90ae5217e1a3864090bb0d541a78ba68a6b0d3c5d444698a6a11a490948598cee06720ffc58f007e07fc352485788e2473a429c3b301891f3630b828d27a9150e33a87cd0dba150c8dd86c08bf30d8c2fc48518e0a41ba426cf4302d24012400c687054a484a3c8c6170516514a320c7911001151e0f7864088fb0eac23e44df89be151c72481691c15090607782412789211e152928e8c7b16ec2e1863c908b1acc2dd85c307e65192135d55104d5069e04481a6908704f430d8f4c907f0a54a66483d806600c470041ff83fe06ea2c9c5930b22021241dc3e50a9120e61ed83d7220d20d612c802527c120ce34d867285f7041c17d8130906308644c44793811a06a236fc1ef0dbd150607f8540874f1e4c1d341f383e63fb23afcf771f2a1d7a0b2c0f702c9207609d881c902b03c440a9350903b051c7cc4453828604dc7e2422b8456423c22990b882cb0594122881597be1092408c69d1017198c2424345958a2a8c1a28a7490132b0c584834d14e5200e33f868115591fee58682cd14ed1fe61a38c268fef369c5d9834f17a91fd693a8aa116120d2456147ef88de121a3f5c0f125b908ae3f58e6b0456420a3f5c229044a39520f9c14703e51fa633183028fcf04e47cd47e19b4e2a923edd0751fce060479047d786ae2c523eac34d06a62a4a3e9c5bd04f11e565468b6716f50e3e7ce906f092e41d2191c6ad071d08d61918794842f08d492d402d842e00b23e7c0ff297d1f261f7918529d11bf637e8edc8f5f400c8fa8f408f531854a2947a39f0e3b2c0c08ff48f3f16ec2e186428f2b0c840424793854a0a8c5cd4791a23a4b023c2c0232985102e83b87851fd6060479244039ff63b440c08f8c87b3102c201818307b117ae19a837a8ad304fc2f542eb8ad20baa351c09323ad016e0f1805a8c231a0ca2c46098a1245222e5c3670d4504f609e86108b4b08042d243618b960d8213ec04504f9038e30b8f28818b1824062405981c601623c7c677257d1e2e82382271c791e160c181851d7d1d7615795248e23378c0ba8ea28da71b4c82281eb20a51c16388870489cb1d742728adb0a1a2b9a3aecaf115f614045724745a07e400c0b78e328e6b1cd479f87451e651cd639a875d02d2400239ac7351e921d147b747358eba409a399c143026e3f1a0bcc7330e6a05e2398c33d06f51caea13866c8e0b38140b78f788c531cac3148e2502ea3cca0d0c023034220da00bc16f002d150638285408e071c0c31387308f070c7c1c84781870a37923bfc36d072119e6276815e8cab091c48a402980520eb22f3c5e7155508860b3801681bf088432a40d381be034a110c67904423efa01cc7390c5600e239ccf3d0e723ff2396c72d1fe51de682e8fc103023c0a3b6cf1103023f2a3b5c6250c5642f23b4c4d123590ace159802c8ebf15f41c8475d82ee1d147fb46298ed61cac0b78df681bf037c314475582ea05dc71547538bf6))) (q (q (ReplayFast.packedGroup 6 0x49c436a8bca852706442eb84e10daa018c3dd86e10d92206493886d509060a4ca038bb88527138436a8483073e0bf4a038bbe801316fc004852d0a2e11041498af915c613849918aef2a2e1efc8f783772a0e2ad453a94fb06e62b12149c4410b7e0024296851709c20a4c56685550f7e47bc1bb95071552299c944837315710a4e22085bf001213842f1852d0a2e13fc2a983a508ca127c2bb82572646396c1b9950725560de439286c1102e203c8f587b50bce0a4c3638ae7155e0e9c2d98a8480bf196c02f44418b7e0bec00443a5874a122217dc0030a5a145c6f286b105f61a24365862106e6541c22092ab064e057c1a8924f0db24094811813d0a9a20b2395c5330396082c32e47258faa29941a48a608e432af41a48a988dbf203c88886d787760cbc56f46c795d62bd46148ad08d8310643608677153919be6398c4b17060fb495892c08cd319d40ce4661a33654f2326cc910a0a326a30fc51118c9181615383028a9b1eb42a645c989961fcc1f68c568b7f00242dc80cb0d1a1a74350846d0b6f059c3f6458d89da14722adc55b25820cbc1dd8b808adb046c0aa455f8abe19dc33a8b63179e10745e0455f8abe06741ab835510e61074587455f893a06722aac5191592545c565448185be048c8098f9e859b1324a9a84cb07da3112031c4ff2a6a132c1f68c4c8013002403187ed0912198c166847395a62bb42768af70a0a2c24953852d1542064433b87f524710b3603182cd0a5a1224331846509da138472d92a7024211c464b8191237e30fa238c12109fe13840c8927524d611cc62d8bc71862178c33b8c3a859b018c296848908ca13b416684e11cb64aac1bc812108e2316c64b8bc71716178c0c88015186111c627f84e12522131c3df91ef08e22e4c0c891a5187d11c627f8191251649d4238406389da12041d2806315ee2b4c58583ed0a5a04b62768af70a1613840c88ac30996206c067ce5b1565018e031868d09020e94276852d0ffe13fc0a8812d019e122e72d92b3024249d49358681091611cca768c3e891730c49b58c70819f043c2708ca718c6178c06740638a5a13b424083a5059a043c72d84ed0242122c64b8c8d0322018c61f448b824213fc27684e103220ee434592930d4249d4935830508e6316c43b8bc688e74a3c238cbaf10b230721dccc89192630c4197911d25150b3627f8c99194e318c1f681910bc6443c62040098012120416683a58d621a2424f81671bc90b2e3de82ca859b002424084ed0196369434687ff02ce120434687ff02a204b40af82cb8ffe34e431583831a5508ae2268d3882cf000c0a882cb1065033e3ff83051cb64acc17587f70f1e2ecc5e580cf174504b600186b5181e493a011c02307da0e942658bf7103630b2067d14b2515032e276851d0a5902ce62c8beb18be2dfca4684c880470e9462b400982ce122423986630fda13b427086a10a5a1a74004815f288204b4953837309fe081c1c1837d06e2234c323860500462c3456b8afb154a29dc166885880471b5457c83a515dd002600187ed0a5a13fc24486630d3a19a43508109027a11c472d92a7091609fc96c86f30aaa157c1bc80cb019a0b9403e8023077a505436395710006033404b80cb019e45cc5f792d90aee0df436880b30bb6153c1dc822b0b1a1bb4261920d0011157e5868ad715f62a943f088588aab1b5457c8aef156a018c562427f87061d3a0b3c4890cc613b413f86a10a5a1a7410392a702ce3a941e8416788e60f440af9441025a0e0c1be872111a618ac24e816687a30e0c1be881d0fad09fe29684890cc61fb427686a10d3a396c953827f02be0e0c1be83d10aad09fe36a820708e613842459441025a46b41c183710aaa1c84469827e8aab510430091ad07060dc41d2872111a61db2245c37d0915024e049929a8a7b14e43d7445793ae115c42687570e79115e31289d70fae1d5c39c427f971209fc5a543d1a7a6115c3a74039832200e49e9845707a114e69e9845707b114de289851115b112ae300860d15c1115e097948502610f463a7819085f7000c08441e191861ffa0d7c5fb035d050e17d944e822b19fc44740c586ba20c205dc2a90aa902ae331856c80ef0af4326405f8d061e9a022c3cd0c3d00f63958734806f050c36f400589da01da001c6610d420e1433086a100060c9c22480ab0cc214dc29c869d26ca15dc103925f08c2116425b805f007a21e46b4886b10ca21843418cc107660fac06240038cc21a8408a83d1063e4e5400180370a7214f49c480050176396c9a7804503c2355c6a388871a9107860558003006e064c6b3871f0f5a487c6b681e11afd02ee2af80ba87a3000c1e883d31b95108e10082d483f3108c078939703f102ae05581150cc214dc29c869d0d424d94103815124be11849e392a7023902ae05586610be105263158286815702ac29640bb9aae04ec6834045808a010c68440ab8cc21a8408a815109561724055866f0682198420d40ab8cc20524055851f0d3a1a8427b8115272a115c05d80ef254e1b5a05dc5bf0b9216dc32182512ae602ea22bc2cf2b0a55cc36b41498292238447187250cc216dc34e86a1040e4684167838908ae0db2471d3b11a4123863ce80aa915722ac87246318c62308a46fc5e90bda4b849b786448b1b0f5c2c647cf8b8a17342de87ce84e3) (ReplayFast.packedGroup 6 0x208493b8bc68287008c004851f09da31bc72d8c8517fe048c059941f02be404c2408e2310ea05b41ae8fd4825b0cdc1c840b38a7a4ef47c940799b4a1ffc10381e08047008c03c8b0d001202cc230845f045a2b8c270955515dd02ce27b802300f22c34004851f09c208e4584860115aa2bbc23385030cfe49748e8407989ee01e401180090a3e138411c80b3025a117c23084c509ca396c12b81fd06f6527c35288070dae185c1c893d50aee20841a18acf237a150c3638add23fe2ba2096c4c509ca04b436a8ac318c20584576412d825a0c7c35283e70daa050c5698ac31012066a059c4c509ca057c2248ad715e2178c2338c29200640f450887bb028a036436481932a2a071c38f40798046002428f84e100f20534262844909ca02cc22f84611cb6042412b81fd0dae1a9441092090b1e1b741a18acf0d8102ce56b8ae515e230a43dd879b24f64bf203cc14d098a139403c86d51cb62bb457088032aa501e672d810903ad008e27b81f700f202cc004851f09c2008c11cce5b0595008e2628bcd0b921b8441380231cb6095c19783bb18f1008e72d84c5179a13140118239252600e20fbc0b300f2310c26280090a3e13840af8c7f0a1254d43df91ef03ed000e00188d48973000c977448b800618c2047c003011d120e00187ce8673000c19c430180060c020b2c00302c90916001824488ff000c40a4473800652fa238c0030ca902e600180b88477000c11d42478006091a22bc0030afd0ac600182b086c3000c1b043d580060f52202c0030809039600180e48883000caa0442780065492071c00301c50876001821c884b000c8b143f78006510a1e8c003236d0e9e001924e85db000c176431d8006136a18dc00322190c66001842485f7000c48a42eb80061592080c003020102660018098859b000c2e842af800619ca0fbce5b0596304429c853d1922048c93c93bd114901e605980090a3e138416684c51cb604240a68bcd00f2095c1b88319055d01e60a68e5b00f20cb418c803905d501e62628bcd08c607dc03c80eb025e0f647bb91ad09bd0bae28585c90dc2209c1b88b6e859b02cc004844909c231fca9a87bb0f3649ec1b88b96816713dc05941d183a212da15bc2350d4a15b4008426b862e38420a6c00308da1ad43ff84b9029a1d72059c4c50166057c004851f1cb60b2c15b84e10a1609aa15bc4c502be0ada165c4b91b4a4a9446042b7898a1384637826b8a720b3429e903d200638cc3708483277a05b440c902f1f260f6420c84bb106a40ca0a1ce5b051e0d9c0a1856c8167002428f84e1016508ae18d831d096d02ce72d810901661fe44608da4816702cc28582cd0daa1b8440c88270456095c1b8855a845704843668c4929022eea059c4c518de112416686e1103209ac115846108be095c0fe83710d4a48242bb858f06ba157c059426b859a1b8440c87bb0f36175c9388bbf24f62da2084c31f02121a92115cc6329022f4a084d40706b61e0c08d84ac801313dc00440cb94ee4a5c55240398c02181c650400981960e9c00180cb1bca1ac4004852d02121a2439f849f045611fc241803904d62b0417682fd0a9509ae296879d1bca1a249558e5b06f20adc066827f08e508ae1b980ca825b175c2f18ad2819709ac0048039019614b427682eb0b7208ac09682cb161104b62dc84ed025a1b5457b412d825a0bea115c15f15ae2b941158b0a825b0fb436a812c85f71b54569426b84d614b20ebc8dd15e22c3456b8afb156e2a94343846723ba19dc15087b928f6075c5838b6d16010be61eb84c30f560be201cc03905f60e9e28c852c85f714b401c8009074e000c3ce84830d621b2c3448de51cb60bec95583790e7e4cfc15b813d019a09fc31b87f50db20df4416854d20490e9e1b9803885d713b423f82ea807300e4296402b804a00ac1fb84268073002401c84ed08fe16e417542afa9ba19bc1578b6e85d70e9428e426b801209ac2c642afa26254d2135c47f0d6a0e92031c28d11be474a01cc00900c614b401c84ed08fe120c27084ff02be0bf472d82390ffe0e946918cef02d20df46984239847209ac3008c97187e323493a816084d7008c6418c3307162f2211ccc4305d6326c3fb8891192100e601c852c83232f34326403984d6000c0c886b508fe120c15783a500720f441bf88370616518411c834084d71ad423f84ed04d60e96001868d0ffe36940848397096909ae24194072882064427f83a50686000c23f82af20261ad427083710e6209ac39f867b0d160e9c3008dad1046208490b91bd0b92320c5fe8b8d1792325415087d0874f30445ea8c91194a2e5c150812303961d843128fb0874b5104001847f055e404c27f86b509c20dc43b4873104d61cfc33d868b074e1ff46d68821237a17245fe8b8d29fe0e9464a43a7982232445cb8ca502460e960e58fac852732642828c8e80c714b4149806300110bf618f82fd0d49018e276879d09fe018c36a848b1cb6048427684ff09c211c494983b880c7396c24184ed09fe1384031880f074a32646318c4107da178c88743a589c2175c22b927105fa0e92031c7b5226e018c61a928b17fd0e961758bb3251e2f2a17ed2a7063e02a433283670b4a0b62149c00909da14b40c8829305fa1b5462e42fd89060e7c2709407074a205c36482fd0daa31d21d2c5d709c2)) (q (ReplayFast.packedGroup 6 0x291c2998071015a270450283070465098e026804b04dd049630b826280171c24393800b024910d6027804b0cca1d02203c3b3148d0c4e21a90c484df0c4c302406380c60d7c44240638a7a222c03186d51101018e0318e5b10a9018e027806310ca14f4445851300960bc4056887904de21aa031c04f0aaa150443780630a2a21aa031c54309fe14f444585230a4221941d9860700d2013c00c801f00e202d443083eb0ab647c421f8447080e0304031884a8ab71f7c413881f0d9a15dc8c888548a83156c26285408aab0bc443c454389fe14f4445801b003215540ad80c90a2a1344432886b0cfe150c43c855f25820dc4425455f876614f4445860d104a1e6c038886107d610fc224852e8aab15542a188788aab15342aa855b815a21aa2aac3b310c9153602780490096100a2a1c04f05e11506247851d0a7b14f400d801906ee21541bc819d06e6056c2ba887903962204026804b264621ac0918f828a7b0dcc42d86890aea21e4035806900da01bc1bb8379254e21540ce8013109d14e6295951f24790ace08582b302b5110e7fa8f870306407a21acf01086a432a0b1c60307d61134221412b88ce0a940b186bb025514b629080228a0712c4236869524610ce619c847282d3400c814816902da3d0471982b125b20f62278c77b1151137e1ad82a90e99136e243848d27ee0a6c40344c3820a40e225dc3d7028e1ba221ec4f115f61424572443787ce1522219c4331e1e438c21a90de886710dc78384331e1110de21b843c846f08dc76044b385421d82249c197032a0212248c63b0a5d0a5e2308296815b02b46d244818a160622056d3490d1a01c42dc86a108da02fc05683a501d102fe236868d0b6d01c617e845909021a34038852d0a5e13bc28e407184ce02fc07682fd0902198c34684590032455ca2a85c3092213bc91387ef00e2547a248c51d222d1206248846d0901124627b84590a4e0bf428e83f3040a116417e85270a3a134c240c0bf048216e43508167268902fe22c84f7085a1e7c19a845909ee149c42880bf087709a428e40bf84ce02fa17ec615066a5432168cab5161a2bbc57180d716090026004852e848302fc13394d708b218f427b842d003601ac120869d25ce1994352811d27861d32120c06b00da01bc12041ff803a007c03783ad0b1e00fc0ff86a505a20bf2103c26707220a3410343fb8a3214aa135c35104d5058e343816287974a1c1f787b70e750eee28b83b8840f008c103852e8773008c2954345a0a23bbc0c08faa866b0e0c6f2410182024c6218dc0230a51001e1e584090bee001a16cc521016504c618d813085971ab48d3422d845a0d7c62b422d8416316434492a7059630541058c59176a0d2415182d918aa175c622837916fa083c91a80150ee213841168c4f2abe145c2e1852b0a4e135c0cb858927ed0b665da820b18b20b2c60a82a322ca044c27f8c4f251e2b2a165c20b06e63162105ce5b17ca1a041058c15054a2b2c1a7936b1889082e1658b3f04160dc45be420b97ca1b5462a8c45041652e44bd8c53038a48ea165c6d518aa2f9414a85ef06620dc40d18c4516fa1b34412895723d60b2c2bb85630a8a314ca438c508597311436688250f36030430685130c8a18fc22486130886314c2d892c683f32fbc0fc80cc853f12dc14f429386f20676323819d150a0a4c15bc517279613b42a087ee8527191c142ce5b06f506760ce8a830a0a29f4233930b1cb62a0453d83ef0d0e2eb20cec19d151e09de1bb85190ef61fc20ceca7d04ee2a14995930b0a164ce45458285033a462c53f91ef08b217b4414934b065e2a22142ca7d26560d249598a7884ef4cac1428377151e09dc425829304ce008a149c4750a2a212c24884d6850b191c1bd92b326460ed213bc6d5151509c614a8737283611020cdc31f033500b610d802c84d71c941a24263916609e2123c89d0525075e63781d70a1631ba11cc5e50bc62d02116c0c123321e6c93d862b04c5081e43e839083f3025c16641f788760cba011c4f90045042610791750cb20a12011c0230012042428f9164821307dc01180090a3e0de48f0877b09ee04220fbc67906e6008a0c8c5f90926228a059c4ed01650426a8286b107b20ddc15888a9025d02ce004802325560dcc0af80b308b611540fe8de48167147c8b286890d62541424f8de5074e07e445f40238212008c05984ed15f102ce00480b30a3e13dc11c40b38012008c08484ed0322396c641851f17fa048c0fb84f7016507de091941f20261204711816d235a3f520e8c68310a500aea39802a83370a5497c4109833600240fb8108824f11d422f8699266e12cc1df812703a107de230851f00f107860f791870619075e289861e838f478413b8246833713b400481090a3e117c230826b033611640fe81c70d4a20141fd9209026246b41ec41c788be118413585b903fa1a94350863b0c6a18bc90484b908e20cd41bd836d04e253820cdc45f08c209ac2dc8459056e21a411a80fd0cca198c35282d905ae1224317858f0b4a0e6411d410989ee04220b0c6d51541042608480090a3e08e2084c4f70212008c2768af702871b5457d41098012050c01184e109da396c084831f0daa316c5fd8c71178e178c94186cc821313842768e5b0d421a2c36a8c5b19022fec64985e30a22181c1dc953d0212) (ReplayFast.packedGroup 6 0x6400840bb803202ea0d2c01904c105ee00c83c082f3006429d415d803213d2064c019043d028600c84f2810b0064260406f803212f2036c019096d01ae00c84ae80d3006425640638032126a027c0190f11013600c845c80970064225404980320fc2017c019085d007e00c917c803b0064042401b83fa0066026848f0142007428e801f005e01a4037801909c214bc231806d0fdd006600e804d003e00bc0318069009e006c00c804b00de01240ad84d10a8214bc1c7833708c6150c03688428093007c024804b09da15aa026c01f0092012c03580c90ad613b4050804b00d60574017804f009a1a3445a84b508ca05e452b89e1060e528c50d41798192012400f804b003a01ac2b5851f04fd05760358049003e012c06484f90ad5032600e802f00d2006c00c806f02b603242688515066e0574502817909f6118a0aec01d019200bc28a89ff01421b54505406b80d60284134804c80d713840ae817923be007c031806b00d2006c00c80b50c524c5408e4179803e0074017806300d2006c00c815b019214544e689ff02f602d44d2844d066e05e20bdc01b0032519c0ad415d805e01a4037815c8143007c017806900de02840bd84f9014105ee297815da3be118a050c575003a145c28c801f0032018c00d815d0a9a14f4024804b0142147c2b584e7080d028600c801b02ba01240258575005e0cd41bc83770e9e24045208963039605ea00fc01d0a4200bc00f806f0142069428b851508de282c4ff87e70abd069600e843b0142007428c89cd13e20dcc00e8519031e25f4304837911d50286050848f003a1e0428e40a1803a148423780a1034a121c00e852100d906960358485003600640ad801f00de121c1d6811d2a260d6c1c293050aa21a92050c01d0a4211bc28b806b0036081424385cf023a02841ad92a28143170c2e78385070e1d64032ce1106f5013601789ff0abe282a00ec02f00d20124025806f009a118c00e83d9014214a200ec1a500ca01a41c3801f003a006400d802f00de013423181bd2a9a07fc0ad820ba06e18ac80b41ff831e007c00e8019003600bcaa6836f06e20dcc4a4838d27fe27b20dec04f00360064024804b220608dc24b81231e360304819815b06de0dc446c41a580ca01bc0178069009a118c027804b0962006c00c8049134a27344ff844d1e3e030447582f3206d0196027804b096201941b9804f009612c40d280190036056c9e5404d809e012c258922f009a06960d285050a1e274a0d2c9cd0a1227c2026c04b0092006400d922f02ba0f6402784b1009a40f47c99033201e3b5c24b89cd018223ac1c28375129a407a036c02f00d6006c036806f023a4a9c949831f10164b7c35240c586820e14185402f841600bc050c4ed019100be0508069005e006403880b504720314036801d041607fc2a981bd09be088429081a5070240a20d2c1a5015a019603289ed0a1e282a11cc02f04160694292829d05090886031835706aa224a105c20b00d200bc03180a1015a396c110801900e202d400d815d070208e4813823f06ae22b211fc04f009640ec81884971f21082e038806b0036007c037820a844301c4050806300d6006c00f806f09c213a427389a90417082c3f7402f8032006c017815d227a00bc031806b00d2006c00c801f09a2056c03880b5066e234408e852f10c61292105c4a5023a4c341d6402f834a018c03480190092012c72d820b00e202d44e38239005e233a105c23f1eb2018c0508049009608fc276856b09d20f6428a84c50a9a013c105899f07660bc4110423f8092012c1ec81a5015a147211cc1a50ab603141bd4221942a3d644da417b809a0124025817b04133e0c0c08ec6834b0de41bb801900c601a430a857522ca145c00d815d0092012c0d283352a1a02d42ac86cf0a9a0dcc27f86cb01421adc310801f00de2b0436c83ad105620bc371877d0f420e541e482090a3e541c31b92ab04720e8c1b283510cd10826031841b0cd506968b286cf0be105ee0268ff08223185416640a1814246d4050811106de25a41b8890706e6297406289e7272e0a5419886cd104a47ac0bd8a470ac615dca6b417b8036006421a86130aba0f440ae946a822323240508371120e013c178837306de291c52e89692972279a050c35f02220284464411184120d7c483804f05e2291c30589950222297433e8a5d120e2654031837b04c624e41a3864107161dd427f8a05047e2882088c5750c2a0ddc523883f12d215dc8fd40a18c42082448380a100c601a400c822322ae26541a5820f00360124025815b2a661dc48cc89e701824a1c7668de1044e0e047628ec305a6088475040a180c601a400c822322ae26541a5884100d6013c00d801d0092012c036811d06da24e40dd82a302b6155c3aa9007031e409c0bd81a51c563b3481085250a4204440508227018227e441b870e8413156c104835f119108261bc820906be2972104c28d0092013430b827904120d7c13789e68abf1b545024407880e28122adc2150516185c3ac4555a37a2122203c40713cd150e0278049092e060478c453d8a7a27c211cca21142a22c44e989a90472254447886a70e55098e34782628a83012402587da886b013c02684348a7b28541d989d2886b16042b84307809a012c33d86810cfe258c4ff8315086a0c0a137c04f05e2)))) (q (q (q (ReplayFast.packedGroup 6 0x10c2918437207e40ec820813b092a07c2012c2331a7e0ac47c88e31200219ac02282b905a60b3c804901d004a09d417282df23c240d40f580d9026e010c01884a707ae40ea012c2330cd60114167901d05a6402415c8d3f056240ec7c8900d05c207ac718900101b204dc0218031033240d407591e104b60e6c39386db078e031c8f08025012e02541664199833207ac1eb81ab0656096c8b99014808b38c480080d90cd608cc01882b3004a008404b809524b6047480e808120760b241658d3f05623e4409b804311960b3481a88a7008a123c1de9030859b010c69f804520624f841df848f0ade159c95d82cd07a64bcc81642cb846609d446542c983ca07ac0f7900d20120bdc80a42b384b214ba030c7b100c10ab697386a084673cfc718810f013e05cc81383810c51080e12d825d244a3afa0b2c6330882105c0b241c181da4f32033c0ed00cd058e2a79530822b1a4c8e641098d16161434f40ab8c02180c63f40798a26143c578405382c6042402980ab07820a7c2768023087a373c72d8195032e2adc21380791fca048c57840ab87fa18840558114834b0b2420741158a56149c0cb82fc81570d7c0b18053161a0b2c1f5810907fa188427f81a50d661fbc252851505620d8c5788e5b022602ac55b8115160e048c42983b31fb6189c29181c101d603dc2ac40ab9cb62adc3438113160e214c2bb869d0d4a0c7c05541a587fa2bec28e84e308da48c41d280e98f7a34fa029c35f05960fac08480530daa11b4346862101d213fc2838af9034a0ed2074c60317ea4acc1e48ab515f2450c346882510421e6c8de843f075e192407492a52479014e1af82030daa2bbc16582ad0cfe1aa41f585d900a62c141b4823280a7396c55a8aef15f2119c33f86a90d164a4c34e8aa30b062bfc1368052855b19fc35483eb0bb2396c55a86cd104a0da458281138d164a4c0894203859614341e8416386be0b2c1f5810907fa058c95586890d3a15dc35086b102fe2be415682b315de47fc5828327074e080a156c17f15f21a2434e85770d620a7c080877b09e22c1457786830a02214a074c4e1053e545c0748aee84071a2434e85830ef60a7c19641638d121ac41fe86a10d3a058c23681670fda0e9446041638d121a7435082ad0596042427f834d02c61e643cb91b1237a1e3427f86890d3a15dc35086b107d60ff428b829f04062b9c40f92ab064e2bd41d385830659080e271840f0406131a1a6c0c10525017e2d981230a1e0ecc02f41a5834a472217ec46303820f9c40842cb84e20b2c36a8ae50ef648fc1b9837715be067455d834d15550b66147819705b10b2e27f86d515ca145c28c92ab15b62b6454b867724720d2420d41098bb2113416582fd15ca0fa428b851915b62b6461487bb0f7e47bc1b98abb0c46042414943e9889a0bf457283e908370dcc55d43e9889a0bf45728379033a0ddc555877b15be0b2c1a6c01325562a5a17ec6d505971134138c35f15c5044e35986a109da0c9c1d387ee81530c7c350929309ee02a435293051016046cab88201009d00fe1658aed06be2bbc01f8af1022600fc57882cb15da18541af8aef0d622af41a18721069a29ac14b83652a1205e413881b30519044e8b28ac102260bf427f8ae915ce19a411642cb807e0b2c0ce83e915b10b2e1bc8af0807f0f445768abd264a2bbc038822d0bc62b641f5860d08362ba40da87cd286a154c01f858f14d6067455683630b820d342b882cb0a662baa20dc3d115da4c9429f807103fe008c20d93fd094a4dbc004441b83fe008c36584078a3a14aa1f4c3e907e30d7c57743e9957a1b5457885d707ba0adc57343dd87de1424a7c86570c96194432c913287a30d7c36a8aee879313b428a853902050f06292802287770a2c10a94b0839b141442441ab839a1cbc0d543b9a9b24a5a098c131254a4b9a1d6c85d21ed0cb6243931109190a169de83dd090d02fe27384c880e70a145b983ad16ee01cc9918b75093e15dc2c291ff058901ce358849f1bca01cc2368519017e52643bd901880e7127c2bb83ad16ee2dd40398b7109ee47fc17882c480e70eb45bb8b750a022de41af8b7b093e15dc6f2868923ba138c3dd879b23d601cc0b1881f075e02f41628619065a0ddc3ee804d2596008ca95856a875b145c1d6916516f21a2498f877b0b860ee440382ad27ed0ee65ba8b73058a0ecc287833b09ae2dc4011844d005614941e29100875b146c1f492d10dca1deca3786a5005651da1d1c23d06310d9641f83e728a90d46a82852e863703ac2384317804614ba183c0c10c1614441d9881f088a111c2bb84490b624a3432242f389fe12a2178c68b065a077435042d9a45e13b425281c10a4d00667ac8159146a0062159c46d0ffe059c91e42ad843e0e14011401980320aca14fc0190a590a7600c84da840f0064103429b80320c6a147c0190771002600c8008851b0064249427f80320b62137c019077500b600c802c84570064115402b803200aa093c019024d09a600c829e8047006401140b3803202ca133c01910d1054e00c815284c7006446b41a1803206820d7c019035d098600c828e847f006423e42398032164a10bc019042d08d600c8234846f006418b422180320ab210fc0190bbd07fe00c8266836b00640da41fd80320a6a0eec01909f906f600c81dc8023) (ReplayFast.packedGroup 6 0x3ef475f804b02b2055c05d8085005a01dc7ce82f50e66016a042c04b02b2055c05d86631f7a3afc68c91c1053a0b6c1b883850b823e747d9884304ba067203bc04b005a3e7475f8371010a01dc0499158810b3f4c7de8e21049e05b40d385c11f6501de025815902ae02ec7de833f067a3afc0168f9d0572035418f874d0e66021412580772269016e17a8fc704460ae402d80ba81a305cc0b68f31005a3e72063c04b02b20dc406640b1870e012c0ab8fd3067a0cfc07d838306de0dc400f840b1f8e026c05780b11f4e0b5415d806281630e1c7ce87331f8e509c71080310b823ecc0f280b12626031c2be81070011031e1c38f9d1a32122c18e8fed01c23f8a058d4271c420e1c7ce80d9006234643af8fe709160c7441c86ec815f3f1c7e98f3123820af403140a79fa608941148fa71c424c1c75f837106de01860ce85c100c102960258fbd1fa602241148e2127f23e741128fa71086024e3f1812c8113012c0ac83291f7a3afc7e980891f3a024c0a28fe681273f4c75f8fbd0652012c0ac80891f3a007c053830501263e7475f818506de0dc41b98a63033a29dc12e825f0d020ba490c91428113035401693db1e6238840b98089034e02947d986fb0eee0d6415c82c1268e3e9a053c04b02b23f4c7e380a7005a4f6c79891c11c420af40b98062814f04b402540939fa6210c0b687e31c423e9c882803503d23f8c315937f07ae3f9a03bc22301fe34649d780990fc63f1c02d910900ed016e16f82ff22d63ecc3b3874900b501de7d9825d0a8d018612e8fb280673ef475f80d5003e00cc7e9822301da0e14a608fc7027e0af40f7806100ee4d9c253827d04b60b7c0cf8fb280ef3f9c1eb83d31fc610847eb40618bf6043c7e98fbd06d6172c03082031f6607ec3f294d71fda189c3fa40619fa63ef475f80d5044601da016c02d07023f4a016c343005a38841c38fbd01fe0e140498fc7014e0182016c3872a3e4fe401694c080c30e1c7de822900c1029e1c08fd3003e3f1c0188ebf01a2080c7d980a71fc607bc11480af0291029ea8f82b9029e03d421b81f31fcd01861c38fbd03de547c15c8ebf01aa0a043a186ff25b602bc7f185231fd63f9c28780a700c102be3a58031003e12ec7f340a7828e0e147e3409381ce024a043d3cf283500a60ff81aa803f010c361401183fe004427085b900e214bc230845f005217a44878787003e4b9a014c235065a05441d382170052202a008c4e1294a16e403880ad0d421a9434792e7101616642cd858f01fa0e64008808700da18d40a7856d014e0fdc10e877e814f1a8434784e125ce1a942cd808700da053c2cc80710b1e202c1cc85b9097200446f285eb0721021e27094a503a1004627086a125ce1a94a52863b001203cc0a78010805f3f3c3158fb6803301c48ef802f265a13dc9248f5907e61acc1fe8019007e044c3f7888924da03fc15888b903ba262c0ad86a10d4a021c164859d23863ddc0ef80c705720e04004845301a6029c275838f0dea0b1a053c7c30f8a1f043b286f90e3a0c3c05381931c79006627b80af24923d6400c87ef06b60b247bb40af89ee49247ac837101521fbca8f875e805f01c457b91df15f2050c8ef8af900e22bdc53684f70d121a8434e85770d121ac41bc92ab064e067403183a706a6123411783ab15e500b642b85fb173e00bc10d802d0232098a017c5fb173e094412a81b3015e02c4017815c80c7058403180711529018e1af8aa3152e018c54d830d154a014c5508e5b015a095c5488a9905c62a7a0b0caa1061a2a9436a816083a307fc004416186be2a8a031c0631546058454a8053264a2a820b0c06323be2a8a031c063153202b40b0406382c201c454b8161152a0fac276830d154a143435b81ff02261fbc0048a9f0892117c23081d100c615dc1994161861a0584552401980320baa186c6b1061a2a840298a950d1213dc350832703ba0e9c03e430d8c2a0c3454d832b152a109427785d486570d7c55185e30d4e0ddc548830d1536306c348837906e62a7c0ce8a930a66072c107865d152d0c3654b830d1532141430a83ef06f20dcc0ce82ed15250c3654b932324522a840ce8053152a4cb454d835f06e62a8c54982fd8bae0f7217bcad500a62c220fec83b03fa0c0a176c3dd0ba6083c23381cd29760f2a172c195032e0e1c11c8644859b1ea428e42cb8d420b2603f8081099a0cca163ce21030237d4a188e30802f063c00b856a856740543159034853b0bb494c423f847e03549f8423f9df2036c6f64233a14e42dc12e8f1283e30c7c09781f103fe0e420f8c35b03c6096c16341e383fe37940d5c325064e01b418b41998d5a200203ec07d0539001e06e800682cb12743fd40eb81d6202209bc7bd08e503de07b8164825f0e1c1c1802309221a92094c5ed085104565538a9106922ad2083c0690d4903e62ca86a481d703ac1a7834b16b503ae59c8357187d031e054809789ee08fa04ac1a10d490166094812f08f2041c20240458a320452012d2d91c6234fc11982b11f220094022900d00b2405406d81e3070a0e0480e902702720b84114809505021d1c3b2830c80b30e1c0124045870e38c481d80311a7e0ac47c880e7029e405406d8045206a010c09d80590a9220ec1f0902d206210241ca80f880b340d480a904100b2025612d82b4808b)) (q (ReplayFast.packedGroup 6 0xd7c3ca421b86be1c4a10cc35f10e503ae1af80ea842f0d7ca96420786be2372101c35f15f107ee1af8a7483f30d7c55a41f386be2b120f6c35f160907a61af8b0883b30d7c61941d386be2f420e8c35f191907361af8c0c83830d7c63d41b386be2e4a0d5c35f194d069e1af8c3e833f0d7c64b419386be32820c8c35f06d906161af8bc883070d7c5db416d86be307a0b5c35f16b505061af8afe810738940418e328277036c90e413582763f4409a8f6c827704ec0a04161a5964ef494c407980f214dc572415d82860a3a0acc0bd08050096012856a82a70fbc24087170e3646f441484cf0ca653a20a2c8a102d605bc703414386be09fc346923d2462396c3ff869d254a453c32481dd072d04ce1af8145165e04cc5968a6309d201c4590413386be2cbc0a18132828b0d7c59781431662051436a8b2c81bb03e406e414582862cc40a2860d164505161af814502862cc459780ad164a1f34016814908be118400d82070686198420c414986be07420a2c143028a07fc056851d051d051e1a18418828b027c588814316622c9433f8511258220948f591990f362c8c18382571655050e1b9835f165e2c7c0f18b2d0bae0994593814307ba2c8a0a1c379162104ce36a8b3082573c540c38fd28087010c09c864e824f085413c915504a6231446381d8822f551c5ae411595ca2c1c1d98af082234b54047410f9f2e4114139904e820f041c0f1812106f20d7c5538ab51556067417e8aae820f041c24792ab06be04540154107891e4aac1af810717421ca40154107891e4aac0838b99069e00aa083c48f06aa00ae137851707024b0c1b9877b00560f140c841038782190a07ec151059503ee35086a52662202a07bc3a901bb165c146408b86be2c3202dd2e90786117c322400989f20f0402d87810011016e1e084f90012016c02ec3850ffd016e27c83c10012016c72d92c280b713e41e0800924c20a7c27684f700ba065c0d080f70116016a02ec133029e13947b090cb219a0be47df405b80a2396c1c284e500ba432c8668fbf216639bc1eb813b01ba1bb402d81eb22aa421207bc3c1053e13b427292e9219a3efc86283130e1503ce8d291f3109103be072809e81ab035404f40e186ba0382076c4e7233a1322073cf891fee4b6446640e1851e0e1c00340d9884208c206ac0e50769034628286870d4e04ac35c80ba813f145435984ed013e140a063c3e701ea0072062c37900e502ee15284670b5a0734233922a8147177457e409f856248f4142409d813a455418882370b22462204ec5870b0208d48c440838306383202bc0c1184900b60168bf1013a02b4601402d813a300c0418c070c2a00b45f3805717f214141f68bed06f20dcc5b582ed17b5015e04e8c030106301c30a86b1091e145c8e4877b06f22fb42dd8f7318022dac0fc8056805b02746018615005a543204ec09d180e1a24953809f02fe2fe204fc35f013a301c5f6837916d6074c1ee837317b5027636a809c8107020c04ec35f1809020e0568bf10cfe14440388be70022020c5fc846723a21b8441392c116d620643df91ef03fe2ac4a408b9d06e2066c5ed91290075020e056807117ce0274602809f010500b60168ab0813f2fb42f7807117ce2ac427480ad17e21acc2f194e70146208404f86dd29022e740f88b6b0c2e0fdc3c8828b07762014a70923722a9028e1f585ef29ce209436491990f3647ac20984490f224d2c5b583071801020e55884e90bc62fc401d80a317da539c1f588250d9210541cf84ed094901ee041807b073a02c600e81bd084502be100801c814f1f1c1ed83cf218101b6036806f1616014c56b4067820a019c0a540a589da1acc28a810308f6140c91e83d5254a049c294409380521a82044c0290d4900f601e90ba810b0eb47b881751d0d01de2da87d280c33be43158f12807b398c0ba8f5a806b17f42ff8173089d001e0038219018a53041c281c1100e4d12003c035070a001a01ac0350535001e1c8821906160d0412786a50402001c0ca81972a3e013c2b04035807a00d4352403d849e0864a57933504020f9c2ce868b051e054c35040078f060c7c350946b06e24894a03814f06de4a94127803d063e06cc15c8373043252bc3a986af266a088c34587ff0d4a065c14682d900a210c48b083e7078e075c030843321be438c86b8fc91cfa439c24b800680c3016c9df8fe921523c8c866813904f9016e0f781e5213100f61b783710b8100d61c2828e80671ac4088402d85320e1c019802d0a5e01b414a863908b24d443198035070e00f431483890f7a0554082809b067100d614c8387006600b4297806d0c66116414a93510c72045c1bf866b0f7a0262019c02d070e14aa016c3870045007e0638033003e0e1c1c18f9d108602ba00fc03300960cfc19e81591fa600b47ce805b01a2388407782ef25ba171c00f838305aa3ddc92480810226470c352401f85de3e9c01a94271a3209140778ebf003e188407b848b0c263f8c2158fed203207b47f384511fb9016e75f803301620a541448373033a0dac0608ae315c21b54572403380b600cc052405b80663ef4053808880670dbc03b8f3100b63ef4025833f1d7e3f4c0428f9d0066388412793350d5e05cca558060810b3cc475f8fd31086018c1608fa706e2018203bc05b009600b47ca812c80b7) (ReplayFast.packedGroup 6 0xe60e880af017603240e885110d0e0b7c1b8831f034e09440f480cf031e4a4c276831700721a943f783e72276046c130816a819f44949ff87170b564a82064c1d103a60a84091868703821b34412882323d6485c17383050d421a2c352953b032502be05781b2817b144489293ff0e2e16a42aa40bb833e074423385110d0e1f240e040af8a221a1c96088270e32048c0c680c1038102760578691013902be0e081d1024202bc0cf8517263e1dec30e817e815f143c1f7837906e606cc07981a6813b0de40bf409387e2048c0fc407388be0c5a034c12f07060e1c01186a1062e1a94345880b00d24d5c1d5835080e3012c14f80c880b7552caa4403f8d0a50c4069400181b608a401880008077404c00f403789da14bc25282e5070e4ff49878644805b0a34147402b816614aa00dc4f72492482c28e80f70a55005635281c301f202ba009c2091fe1003e91e923108da0f940de821f0a5e116c1d240018dce04ec3918000801b19140b18642801300fc72d800f002600340ff8b0b091e01e41c38ab72586048c00a829f078200243158fe4802b003c009800d03fe2c2c0298ad715ca022c2eb8385005606bc178807316022c1c40f867500590036009800f011600ac111848f001a008c01d829504ae00440da814900e2066c08a805b20de430c567845f08c2018c00a801b006e437201dc013001e022c011802b1616175c572805315ae0c5c0d782f108b611545808b07003619d461c802da75203ea007c03b1cb619fc015800d0d5a024c03182a3013a1b546308677156621ec43f8ae1005a1434a7385af042608444128823033247ac90b87a508d211ac233800f15ee1ecc0898b030246207c1d982e72852128204ec67f091e07a411b827129ce209441191eb013a07b42b981410646119c0898202813b30e40d78140812700ec255802b06ce0c7c049819d05124c043c18195032e54f404a882523d602740f4827103da30e40a0409d80560d9c01d831f0956024c0ce953d10461e9490b882523d60a243c18197032a025428893010572396c33f800d0daa2acc5708b0315fa0a940919281103e0ecc17381c90af64efc25040938026396c6c3403b8a22003401582950bde396c33f803b00c602741a18641033a185ca6f8791020616e404982570636198c0938486813b00ac2f78e5b00260dec6cc8791013a0c240ca9208807700ac72d801306ce00ec1bd4059854e1a3c18a8161060500ee30b8309032a05e2015ce5b001a00ac0098ab7054a29dc106824523ca1dc43b791eb242e1a1c152808b024603441738afb060a044c3528ae52a762c1a015c00d005600ec36a8ae114e603ac106802d019d00ee015800d03f609c411b820d1cb607e40168343045e0c7c27b86a101520eac405402daa6e479a015c48f001a024c0ff812f1cb600440a4868b08be118400d8391068606440f8819d0f9a14dc36b882122361b7401581fb261207e2015c419005a4a2401d401380260ddc0834013801a0b7c05e8013091e4aac03183490055004e0068379033a083c02c80bd0d0e1ab434492ab00c619dc2d0801301761dc457a86190ef60bcc56d40bd86f200340ce80d70a2e1dec0b64059801a02f40f4837703f20de40ce805901af080c28280f307de09c202cc19d03f21854138805903da1a4498f40bd8526035c15b83350c2a54341bb800d017a2abc55485e307ba2aaa05ec26b02be0cd41bb800d0246083c247947d186e1dbc3b980bd242e1c64940818904ba063c00482850ab1035e1bb800d04b6123c09080d70242145c3bd827881af034457b40a38bae028a006c00d158e078c0068ac703ca008c5618053008a379418b845503b900360f2800d062e00a41928327158601bc0298ab8801b0a2c0f9814701ae00320a3c68b058a205c8f5827c81af004455d828b0d1e2a9c13f803f0d160b1406b819d03ca07cc09787cd0722051c55f428b85162ae4029809315850a2e0f980710019097e350825f03b909fe0f980ad1586079401183fb0bc109f655d86a10d4a1a342bb881f007d07960f28781158d07960f981ff0019010e0f28042813b17bc14a82150c2e4d74a79943d052e0274a54427995c22c0c5768059033908b657b81e909c62b4a0bfc1d1024206cc0e08059032505b60f6805904e1040640f8b0680e72c040398579160d01ce2bb886680bf07c497e4045808a396c5eb4045957204040228c2102da05fc1a1835706aa2ccc5d2805f05be53c48aa83a103e201ca0bfc0451842304c306817f183a09e440780ad22221264116427982020b146098045184205b40568011045a106406b8c190f9a01ca0bfc04518421b540b64101808a30840b6825700bf1b5460e40598396182c02f4045808a078c60e404582da099460b80452556119c1168e5b093e016434486b108ca0abc2c18519020222da02cc6890d62119402c8da50a9604042444059845a119c0bf8c16808b1a9c72d8bd70daa30841bc849f255637940398577174a0edc182832723da016416280450b0608b460c868702460f7ca344273815a101a135c5050a1e2b6a131c36f034d05a66a1816884bf4d8c2974251834e0a940e6424b86be24ba055c35f015509161af8d6a846f0d7c17b423586be0b42118c35f04fd08be1af826a81670d7c059403986be00e20b2c35f02c908961af92ce843b))) (q (q (ReplayFast.packedGroup 6 0x4a052c0a5002500de01b801282f309cc009400d801a004a094c1290025017e02f8012819b033400940d98c42036207ec62101f9040e08180128023004400940298052004a019c033002505260a4801281130224009416d83c6004a0b5c2cd00250426084801282cf525c00941638c4208da0b0c3650025057612080128153188405440ad815a004a0a9c6212a0904960928012828f08ac009414584d2004a09dc791002504c62168012825f12e400941279166004a090c2390025047e3cf801282371884617411983fe004a08bc1b500250456198801281ab188406a411382f6004a083d50d002503ee60d801281c7038c00940f7a9be004a07ad4f1002503ce148801281db0c2400940eba90e004a074c3f700250396a2a801280d701ac00940e1a2fe004a068c58f0025032e2c28012818b18d400940bf8c5e004a05ec617002502e630a80128147184c009409f8bde004a04bc5ed0025015e2cd801280931664009403988b2004a00ec645002700741b9801d002600e41bb8121009203440628013003a0ddc09080390092034423385050246015c61283ef29c901260248c2b002600741bb812106f22e1c8d287730dc200e404f8c6b012e1af41ee404984ee007601c8013003a012427380b8803b00e400e80bd069e02e200ec03901720d5c051801d0286038200ec039002613141b7812106e2032c35f8247017e048c75887bf0e360634060801c81af13dc12f40cf828a227a03ec08100f903360349236803b007463e40cb803a2e5205fc01d191d02f600e8c408173007458540a3803a2d72002c4ed0fde001423d84a5245e149c9b7852b01ea0f8c986846280f7032c045404f8d36059a024c01d1616007402480d7191d0126027801300f6007401c80bf01da1efc33b86750e2a2f4c64e817d1a82012408b812103720344620404f80f600740098039031e05740118c8f01da19dc33a86d917a6013c72d9293062e20ac090828508921c343be8123034a06b47ee409f802614142848c6a80f7007401c85e30bba013a00ece5b0072007400984c500f608b40248afd0cea028c270850b05e2016c0fb8b0280f7007409080130a1601ec255914280f70074009850b104246f404f804900f5027e41091bd104a255c01c801d0026142c57e80a30cea016c03dd1a915a5016e27b80fb070a0c9c192806f062d007606b80130072139c090850b2a5e203c03d9271098a027c05e818f004603a4098802502be007402d409f802600e427381210a1654bc407807b24e2211c5e1801d185501ee285859f0b4611da02dc0390026139c5e1841d16c9007600980390242142c273952f0f960c7c26f82a906b6501c04e86a50346046c05781970aee01ec00e85450b2a321a027cc6300923272009c0e509da1fbc02780131eee547c07e804906a1004e072805b022613b4359809f019e0b7c0988f5927ae01c41b8837d070216ec2e183f906ba0ffc06682790172004c3d1801711b503261f2807b0b4d013e02d82a901ca501c18f835b023613b4352809d094a01ec0cb804e80b7016c13280e480b7033c08a81230d0e0b7c07286b3013e00e427684a502620d8c02d8c4118fa0a9406482e701d61d6a064c12300720c1435086a50d1615dc65191fb0766207c3ec86d900d2446c4178fb925121d240f7828280b7027c02d80cf022a048c34380c9184a1b34412882323d6485c3d280f305ce0c1435086a50d1621c2079c6870cb649ac25192932aad032604f805b019e0454091868700720a9408380c9060a0c7c1738bbb069203da064c115019e027c01c86a10d1603240798498820f033c04f81070071045604f80cf007230ac6478c6b020f1b34079c82101d7446c945800881cb041c5e380f3186203ac64c809f048e03948f78829065e4a4c64940e5819e039401c4107819e03cc61882a501d6326404f82471902048c3438039069203dc17383050d421a2c649860707162bda07bc75b242e446c411929f23cd03ce0798305019e03ac64c809f048e1a84352868b0aee324c197882523d6158c07b40f3819e03ac64c809f048e3204091868701e6324c1978823242e0ba40e580f786e22e2a079c68b019e03ac64c809f1902048c3438c710d9a208c90b82e705424a9c5e340eb81d60dcc61840eb9bca0c1404f8c81019e048c3438039054a0b9c3ad911b01cb4a2c57b409f813e2bdc06bc7ff070a057204fc0cf05be027a067ce5b02410326306860718ed02ee0348782815f063c05e409d80d20e4204bc4cb1d620fbc635404980920eac27b848c809306bc88f920b040201240dd802700920eac27b880b2631012627b83ab091a447c0d881190236012404b405980f6031a01cce5b0072070405781ab039a1b3441091bd013a01640cf81e9028654d401584e1031e140c08f8152815f09dc01c409d80b2067c28481c080b300e402c809f06ee06ac28981c080b300e404f826303820dd40d980c1007203940e982a3041e553c4ce4039807207340e8809d036601640e280af035619fc28881c10182204c13140af8072085a02cc039039a02bc0e8851103a219fc04e81b303d201640e9885f0192069a02cc09d0366074433f8039039a0dbc96081a71042446c05d8058819300e41b781cc817707a41b3912902d502be1bb81aa813b00e41ba81cc80730b7c01c809d0355) (ReplayFast.packedGroup 6 0xd9c04e8147062d009e1b98002803b2b9413886d502320a3a009c011252d002e1ae80070139000e0098003070a002c0af81970092007440386a5004e149c28b8064804f148c1f3833b28390076024802b0006065c0ca8381070e002c009922501ae547ca39878502be00740248003032e0e041c3800b0f0a057c9fc94c10b8e041c01c815d010e04a200ec03d003a148c013807e807b059c090930f091900d601a8061115e06840209581007a18ac7ad8e63217242ac840813f07ae07ac20f8568807b42dc11982bf08722c3a015c00307020e1c0058013244a547c0af80d7045e087401584ef0782530402286af01ca086c060844d1d5205cc6f8402b845e000c1c0838700160e143c287bd007a1c0402385bd00561a92023c0030016057c1c0822f070e00f4009838504aa1754032403d8026035c10e822f0006065c0ca8385031e002c0af94c100ce076c2e385fb0216043410d84d72a16148c1bd822527d2062c33d81fd0d49004e06b80030016547c1c2878502be1ef40249405070e0e040ca819706ea130c009822f042a038c01e94c103b6171c9e485fb021a135c29193e9279e1d4201ecb8f049e52d403b4013832e06541c394050b1604d4009886d007a07bc023852300ff01fc0424047847e20f401e80470c563dac87881751d01004e0cb815f03b6171c086801309ad01fe095807f030e3cb40ba8e1880ff3a9c0ba8dec809319e4005404784b60074092924d078e1522013c14b020a11d4050401389a21fba001c0030016057c06b8013004e23447ca809c80571abc12785db26e1000e01580270322088c00594730f0a057c06b826f062e0f04001828f2862050c37e93e12572033c0208705027a0f341be80690d4a225401f86f7008e1bbc9e786f2808f07bc9b391c504b60b7c1bd4003862e0f042958081062e0f0401580030016035c0a1815303ba396c809815480570c5c005815f1eee000c0a9924901f9000e0c8809f0016000c0828137017202f43de815f06f611bc180400386fa004c00587bd0322057c26a80e909a200ac0138069008e034c04f822328e6035c02480030476058424186ef0492225437e81ef0082467c06783cd03c21c1416f83bd22f20dea024c4d100d2034c04f82230b8a1b44051825306f607d416f852f017e114c0f382870e8e1eb40f087110cce22aa015c00b0f7a064403480470056037a023c09f038e04ec928402b80d2064404f8027001651cc3c2815f0f7a035c26884d5007e1bdc44d80e91eee03fc24186a3108a020403f813704a6100405181f5037e00c41df80470a7e492425293bb03ce029c3bc4027862e002c04688b90351002e013800b002700ac06b400b8016009c06b8013032208f4126804901661acc0b840b3804e002c0098191047a093406b80490166023c06cc5c300b902ce00592d90026064412180d7028603b406b8231002606440058243004e1a5c9c4874e80931ac4368808f062d002e06b80270016008e01186288017009c9c480b301ae002c00b80251d863e0471280310cd601a42ac837d0f4607bc09c80d30c1e0f643b581430092020e041925308220562041c36327c21b8c1c9840d07a617ca005c0d7004e02cc335819104464e2401280e71196036412d82892796020c396837d04ea0de40b780db08861bac7f881d71f020a04170848f0272002c3a140b3804e02cc06b40e7804e035c06c80b30e89036601380d7053e18a40248259100a008492d8de500bb08140b84049804e0c5a016c13b06f5004e06b8013004e02ca009c0270026035c33587352712039a013c02701b20e14352804900ae00b2013c05d002614941c38381004d017606c8385100e13641c080d900260e1402e8de503ae40a206cc38101b103b608f820502d503660098523070e0464013d0110c56408a009c0d7068608bc0138013070a036404f8069032a03842918231028603b408985c30172506c0b5940309ba0dec0fa86710fd1036606b8013070a009c034822f0686086c0ca80ed0226087415a80c101b21acc1fa811101ea19c4331847503ea115c18180fb06f503660a685091dad004e01380d70686086c0b682250a2605a406b8343045e009c0b68171013e0a7c39a809d02a203cc00982050b860512013c0d7004e03641a1814d043614240b481710d6208c4367809d0e6a05441d3417182861472013c781004d04460889226829b053429a8184829b0d541a381d8804f053411280270a4a1b541c2838704161ffc125402781ae0e141a186a5100e05341128195032e0e1c11784d90a4e009c0638437117a080436a941b049e4b64a70821d02e205dc15e903f0a1606120b8cf371d42097479a414d81ae0e1c1c282310a46201c3528027056605dc0a64027832a065c1c3822f068604742428e5b004e00849e7837b03aa093a0a6cf3d0c563cda06cd3cb0686035c06c829f0cd5036611780d704360534060821d05124b649e5834301ae08c439a93890e9e11bc06c8484829b4b649e580d704623b540b88ec2808b01141a783470305035e06b80ac822313641b0870081af035c02e800881af0024346827700a6044436a80d702c5044606b8ad6815b02b400441098e6a18a41d1824d022103e618f835b09be03e404e81b70519003e35a814d0ffe369414f8385001d0326182810880e71884064401380e6)) (q (ReplayFast.packedGroup 6 0x5200bc011000600040038015853e1cd2009c013001e01a42e285bd01c20002009c00f00d217142e685bd0022040c00c81268023004411880008023396c952800f002200941c38001001e05b40128523023e0172007c013053e003c18b8015090e01f40268806802b004c0078317053e053c0038197070a1a84001830b0d4a202c1f283810161004e0098007062e003e0078523000e004a007c3c1051e002c00a80030d6a0dcc00b87350032170c0b8800f09b90066314810908fd005e00a800306e61ad4147801701e222ec00c831908fe023c05a85f5004203f408e40198016036200bce5b051e002c1e092a5004a005400181430cd61dac1b8837d00d2478422988971132005c06981ef1f023b0c3078e250062020a00ac0271cb600549528018802b0a3c00583c10e6a00543144019803202ec1478015807a005200cc28f00160f0400c82b9028619ac16782d30d4a201c35083e70d160144386800b02e20f0402284531cb6137489588050236005c069862d11320dec369825b00b2389200cc28f00160f041b9946b002a0d6c335401580160f0405b935101e2115413384bf02e1004e000800502bd003e1be8806800f0e04003837300e200240b88000800f001c14f8197032a0e1435281a102320cf41c0800f09be4a9c039880a801f0a7c4038074800f065c0ca83850d4a002408c800f06e248941b784c30702063c0348373000a001c061944127f254c426f951f055a0f0401a838d03ae073c0b2821927fe04ca007c38501ba1a92004c009002a022c00d8141001e0fc433f80d7002607ec00c805f1cb6018c0fc8093054209c4a7388251046255c90b92ad05ce15dc02a401b803203440444015803205b2009c0d70032027c004801304ca0dc41b780cd033a011c11a4013803200f408a811700be046497a93610139002600d800f0012005400986cb066e1474000401580320054014809c802b006c00780090d960dbc4018371033a063c00a818b00390056009801b0d96003c28e4013802a003c004801b0032001427f805f1cb600a403186a50026032c36f4015802a003c53580090032017c72d802900c604cc352812306e215dc065819d096629c200ac00f0012006400a803d00e1005600280150291006e00c816d00360064056805f00c600440178b07003e15dc068805716020ee453b803d11060452017c0190022396c55b80ad00be018c1508069019a03ac04f8b0114ee0324161401f803202b497e8e5b156e072c00d8afb15ca18446d28af08037006c023801900222bc400c8e5b156e0024091805f003e00f403d8817005247ac57286a50aee032c080401f8076012a00dc29f00090066007800906de0dcc00d8005053e00fc36a8af1156e048c00c80712026005400f86bf00d200ba00cc00f00120dcc00d8053007e1b5456b84c5003100fe007800906e6006c03c84c506de0fc404581f90126058c05584991046209c90b87190082018c15092b7060a00fc00cc03d003100fe8ea809c8037003c004836f06e6006c10183f1011607e401f8063015e0d6c05d403f801e00241b9801b011618041f8836f03f2126441192170406119c10382a1111a05045b681ed0fa24bf200dc00f00120dcc1b786d5156e00fc03182a10cee2bc457d8467040e010c580801b15ae30a43dc947b16da2c1a021c00f00120dcc1b786d5156e0a8433b8af10d0e119c2eb853104da1bc43dc87cb1852016c56b403f8daa003c004836f06e60dc407c84df033a2c040d192930cea00fa020c0f906b602a2007c00f01ad00fe55b8b0727562c0200ac00b0a460a7c3de80150092002c00a803f04f6148c096800b002a0dcc020403f80d2010c00594310a460a7c77f803f28de0272024c16d02f202240ab80c5017e0262021c00b0a460054008837300d204b4020c327064a01b403786d502c50056001801502bd00fe8d683370a2a0022005c14300820cdca3993e100060ae43c291ad0a2e1ef4a188523053e01246a082b1278222e4169806925260dec352803f00a24d6412d800b1dfe100444d816f021d002e229862d0c36010c030800b00b2418a005c00b0a8e089c7d381811dd5002e0058f0c8087114c3168043009e019470b81811bd5019618787070ec60f343938e5f1c3e1aac72a40439c8a383c71e8e411c720f3402140618c36114c316816f00b222ac1a2905f208e1e2c1d840598a8e0c3c1138767209a4764825404f9c3606046f740418f7a148c14f804901fe026c02c806100824fdc19986a51eee121419083e300de046c3f587028083148c024804f00d21e0c020404f8a4601243de815f09a6013c04e4061825e022202cc33f0905012614f80490fde46b2024c29f0f2619b2023c0d50149005607780088017060480e90131f8d00069e58049051e0e1c02c800306e6046434680010782075c1054001851e012402c83810cca000c1a085c506e2065c02385bd05f60dbc0ca8385012a0ffc21386c50d1a0e1c00580150d4a046445d83730a4e0f9c06381df283a20340eb9033202e3e4c81e901f2052402c7198497079a04e410c82bb000101660248665051e0e041c2819500c201643524061851e0e146f2806b051e0e141c3820b0ffe075a024c5f1051d011e147865f0be1009e9558026808b1e8c96c889680833e54a8f812c807b0d9c1ae80028057) (ReplayFast.packedGroup 3 0x240058007001600040af80050002000c01e93f90019000e0008003011a003600084d50f3a003c2918131006d000e00094730006056c07f83850441002e000828f00160c5a000c011001a003c0158001001a0044a35800f02da396c291802c802300340088001053e004c0038002802700f439a400d80260e040064013862e004c007803926a1004e0088022801b004400a85570002004c00b92a3001e396c034838505ae0b74155801906f602f4291800c8033003c0b640158026005c951800f002a4b149ed8097012200cc0078e5b01ee0dea00ac0010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29602 : (runProg 6 (evenMask 217) (s29602,get4 s29602 0) p29602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h15 h60 h64 h78 h79 h95 h96 h103 h106 h108 h112 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R Z7303 u13 13),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z4613,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1929,Z5494,Z1929,Z1929⟩,⟨(R u53 Z2808 53),Z6738,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4036 u78 78),Z7502,(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R Z4773 u78 78) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2169 106),Z5792,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3012 57),Z6842,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4240,Z7820,(R u65 Z421 65)⟩,⟨(R u95 Z1386 95),(R Z4893 u78 78),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2412,Z6158,Z2412,Z2412⟩,⟨Z3384,Z6979,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z710 15),Z4390,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5263 u103 103),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2693,Z6434,Z2693,Z2693⟩,⟨Z3641,(R Z7173 u13 13),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7355 u13 13),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z4644,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2859,Z6760,Z2859,Z2859⟩⟩,⟨⟨Z242,Z4142,Z7586,Z242⟩,⟨(R u57 Z1239 57),(R Z4795 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z5864,Z2214,Z2214⟩,⟨(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R Z6885 u13 13),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4278,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u124 Z1435 124),Z5090,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2484 112),(R Z6234 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3472,(R Z7027 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),Z4477,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5325,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2722 53),Z6522,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,Z7202,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3966,(R Z7393 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z4696,Z1114,Z1114⟩,⟨Z2000,Z5583,Z2000,Z2000⟩,⟨Z2908,Z6786,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z301 15),Z4174,(R Z7668 u108 108),(R u15 Z301 15)⟩,⟨Z1305,(R Z4821 u78 78),Z1305,Z1305⟩,⟨(R (R Z2266 u42 42) u60 60),Z5998,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3183,Z6914,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z561 4),Z4321,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,Z5130,Z1498,Z1498⟩,⟨Z2576,(R Z6282 u13 13),Z2576,Z2576⟩,⟨Z3543,(R Z7065 u13 13),Z3543,Z3543⟩⟩,⟨⟨Z915,Z4508,Z915,Z915⟩,⟨Z1815,Z5384,Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z6630,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3743,Z7236,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4004 u78 78),(R Z7439 u108 108),(R u4 Z156 4)⟩,⟨(R Z1151 u31 31),(R Z4752 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u112 Z2076 112),Z5703,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2936 121),Z6818,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4206,(R Z7718 u108 108),(R u4 Z352 4)⟩,⟨Z1349,(R (R Z4855 u78 78) u103 103),Z1349,Z1349⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨Z3337,Z6948,Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4355,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1531,Z5194,Z1531,Z1531⟩,⟨Z2634,Z6351,Z2634,Z2634⟩,⟨Z3579,Z7115,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z973 4),(R Z4540 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5429,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z6715 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3792,(R Z7278 u108 108),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z7316 u13 13),(R u1 Z13 1)⟩,⟨Z1023,Z4618,Z1023,Z1023⟩,⟨Z1937,Z5499,Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6744,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4046 u78 78),Z7516,(R u1 Z176 1)⟩,⟨(R u96 Z1210 96),(R Z4779 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5807,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6846,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4249,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R Z4899 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2416 15),Z6182,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3422,Z6986,Z3422,Z3422⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u31 31),Z4402,(R (R u15 (R Z728 u13 13) 15) u31 31),(R (R u15 (R Z728 u13 13) 15) u31 31)⟩,⟨(R u96 Z1643 96),Z5283,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2699,Z6456,Z2699,Z2699⟩,⟨Z3651,(R Z7178 u13 13),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7359 u13 13),(R u65 Z32 65)⟩,⟨Z1090,Z4674,Z1090,Z1090⟩,⟨Z1971,Z5554,Z1971,Z1971⟩,⟨Z2878,(R Z6768 u13 13),Z2878,Z2878⟩⟩,⟨⟨Z251,Z4153,(R Z7624 u108 108),Z251⟩,⟨(R u121 Z1268 121),(R Z4801 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z5927,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6895,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4290,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨(R u112 (R Z2502 u108 108) 112),(R Z6246 u13 13),(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,⟨Z3500,Z7039,Z3500,Z3500⟩⟩,⟨⟨Z882,Z4484,Z882,Z882⟩,⟨Z1750,Z5332,Z1750,Z1750⟩,⟨(R u53 Z2728 53),Z6548,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,Z7212,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),Z7401,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,Z4705,Z1120,Z1120⟩,⟨Z2030,(R Z5659 u103 103),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6790,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4184,Z7674,(R Z330 u103 103)⟩,⟨Z1313,(R (R Z4838 u78 78) u103 103),Z1313,Z1313⟩,⟨(R Z2318 u13 13),Z6014,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3208 u128 128),(R Z6920 u13 13),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4328 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,Z5159,Z1507,Z1507⟩,⟨Z2584,Z6298,Z2584,Z2584⟩,⟨Z3548,Z7072,Z3548,Z3548⟩⟩,⟨⟨Z926,(R Z4517 u103 103),Z926,Z926⟩,⟨(R u4 Z1822 4),Z5395,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6646,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,Z7245,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4014 u78 78),Z7449,(R u68 Z160 68)⟩,⟨Z1156,(R (R Z4757 u78 78) u103 103),Z1156,Z1156⟩,⟨(R u57 Z2097 57),(R Z5720 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4218,Z7748,(R u68 Z366 68)⟩,⟨(R Z1366 u31 31),(R Z4870 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2368,Z6086,Z2368,Z2368⟩,⟨Z3352,Z6953,Z3352,Z3352⟩⟩,⟨⟨Z664,Z4364,Z664,Z664⟩,⟨(R u96 Z1539 96),Z5207,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2649,Z6370,Z2649,Z2649⟩,⟨Z3586,Z7124,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z982 4),(R Z4549 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z6719,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3800,(R Z7284 u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7333 u13 13),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),Z4628,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1947,Z5508,Z1947,Z1947⟩,⟨(R u53 Z2822 53),Z6750,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4126,Z7546,(R u65 Z208 65)⟩,⟨Z1221,(R Z4784 u78 78),Z1221,Z1221⟩,⟨Z2193,Z5816,Z2193,Z2193⟩,⟨(R u121 Z3036 121),(R Z6864 u108 108),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z452,Z4257,Z452,Z452⟩,⟨(R u96 Z1421 96),Z5058,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u15 Z2420 15),Z6206,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3455,Z6990,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),Z4413,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5305,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2704,(R Z6474 u108 108),Z2704,Z2704⟩,⟨Z3675,(R Z7184 u13 13),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3906,(R Z7379 u13 13),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,Z4679,Z1099,Z1099⟩,⟨Z1976,Z5562,Z1976,Z1976⟩,⟨Z2892,(R Z6775 u13 13),Z2892,Z2892⟩⟩,⟨⟨Z270,Z4160,Z7639,Z270⟩,⟨(R u121 Z1277 121),(R Z4807 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u108 108),(R Z5966 u13 13),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6903,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4297,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1472 u13 13),Z5101,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6256 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7049,Z3527,Z3527⟩⟩,⟨⟨Z899,Z4493,Z899,Z899⟩,⟨Z1773,Z5338,Z1773,Z1773⟩,⟨(R u53 Z2735 53),Z6558,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3730,Z7221,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3988 u78 78),Z7412,(R u4 Z148 4)⟩,⟨Z1124,Z4714,Z1124,Z1124⟩,⟨(R Z2055 u48 48),Z5674,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),Z6796,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4189,Z7690,(R u4 Z335 4)⟩,⟨Z1328,(R Z4844 u78 78),Z1328,Z1328⟩,⟨Z2325,Z6034,Z2325,Z2325⟩,⟨(R u95 Z3257 95),(R Z6925 u13 13),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u68 Z586 68),Z4340,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1517,Z5171,Z1517,Z1517⟩,⟨Z2602,Z6318,Z2602,Z2602⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩,⟨⟨Z952,(R Z4522 u103 103),Z952,Z952⟩,⟨(R u4 Z1831 4),Z5413,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,(R Z7252 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4025 u78 78),Z7471,(R u68 Z164 68)⟩,⟨(R u95 Z1166 95),(R Z4763 u78 78),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5728 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),Z6827,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4224,Z7755,(R u68 Z373 68)⟩,⟨(R u95 Z1372 95),(R Z4875 u78 78),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u112 Z2377 112),Z6110,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,Z6961,Z3359,Z3359⟩⟩,⟨⟨Z668,Z4373,Z668,Z668⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5223,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2662,Z6390,Z2662,Z2662⟩,⟨Z3594,Z7134,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z989 4),Z4592,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5475,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6725,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3806,(R Z7294 u13 13),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7341 u13 13),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z4634,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z6754,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4133,Z7575,(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R Z4790 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2200,Z5834,Z2200,Z2200⟩,⟨(R u121 Z3041 121),Z6872,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4266,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u124 Z1430 124),Z5082,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u112 Z2433 112),Z6220,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7018,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5313,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2709 124),Z6496,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3683,Z7191,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3930 u103 103),(R Z7386 u13 13),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨Z1988,Z5577,Z1988,Z1988⟩,⟨Z2901,Z6780,Z2901,Z2901⟩⟩,⟨⟨(R Z279 u78 78),Z4168,(R Z7647 u108 108),(R Z279 u78 78)⟩,⟨Z1288,(R Z4814 u78 78),Z1288,Z1288⟩,⟨Z2241,Z5981,Z2241,Z2241⟩,⟨(R u64 Z3170 64),Z6907,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4308,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1481,Z5111,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6272 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R Z7057 u13 13),Z3534,Z3534⟩⟩,⟨⟨Z908,Z4498,Z908,Z908⟩,⟨Z1790,Z5362,Z1790,Z1790⟩,⟨(R u117 Z2739 117),(R Z6610 u108 108),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3737,Z7231,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),Z7430,(R u4 Z152 4)⟩,⟨Z1128,Z4729,Z1128,Z1128⟩,⟨(R u112 Z2070 112),Z5679,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2927 57),Z6808,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4196,Z7712,(R u4 Z345 4)⟩,⟨(R Z1338 u122 122),(R (R Z4850 u78 78) u103 103),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2344,Z6054,Z2344,Z2344⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z6932,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨Z645,Z4349,Z645,Z645⟩,⟨(R Z1521 u32 32),Z5182,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2610 u122 122),Z6334,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3572,Z7099,Z3572,Z3572⟩⟩,⟨⟨Z967,(R Z4533 u103 103),Z967,Z967⟩,⟨(R u4 Z1837 4),Z5423,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6690,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3786,Z7269,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4032 u78 78),Z7484,(R u68 Z168 68)⟩,⟨Z1178,(R Z4768 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z5745 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R Z6834 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,Z4233,Z7764,Z387⟩,⟨Z1377,(R Z4881 u78 78),Z1377,Z1377⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6138,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3376,Z6972,Z3376,Z3376⟩⟩,⟨⟨Z672,Z4385,Z672,Z672⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5231,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2667,Z6418,Z2667,Z2667⟩,⟨Z3613,Z7154,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z5482,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2788 117),Z6733,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3832,(R Z7299 u13 13),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R Z7304 u13 13),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z4614,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z5495,Z1931,Z1931⟩,⟨(R u53 Z2809 53),Z6740,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4042 u78 78),(R Z7507 u108 108),(R u68 Z173 68)⟩,⟨(R Z1204 u32 32),(R Z4775 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u106 Z2180 106),Z5794,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3013 57),(R Z6843 u108 108),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4245,(R Z7824 u108 108),(R u65 Z422 65)⟩,⟨Z1391,(R Z4894 u78 78),Z1391,Z1391⟩,⟨Z2413,Z6162,Z2413,Z2413⟩,⟨Z3388,Z6980,Z3388,Z3388⟩⟩,⟨⟨(R u15 Z712 15),Z4397,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5266 u103 103),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u124 Z2694 124),Z6442,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3642,(R Z7175 u13 13),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7356 u13 13),(R u65 Z29 65)⟩,⟨Z1076,Z4645,Z1076,Z1076⟩,⟨Z1965,(R Z5537 u103 103),Z1965,Z1965⟩,⟨(R u64 Z2867 64),Z6761,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z248,Z4143,Z7589,Z248⟩,⟨(R u57 Z1242 57),(R Z4797 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨(R u124 (R (R Z3102 u108 108) u122 122) 124),Z6886,(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u15 Z512 15),Z4281,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 Z1436 124),(R Z5091 u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2489 112),(R Z6236 u13 13),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3489,(R Z7028 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z864,Z4478,Z864,Z864⟩,⟨(R Z1736 u42 42),Z5326,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),Z6538,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,Z7203,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3970,Z7398,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z4701,Z1116,Z1116⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R Z2909 u128 128),Z6787,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z304,Z4175,Z7669,Z304⟩,⟨Z1310,(R Z4822 u78 78),Z1310,Z1310⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z6002,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z6917 u13 13),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4322,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨Z2581,(R Z6284 u13 13),Z2581,Z2581⟩,⟨Z3545,(R Z7066 u13 13),Z3545,Z3545⟩⟩,⟨⟨Z916,Z4509,Z916,Z916⟩,⟨(R Z1816 u103 103),Z5386,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),(R Z6634 u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3745,Z7242,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4005 u78 78) u103 103),Z7440,(R u4 Z157 4)⟩,⟨(R Z1153 u31 31),(R Z4753 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2079 u103 103),Z5704,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2937 121),Z6819,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4209 u103 103),Z7720,(R u4 Z353 4)⟩,⟨Z1355,(R (R Z4857 u78 78) u103 103),Z1355,Z1355⟩,⟨Z2356,Z6074,Z2356,Z2356⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩,⟨⟨(R Z650 u78 78),Z4356,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1533,Z5202,Z1533,Z1533⟩,⟨Z2635,Z6354,Z2635,Z2635⟩,⟨Z3581,Z7116,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z976 4),(R Z4545 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5430,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z6716,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3795,Z7279,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z7317 u13 13),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z4620,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,Z5502,Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6745,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4048 u78 78),Z7523,(R u65 Z202 65)⟩,⟨Z1212,(R Z4780 u78 78),Z1212,Z1212⟩,⟨(R (R u106 Z2187 106) u122 122),Z5809,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6856,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1416 u32 32) u60 60),(R Z4900 u78 78),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u15 Z2417 15),Z6190,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3424,(R Z6987 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u31 31),Z4404,(R (R u15 (R Z729 u13 13) 15) u31 31),(R (R u15 (R Z729 u13 13) 15) u31 31)⟩,⟨(R u96 Z1644 96),Z5288,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u124 Z2700 124),Z6462,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3671,(R Z7180 u13 13),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3888,(R Z7360 u13 13),(R u65 Z33 65)⟩,⟨Z1093,Z4676,Z1093,Z1093⟩,⟨Z1972,Z5555,Z1972,Z1972⟩,⟨(R u64 Z2879 64),(R Z6769 u13 13),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z254,Z4154,Z7633,Z254⟩,⟨(R u121 Z1270 121),(R (R Z4802 u78 78) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6897,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4292,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1469 u31 31),Z5097,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),(R Z6248 u13 13),(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨Z885,Z4489,Z885,Z885⟩,⟨(R u106 Z1755 106),Z5334,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2729 53),(R Z6550 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,Z7216,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3984 u78 78),Z7404,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨Z2031,(R Z5661 u103 103),Z2031,Z2031⟩,⟨(R u57 Z2916 57),Z6791,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4185,Z7675,(R (R Z332 u79 79) u103 103)⟩,⟨Z1317,(R Z4840 u78 78),Z1317,Z1317⟩,⟨(R Z2319 u13 13),Z6018,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3211,(R Z6921 u13 13),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z577 68),Z4333,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨Z2585,Z6302,Z2585,Z2585⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨Z935,(R Z4518 u103 103),Z935,Z935⟩,⟨(R u4 Z1825 4),Z5396,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6654 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3775,Z7246,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),Z7450,(R u68 Z161 68)⟩,⟨(R u95 Z1160 95),(R Z4759 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u57 Z2099 57),(R Z5721 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2941 121),(R Z6824 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4220,(R Z7749 u108 108),(R u68 Z367 68)⟩,⟨(R Z1367 u31 31),(R Z4871 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6094,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3353,Z6955,Z3353,Z3353⟩⟩,⟨⟨Z665,Z4365,Z665,Z665⟩,⟨(R u96 Z1541 96),Z5216,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2658,Z6378,Z2658,Z2658⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z984 4),(R Z4550 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5453,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z6720,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3801,Z7287,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7337 u13 13),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),Z4629,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,(R Z5521 u103 103),Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z6751,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4128,Z7567,(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R Z4785 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z5828,Z2194,Z2194⟩,⟨(R u121 Z3037 121),Z6865,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z461,Z4258,Z461,Z461⟩,⟨(R u124 Z1424 124),Z5067,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u15 Z2421 15),Z6210,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3456,Z6995,Z3456,Z3456⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4414,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨Z2705,Z6478,Z2705,Z2705⟩,⟨Z3677,(R Z7185 u13 13),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3910,(R Z7380 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,Z4686,Z1100,Z1100⟩,⟨Z1982,Z5564,Z1982,Z1982⟩,⟨Z2895,(R Z6776 u13 13),Z2895,Z2895⟩⟩,⟨⟨(R Z275 u78 78),Z4165,Z7640,(R Z275 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4809 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),Z5970,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6904,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z546,Z4298,Z546,Z546⟩,⟨(R (R Z1473 u13 13) u31 31),Z5103,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6262 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,(R Z7053 u13 13),Z3528,Z3528⟩⟩,⟨⟨Z901,Z4494,Z901,Z901⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,Z7223,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3990 u78 78),Z7423,(R u4 Z149 4)⟩,⟨Z1125,Z4717,Z1125,Z1125⟩,⟨(R Z2056 u48 48),Z5675,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),Z6800,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4190,Z7691,(R u4 Z339 4)⟩,⟨Z1331,(R Z4845 u78 78),Z1331,Z1331⟩,⟨Z2334,Z6042,Z2334,Z2334⟩,⟨(R Z3258 u128 128),(R Z6926 u13 13),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4345,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1518,Z5178,Z1518,Z1518⟩,⟨(R Z2607 u122 122),Z6322,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3566,Z7082,Z3566,Z3566⟩⟩,⟨⟨Z958,(R Z4524 u103 103),Z958,Z958⟩,⟨(R u4 Z1833 4),Z5414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6674 u108 108),Z2753,Z2753⟩,⟨Z3782,Z7253,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4028 u78 78),Z7475,(R u68 Z165 68)⟩,⟨(R u95 Z1169 95),(R Z4764 u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5730 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6829,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z4229,Z7757,(R u68 Z377 68)⟩,⟨(R u95 Z1373 95),(R Z4877 u78 78),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u106 Z2379 106),Z6116,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3372,Z6963,Z3372,Z3372⟩⟩,⟨⟨Z669,Z4374,Z669,Z669⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5224 u103 103),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2663,Z6394,Z2663,Z2663⟩,⟨Z3595,Z7145,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z990 4),Z4597,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),Z5476,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z6726 u108 108),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3809,(R Z7295 u13 13),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R Z7343 u13 13),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),Z4636,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z5527,Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6757,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4134,Z7576,(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R Z4791 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2202,Z5837,Z2202,Z2202⟩,⟨(R u124 Z3087 124),(R Z6874 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4269 u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1431 96),Z5086,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2439,Z6222,Z2439,Z2439⟩,⟨Z3467,Z7019,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z823 1),(R Z4469 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5319,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2710 124),Z6502,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3684,(R Z7197 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3938,(R (R Z7388 u13 13) u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨Z1990,Z5579,Z1990,Z1990⟩,⟨Z2904,Z6781,Z2904,Z2904⟩⟩,⟨⟨(R Z280 u78 78),Z4169,Z7648,(R Z280 u78 78)⟩,⟨Z1299,(R (R Z4815 u78 78) u103 103),Z1299,Z1299⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z5982,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨(R u64 Z3171 64),Z6910,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4309,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 Z1484 95),Z5113,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6274 u13 13) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R Z7058 u13 13),Z3538,Z3538⟩⟩,⟨⟨Z911,Z4499,Z911,Z911⟩,⟨Z1805,(R Z5369 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z6614,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3738,Z7232,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3996 u78 78),Z7431,(R u4 Z153 4)⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨(R u112 Z2071 112),Z5683,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2928 57),Z6810,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4197,(R Z7713 u108 108),(R u4 Z346 4)⟩,⟨(R Z1339 u122 122),(R (R Z4851 u78 78) u103 103),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2345,Z6058,Z2345,Z2345⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4350,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),Z5188,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2611 u122 122),Z6338,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3574,Z7108,Z3574,Z3574⟩⟩,⟨⟨Z968,(R Z4534 u103 103),Z968,Z968⟩,⟨(R u4 Z1838 4),Z5425,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z6694,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3787,Z7272,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4033 u78 78),Z7490,(R u68 Z169 68)⟩,⟨Z1182,(R Z4769 u78 78),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5748 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,Z6835,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),Z4234,Z7797,(R u1 Z389 1)⟩,⟨(R u95 Z1379 95),(R Z4882 u78 78),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2388 112),Z6142,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,Z6975,Z3378,Z3378⟩⟩,⟨⟨(R Z675 u13 13),Z4386,(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5233,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2669,Z6422,Z2669,Z2669⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1006 68),Z4605,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u103 103),Z5484,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2789 117),Z6734,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3833,(R Z7300 u13 13),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R Z7305 u13 13),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),Z4616,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1933,Z5497,Z1933,Z1933⟩,⟨(R u53 Z2810 53),Z6741,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4044 u78 78),Z7509,(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z4776 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5795,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 Z3014 57),Z6844,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R Z7834 u108 108),(R u65 Z424 65)⟩,⟨Z1394,(R Z4896 u78 78),Z1394,Z1394⟩,⟨(R u15 Z2414 15),(R Z6170 u13 13),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z714 15),Z4398,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5267 u103 103),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u124 Z2697 124),Z6450,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3645,(R Z7176 u13 13),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z7357 u13 13) u108 108),(R u65 Z30 65)⟩,⟨Z1087,Z4646,Z1087,Z1087⟩,⟨Z1966,(R Z5538 u103 103),Z1966,Z1966⟩,⟨(R u64 Z2876 64),(R Z6764 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z249,(R Z4145 u103 103),Z7590,Z249⟩,⟨(R u57 Z1248 57),(R Z4798 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z6887,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z517,Z4282,Z517,Z517⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5093,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u112 Z2495 112),(R Z6238 u13 13),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3491,Z7031,Z3491,Z3491⟩⟩,⟨⟨Z875,Z4480,Z875,Z875⟩,⟨(R u106 Z1743 106),Z5328,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),Z6544,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,Z7205,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3977 u78 78),Z7399,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z4702,Z1118,Z1118⟩,⟨Z2002,(R Z5654 u103 103),Z2002,Z2002⟩,⟨(R Z2910 u128 128),(R Z6788 u108 108),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4181,Z7670,(R Z328 u79 79)⟩,⟨Z1311,(R Z4824 u78 78),Z1311,Z1311⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z6918 u13 13),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4325 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R Z5139 u103 103),Z1505,Z1505⟩,⟨Z2582,(R Z6286 u13 13),Z2582,Z2582⟩,⟨Z3546,Z7070,Z3546,Z3546⟩⟩,⟨⟨Z917,Z4510,Z917,Z917⟩,⟨(R Z1817 u103 103),Z5388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z6638,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3746,(R Z7243 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4008 u78 78) u103 103),Z7442,(R u4 Z158 4)⟩,⟨(R Z1154 u31 31),(R Z4754 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,(R Z5717 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6821,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4212 u103 103),(R Z7723 u108 108),(R u68 Z361 68)⟩,⟨(R Z1363 u31 31),(R (R Z4858 u78 78) u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2357,Z6078,Z2357,Z2357⟩,⟨Z3341,Z6951,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u79 79),Z4361,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1535,Z5204,Z1535,Z1535⟩,⟨Z2639,Z6362,Z2639,Z2639⟩,⟨Z3583,Z7118,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z978 4),(R Z4546 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z5445,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z6717,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3797,Z7280,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7328 u13 13),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z4625,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z5504,Z1942,Z1942⟩,⟨(R u53 Z2820 53),(R Z6748 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4122,Z7525,(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R Z4782 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5812,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6859,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z4903 u78 78),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2418,Z6196,Z2418,Z2418⟩,⟨Z3427,Z6988,Z3427,Z3427⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u31 31),Z4405,(R (R u15 (R Z731 u13 13) 15) u31 31),(R (R u15 (R Z731 u13 13) 15) u31 31)⟩,⟨(R u96 Z1646 96),Z5290,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u124 Z2701 124),Z6466,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3672,(R Z7181 u13 13),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3889,(R Z7373 u13 13),(R u65 Z34 65)⟩,⟨Z1097,Z4677,Z1097,Z1097⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨Z2882,(R Z6773 u13 13),Z2882,Z2882⟩⟩,⟨⟨Z257,Z4156,Z7636,Z257⟩,⟨(R u121 Z1271 121),(R Z4804 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5958,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6901 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z543,Z4293,Z543,Z543⟩,⟨(R (R Z1470 u13 13) u31 31),Z5098,(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),(R Z6250 u13 13),(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,⟨Z3503,Z7043,Z3503,Z3503⟩⟩,⟨⟨Z895,Z4490,Z895,Z895⟩,⟨Z1761,Z5335,Z1761,Z1761⟩,⟨(R u53 Z2731 53),(R Z6552 u108 108),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3727,Z7217,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3985 u78 78),(R Z7406 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,Z4708,Z1122,Z1122⟩,⟨Z2033,(R Z5662 u103 103),Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z6793,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4186,(R Z7679 u108 108),(R (R Z333 u79 79) u103 103)⟩,⟨Z1325,(R Z4841 u78 78),Z1325,Z1325⟩,⟨(R Z2320 u13 13),Z6022,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3237 u31 31),(R Z6922 u13 13),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z580 68),Z4336,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,Z5166,Z1509,Z1509⟩,⟨Z2598,Z6306,Z2598,Z2598⟩,⟨Z3551,(R Z7077 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z938,(R Z4520 u103 103),Z938,Z938⟩,⟨(R u4 Z1827 4),Z5406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z6662,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3776,Z7250,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4018 u78 78),Z7451,(R u68 Z162 68)⟩,⟨Z1161,(R Z4760 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5723 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),Z6825,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4221,Z7750,(R u68 Z371 68)⟩,⟨(R u95 Z1368 95),(R Z4872 u78 78),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6106 u13 13),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3355,Z6959,Z3355,Z3355⟩⟩,⟨⟨Z666,Z4366,Z666,Z666⟩,⟨(R Z1551 u78 78),Z5218,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2660,(R Z6382 u108 108),Z2660,Z2660⟩,⟨Z3591,(R Z7132 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z986 4),(R Z4552 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5458 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),Z6721,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3803,Z7288,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R Z7339 u13 13),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z4632,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z5523,Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z6752,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4129,Z7571,(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R Z4787 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨(R u121 Z3039 121),Z6866,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4260,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5074,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u112 Z2428 112),(R Z6214 u108 108),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3458,Z6997,Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4416,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u1 Z1663 1),Z5309,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6482,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3680,Z7188,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3914,(R Z7384 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,Z4688,Z1101,Z1101⟩,⟨Z1984,Z5565,Z1984,Z1984⟩,⟨Z2897,(R Z6777 u13 13),Z2897,Z2897⟩⟩,⟨⟨(R Z276 u78 78),Z4166,Z7641,(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),(R Z4811 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u108 108),Z5974,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6905,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4305,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u95 Z1475 95),Z5109,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6266 u13 13),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3530,(R Z7055 u13 13),Z3530,Z3530⟩⟩,⟨⟨Z903,Z4496,Z903,Z903⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,Z7224,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3992 u78 78),Z7424,(R u4 Z150 4)⟩,⟨Z1126,Z4718,Z1126,Z1126⟩,⟨(R u112 Z2067 112),Z5676,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2922 57),(R Z6801 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4193,Z7693,(R u4 Z340 4)⟩,⟨(R Z1336 u122 122),(R Z4847 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,Z6046,Z2336,Z2336⟩,⟨(R u64 Z3266 64),(R Z6928 u13 13),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z595 u108 108),Z4346,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1519,Z5179,Z1519,Z1519⟩,⟨(R Z2608 u122 122),Z6326,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3568,Z7085,Z3568,Z3568⟩⟩,⟨⟨Z964,(R Z4529 u103 103),Z964,Z964⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z6678 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3783,Z7254,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4029 u78 78),(R Z7479 u108 108),(R u68 Z166 68)⟩,⟨(R u95 Z1172 95),(R Z4766 u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u121 Z2121 121),(R Z5731 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),Z6832,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4230,(R Z7760 u108 108),(R u68 Z378 68)⟩,⟨(R u95 Z1374 95),(R Z4878 u78 78),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u106 Z2380 106),Z6118,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨Z670,(R Z4377 u103 103),Z670,Z670⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5226,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3596,Z7148,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z999 68),Z4598,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5477,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z6727,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3823,(R Z7296 u13 13),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7349 u13 13),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),Z4641,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5528,Z1961,Z1961⟩,⟨(R u117 Z2847 117),Z6758,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,Z4136,Z7581,Z225⟩,⟨Z1231,(R Z4793 u78 78),Z1231,Z1231⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),Z6878,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4270 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1432 96),Z5087,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6224,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3470,Z7020,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z825 1),(R Z4470 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5321,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2715,(R Z6514 u108 108),Z2715,Z2715⟩,⟨Z3686,Z7198,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3954,(R (R Z7389 u13 13) u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z4693,Z1110,Z1110⟩,⟨Z1995,Z5580,Z1995,Z1995⟩,⟨(R Z2906 u128 128),Z6782,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z281,Z4170,Z7650,Z281⟩,⟨Z1300,(R Z4817 u78 78),Z1300,Z1300⟩,⟨(R (R Z2264 u42 42) u48 48),Z5986,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u64 Z3172 64),(R Z6912 u108 108),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4310,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 Z1485 95),Z5114,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3539,(R Z7062 u13 13),Z3539,Z3539⟩⟩,⟨⟨Z913,Z4505,Z913,Z913⟩,⟨(R Z1813 u103 103),(R Z5371 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3739,Z7234,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4001 u78 78),Z7432,(R u4 Z154 4)⟩,⟨Z1135,Z4732,Z1135,Z1135⟩,⟨Z2072,Z5686,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z6811,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,Z7714,(R u4 Z347 4)⟩,⟨(R Z1340 u122 122),(R (R Z4853 u78 78) u103 103),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2346,Z6064,Z2346,Z2346⟩,⟨Z3331,Z6942,Z3331,Z3331⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4353,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),Z5189,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2613,Z6342,Z2613,Z2613⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩,⟨⟨Z969,(R Z4537 u103 103),Z969,Z969⟩,⟨(R u68 Z1848 68),Z5426,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6713,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,Z7274,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4034 u78 78),Z7491,(R u68 Z170 68)⟩,⟨Z1185,(R Z4770 u78 78),Z1185,Z1185⟩,⟨(R u121 Z2128 121),(R Z5749 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z6836,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4237,Z7799,(R u65 Z415 65)⟩,⟨(R u95 Z1384 95),(R Z4890 u78 78),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u106 Z2391 106),Z6146,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3380,Z6976,Z3380,Z3380⟩⟩,⟨⟨(R Z676 u13 13),Z4388,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5249,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2670,Z6426,Z2670,Z2670⟩,⟨Z3633,(R Z7163 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z5486,Z1924,Z1924⟩,⟨Z2806,Z6736,Z2806,Z2806⟩,⟨Z3835,(R Z7301 u13 13),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7310 u13 13),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z4617,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,Z5498,Z1935,Z1935⟩,⟨(R u53 Z2817 53),(R Z6743 u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z175,(R Z4045 u78 78),Z7512,Z175⟩,⟨(R Z1208 u32 32),(R Z4778 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5803,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z3015 57),Z6845,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,Z7838,(R u65 Z427 65)⟩,⟨Z1396,(R Z4897 u78 78),Z1396,Z1396⟩,⟨Z2415,Z6174,Z2415,Z2415⟩,⟨Z3417,Z6985,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z723 15),Z4400,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5281,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2698,Z6454,Z2698,Z2698⟩,⟨Z3647,(R Z7177 u13 13),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7358 u13 13),(R u65 Z31 65)⟩,⟨Z1088,Z4673,Z1088,Z1088⟩,⟨Z1968,(R Z5540 u103 103),Z1968,Z1968⟩,⟨(R u64 Z2877 64),(R Z6767 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z250,(R Z4146 u103 103),Z7591,Z250⟩,⟨(R u121 Z1265 121),(R Z4799 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6891,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z529,Z4289,Z529,Z529⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5094,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6242 u13 13),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3498,Z7038,Z3498,Z3498⟩⟩,⟨⟨Z877,Z4482,Z877,Z877⟩,⟨(R u106 Z1749 106),(R Z5329 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),Z6546,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3721,Z7211,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3978 u78 78),Z7400,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,Z4704,Z1119,Z1119⟩,⟨Z2003,(R Z5655 u103 103),Z2003,Z2003⟩,⟨(R Z2911 u128 128),Z6789,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4182,(R Z7673 u108 108),(R (R Z329 u79 79) u103 103)⟩,⟨Z1312,(R Z4825 u78 78),Z1312,Z1312⟩,⟨Z2316,(R Z6010 u108 108),Z2316,Z2316⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6919 u13 13),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4326 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1506,(R Z5142 u103 103),Z1506,Z1506⟩,⟨Z2583,Z6294,Z2583,Z2583⟩,⟨Z3547,Z7071,Z3547,Z3547⟩⟩,⟨⟨Z924,Z4512,Z924,Z924⟩,⟨Z1818,Z5393,Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6642,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,Z7244,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4013 u78 78),Z7447,(R u68 Z159 68)⟩,⟨(R Z1155 u31 31),(R Z4756 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2095 57),(R Z5719 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6822,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4217,(R Z7724 u108 108),(R u68 Z365 68)⟩,⟨(R Z1364 u31 31),(R Z4868 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2358,(R Z6082 u108 108),Z2358,Z2358⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4362,Z663,Z663⟩,⟨(R u96 Z1537 96),Z5206,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2645,Z6364,Z2645,Z2645⟩,⟨Z3585,Z7122,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z980 4),(R Z4548 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5448,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z6718,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3799,(R Z7283 u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7329 u13 13),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),Z4626,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,Z5505,Z1945,Z1945⟩,⟨(R u53 Z2821 53),Z6749,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4125,(R Z7526 u108 108),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R Z4783 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6863,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z440,Z4254,Z440,Z440⟩,⟨(R (R Z1420 u32 32) u60 60),Z5057,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u15 Z2419 15),Z6202,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3451,Z6989,Z3451,Z3451⟩⟩,⟨⟨Z758,Z4406,Z758,Z758⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u124 Z2703 124),Z6470,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3674,(R Z7182 u13 13),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,Z3890,(R Z7374 u13 13),Z35⟩,⟨Z1098,Z4678,Z1098,Z1098⟩,⟨Z1975,Z5561,Z1975,Z1975⟩,⟨Z2891,(R (R Z6774 u13 13) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z264,Z4157,Z7637,Z264⟩,⟨(R u121 Z1274 121),(R Z4805 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u108 108),Z5962,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6902,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4294,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1471 u13 13) u31 31),Z5100,(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),(R Z6254 u13 13),(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,⟨Z3505,(R Z7048 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z897,Z4491,Z897,Z897⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6554,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,Z7220,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3986 u78 78),Z7411,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z4713,Z1123,Z1123⟩,⟨(R Z2052 u48 48),Z5672,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),Z6794,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,Z4188,Z7683,Z334⟩,⟨Z1326,(R Z4843 u78 78),Z1326,Z1326⟩,⟨(R Z2321 u13 13),Z6030,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u95 Z3256 95),(R Z6924 u13 13),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u68 Z583 68),Z4337,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1510,Z5170,Z1510,Z1510⟩,⟨Z2599,Z6310,Z2599,Z2599⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩,⟨⟨Z942,(R Z4521 u103 103),Z942,Z942⟩,⟨(R u4 Z1828 4),Z5407,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6664,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,Z7251,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4020 u78 78),Z7470,(R u68 Z163 68)⟩,⟨(R u95 Z1163 95),(R Z4762 u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5724 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2943 121),Z6826,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4222,Z7751,(R u68 Z372 68)⟩,⟨Z1370,(R Z4874 u78 78),Z1370,Z1370⟩,⟨(R u112 Z2376 112),(R Z6108 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,Z6960,Z3357,Z3357⟩⟩,⟨⟨Z667,Z4368,Z667,Z667⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5220,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2661,Z6386,Z2661,Z2661⟩,⟨Z3593,Z7133,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z987 4),Z4589,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5460 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),Z6724,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3805,Z7290,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R Z7340 u13 13),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z4633,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5524,Z1954,Z1954⟩,⟨(R u117 Z2836 117),Z6753,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4130,Z7572,(R u65 Z214 65)⟩,⟨Z1224,(R (R Z4788 u78 78) u103 103),Z1224,Z1224⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z6870,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4265,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u124 Z1429 124),Z5079,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u112 Z2430 112),Z6218,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3462,Z7016,Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4417,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u65 Z1689 65),Z5312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2707 124),Z6486,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3682,Z7190,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3915,(R Z7385 u13 13),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1102,Z4689,Z1102,Z1102⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨Z2898,Z6779,Z2898,Z2898⟩⟩,⟨⟨Z277,Z4167,Z7646,Z277⟩,⟨Z1282,(R Z4812 u78 78),Z1282,Z1282⟩,⟨(R Z2240 u108 108),Z5978,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3158,Z6906,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1476 95),Z5110,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6270 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7056 u13 13),Z3531,Z3531⟩⟩,⟨⟨Z905,Z4497,Z905,Z905⟩,⟨Z1789,Z5361,Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,Z7228,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3993 u78 78),Z7428,(R u4 Z151 4)⟩,⟨Z1127,Z4720,Z1127,Z1127⟩,⟨Z2068,Z5678,Z2068,Z2068⟩,⟨(R u57 Z2926 57),Z6803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4194,Z7709,(R u4 Z341 4)⟩,⟨(R Z1337 u122 122),(R Z4848 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨(R u64 (R (R Z3285 u48 48) u60 60) 64),(R Z6929 u13 13),(R u64 (R (R Z3285 u48 48) u60 60) 64),(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨Z1520,Z5181,Z1520,Z1520⟩,⟨Z2609,(R Z6330 u108 108),Z2609,Z2609⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩,⟨⟨Z966,(R Z4530 u103 103),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5419,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z6682 u108 108),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3784,Z7268,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4030 u78 78),Z7483,(R u68 Z167 68)⟩,⟨(R u95 Z1175 95),(R Z4767 u78 78),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u121 Z2123 121),(R Z5743 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),Z6833,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4232,Z7763,(R u68 Z379 68)⟩,⟨Z1375,(R Z4879 u78 78),Z1375,Z1375⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6122,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3375,Z6971,Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4378 u103 103),Z671,Z671⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5227,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2666,Z6412,Z2666,Z2666⟩,⟨Z3603,Z7150,Z3603,Z3603⟩⟩,⟨⟨(R u68 Z1002 68),Z4601,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z5479,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z6732 u13 13),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3830,(R Z7297 u13 13),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7350 u13 13),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z4642,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨(R Z2857 u103 103),(R Z6759 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z228,Z4141,Z7582,Z228⟩,⟨Z1235,(R Z4794 u78 78),Z1235,Z1235⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6879,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨Z493,Z4277,Z493,Z493⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5088,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u112 Z2482 112),Z6226,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3471,Z7024,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R Z4472 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6518,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,Z7199,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3958,(R Z7392 u13 13),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z4694,Z1113,Z1113⟩,⟨Z1998,Z5582,Z1998,Z1998⟩,⟨(R Z2907 u128 128),Z6783,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z289 15),Z4173,Z7667,(R u15 Z289 15)⟩,⟨Z1302,(R Z4820 u78 78),Z1302,Z1302⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),Z5990,(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,⟨(R u64 Z3174 64),Z6913,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u95 Z1487 95),Z5129,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2560,(R Z6280 u13 13),Z2560,Z2560⟩,⟨Z3540,(R Z7064 u13 13),Z3540,Z3540⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨(R Z1814 u103 103),(R Z5372 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,Z7235,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4002 u78 78),Z7437,(R u4 Z155 4)⟩,⟨Z1139,(R Z4751 u78 78),Z1139,Z1139⟩,⟨(R u112 Z2073 112),Z5701,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2935 121),(R Z6813 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4205,Z7715,(R u4 Z351 4)⟩,⟨Z1341,(R (R Z4854 u78 78) u103 103),Z1341,Z1341⟩,⟨Z2347,Z6069,Z2347,Z2347⟩,⟨Z3335,Z6946,Z3335,Z3335⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4354,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),Z5192,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2623,Z6350,Z2623,Z2623⟩,⟨Z3577,Z7114,Z3577,Z3577⟩⟩,⟨⟨Z970,(R Z4538 u103 103),Z970,Z970⟩,⟨(R u68 Z1851 68),Z5427,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6714,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3791,Z7275,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4035 u78 78),Z7494,(R u68 Z171 68)⟩,⟨Z1186,(R Z4772 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2167 106),(R Z5752 u103 103),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3011 57),Z6841,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4238,Z7819,(R u65 Z418 65)⟩,⟨(R u95 Z1385 95),(R Z4892 u78 78),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2401,(R Z6150 u108 108),Z2401,Z2401⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩,⟨⟨(R Z677 u13 13),Z4389,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5257,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z2692 u60 60),(R Z6430 u108 108),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3637,Z7167,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,Z5487,Z1925,Z1925⟩,⟨(R u53 Z2807 53),Z6737,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3837,(R (R Z7302 u13 13) u108 108),Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29602 ok29602)
