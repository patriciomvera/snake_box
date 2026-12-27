import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963857188119035934) (lf 155653) (lf 155653)) (node (lf 15906218149) (lf 7305586271203111387150) (lf 15906218149) (lf 15906218149)) (lf 69825498701911) (lf 3457387)) (node (node (lf 13624254603) (lf 139646432886830) (lf 13624254603) (lf 13624254603)) (node (lf 12819325107) (lf 108861986488346) (lf 12819325107) (lf 12819325107)) (lf 1941613) (lf 8926216238)) (node (node (lf 84023517546404981246148614) (lf 102261024309302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217785703672605851654) (lf 101166881374256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 208915598835820) (lf 1134993975837704220)) (node (node (lf 2617548835) (lf 1026932871938179148) (lf 2617548835) (lf 2617548835)) (lf 5839167571) (lf 3408175) (lf 117654187327516))) (node (node (node (lf 1597579) (lf 1135001672419229740) (lf 1597579) (lf 1597579)) (node (lf 97318323159184) (lf 7674728318260832927758) (lf 97318323159184) (lf 97318323159184)) (lf 14967029918) (lf 3219847)) (node (node (lf 918828891648401540) (lf 139646433083438) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228341807) (lf 96768163708966) (lf 4228341807) (lf 4228341807)) (lf 1957999) (lf 6040240133)) (node (node (lf 12416393367) (lf 1026938369496236086) (lf 12416393367) (lf 12416393367)) (node (lf 14027399367) (lf 114362497499206) (lf 14027399367) (lf 14027399367)) (lf 3162371) (lf 5234868252)) (node (node (lf 1368103) (lf 1135023662652145748) (lf 1368103) (lf 1368103)) (lf 119311307530389) (lf 3522875) (lf 774706002561171486))) (node (node (node (lf 581639) (lf 94564040425516) (lf 581639) (lf 581639)) (node (lf 31339638464533) (lf 108861583835156) (lf 31339638464533) (lf 31339638464533)) (lf 129757741613220) (lf 94566925828124)) (node (node (lf 5436219409) (lf 1135033558256893998) (lf 5436219409) (lf 5436219409)) (node (lf 17047216314) (lf 1556542) (lf 17047216314) (lf 17047216314)) (lf 13577299093589848621104) (lf 1135019265209892940)) (node (node (lf 102265185853578) (lf 1035930175722340410) (lf 102265185853578) (lf 102265185853578)) (lf 44535388921869) (lf 3162383) (lf 1144013269854748700)) (node (node (lf 7046832169) (lf 139646433230938) (lf 7046832169) (lf 7046832169)) (lf 119311441649815) (lf 3457357) (lf 9297969747952281223198))) (node (node (node (lf 1646725) (lf 1144008871808598060) (lf 1646725) (lf 1646725)) (node (lf 93696104730989123407855654) (lf 101165136543766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638257833) (lf 1026915281966759980)) (node (node (lf 12013723795) (lf 954862083089530932) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 7674593222366639472676) (lf 14161600707) (lf 14161600707)) (lf 7852564565) (lf 1135032459349426276)) (node (node (lf 10551960982613777399830) (lf 1144016568389943354) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 52232104501263) (lf 3522845) (lf 102261024309276)) (node (node (lf 11611234467) (lf 104463000387596) (lf 11611234467) (lf 11611234467)) (lf 977398781112287384) (lf 3318163) (lf 8412553054010376405022)))) (node (node (node (node (lf 548875) (lf 1026907583170691102) (lf 548875) (lf 548875)) (node (lf 26941189316623) (lf 96766553096206) (lf 26941189316623) (lf 26941189316623)) (lf 69825498701855) (lf 3441009)) (node (node (lf 13624369291) (lf 102261024309294) (lf 13624369291) (lf 13624369291)) (node (lf 855786745484361882) (lf 1261594) (lf 855786745484361882) (lf 855786745484361882)) (lf 892973) (lf 138547391594542)) (node (node (lf 7895918115861830975622) (lf 112156629106742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486466154191170060422) (lf 108863462883376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2072813) (lf 837764092583575580)) (node (node (lf 12013854883) (lf 1144030862041055310) (lf 12013854883) (lf 12013854883)) (lf 14430150867) (lf 3424565) (lf 1144031961552699420))) (node (node (node (lf 7158066364012550996100) (lf 94563234922540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318323159184) (lf 118756785979406) (lf 97318323159184) (lf 97318323159184)) (lf 1585320401457315920) (lf 3441021)) (node (node (lf 81605370723237347941498886) (lf 117653784674350) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228309023) (lf 1359910) (lf 4228309023) (lf 4228309023)) (lf 909359) (lf 126452763508790)) (node (node (lf 14564139161) (lf 125351037190198) (lf 14564139161) (lf 14564139161)) (lf 15638012101) (lf 3547567) (lf 6442827804)) (node (node (lf 88859811120682653817520134) (lf 1135023662652194900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14564368533) (lf 3473729) (lf 9297933719155262193694))) (node (node (node (lf 1630343) (lf 954857685445673004) (lf 1630343) (lf 1630343)) (node (lf 12416622771) (lf 1212436) (lf 12416622771) (lf 12416622771)) (lf 13208400242012188368934) (lf 8925921308)) (node (node (lf 11879456909) (lf 98962489393204) (lf 11879456909) (lf 11879456909)) (node (lf 4228325425) (lf 127556503011396) (lf 4228325425) (lf 4228325425)) (lf 974965) (lf 138547391594574)) (node (node (lf 156132597514252) (lf 954865382027067450) (lf 156132597514252) (lf 156132597514252)) (lf 13758980293) (lf 3326223) (lf 117653515976732)) (node (node (lf 15637749927) (lf 1144039658134208608) (lf 15637749927) (lf 15637749927)) (lf 999917878962176198) (lf 3457359) (lf 954849988058726430))) (node (node (node (lf 1384601) (lf 98961281417262) (lf 1384601) (lf 1384601)) (node (lf 3825655849) (lf 122055857782806) (lf 3825655849) (lf 3825655849)) (lf 893003) (lf 1144008872278605868)) (node (node (lf 46731190542357) (lf 9298122882434240004148) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926090784102505085681668) (lf 7674737337554715590692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523800663) (lf 1144052852743716988)) (node (node (lf 105014032031887) (lf 1144016568389992506) (lf 105014032031887) (lf 105014032031887)) (lf 53331750412365) (lf 3195173) (lf 1144016568389681180)) (node (node (lf 12550758539) (lf 118756651761676) (lf 12550758539) (lf 12550758539)) (lf 1558295504352788506) (lf 3473761) (lf 918821190637289502)))) (node (node (node (node (lf 1138821) (lf 9298185920734395400222) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 1163278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 69825364451407) (lf 3359091)) (node (node (lf 81000833945388945089052676) (lf 112155421147182) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16980025517) (lf 7305703371390492999706) (lf 16980025517) (lf 16980025517)) (lf 8389500973) (lf 98964972617780)) (node (node (lf 1253401) (lf 6443089974) (lf 1253401) (lf 1253401)) (node (lf 5436416071) (lf 108863999754296) (lf 5436416071) (lf 5436416071)) (lf 1720444884563509310) (lf 94564442800156)) (node (node (lf 88253503491431971867082756) (lf 1144031961552699470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430134419) (lf 3424567) (lf 125351037239324))) (node (node (node (lf 565253) (lf 837764093925867564) (lf 565253) (lf 565253)) (node (lf 3959873587) (lf 84672327663636) (lf 3959873587) (lf 3959873587)) (lf 13134604257418583777348) (lf 3359103)) (node (node (lf 86871083442310) (lf 6443188270) (lf 86871083442310) (lf 86871083442310)) (node (lf 8523341855) (lf 114361021104176) (lf 8523341855) (lf 8523341855)) (lf 8523735119) (lf 102261024309255)) (node (node (lf 32437539397651) (lf 139646433230902) (lf 32437539397651) (lf 32437539397651)) (lf 5302231115) (lf 3227913) (lf 139646432821276)) (node (node (lf 1384489) (lf 1026938369496318038) (lf 1384489) (lf 1384489)) (lf 52232775721031) (lf 3195205) (lf 86867458768926))) (node (node (node (lf 79791760605869320014184452) (lf 9371909854331165917228) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12148170901) (lf 7674638249566820237332) (lf 12148170901) (lf 12148170901)) (lf 128108608413863) (lf 139646903238684)) (node (node (lf 1543675923) (lf 8486340042399976734772) (lf 1543675923) (lf 1543675923)) (node (lf 21475344432) (lf 127556637229126) (lf 21475344432) (lf 21475344432)) (lf 974899) (lf 1144031962022789206)) (node (node (lf 34636696870935) (lf 963872581281824826) (lf 34636696870935) (lf 34636696870935)) (lf 14027432077) (lf 3277077) (lf 126450682740764)) (node (node (lf 12416589993) (lf 78074720927756) (lf 12416589993) (lf 12416589993)) (lf 1777753) (lf 3424599) (lf 1026907583170396190))) (node (node (node (lf 1138699) (lf 1135006070465789998) (lf 1138699) (lf 1138699)) (node (lf 12416622745) (lf 7674638250666331865110) (lf 12416622745) (lf 12416622745)) (lf 614443) (lf 102263507337262)) (node (node (lf 83418980840614172431630340) (lf 1026919677798645812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125908377247941) (lf 101166210285606) (lf 125908377247941) (lf 125908377247941)) (lf 7986667575) (lf 86865042718748)) (node (node (lf 122606218043535) (lf 9372080998813587701818) (lf 122606218043535) (lf 122606218043535)) (lf 6510223433) (lf 3162407) (lf 6040436764)) (node (node (lf 11068532859376786292772) (lf 6789194529629104635916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 2064596) (lf 3424613) (lf 963857187447881758)))) (node (node (node (node (lf 1138823) (lf 963864884029014060) (lf 1138823) (lf 1138823)) (node (lf 401455) (lf 96766553096206) (lf 401455) (lf 401455)) (lf 69825364418591) (lf 3506547)) (node (node (lf 112711552868493) (lf 6040436782) (lf 112711552868493) (lf 112711552868493)) (node (lf 16912957612) (lf 96768029491236) (lf 16912957612) (lf 16912957612)) (lf 15906676909) (lf 102263507337270)) (node (node (lf 3825410069) (lf 116554675683382) (lf 3825410069) (lf 3825410069)) (node (lf 7047028805) (lf 7674737355146901635140) (lf 7047028805) (lf 7047028805)) (lf 17114710238) (lf 98959536537628)) (node (node (lf 99517413531813) (lf 126450683084878) (lf 99517413531813) (lf 99517413531813)) (lf 12544308436063486623764) (lf 3391803) (lf 1135032458745249820))) (node (node (node (lf 1613957) (lf 7896125292435443646508) (lf 1613957) (lf 1613957)) (node (lf 12550824099) (lf 96766955749396) (lf 12550824099) (lf 12550824099)) (lf 129757943210180) (lf 3473791)) (node (node (lf 3288473615) (lf 125351037239342) (lf 3288473615) (lf 3288473615)) (node (lf 69823216672815) (lf 122058139484216) (lf 69823216672815) (lf 69823216672815)) (lf 17047609574) (lf 1144016568860000314)) (node (node (lf 102815008776331) (lf 918836585008037946) (lf 102815008776331) (lf 102815008776331)) (lf 13758980235) (lf 3195149) (lf 963869282075574300)) (node (node (lf 7046766631) (lf 9372081014206750490710) (lf 7046766631) (lf 7046766631)) (lf 122610110882003) (lf 3227975) (lf 810734797969588254))) (node (node (node (lf 1646727) (lf 1144008871808548908) (lf 1646727) (lf 1646727)) (node (lf 34638441930791) (lf 114359142055956) (lf 34638441930791) (lf 34638441930791)) (lf 130857387475110) (lf 837764097616855084)) (node (node (lf 10403094675) (lf 954862082686828596) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 1704016) (lf 5033730115) (lf 5033730115)) (lf 1720498) (lf 125353251864672)) (node (node (lf 52231030431771) (lf 102261024571450) (lf 52231030431771) (lf 52231030431771)) (lf 44535523139599) (lf 3227927) (lf 102259816349724)) (node (node (lf 3154485291) (lf 7231790286609372577804) (lf 3154485291) (lf 3154485291)) (lf 14564384969) (lf 3440987) (lf 7822257243650597011486))) (node (node (node (lf 2885902347) (lf 117653515976750) (lf 2885902347) (lf 2885902347)) (node (lf 1414164371814629402) (lf 96767358402586) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1958091) (lf 5234868231)) (node (node (lf 954862087250813060) (lf 102259816349750) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412670172896167501956) (lf 8191291208715307974694) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1769656) (lf 954849988058529820)) (node (node (lf 999886538786652302) (lf 1144026463994495052) (lf 999886538786652302) (lf 999886538786652302)) (lf 114912656949392) (lf 3391789) (lf 963886874261880860)) (node (node (lf 11611234445) (lf 6493920524759159963662) (lf 11611234445) (lf 11611234445)) (lf 53332690034767) (lf 3424615) (lf 1144001175227056158))))) (node (node (node (node (node (lf 548869) (lf 9298122870339612098590) (lf 548869) (lf 548869)) (node (lf 8707655931444491223180) (lf 82472901722126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332690001951) (lf 3285391)) (node (node (lf 10403045515) (lf 102259816349742) (lf 10403045515) (lf 10403045515)) (node (lf 12819325083) (lf 114359544709146) (lf 12819325083) (lf 12819325083)) (lf 893029) (lf 8926265390)) (node (node (lf 118207768879251) (lf 1035930175722176566) (lf 118207768879251) (lf 118207768879251)) (node (lf 98531217821732469624815622) (lf 7231979457584931782704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 25502392436) (lf 1144001175226662940)) (node (node (lf 2885984291) (lf 1035940071327137868) (lf 2885984291) (lf 2885984291)) (lf 6107603027) (lf 3440943) (lf 1026938369496236060))) (node (node (node (lf 1335443) (lf 1144008871808188460) (lf 1335443) (lf 1335443)) (node (lf 11879678120) (lf 8191237152325639897102) (lf 11879678120) (lf 11879678120)) (lf 139652943757470) (lf 3375485)) (node (node (lf 43433863667727) (lf 963886874261880878) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341791) (lf 101166210285606) (lf 4228341791) (lf 4228341791)) (lf 909415) (lf 6040240135)) (node (node (lf 14563877015) (lf 1035945568885194806) (lf 14563877015) (lf 14563877015)) (node (lf 14564270279) (lf 118760544075846) (lf 14564270279) (lf 14564270279)) (lf 3195139) (lf 116553870065692)) (node (node (lf 56628540203047) (lf 1144030862041104468) (lf 56628540203047) (lf 56628540203047)) (lf 14295916741) (lf 3350935) (lf 774706003366477854))) (node (node (node (lf 1171591) (lf 94564443078700) (lf 1171591) (lf 1171591)) (node (lf 11363716797751741530148) (lf 114359142055956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1892455) (lf 8925855772)) (node (node (lf 9731956877) (lf 1144052852273938478) (lf 9731956877) (lf 9731956877)) (node (lf 139650796044446) (lf 108864805060676) (lf 139650796044446) (lf 139650796044446)) (lf 1657385143260282928) (lf 1144026464464650316)) (node (node (lf 102264984453258) (lf 1135009369000886330) (lf 102264984453258) (lf 102264984453258)) (lf 44535388872717) (lf 3211535) (lf 102258474139676)) (node (node (lf 11342766245) (lf 1144039658134208602) (lf 11342766245) (lf 11342766245)) (lf 122609976631495) (lf 3490125) (lf 9371756724247253647390))) (node (node (node (lf 1253521) (lf 9371972904725949218860) (lf 1253521) (lf 1253521)) (node (lf 93696104730989123407855638) (lf 104463671476246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638241449) (lf 1035922481221517356)) (node (node (lf 14161207443) (lf 954862083492184116) (lf 14161207443) (lf 14161207443)) (node (lf 945866985711370435) (lf 6789194542823244169252) (lf 945866985711370435) (lf 945866985711370435)) (lf 7852564533) (lf 1144039658604183652)) (node (node (lf 10551960982613777399822) (lf 1026922976333529146) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644900102929465414) (lf 3359007) (lf 1026922976333217820)) (node (node (lf 12550774955) (lf 107761535320076) (lf 12550774955) (lf 12550774955)) (lf 1558297154224275530) (lf 3375457) (lf 8486340030305348829214)))) (node (node (node (node (lf 286739) (lf 1144001175227154462) (lf 286739) (lf 286739)) (node (lf 34637904994319) (lf 104463134605326) (lf 34637904994319) (lf 34637904994319)) (lf 52232909938767) (lf 3457393)) (node (node (lf 7453250302387237781643) (lf 1035930175722176558) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840493) (lf 6494001596149522546714) (lf 12550840493) (lf 12550840493)) (lf 8389501029) (lf 139646903238702)) (node (node (lf 963853893275631750) (lf 116553870327862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1035945575462789254) (lf 114361021104176) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2089087) (lf 94563234840604)) (node (node (lf 801734203301724323) (lf 117653784674382) (lf 801734203301724323) (lf 801734203301724323)) (lf 14295916739) (lf 3473717) (lf 6443188252))) (node (node (node (lf 106501) (lf 94564040228908) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 122055320911886) (lf 1466419) (lf 1466419)) (lf 193520556818520) (lf 3473789)) (node (node (lf 87420906365067) (lf 117654187327534) (lf 87420906365067) (lf 87420906365067)) (node (lf 8523341879) (lf 101166881374256) (lf 8523341879) (lf 8523341879)) (lf 8523735143) (lf 139646903238710)) (node (node (lf 1269787) (lf 139646433181750) (lf 1269787) (lf 1269787)) (lf 14564335817) (lf 3383707) (lf 125351036829724)) (node (node (lf 92370185240710) (lf 1144030862041153620) (lf 92370185240710) (lf 92370185240710)) (lf 972894631594852500) (lf 3506497) (lf 86865042849822))) (node (node (node (lf 598033) (lf 963864884297777196) (lf 598033) (lf 598033)) (node (lf 101716973740197) (lf 7231862348601457147924) (lf 101716973740197) (lf 101716973740197)) (lf 13208400242012120989734) (lf 102263507337244)) (node (node (lf 14026940557) (lf 1144013269854765108) (lf 14026940557) (lf 14026940557)) (node (lf 175926021652528) (lf 1605700) (lf 175926021652528) (lf 175926021652528)) (lf 958547) (lf 139646903238734)) (node (node (lf 156132597465100) (lf 8486457139288823463994) (lf 156132597465100) (lf 156132597465100)) (lf 13758980237) (lf 3178773) (lf 6040240156)) (node (node (lf 11879653541) (lf 1135033558256894048) (lf 11879653541) (lf 11879653541)) (lf 999917878962176150) (lf 3342673) (lf 963857187447685150))) (node (node (node (lf 1646745) (lf 963869282075574318) (lf 1646745) (lf 1646745)) (node (lf 3825655833) (lf 1228822) (lf 3825655833) (lf 3825655833)) (lf 892971) (lf 1144008871808172039)) (node (node (lf 46732801187861) (lf 9371909858729212428340) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 7674638259462424887334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523800631) (lf 774706000279355420)) (node (node (lf 122606218076303) (lf 8486529196882861523002) (lf 122606218076303) (lf 122606218076303)) (lf 5436465229) (lf 3227941) (lf 112155421147164)) (node (node (lf 1417261) (lf 122055186694156) (lf 1417261) (lf 1417261)) (lf 12765570287405265141786) (lf 3490145) (lf 918821191845249054)))) (node (node (node (node (lf 1204357) (lf 810742494416715820) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 7674593210272011567118) (lf 1450033) (lf 1450033)) (lf 52232909873183) (lf 3391859)) (node (node (lf 81000834017446539126980612) (lf 112156629106734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12483723436) (lf 96767358402586) (lf 12483723436) (lf 12483723436)) (lf 7315497005) (lf 954862085975212084)) (node (node (lf 1677910037) (lf 125351037091894) (lf 1677910037) (lf 1677910037)) (node (lf 5973286983) (lf 108864402407486) (lf 5973286983) (lf 5973286983)) (lf 1720444884026638398) (lf 1026915279751708700)) (node (node (lf 88255274378863047984037892) (lf 6443188302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 963886882651390098) (lf 3473719) (lf 126450683084828))) (node (node (node (lf 1155205) (lf 837764094731173932) (lf 1155205) (lf 1155205)) (node (lf 12550840499) (lf 6051225691885624573972) (lf 12550840499) (lf 12550840499)) (lf 13134604257418583777316) (lf 3383707)) (node (node (lf 86871016292486) (lf 126450683035694) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638576148527) (lf 122057602613296) (lf 34638576148527) (lf 34638576148527)) (lf 8523735087) (lf 1026922978548154426)) (node (node (lf 50031738724379) (lf 1144039658134208566) (lf 50031738724379) (lf 50031738724379)) (lf 6107537483) (lf 3260681) (lf 918833285130780700)) (node (node (lf 2751782949) (lf 1035945568885276758) (lf 2751782949) (lf 2751782949)) (lf 48934106488855) (lf 3227973) (lf 86867861422110))) (node (node (node (lf 1187975) (lf 94564443177004) (lf 1187975) (lf 1187975)) (node (lf 12416622757) (lf 96766955749396) (lf 12416622757) (lf 12416622757)) (lf 130857454854342) (lf 94566925844524)) (node (node (lf 1812111379) (lf 9371783757939645825076) (lf 1812111379) (lf 1812111379)) (node (lf 175926021652528) (lf 1622086) (lf 175926021652528) (lf 175926021652528)) (lf 679987) (lf 139646433181701)) (node (node (lf 52228882915351) (lf 8486466146488078221370) (lf 52228882915351) (lf 52228882915351)) (lf 13758931085) (lf 3293461) (lf 138546787041308)) (node (node (lf 15637815465) (lf 6493893502061884063756) (lf 15637815465) (lf 15637815465)) (lf 53332287348821) (lf 3277145) (lf 1134993975837900830))) (node (node (node (lf 1006739467) (lf 1144013269854748718) (lf 1006739467) (lf 1006739467)) (node (lf 101716906541208) (lf 7674674279463350894614) (lf 101716906541208) (lf 101716906541208)) (lf 1630363545496010794) (lf 112159112134702)) (node (node (lf 810731505810817156) (lf 1135006070466150452) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7822338331541218279556) (lf 7674701309857208188966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638143161) (lf 837756396002066460)) (node (node (lf 122608365592727) (lf 963882476215320652) (lf 122608365592727) (lf 122608365592727)) (lf 6510223377) (lf 3227943) (lf 6443089948)) (node (node (lf 11068532859376786292748) (lf 96766418878476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 2064588) (lf 3457381) (lf 86867459031070)))) (node (node (node (node (lf 1597575) (lf 94564040163372) (lf 1597575) (lf 1597575)) (node (lf 401453) (lf 101164599672846) (lf 401453) (lf 401453)) (lf 69825364353055) (lf 3252619)) (node (node (lf 774698310208405636) (lf 6443089966) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16912908460) (lf 101166076067876) (lf 16912908460) (lf 16912908460)) (lf 16980484301) (lf 112159112134710)) (node (node (lf 5972893717) (lf 1144030862041055286) (lf 5972893717) (lf 5972893717)) (node (lf 5973352521) (lf 8191246189211708604484) (lf 5973352521) (lf 5973352521)) (lf 17114710206) (lf 3624255516)) (node (node (lf 125906229502117) (lf 138546787385422) (lf 125906229502117) (lf 125906229502117)) (lf 12544308434414017740820) (lf 3440955) (lf 1135033558256893980))) (node (node (node (lf 122887) (lf 918828888023990316) (lf 122887) (lf 122887)) (node (lf 12550824083) (lf 101165002326036) (lf 12550824083) (lf 12550824083)) (lf 129757943210148) (lf 3506559)) (node (node (lf 5435957263) (lf 126450683084846) (lf 5435957263) (lf 5435957263)) (node (lf 69823216607263) (lf 1507384) (lf 69823216607263) (lf 69823216607263)) (lf 7047094321) (lf 112159112151116)) (node (node (lf 837756402512576650) (lf 8486421110491804434490) (lf 837756402512576650) (lf 837756402512576650)) (lf 112163810721930) (lf 3244301) (lf 98962086723612)) (node (node (lf 3288670245) (lf 125351037239386) (lf 3288670245) (lf 3288670245)) (lf 119311441748119) (lf 3260743) (lf 810734799580200990))) (node (node (node (lf 1187973) (lf 1026915279752134700) (lf 1187973) (lf 1187973)) (node (lf 34638441930775) (lf 118757188632596) (lf 34638441930775) (lf 34638441930775)) (lf 1908841) (lf 94566926106668)) (node (node (lf 12013707411) (lf 98962086936628) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 1769560) (lf 13356277955) (lf 13356277955)) (lf 8389566565) (lf 138547391594592)) (node (node (lf 34636696838159) (lf 1026922976333479994) (lf 34636696838159) (lf 34636696838159)) (lf 52232238784583) (lf 3277079) (lf 954865381221548060)) (node (node (lf 3959791659) (lf 82472767504396) (lf 3959791659) (lf 3959791659)) (lf 14564384921) (lf 3473755) (lf 7896044219945569435678))) (node (node (node (lf 9597722763) (lf 6442893358) (lf 9597722763) (lf 9597722763)) (node (lf 1414164371814563866) (lf 101165404979226) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1958059) (lf 9060335662)) (node (node (lf 47832447049751) (lf 954865381221548086) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 114360350015526) (lf 1630279) (lf 1630279)) (lf 15571026104) (lf 86867458637852)) (node (node (lf 999903581552459926) (lf 963882476886474828) (lf 999903581552459926) (lf 999903581552459926)) (lf 14027423888) (lf 3440941) (lf 116554273030172)) (node (node (lf 11879686309) (lf 81373390077966) (lf 11879686309) (lf 11879686309)) (lf 69825498701915) (lf 3457383) (lf 954849988461625374))))) (node (node (node (node (node (lf 155659) (lf 9371909846634584522782) (lf 155659) (lf 155659)) (node (lf 26941189349391) (lf 84671925010446) (lf 26941189349391) (lf 26941189349391)) (lf 69825498701903) (lf 3375473)) (node (node (lf 11476787339) (lf 963872580610506798) (lf 11476787339) (lf 11476787339)) (node (lf 12550824091) (lf 118757591285786) (lf 12550824091) (lf 12550824091)) (lf 1024109) (lf 125353251864622)) (node (node (lf 118208171548823) (lf 1135009369000722486) (lf 118208171548823) (lf 118208171548823)) (node (lf 963880284776317062) (lf 104465416306736) (lf 963880284776317062) (lf 963880284776317062)) (lf 25502392428) (lf 94561087356956)) (node (node (lf 11208532131) (lf 1135019264605683788) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 3457327) (lf 1035945568885194780))) (node (node (node (lf 1597587) (lf 810742496966901804) (lf 1597587) (lf 1597587)) (node (lf 11879678096) (lf 108861181181966) (lf 11879678096) (lf 11879678096)) (lf 17047478430) (lf 3391869)) (node (node (lf 81604190059559036492267526) (lf 116554273030190) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8523341883) (lf 108862791794726) (lf 8523341883) (lf 8523341883)) (lf 1040495) (lf 8926265398)) (node (node (lf 12416393365) (lf 1144031961552699446) (lf 12416393365) (lf 12416393365)) (node (lf 15638012103) (lf 122059079008326) (lf 15638012103) (lf 15638012103)) (lf 3416479) (lf 117653515911196)) (node (node (lf 88858040197222780681601030) (lf 1026937269984690260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295916693) (lf 3375425) (lf 774706003769131038))) (node (node (node (lf 1237127) (lf 1026915279751987244) (lf 1237127) (lf 1237127)) (node (lf 11363716797751741530132) (lf 118757188632596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 57731273252903) (lf 9060073500)) (node (node (lf 11879456911) (lf 98961281433652) (lf 11879456911) (lf 11879456911)) (node (lf 17047216286) (lf 114362363281476) (lf 17047216286) (lf 17047216286)) (lf 1657385142991847472) (lf 8926265422)) (node (node (lf 15944730714125) (lf 1144016568389845050) (lf 15944730714125) (lf 15944730714125)) (lf 12249124497688531386436) (lf 3244303) (lf 5234933788)) (node (node (lf 11879653543) (lf 1144052852273938522) (lf 11879653543) (lf 11879653543)) (lf 122609976631447) (lf 3408207) (lf 837756396002263070))) (node (node (node (lf 1384593) (lf 98959670804526) (lf 1384593) (lf 1384593)) (node (lf 1515577) (lf 108861718052886) (lf 1515577) (lf 1515577)) (lf 1049465172316979368) (lf 1135001673023848492)) (node (node (lf 12013756563) (lf 963869282344288308) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 7010555471708161441828) (lf 1613893) (lf 1613893)) (lf 7852433461) (lf 1144039658738401380)) (node (node (lf 105014032031895) (lf 1035930175722487866) (lf 105014032031895) (lf 105014032031895)) (lf 100949364644900102929465358) (lf 3522847) (lf 1035930175722176540)) (node (node (lf 11611234443) (lf 108861046964236) (lf 11611234443) (lf 11611234443)) (lf 1558297154224275482) (lf 3408225) (lf 9297996769550045495326)))) (node (node (node (node (lf 548883) (lf 1134993975838244894) (lf 548883) (lf 548883)) (node (lf 34637770711055) (lf 114358739402766) (lf 34637770711055) (lf 34637770711055)) (lf 69825364451415) (lf 3482023)) (node (node (lf 42334217805837) (lf 1135009369000722478) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980074677) (lf 6789194537325686030362) (lf 16980074677) (lf 16980074677)) (lf 7315693613) (lf 98964972421172)) (node (node (lf 963857191877664902) (lf 117653516173366) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1035945575395639430) (lf 7674701319752812838968) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1720444884563640414) (lf 963864884028997660)) (node (node (lf 1351717) (lf 117654187327566) (lf 1351717) (lf 1351717)) (lf 14295916691) (lf 3506485) (lf 138546787336220))) (node (node (node (lf 172037) (lf 94564442882092) (lf 172037) (lf 172037)) (node (lf 3691421747) (lf 82473304375316) (lf 3691421747) (lf 3691421747)) (lf 193520556818512) (lf 3506557)) (node (node (lf 711647915559436422) (lf 1135024762163740718) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228243487) (lf 104465416306736) (lf 4228243487) (lf 4228243487)) (lf 7449927759) (lf 954865384510095418)) (node (node (lf 32437673631771) (lf 125351037239350) (lf 32437673631771) (lf 32437673631771)) (lf 15638077641) (lf 3178761) (lf 126450682675228)) (node (node (lf 1035920284480454790) (lf 117654187360342) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1761367) (lf 3522881) (lf 837756396002197534))) (node (node (node (lf 598041) (lf 963864884700430380) (lf 598041) (lf 598041)) (node (lf 101716973740181) (lf 91269397528596) (lf 101716973740181) (lf 101716973740181)) (lf 131407277777095) (lf 125353251864604)) (node (node (lf 14027202705) (lf 7896044232040197341236) (lf 14027202705) (lf 14027202705)) (node (lf 175926021652528) (lf 114362497499206) (lf 175926021652528) (lf 175926021652528)) (lf 958515) (lf 1026937272199315540)) (node (node (lf 1302559) (lf 9371900854828492554298) (lf 1302559) (lf 1302559)) (lf 14027432133) (lf 3195157) (lf 6442893340)) (node (node (lf 12416524453) (lf 1144040757645852768) (lf 12416524453) (lf 12416524453)) (lf 972895731106496662) (lf 3424597) (lf 86867458834462))) (node (node (node (lf 1646761) (lf 98962086723630) (lf 1646761) (lf 1646761)) (node (lf 3825639449) (lf 7674593214670058078230) (lf 3825639449) (lf 3825639449)) (lf 909387) (lf 98964972404782)) (node (node (lf 83417800140907063963435012) (lf 98962489688116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 117111747289283) (lf 96768163708966) (lf 117111747289283) (lf 117111747289283)) (lf 7986798679) (lf 86864505847836)) (node (node (lf 122608365592731) (lf 9298194943326812946490) (lf 122608365592731) (lf 122608365592731)) (lf 6510223439) (lf 3260709) (lf 112156629106716)) (node (node (lf 26941055131685) (lf 1146892) (lf 26941055131685) (lf 26941055131685)) (lf 16980287693) (lf 3514795) (lf 9298077834343338311710)))) (node (node (node (node (lf 1335429) (lf 94563234857004) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 91268994875406) (lf 3288719405) (lf 3288719405)) (lf 69825364451359) (lf 3424627)) (node (node (lf 112709673787531) (lf 116553870327854) (lf 112709673787531) (lf 112709673787531)) (node (lf 138550948823212) (lf 101165404979226) (lf 138550948823212) (lf 138550948823212)) (lf 16980484325) (lf 98964972765236)) (node (node (lf 3825410071) (lf 138546787237942) (lf 3825410071) (lf 3825410071)) (node (lf 7047028807) (lf 118760007204926) (lf 7047028807) (lf 7047028807)) (lf 14093884494345342271550) (lf 1035922479140667420)) (node (node (lf 99517413499043) (lf 139646433181774) (lf 99517413499043) (lf 99517413499043)) (lf 1744981) (lf 3309881) (lf 138546787385372))) (node (node (node (lf 1220741) (lf 837764095133827116) (lf 1220741) (lf 1220741)) (node (lf 12148170915) (lf 84672327663636) (lf 12148170915) (lf 12148170915)) (lf 13134604257418382180388) (lf 3408255)) (node (node (lf 1187857) (lf 138546787336238) (lf 1187857) (lf 1187857)) (node (lf 69823216705591) (lf 1441840) (lf 69823216705591) (lf 69823216705591)) (lf 7449731119) (lf 1035930177802911802)) (node (node (lf 50031738740763) (lf 1144052852273938486) (lf 50031738740763) (lf 50031738740763)) (lf 6107553867) (lf 3326217) (lf 98961281417244)) (node (node (lf 3288670247) (lf 1135024762163822678) (lf 3288670247) (lf 3288670247)) (lf 103367511432038939215151174) (lf 3342661) (lf 1134993975837835294))) (node (node (node (lf 1253511) (lf 1026915279752085548) (lf 1253511) (lf 1253511)) (node (lf 12416622741) (lf 101165002326036) (lf 12416622741) (lf 12416622741)) (lf 130857454854310) (lf 810742499852582956)) (node (node (lf 1812127763) (lf 918833285265195060) (lf 1812127763) (lf 1812127763)) (node (lf 21475295280) (lf 118761215164496) (lf 21475295280) (lf 21475295280)) (lf 1666396741098422322) (lf 139646903238746)) (node (node (lf 34636696870927) (lf 9298122885732774887482) (lf 34636696870927) (lf 34636696870927)) (lf 15906480269) (lf 3162391) (lf 139646432886812)) (node (node (lf 15637881001) (lf 81373255860236) (lf 15637881001) (lf 15637881001)) (lf 12691760790363645214744) (lf 3359067) (lf 1144001175226859550))) (node (node (node (lf 1812045835) (lf 102258474139694) (lf 1812045835) (lf 1812045835)) (node (lf 1531963) (lf 7674701301061115166742) (lf 1531963) (lf 1531963)) (lf 1958125) (lf 5234868229)) (node (node (lf 954846693886673028) (lf 1144013269855109172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412634141899923931268) (lf 104464745218086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1900760) (lf 918821190502694940)) (node (node (lf 122608365592719) (lf 112156629123148) (lf 122608365592719) (lf 122608365592719)) (lf 101553310987325458780586000) (lf 3260711) (lf 138546787237916)) (node (node (lf 11879686315) (lf 101164465455116) (lf 11879686315) (lf 11879686315)) (lf 1826911) (lf 3359079) (lf 86867861684254)))) (node (node (node (node (lf 1204363) (lf 94564442816556) (lf 1204363) (lf 1204363)) (node (lf 401449) (lf 104463134605326) (lf 401449) (lf 401449)) (lf 140202699579551) (lf 3449251)) (node (node (lf 918813498284261508) (lf 126450682937390) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 114360215797796) (lf 1564735) (lf 1564735)) (lf 16980484269) (lf 116557158711350)) (node (node (lf 5973155865) (lf 117653784674358) (lf 5973155865) (lf 5973155865)) (node (lf 7047094345) (lf 8191291225207982391364) (lf 7047094345) (lf 7047094345)) (lf 17114579134) (lf 102258474074140)) (node (node (lf 6641602578041397330052) (lf 139646433230926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564368595) (lf 3473723) (lf 1144052852273938460))) (node (node (node (lf 188423) (lf 918828888426643500) (lf 188423) (lf 188423)) (node (lf 837768498751226002) (lf 104463537258516) (lf 837768498751226002) (lf 837768498751226002)) (lf 1062977070777794724) (lf 3539327)) (node (node (lf 3288473613) (lf 138546787385390) (lf 3288473613) (lf 3288473613)) (node (lf 140200551866527) (lf 114361960628286) (lf 140200551866527) (lf 140200551866527)) (lf 1657385143260479568) (lf 954875280114745420)) (node (node (lf 86871821664394) (lf 963872580610670650) (lf 86871821664394) (lf 86871821664394)) (lf 1679437) (lf 3260685) (lf 98962489376796)) (node (node (lf 3825541157) (lf 126450683084890) (lf 3825541157) (lf 3825541157)) (lf 122610110881991) (lf 3342663) (lf 810734800385507358))) (node (node (node (lf 1253509) (lf 1035922479141093420) (lf 1253509) (lf 1253509)) (node (lf 31339772698647) (lf 84672461881366) (lf 31339772698647) (lf 31339772698647)) (lf 7047274597) (lf 954857687928700972)) (node (node (lf 14161191059) (lf 98962489589812) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1818718) (lf 14161584323) (lf 14161584323)) (lf 8389566549) (lf 138547525812320)) (node (node (lf 52228882882575) (lf 1035930175722438714) (lf 52228882882575) (lf 52228882882575)) (lf 44535523106831) (lf 3293463) (lf 963872580610506780)) (node (node (lf 3959808043) (lf 96766418878476) (lf 3959808043) (lf 3959808043)) (lf 14564368585) (lf 3490139) (lf 837756398149779486))) (node (node (node (lf 10403029131) (lf 125351036895278) (lf 10403029131) (lf 10403029131)) (node (lf 1414162721943142426) (lf 104463939911706) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1663147) (lf 116557158711342)) (node (node (lf 84022336846697872777953286) (lf 963872580610506806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687948871) (lf 118758396592166) (lf 56630687948871) (lf 56630687948871)) (lf 15571026104) (lf 86867861291036)) (node (node (lf 999903581552459918) (lf 112156629221452) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027391120) (lf 3457325) (lf 116554675683356)) (node (node (lf 11879686285) (lf 82472901722126) (lf 11879686285) (lf 11879686285)) (lf 53332690034719) (lf 3359083) (lf 954849988864278558))))) (node (node (node (node (node (lf 286731) (lf 86867861782558) (lf 286731) (lf 286731)) (node (lf 34637904994343) (lf 6493947546356924235790) (lf 34637904994343) (lf 34637904994343)) (lf 53332689936415) (lf 3408241)) (node (node (lf 11476885643) (lf 102260621656110) (lf 11476885643) (lf 11476885643)) (node (lf 105015911276699) (lf 122056126218266) (lf 105015911276699) (lf 105015911276699)) (lf 893005) (lf 126452763508782)) (node (node (lf 711652314142883974) (lf 1144016568389681206) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1035937878814244998) (lf 107763951239216) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 208915598835820) (lf 94561624227868)) (node (node (lf 12013838499) (lf 1144026463994642508) (lf 12013838499) (lf 12013838499)) (lf 5839151171) (lf 3375413) (lf 1135024762163740700))) (node (node (node (lf 1597603) (lf 810742497369554988) (lf 1597603) (lf 1597603)) (node (lf 11879645328) (lf 114358739402766) (lf 11879645328) (lf 11879645328)) (lf 53332690018385) (lf 3416479)) (node (node (lf 81605370651179753903570950) (lf 116554675683374) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4228309039) (lf 114360350015526) (lf 4228309039) (lf 4228309039)) (lf 909391) (lf 125353251864630)) (node (node (lf 14563877013) (lf 6443188278) (lf 14563877013) (lf 14563877013)) (node (lf 14564270277) (lf 122059750096976) (lf 14564270277) (lf 14564270277)) (lf 3514795) (lf 6040174620)) (node (node (lf 88859811084653856798556166) (lf 1035944469373648980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564368581) (lf 3408193) (lf 8412490003615593103390))) (node (node (node (lf 1368199) (lf 954857685043019820) (lf 1368199) (lf 1368199)) (node (lf 11363716797751741415444) (lf 122055723565076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 13208400242012188368966) (lf 98964972404764)) (node (node (lf 14026940559) (lf 963869282075590708) (lf 14026940559) (lf 14026940559)) (node (lf 139650796044446) (lf 118760409858116) (lf 139650796044446) (lf 139650796044446)) (lf 1657384043480219696) (lf 125353251864654)) (node (node (lf 156132597514260) (lf 954865381624414266) (lf 156132597514260) (lf 156132597514260)) (lf 12249124497688531386380) (lf 3260687) (lf 116553870131228)) (node (node (lf 12416524455) (lf 1135032458745249888) (lf 12416524455) (lf 12416524455)) (lf 118211661586583) (lf 3440975) (lf 86866653528094))) (node (node (node (lf 1646737) (lf 837768490630152238) (lf 1646737) (lf 1646737)) (node (lf 3825655861) (lf 118757322850326) (lf 3825655861) (lf 3825655861)) (lf 909421) (lf 1144008871808172037)) (node (node (lf 14161240211) (lf 963869282746941492) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 96768029491236) (lf 55531042086981) (lf 55531042086981)) (lf 8523800679) (lf 1135033558861054054)) (node (node (lf 122606218076311) (lf 1135009369001033786) (lf 122606218076311) (lf 122606218076311)) (lf 1712209) (lf 3178789) (lf 1135009369000722460)) (node (node (lf 12550758563) (lf 114358605185036) (lf 12550758563) (lf 12550758563)) (lf 1558297154224209946) (lf 3440993) (lf 9371783745845017919518)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175227203614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 122055320911886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232909938719) (lf 3539313)) (node (node (lf 80999653353768227677749252) (lf 1144016568389681198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16980074669) (lf 7231916395095520575514) (lf 16980074669) (lf 16980074669)) (lf 8389501005) (lf 837768495663366196)) (node (node (lf 963857191810515078) (lf 6040436790) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4899528773) (lf 107764488110136) (lf 4899528773) (lf 4899528773)) (lf 1720444884563640382) (lf 94564040146972)) (node (node (lf 55528894341157) (lf 1135024762163740750) (lf 55528894341157) (lf 55528894341157)) (lf 14430134467) (lf 3408183) (lf 139646433181724))) (node (node (node (lf 303109) (lf 1135001672419295276) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 82473304375316) (lf 3959857203) (lf 3959857203)) (lf 57731139018789) (lf 3539325)) (node (node (lf 79174434898054) (lf 1144031961552699438) (lf 79174434898054) (lf 79174434898054)) (node (lf 8523341871) (lf 108863462883376) (lf 8523341871) (lf 8523341871)) (lf 7449927727) (lf 102261024309253)) (node (node (lf 50029859676187) (lf 138546787385398) (lf 50029859676187) (lf 50029859676187)) (lf 15638143177) (lf 3211529) (lf 138546786975772)) (node (node (lf 126455112851590) (lf 1144031961552732246) (lf 126455112851590) (lf 126455112851590)) (lf 52232775721043) (lf 3547567) (lf 86866653462558))) (node (node (node (lf 598057) (lf 8412679162496524402732) (lf 598057) (lf 598057)) (node (lf 12148170917) (lf 6789194534027151147028) (lf 12148170917) (lf 12148170917)) (lf 131407277777063) (lf 138547391594524)) (node (node (lf 936845489248256140) (lf 837768493180338228) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 21475344440) (lf 118760544075846) (lf 21475344440) (lf 21475344440)) (lf 974931) (lf 1144030862511161428)) (node (node (lf 17044242358287) (lf 963872580879171642) (lf 17044242358287) (lf 17044242358287)) (lf 15906513101) (lf 3227925) (lf 125351036895260)) (node (node (lf 15637749925) (lf 1144052852273938528) (lf 15637749925) (lf 15637749925)) (lf 999917878962077846) (lf 3490133) (lf 86867861487646))) (node (node (node (lf 7379454317793767374980) (lf 98962489376814) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11511025036863824265240) (lf 91269531746326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 909355) (lf 8925921326)) (node (node (lf 83418980732527781374738436) (lf 1144013269855060020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840311491) (lf 7674674288259443916838) (lf 125907840311491) (lf 125907840311491)) (lf 7986798647) (lf 810734797835190300)) (node (node (lf 105014031999119) (lf 9371981919621785370682) (lf 105014031999119) (lf 105014031999119)) (lf 6510223437) (lf 3309861) (lf 1035940071326973980)) (node (node (lf 26941055082509) (lf 6789140486433576091660) (lf 26941055082509) (lf 26941055082509)) (lf 1736908) (lf 3375461) (lf 954849988058923038)))) (node (node (node (node (lf 1597573) (lf 954857684640055340) (lf 1597573) (lf 1597573)) (node (lf 3288719405) (lf 7674638246268285353998) (lf 3288719405) (lf 3288719405)) (lf 69825364418639) (lf 3473779)) (node (node (lf 112711552835723) (lf 117653516173358) (lf 112711552835723) (lf 112711552835723)) (node (lf 16912957620) (lf 114359544709146) (lf 16912957620) (lf 16912957620)) (lf 15906676941) (lf 1144013270325116980)) (node (node (lf 5972893719) (lf 116554273030198) (lf 5972893719) (lf 5972893719)) (node (lf 5436416069) (lf 122058542137406) (lf 5436416069) (lf 5436416069)) (lf 140203773386943) (lf 1135001672419213340)) (node (node (lf 125905692565667) (lf 125351037239374) (lf 125905692565667) (lf 125905692565667)) (lf 48933972254741) (lf 3359035) (lf 139646433230876))) (node (node (node (lf 1351813) (lf 918828887218683948) (lf 1351813) (lf 1351813)) (node (lf 12148170899) (lf 90169885884436) (lf 12148170899) (lf 12148170899)) (lf 128108474179749) (lf 3441023)) (node (node (lf 1140973581) (lf 139646433181742) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705583) (lf 114361557975096) (lf 69823216705583) (lf 69823216705583)) (lf 17114718439) (lf 1135009369605242938)) (node (node (lf 102815008776339) (lf 918836583800078394) (lf 102815008776339) (lf 102815008776339)) (lf 13758980291) (lf 3178765) (lf 954862082686615580)) (node (node (lf 3825541159) (lf 1144031961552781398) (lf 3825541159) (lf 3825541159)) (lf 103367511432038939215151126) (lf 3211591) (lf 1144001175226794014))) (node (node (node (lf 1384583) (lf 1035922479141044268) (lf 1384583) (lf 1384583)) (node (lf 828761849185206420) (lf 108861583835156) (lf 828761849185206420) (lf 828761849185206420)) (lf 127558852591782) (lf 94566925910060)) (node (node (lf 10134659219) (lf 918833286473154612) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 122059750096976) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 139646433181703)) (node (node (lf 52228882915343) (lf 9371909862027747311674) (lf 52228882915343) (lf 52228882915343)) (lf 8707800064226900869260) (lf 3211543) (lf 918836583665713180)) (node (node (lf 1400875) (lf 6051198665889813790732) (lf 1400875) (lf 1400875)) (lf 14564384981) (lf 3391835) (lf 837756397344473118))) (node (node (node (lf 1812062219) (lf 5234933806) (lf 1812062219) (lf 1812062219)) (node (lf 1414164371814629418) (lf 104463671476246) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1941675) (lf 8926117934)) (node (node (lf 954862087049461892) (lf 9372080995515052818484) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670170696942895236) (lf 108862791794726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1900728) (lf 86866653331484)) (node (node (lf 855771350710796430) (lf 1026932871938031692) (lf 855771350710796430) (lf 855771350710796430)) (lf 14027423944) (lf 3375405) (lf 139646433083420)) (node (node (lf 11611234469) (lf 114358605185036) (lf 11611234469) (lf 11611234469)) (lf 53332690034775) (lf 3408231) (lf 1134993975838097438)))) (node (node (node (node (lf 1335435) (lf 1026915279751725100) (lf 1335435) (lf 1335435)) (node (lf 401425) (lf 7305793436785970806798) (lf 401425) (lf 401425)) (lf 17047478486) (lf 3187075)) (node (node (lf 918828891447050372) (lf 138546787237934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228341815) (lf 1343524) (lf 4228341815) (lf 4228341815)) (lf 15906480301) (lf 117656670355510)) (node (node (lf 10268893333) (lf 117654187327542) (lf 10268893333) (lf 10268893333)) (node (lf 13490512069) (lf 114362363281476) (lf 13490512069) (lf 13490512069)) (lf 140203706269886) (lf 112155286683676)) (node (node (lf 8412526037914533249156) (lf 116554675732564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 119311307530437) (lf 3506491) (lf 774706000413687838))) (node (node (node (lf 319495) (lf 8486421102795223040044) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 107762072190996) (lf 1482805) (lf 1482805)) (lf 127558718357668) (lf 86870344319004)) (node (node (lf 5435957261) (lf 139646433230894) (lf 5435957261) (lf 5435957261)) (node (lf 12819316894) (lf 122058542137406) (lf 12819316894) (lf 12819316894)) (lf 1657385143260479536) (lf 112159112298572)) (node (node (lf 102265185853586) (lf 102261024473146) (lf 102265185853586) (lf 102265185853586)) (lf 44535388921925) (lf 3293453) (lf 1135006070465789980)) (node (node (lf 3825606697) (lf 138546787385434) (lf 3825606697) (lf 3825606697)) (lf 122610110881943) (lf 3391821) (lf 810734800788160542))) (node (node (node (lf 1384581) (lf 1135001672419639340) (lf 1384581) (lf 1384581)) (node (lf 34638307581975) (lf 96767089967126) (lf 34638307581975) (lf 34638307581975)) (lf 15638257893) (lf 94566926254124)) (node (node (lf 10403111059) (lf 1144013269854961716) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1900648) (lf 13624729795) (lf 13624729795)) (lf 8389566517) (lf 139646903238752)) (node (node (lf 52231030431759) (lf 1135009369000984634) (lf 52231030431759) (lf 52231030431759)) (lf 52232238784527) (lf 3490077) (lf 102260621656092)) (node (node (lf 3959775267) (lf 101164465455116) (lf 3959775267) (lf 3959775267)) (lf 14564368537) (lf 3539291) (lf 837756398552432670))) (node (node (node (lf 11476770955) (lf 138546787041326) (lf 11476770955) (lf 11476770955)) (node (lf 11584834533905444192282) (lf 107762474844186) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 130857723052202) (lf 117656670355502)) (node (node (lf 84023517438318590189256710) (lf 102260621656118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98530627489893313900199942) (lf 7674674293757002055728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 208915598835820) (lf 1026907583170199580)) (node (node (lf 999903581552427150) (lf 1144026463994593356) (lf 999903581552427150) (lf 999903581552427150)) (lf 1728595) (lf 3522861) (lf 117653784674332)) (node (node (lf 11611185293) (lf 6124994650483552600078) (lf 11611185293) (lf 11611185293)) (lf 53332690001999) (lf 3391851) (lf 9298113863140357341214))))))
set_option maxRecDepth 524288 in
private def p17788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e631385788b7f189c2df45bb8c6617d22b1c6330ac515d630185748adb180c2b6453d8c0614f22a3c6030a8d16e630185ba8b67186c2d945738c3615ca2acc61b0ab1153e30d854e8b5f186c2dc457f8b5e15fa2b2c5af0ac915862d785608b9b17b42e745c38bda170a2afc5ed0abd11ce30684728b97183430545898c3a16222dac61d0b99168e2d185b48b7b168c2e545b18b4616f22b7c5e10add003e310800e8ae318842d845218c3e148229ac61f0ae1135630c84d48a5f185c26a40518a6a0142296c52f00a1148e2968050801f148c0074bcf808a2f3a603c1c30355037602480dc972f01145cb4b65806a2d920d6c04703590c260248308861b0124186430780920c1a182c04906090c2e024830a835f011c0d7409f8066027a04ec033013903de01a80f681eb00d407a40f3806a03ca057c043015d02ce02180b282130114084410b808a042a087c045021d0436022810c8163010c05840ad808602b2050c0330141041e022810681f300d407c419d806e06720cfc037033d0bd601c82f485e700e417942f780720bda17cc03905f11486290800e980b086410d882093b7276c516814514b9300e0f481e709b20e461c783910051300621d84f7039a2fda57ac48d031e07c2170c2e100920f3a50eca1d04122bd25ffc3d709f10b861e783cb05c20c1a5fec38907552fee091812109f12fe61ed83cc97ef13d427b812904e52eae25784ef17ed18965d5862497ef068c2244bf589b6122c280458b8b1615f6306857c97e70cd45994b5789e22d5a5f8ca79147205144ee4b2f965e0b3a5f7c1dd16b12fb60ee8b3697d729240a289ec95ab29244f68145151118c62808ad50c61172630685c88b2f103428645078a0e165a5f4c62f0a520b322bdc18f0af52f9e11e84d897672ecc5f245f183b62d622bdc4e3091a08540ec843303e217c430e857a97cb08b4133826097c716142ce4bd997b201425f0cb530b4917562ea86330bc610a22fcc5f90c3a171a2f9c60d0be514c630d853100a12f0e0288bc303212f7e2f8861d0c512f76090806e8aab187c2aa4bdb8bf6176a309c6270c2613522a6c6210a992f6629c852e97af034407f4bd597aa0fdc1fc83fb13212f565ea899d081626da5eac40d082226325e9c993082e26b25e8c9af07fe26524c5c401080a262a5e7c123020d2f364e789bf081a26d22c8c61d0b212f2e27186158c3a185426a45418c3e150229cc6210a712f2619584f4978f10343004bc58a7218842ab4bc38ad214ba5e0c5450ad7186c2b546e58dc61b940374bbf818e01ba5decb2f05992eee094806e8bbb0f5c1f843b789d210341c283e50bba17b42cf863b04f605062378514827f050400e813e823b045408e83b68b4316842d785de977312dc28d45eb856a17aa5dbc3fb054a144a2e8c61d0ba12ed62d785a09767164c2fdc60d0bf52db615a8b6c8c6318c42cb84d18a1e134413b4bb196a6188a5acc29f16d92cc61518135166209e42388b58975f0e141fb83e2975b04d41fe83e696630a8c5984b7b89122dea5d5c6270bc92ea617e8446974f117425f4ba5865201ba299c53300a116562f085948c0314ac28645d7894a1432239c60108e5149629286248a5718c431a852b0a4a188c2eb8b6f96de2e8e2348504974318cc2ea4b9f892208545cec50517370b445ccc6250c4e169a2f5c4eb0a21149e29385ea972f037c0874b95894a13ac286438b8baa14ac2f1842c844b0e2c1c6802884470894032822289ff12cc27582b90a1d12ae27f8b7709ce12ac2874b9396ee14122ffc1c9038610ea2fec52b0bfa11ca2c0c473041e17fc31385809723149c2ee4b8f88222e3c27f86230a5617543188b48971f104419a84b10992132c2868b8d86f60f8a5c5c6270bad2e2619c833700512e1e286837b86f6175a5c2c21b097d170630685c0868f12241b58331011a0d1a5c1c4bf17031894313860696ff2cb43024b67893e2d9a5bec4a50a1d2dee10d84c296f3125421d4b7795aa18c22c1c58316eb18742fc4b7383b2085c107444b85fa112a5b8c0c9044d2dbe1f184cb0a052db61188276840b11ac23884c3040a0d925b5c1dd0432083a5b4c5d515ab18cc31145858c1a16120d5c047035514ce301853281bb0b6c18340db81ba036c26c4acf89ae0f22566c3b909b10c465668acf06222b52568c0e7073e0e4a566c31306362b32562c04916d12b0e5618311061e2b12561cacd062e2b0a564cb6b15a20c3c5644b6b862a0c645614b6985be0c125b3c1e308fd2d8e0238b6296cb036409280f296c706b4013830896c30f0c26c4b5f86420df225dcadf09762b625aec25304e5026e019809a8ad318842b445078a56188c2834b5b8b2e167c29585270c4617741f283e7099611a42834b5989a60fa25abcb570a0e188c308c52b0c2213525abc46b09aa09dc30a861d0b352d5603183e096a718cc2cb4b51846213ac13f8b4f9672143a1bdc5250c690dde1bb806706f52d3613382ce9697156430d8544969312c419a850d099e0f8a5a3c63d0b5b0b44294c5290b592d1607d81609687141423582769683066c59fc2f108812cf626f8b3b8922140259ac279099a2cd259cc6350b33189c2cc4b37845e09da59ac27b08d61402599c38307c52cc609a827a965f1694596c6330c612cae248850496530ffc19882fd06c5) (ReplayFast.packedGroup 6 0x31965bf850c984f1264632439188c2309c22c4103804600740818390998b09040c84cc38242038e08580e181c6038426c45498b621522657c0d101e1320e23a847906ad303e22c846486ab0d541a5847e961311341834a198046007c0a1451f896e147a0d4c2af05420a9c483407195ba06a403882190a6d15ae1ce84d880e315ac03881a918920c2c607837d019a031c58483611431303e662807180e20cf41b78b9786ee2b622b5c06700da072e1138ab480e3072c038454381960df20e5cab50327032411381d303a213da038c07106e62ad42a98ad880e306a455a807113da064c50841c580d2320a005c0fd001606920c9c0730326029c2a18539012607ac1114193829a055c0ae8a89172e29aa038c9ed018a089c0e881c50396074c0d8822303d62b7c54f8aa91576064c29d809300e202ba0c9c56b0ae606040c94679844e074433ac1d309f915a6192830a8a6f14dc1fb83ff113114de45483f9112d0dc65a982138b4a0b3a0d4c1a90a6e084c034821b043e087410c8ad915ba12ec1b68371084e07540e481cf0cea19e456d8abb15522a7c0c08cc30a5a148c2b485350322099c0d242138a6e06a410c821315b22b7425d836d084e19dc33d8adb065e13cc607806e842714dc0d4821b0432146423c847b08ea3124033821315b212ec1b6836f08ca2054448809906ae10dc10145378352086c10f821906ee0cf456e860f06fa031c0658a1113da01cc04985370a8202942038cae979301b4032837c8c1f0cb45e445cf8b9e080a175c45d05d506a60d48553156906a60d4837315b106a628e8cc5053a146425081a906de121c26185ad8b5a183a662c36d15b106a655a8add15b2088c0f58371084e2b6c0d48227019203144f68a1100e6024c29b8541014e05340ab815d151229ac06fc0df179d06a603481b103a2074c0e581c515762b7c54f8aa9005e060401f8cc30a5a148c2b485350327064c0c8845d04ce06a2661c119022a292453580d7195933061d48ca381b603d22b7c4851945154e066837d00da089a29fcb4d01cb2e64630404f81ca01f41428142809b039426c404b809a012c02781910ade154c29f80ed000a023a65fc497087532f61d683e09977034c0a280ee997301f404e4cb7835214d42b34cb58ade154a659c073014e0244658c5390a8532be03980a8995b0ea407a40ad80f6030c05644d1965a2d4c2684cab8b4e16942cc8b2d09a132a6239859d0c721342653c50f194b2ce413b4ca3970614025d2c0391749003629980510ab616c4080800d05fd32861c984d88af315e41664c9f81722ac264ec077014d326e05d8a08993300b4018802f1495325e1c2838113450e461c883ca986f137c61b4c9583ba084230ec31f0c39324e0c081909923049c07c439987a603ac1c083988a9b03b42a68556991f01f409e4c8d89661452645c14f141515e62bc85a699131394133822d01d609122e9c2a90ba5321e047853d0aa1321611782789907018c113439b81d60e6a1eac53307a931fe10a8ab48ba703ec2788c7e87ab174c1ea45e78bce10aa640c48f0a09042606f8108973f0ab45cf4c7f84ce08b41314c7d827e29f259ac13505462cd263dc47104fd31e6259851298ef13742814c75826a09f2121c18f048531ce0978c7187060f92637c28509b131b656082831511316e0998c5a98d7125c21c43b782660eda634c4df0a01319e08f810698cb066c21d4621896a1882631c45b08a9318626f85028a6314c42a24c5f866a028c25a836498bb08c413c4c5b96b609e2086c123021931660e381ae98af0a0c09f4201840211fa62ac54d0a59314e0cd8c5189321102627c2830585313611984d8810b021405941e9972218b428241e783ce07a41124c4b88be3022624c4b70a31311e2808b770a193116272861498872cb41f1846d0a19310622d84f4987f007c11e4c3d892a117c27a83a7087130d622d82fb08a5115e22f84568bff2e441f2445788a6115c23a85ff186a06aa61dcb770a0130e60c3819c986f03ac1cd85010b9a18b261ac185087530ce16d830498631404617cbb104f130b625b8323065e114a615cad915a60d745084c29839206aa613c1890355302e26e8c0a8b470ba42d18050984b2b6c56983b314d513565c884d4984713dc19784f898430a3415f4c1f81be30760908106983707542324c1983a209ca60bc12501e504ee11e801f0275305604180b29827036c0794a7794ee0ecc58a4c118aaa148a607c3db09f130361e884fc975f0ccc5d74c0b891e1402604c49705e210e2305c3690c152f5e5b48500975317242ed4b738a4e10b25a8c33307c52d261f682f696672fcc5d085e308552ca60e9846495a30cd41f1463386660f9a2e3c1dd04fd0ed62e385d10769189e06280b08c430764239461f95fa1114591461d85b60c2230dc3331665081625a82048c3313b45d4461788222d22306c2b516a1182e2568b288c0700f45eb45f5824209ca2f6c4a916e517861dc8ad08b9f07345ae40ed805a03b20c9c02f03250646017819085d700c417542e980620ba2049c02b0125023e015808e812300ac0484101807a040207fc03d01fd03f601e80fc81e300b407840a580760292054c03b0151029e01d80a6834f00fc0d341a9807e06a20d2c03f034903be01680ee86030104180430380820c0a17fc04105fd)) (q (ReplayFast.packedGroup 6 0xd5a0cec44119e206725c6c2ab19dd253615884150a25246e2cb8385081a2e322fec5fd0c09164e130820f0b0a164a47dc8fb054a0a7c48d48fb929a0aac47d4d4988b612fa633c4eb165a2d4c287846f16b110ce24584db086506562548c66831706540c54d41894a086c68c4d37842a076457a4bb183ba2fd45d88b58999f0c941824ba784322e9a5a3c4b304322d1c2894b3d842e076466781f28aff076410b8b3d15ea15fc3174c3b9876143a68ec45d17550c4e2428d4080030c4c000424b861e092a137c11504dd07a61fc81e8969f13ac5a74c9d890a34da633c48519392d2e0a78b4a88a301dc68e443988a210e2081c05d0205035e06b8c6696e7101c5b94d0f896e30a2677c4a519dd03b608c80ec97b302ec5ec4cb3816e32ca662c1bd1989183619c860c833f07340cf4c938366324a584c325161118662568618993f02ec64f4c9b8182326a301c1130c05178616e85e096e307445b8471d99921c722dbc07b0b6d0c2601d83089867030c6874b6d863e30ca06ec31f01b92d3e15a8b4f16d9351e10c8d4497d308645f48c609a7308dc69c4d41987633ba65fc489090a21244d48cbf051e252269fc2191a3132fe4cf877d08d2119c23581331a7e26ac1528cbf04f6133c2cf8b9107d134fe3be899f026611a42358d4104f616742cf8585172234fc1fa846708d631244d388a70432083c0d189189a8b0a8466b8d1a98bf104c62f4d43976a18bc2814d41853e246269fc99f1a7b04cc1f34cbf854a04cc5a7827a9777119c2358ca6864307445dd410185e632fc17b40cb86360304291400d81960282001c3210615000602083b3001a000c000855b020134ee0368067044d0226031837c810f0224043847e9a7308d40144c07830a301a1a2c331068934de10d8b3b17032e042614c9d843212fa5a5cc9d01aa2d2a69ac4a9042134ce31e85129a6318d42cc8c5c84730b6c26c8239005134ae03e809a8c1b025c0f2808a8abb0774306426f84de157407e409180e6024259fc497167d024605b80909a3f0c8c0374bd980ee347a073c14500ea02fc5ec8d2a809b039c0264b4b969603f2697c01d013516560a285949a5b0b6c18f82f29a5702fc1a180908b2b01d4048455d8b2a1572694c073016e029a693c3190a59349619183049a4703646564d21830e08f200cc011003201ba679c06300ca0924139424b80820b5c2d1419f8496067a60bc255182d020612a8b6480ff01fc040847e8387070c6794d1f86ba029a68ec14f0412029264ec14f193903be01680ee8b6f030c04d42e9861e0b5c17f82e90ae216da68dc2a117d9134615281db09a1346627582ab04ce2ef428740ed81a609040764d1786160c340338021015d32b60938cac96ab019c5aa4d1587120f5c1d540038b7214cc00182fe9a2701dc0524ce587063392688c1d3044d03d61d480f481df14cc2a880ee96930c9c08fcb4905e903d608f80d701e92f0e0c08bc29a1f01ec0574cf5823e33d2686c0af058205da685c47107d134260998d0787ee0e141f24bb389de0a9c5d581a317651916321864500dd341609280f89a0718d42cc827899f70a9467d4d01825201bc0e881cd040533fe2328bf6882f105c3fa4cfd883626325e9c50b17aa2f4a67dc2ab120133e6097895899ef07541394c0d80d601a42324b6387523242514c33507cd0cb61968a03819a0df24a7c29f0be22f841684451881a0fec4a84439929e10044ac4309807a280c020803f144a2854184845109ea13dc1e08cc28313062411e43c7893210e2184c03f142a01045128309035a008c0c483c716c6042a184c041144a01b40348c0d14520f0418480250215303601f8a15038e07246064cf581ae03ca1e3c3c709b12d8e035806916c533ce0c2819c98531164614845299e311040e7843891230dbc1b6889099df13ac2874ced86a60eaa675c38909b133a62808b6915a1339e2e58b8499cb17545684ccd96762e045c24cc98e3233241fa87290e422dcc397828f19992dce1b684850a022dcc3164cc999921cc4671c0710e51338601181aa957b2ac455e82c9156d332e31585cb0979165e274859699931ca466484a51996143431a8525198e1cbc31c85cb051e1c1410d848909860db43904cdf8556143a66ec3fd0855336e287846f04ed33660738392970b12245c24ccf8bfa15da297c4730a5d0be619482f8987b305c27c47198e321ca2395c45f09f51c6661e872f09ba136c26f87230e561c641f9848516823024625870508b61cb4595821b09462e0a0f4c1e915a13336382822304362ad261ecccd0e6201c466687310e361c8426583f519b21bb420e87270e4a0cd41f185db0bbe17245da8c3d0e320a341488ccf0e3930f627284e30e461cac1f68c3d0e3e182c3964cd987ea1c842658cd90e4e0cd41f185db0b96336c38c84e509c61c8c39583ed07ae30f438f84f50e5a0da422d84ad090e12f266dc14d0e360a3438e82bf053e2b0266cc14d0841335e5f082cc99a7086c1664ccf8be21c12666cccf0c6a13242528ccc999f2e2c6698723199e1c9a669c72709ba1cbc27287190b322e2c26684cb07f60f8c238828d19a533560c681f099a71c741528276999f14941fd84cb198e333c3974cd185561c6a667c3e307da0ccc38f4ccd8a1a332e1fd87269683127c5a04cc989d61c6a663c4850a09) (ReplayFast.packedGroup 6 0x347a225c1a3089617dc1f5c59917dd0ace25782b284ff12cc3184245870613941224141881a0e146e883eb04fe18d40a04c75870a3582225c4ed0895098627782608a5f13842974c4587063112639c41307cd254e28089530c5531a631185048a0f141c13e4c43976a18bc2824be39a36378c6d146318c622f8c2668ca497c7143c264863088ab0ad467742df88b2115416f8cce85670acc5f781a317c6083a2c0c1d9042a16025f4cba1165a0f9c1f2846d099e1452225c4ad08952f4610c8d6d0c5d14fe154853e9787123c6344b9b854e2fa25bbc037006a095a5b9cbd517a11e7e10d879e85e712dc22982f308a915660c08cb7192507b601f8558832304d463a84d307c9060e0dd81ed030606425a3cb07085e2b9a4cac40713290ae615c8dc092db2e84621448d891a18824b5cce70c7125961578c7892bb2ddc289495383ba12d22f5c4eb0bd5252e252851292832e6c5fa493b86da36723f1cd7d0bb5058e15681628ecb18ac2e58194885725944ae894108561d944a58d971742178c6f8842c885710ac3f1896507fa2572481c3fd18e51d964ae8765127625941b7833308561f8c1fe842d0bca2e2c5e183e691a3137c5b9476588561f8c3b2812f12ca0ff448188d107da25b414c8b4112d62fd43118ba107ce0cd44a04903847e222e1f68296885725944a0842b1206254c1ff836912ba2ebc2ed8ba10b96178c21483d109ea116c2438dda885724ec2158ba11116240c4a983ed12ba2d1c4a54deb8802361e27485d6968f361c4a0442b911624ec1f6842a92df0abc5a3442b9206254c4a583d30bc6240c4a9842b07ee2572445c96d12ca12144458df3198d240e4b289411bea25bc6f58903080a13ac286863b0a4e10146ffc36d085937f611684e50c25337e2758cde9bf714942824df9874e320a6fbc38907ae0f2a6facded12c937ce31585cb1b3a37c61b689409bdf132c2804ded883a01c26f5c4a911152f0e09787648ae70ac43b4455983662f0a005c5590ae6002a6f4c073014934b619e8d2c820f0384083439795962b6c1cb8a4898ab08ec14440d38236034c62a4de797322fd2079c01d00c603ca26acbaf070a13525efc38508162b42219c43317be2fd26f2c3f91451378e2e5859c81df03440774473866611ca5bcc38516ad070e5bc81c308a90bbe24b82ee88a302e4228410380aa040a0cfc187033d08e6024823884c308c41308bee9bc30afc28e42f3980e0bca6efc4951b3537761b483449bb7129c1b684bc9bb316646ebc1dd04ed30be61785029bab07840d54dd385b60bd21f5c59917160faa63dc36d098525de1b7848709850fae63d83ea8bd708c41fd83830bd523561b6836f12ed12c61b788d486f712c4208837a9ba32ed431e859f17220e14206851508da0faa6e7c0dd0755315662a80f09b9b04cc62e44b18962104428a455d896615726e5c2fb06c537265a98bec9b8f04cc4584dc58266201a6e1c045008605da308c1db169d09860d1859b0b220982122c0eb0c22091261ac331097a30d41b1410f81c2043a6e0c4a50625342e0998d0b04fd36fe11889268bd736fc2f542458b0e09126dfc6150c6d329e15b84b303ba329a6dec619139512d619a84b49b77108428e4cdb965a2d4c66d4bf397ae2fca6dcc48308e5235e46b836b11b936de2688576970f093c26c4581895e068c2c0461b970e186a6d9c41117e533f659c8d7a900312cc28744179002106420b480199fa20022bccd37042a15e21bdc37b15a1106e6d98db7083610544c94db79382104c4ce4db582fe05ec04180ae9b67203c40384110fe936c62488c3a9b5f01cc05b8092864b0c941e74dad854222fa6b6c5291ad936ae20e851c9b5304b45444b9997320b3a6a1c1dd1a862d626d3c21b043220722a6c0d1022615326d2c0871ae5114e25b84529b4708646ad4da18b9617a26cfc4950881367610c84a90985366e01c80370881366615482ce9b2f0fe45f94d95895a0cd42394d6b83b208546b54b57853e08c45ab4d93825a35ea6c8c135025a1e3a6c7c45b1abd363614482330535362e153871c9b1324ac15388b69b0f102c5f944b5896a11ca598cb5317422cc22bac0470092116221ec43d0d0906960d285750ab5361610c82d0828f04bc0a34d83843235b2669cb3b1732334a21ec499087915362a680fc9b03125c21e4be781b603da2e6c025004e2f9a2c6c5cd0b1935fe099827b8542077413d4d7d8bf618626bdc29f18b935e62d0827a85df009c177819c9aef0fa4238827a9aeb15840a34d73809a050a631c133101517b625485850b9617b46318b848b0713b430a4449841e160c2244d718b0a172c10784bf18c706846314cd783ba086466b8276831708d40c54d6f896e1152446c383066a0fa20c5c1e103150dc61b88c5c86830d0426147e5911a1f9415087b4911b0a8c156888c9adb0ab41684d6b811a124c0f94d69854e0b420b1c0a30826058a6b3cab314f2054c52f4d6584321ed26b1c25d1541358619a83ea8a830ccc1f440cb8a82032a6afc26509f5357619382f69ab712a425f45bd88be11521bac0510b7a0dd26acc45f08ae0bce21d843f063e0b6c24b82f29a9f086c6a74d5791860a9c49a45bb8b7618126aac0eb1471354e026813c9aa30e0c1f440cd819a08a26a7c2191045353624481f29a9700841c94cf183fe))) (q (q (ReplayFast.packedGroup 6 0xcc364848f09fe318410c862b0b96130c1b786c4802f193425384ff00661a2426f836b002e327432940178c9a0dac25380330d12123c198805b00c20cf41bc864b09fe005401b805f002e0fd42178bc30c5617242e58363097a0bec22d827f08a606b4343844515c110be01c8b1e802f192c00b864d06d6129c0198689091e13fc00a805f178618ac2e584bd08b6192213fc0370072116c217843c802f19341b584a700661a2424784ff09be016c030833d06f200440578015002e00e402f81ad060e1a1c13f86550cba0d8432b8af88cbb19341b584a700661a2424784ff09be016c030833d06f200440578a130caf14042228cca8cab00cc344848f09be00dc57485010c56172c66284bd085e1a12326c05b00c20cf41bc836b00b6017c1138219161511f623e83568c97063c01986e90d1613fc630862b0b9606542428d9d0dbe116c0c7868b0432016c02f8227006e00e41b786c3168e0ae4371464782b6297a27fc66d0432016c02f822700c21a4434a837d09570db4585448d870a0fa2019c03309560a44110828d0026004433886590c9608540a18034806712ac146848d002a005c0308033096e31245dc8647185100ce0198ddf00be01842324261853e0982019c4ab0522123432682210c9e13fc019803703dd13fe329865709fe198a327c21b0432194a326c01500be19260d58d6e8c8f0afc20e830489ff077415944ab891a017400a805f00c212ac27f84b718922ee414082731852136427c8b61073a0f8227fc05f1bbe018467f4035806a00cc5f844cf84322ad2121c4e3048512ae02f805d04e613e45fb8015002608f46ef806108ca123400a801700c212dc6248c29159a0c12246c18f0dbe1a2c01a8039091a1b3c1f68d150daa1b0c3688baf0bb615f42558697052219a46b586508957063c24686cf0daa0fb436186df007200d468a86d1175e177c5da85db0afa377c371868b1a3634dc35c828f0cd112360c786d5031e1b2c0c786df1bbe1b8c3458d97066a176c2ef848d176a19a4148828f0d2e346c35c427f96322884511835b143d063e0c784b3055e086413f81dd062732ac168427f831e0864157805b00be089c25584b304fe142c01b803906260a3414886b70cb20b0434c8ae5160613fc217896a8627063c10c84ab0966133c14783130c8d133e267818f043212cc32a8d190cad133e0c7821900b6017c11384ab1bbe09fc01a80330c8e133c35b86490c99191e0c7821900b6017c113803500661a3c323864994a627cc667814505062a4a267c18f0432016c02f8227006e00e45a3857a8957063c10c803300b6017c11389f3006a294c0c7827f199e142c16082830c9e05145494481806e00e46cd843f09023522189cd190d310b9e0998680831f063c13f8689094a0a44329828d0cde1844338418f8cda09fc3448ddf0d0a016c01b805f044e0b9c329818f04362b9a173c05b00be089c13f8689094a00cc01b849d051e080c33881d7169e19ba15cc0370072360213fc2b90cfe0b9c267827f0ce219bc15a8dc084ff09fc15cc67f05ce133c0f1831309560ae432b44cf89ba136c65e86cc89570c4c10b81d905ce1214252803300720ae41578b3b193a12ac31583670d52320c6b8431385ce078c33f84a50cfa19bc32984dd09d60aac6d841e380b600cc01b805f093e078c113820285cf1a7c15786930cfe0b9c145823316ee099418984dd0d3a2ef432e4313894a0c4c669865685cf1a6c34684df0cfe121401b85030956370431186a90d3a2cb46ac8b7d0d4e133c1738c370c911a6e33f86bd1c0a1a6a34fc6730cfe19f46058623165a2e3433746938cfe09fc339867d0ce2302c3118b2d0d3d09fe33f827f0d5a1a6426e82b884ff121413f468d8cfe1a343498e0589ba370213fc2b704fd1a7e22a866e8cff331c3118b2d0cfe1a7c341467f8d4a37ac01a80391a2a19fa352c48517251a7e27f86a48cff19fc27f869e9c0713a42008c4684ff077413f4be583462f92700c36119652ef6155821b177a2e326fac4a5097d161e59685869ba712945c24cc5806e00e462840ef807a03ba5d6c33312352d161548b44950b0db41c58bde93d329144f48145150906465d68471032129a60ab814f14d1322e507815313f9298e53e8c8b14c51ade3598ddf0d6d198624584910cc132f624b8d9a85970b2c5f08c84996b0b5c028824b0b620e5465e82fe863f0c7c6e94b1d998a32d40764b1b85620a8c4474b1996322c741ae8b1a96330d841af8b1899630cac05a837c828313ac1188140834b0b5c17f40fd834a03f2299c3150a652e960ea8ba497a7101420d40ef822603ba4c5c98b17a5023e658808e9b230d746594d7d875235f2006c351001921d615588749a270aa414f87e68a6314c46894c639b22318c3814df39bc617c26f8c06b00da09ca54bc125152d37460e880cc9afb09546824d618032026a110c05f00b60882639c33518e5019e0338d609adb13e419784649ac301942324d1f86560df25dfc32b177d339e2428b8e83df2a7c4f681ef1569333e1578b0584322c12592c3191821126624c845f08752c861eb84f4952f09541394a59944e0d845904a2b964e2c941ae8a2a93ef27dc54b814514b115d625b8574996f08642d68d9c994b071c0d54be589d60aac5f24c7989220abc5c9880085e7117c17946318092) (ReplayFast.packedGroup 6 0x1f9a348c781081a1e2a347c4eb09ce13a44914685845e1a12332c36f0cc91a360a28a3c8d1709745a54677809a19da344c6890dfa37143ef46898d1233e43b04689825a04d43c544178cae105c40789b7081e2702343c01d04791a161168900838712dc0e14047808e07240374683920604bc6ba85de8d032d8c61e467f89c217aa33ec04d09b219de61f81428ce712a425384a3113919c633883fb08022392338c8ed081a239a337c8f511de0fdc475466d86d6226a334c76d06d61dca332c36b1085198e1b68734807300e449c836d126d19862528bac8caf195c204840307fa26ba32bc65710160fdc4024325864a13d232fccfb1b5a25a232ec3ef092a13e41ce83a709b206740c384408387117c0e1465b906e20fc30c88388cb30f5c1f74657880a10043f8453197aa14c2222c44507f610243f9406980da01a41f0453193162dcc4e0427d8b322e2c0998d3d07ca11c413e436590b621541b2886307f625bc40f436586ca14c442a841d0cad14c63d3884510b6215432c871286cb01c442d436399fa2e3218ac5cb0b920db46ed821d06ca0d8c18a85308c4b10b431285048caf195c4274659882604bc51485db0b920db462f881e8caf216c422864b87ee2a1222acd3108a90f9e031827287170ff4097838b07cd179e0d581c7039213da268c5b50bcd0d0625281db04360a94268864b195218141a04655855613ac1188379177631a2329cbb91ada13da17bcc5313910b7619482dd05ed17fe05f85948a8b0aac5978b94832b10541f240fd8c9e0fec2ff40a5843206546c782cc80171414281846709921802002c1b5001615140528005000e03f2328c2b719191456275864f17220fec1c183e308da14546fe86348c9f18ec326c3fb1295134e26982788c97076c252821b1b6e3532324cd79111919160ee84a9043212146b8859d0c56375c26685028c830a84320464385a22f845f64641890a08645ce463f85520b42318c2171ab5182e015802f006200b44eb8353149517e62428b931bd516e623483e28b430a8466b437b85560dea2bfc437153d09f6269827c8af714145b48bde8a9b09742a643b589da0bf4256840b066a0e141da8362802300445df4559802218c22a0c0111a7108e600882388a03004468041e78022079a27fc011180513f60088b88844b00441124029802200a2037c01100dd0c3e1878cb4895706bc62c81c909f9123e25b81ac890328440ad8a6a874312a41d04451824e328a0f6c02f03d9111e26e8bf28733120c1cc418f86d6063a222c50b17a510fe1558d1285bf11e416f443d836615620d2c30f03490fa605b8de88743122459e439989462e9a0b1c12f02c50de61558c668003045c000424b8062092a198c29f1b990c865608add02be284217fc4e507310b9e5d78ba90c150ae60938cc084ff060458e40a797a6106c1fc880a8013151c2dc80a700120bfa110c4470bf20d8a0f8c02d005627520f2c1270742328a0f1c385081633a20e9c4a70b9617241b58c34831f0cc42538362827b12240ec821703e100960108025028503b656082c9157501866498bc108a1017e24f81e5012e080a02ec80f0f9e0ad43ef405b8242041a01cc36f06d624fa01bc59f176a2e443178ba307d100d6008806f0642074c27b40339b9a16842a04017802201145ee4015828a03b2009c4dd17ae3542008c011002e00dc01c80130ce219bc00a8685087e314c32786530be2117c2ce86870b96128c24040158022004c338866f04620054019848b09b630c41738642802b00440098671053e19ba009c01304320a8401981dd090a017428240138026004401980170072196434c8c5304320a9c4a086b28027004400982a1054e1a62009c0350066004c008801500be016c35984db035612a4666845b1ade09fa02ec0170c4618bc5a9852904ee0b34115826516ed016e0ec80330922005c02d8cd30a0209943118b7716a608ac13b405b806612442668c431bad00d610a8033092212a42408dfb0c0d004e0088033031e00dc01c868b0d720a8401a8669042a004c371843f08b612a42408ccd0c0e13346ec4035831e005c02e805b0072017c0308c530dca004e0198011031e1ae43458bb10d5500460198017031e017402d805f00c208cc5bb828b04ca004434586690922085400986c3197a1b9426d81e30a01004e00b818f00221944019828b0cd21a2c6b5857d0c563202008c01705160044009821b0ca5004e10c801180ba0ae400b805b051600cc02f8061002218fc3208b9f0c89004600b828b0442004c008813d00690ae615e805f002a06ac008805b015e005c1458221057208365568a09041a2a8215cc017051608cc5bb82650066194c59581e38c5e14a416a403380661a2410c805b00be089c019805b00c21b241be84ab0db5005e019801500be192c00b837908b6078c36082b90dc2117432486e683c7005c0f186bb0ce6121427f8c610c56172c6ce836d0d7d078e1bc845b09fe0ae40f18661087a194c32d8c610c56172c49d865e887b13fc26f843d0cee129c64e836d0d0510f61bc845b057213fc25484df193a15fc363836d0db10de61bc801709fe00cc21786c103c619942bd8cbd0dc1078e01981e2885f1d946304379802e13fc01986890cee19cc26f84a7199a194c0f1c1e3052d09fe35a845d0d65005e00b86770952)) (q (ReplayFast.packedGroup 6 0x1a2c4ee8343147101d6354822306ee0534173854d042e1752033c03b07be0f7400c802909e62ee402380a106ee0f4411186e102e2096435484cf0cd900ee00c8065007605d428d8bb908ea11ec03a84f300ce006c32e839d074e2e1c220407589ee01d41af829280eb146c23d8d8d051a2fda01dc06500320ddc1ee803b0dc60af428b82230532033c04f8021003e01fc69281ab092a303a01dc0190053088c1bb84ba8037363414c401987be0f7400c8043186605d40b8851b08ea11ec00d806f006a140410181cf09ed006e5dc82010a3611e423d84751866010c0f5837707be0e541e88065016a03140558203030a006c2798067086e04540cd81970052096411284d904761aa4018c07506d60dbc34c401b96ba13da00cc6df07be0f740e8804709e6116c37181730a2e00640d88461039e118c36c86730076045415e829d03d60ddc1ca829705ea127464c839d09b2173411586870676027423f86b903ae006c3548030803719b401c84b10d9a375c241859d086236e418b833f05b2168a00cc0470ab201bc00c8c0f00360cec0fb83a718a1074627b83770db6074425dc4bb15691b7e36f806507ba1b8c15e851707e60a441ce83a709b217343438d2506760e440fb8c5108c91b8e1ef86e181c605da36fc0650db72fdc36cc29107e5042e27b817701c2042a36ac24f187111f619583e088ef11dc23e4339815e05e2045c33901151aa654189e7028a1aa2176c4fd05da00a2367c39d0cf9198e331873c8d8b0a0c14c405580b201541f046bd8d7a1b141b587f48d6700f4359448f808200f4532427f985a1b3c2294185830a123a125c14504fd01d636a86d90496051403a8cba849729e453f8a7b04962a0236cca39148228ec1258a3e8dab278c4f289df13ba092e0df824a8da312142bd45378dea0dbc37e42f5857a0bd21dac537113622ac45d83b511611b3e6b78305860a009c0d542598646096420746cd91aa265c46a836b13010c8e334836f06da1daa100c323061507de0fb82008d97048c07146c9819e0062164cab305922afa363c43f0f8a0a943ea45ef8436086440944e3918a0db4464439f925e0db448a4187830e086433642f5873e173417a4187896200e40c3866c8863138c2188dc90bdd0b8e10c8186805300a411282e28d83368426146b594b22b5a048c53b012100c635a8a42805700b4018802b13b11ace02086b2822b1b04516811514751b1635e87ea8963235c1b684b08d7f1afc06080bd13cd096e10c889084b309645868a7504ba2bca12cc25b14e60964536425b84b6097c577403b807a00ea35acaa7156e2a0c13f8a9c8d3f08643cf415b94c61a7c502815b14b9131635a84c48d8706ec0df8a9a8d6b030435a46a98752290a01dc03f007627fa240c4811581048635483cc82170484590810a8d8304640898a608a9b153452846ab95762b2c3558a8915b20464073454d95fe29c42a68aea8d7f277405f8ab08d77282405b89dc8d731aec35c46bd86de0db43f446bb817e02ec4e846b993ce02dc50645bf8b8616fa0a7ca891422053c53544c78086030c03744c5993e326c50b44679412297c0ae8ab2865310846f0431f898e119c26243078436086440d42db86520b6c18f845f060d01d603a8c868d6f086c10c88148cdb224433688928d6b02e450646b380762802338c0b9017a2742047c08f1a5119be08d811314cd14ce02085328aab10041fb878e8a4719c433740ef807a00b40778523072a15541f083ad0c051ab61fe89948a93258414f892a81cf0c5c07341a586ba2f642a481a48d57010401f8aa4836b2bc40da8b008d53059c1e446a7870603f20cac635025e2e2c0ca419d804e067234fca6302aa05444fe40058412001234ec0710df91a6e34d8a6919151a6e5028a5d02ba2a1a34cc9110d2e099c46e4697933224fc44d826112211a564e989f9028a281a1a1c02d017600ec0a28a8f15162a4418b8343036e0d7465a468b93e2293c0a28a8c86bf09242b5435b94560d7c1ad8a248bab1c3438587150e0e1c2422587048b8727ec1ae8a5685670b9c207866900720dbc0ee876f04320aca2dfca5513f628d45178a4d022a1a2a2d9c25317ed124e10c889686d307141f0434587f61dfa126c1dd095217f46ce41f384661d841a287670ebe07cc03883f5049a0fb43ab824909f22ffc1e8875d0eb22ebc1b485d4849b07cc119875f0eb60934236c24909f109363b0807107ea0f44599875883e708cc3af83450ece0a4438487610e8616cc3b486430b7e0fec327814d0c722e442e1824d0eb60e0c6d983e308e211a4236871d042a07ca126c233068a1d9c148870909ae0fb43ab8493175e1d745ff83d70eb209341d582e51bb9190e1618ac085db0bb401445bf89d6200438e434584661d843ac871d090a0db46ce86070b7e14945958c7717ea1c243ad876318a62d0417283450ead16ce11984731b161d0a2d7c6091bb511ce14f82a10e35103e3a2874d0e921d2c3a8836d07690b9e39387290e3e1c8439282e70e590c56151829f0de1087e10f8314874b086c40b439b89ca0e6a108c385081e0f920f9c57d0b0a11cc0f98cb304210046021801086030b5c2d785b305d60c0216ec3a507e1067e21b819f09b20e2416e400b92da188c00541878542190a011c441033a008c0c38ca08d0f007c343469398c6) (q (ReplayFast.packedGroup 6 0x2cc010801d1941001e23c8475000e0d5a015c03b069a000c00f86cb00c200ac0a740758ce21aea033c43718010186001801f0d9600a4015c51d050600ac03a4029800605e4193801f0a3211ec23a8c49040201a434e83e1035e12ec0948c0d086e00a4101869e80770184001851d0076007c28c847b08ea3124033832f009a0a0c1498203039e11940cb823d00eb013426c8d4b1ae5019e01d80030a3211ec23a851d09ee0a0c09485cf0525018600f806916aa089a01dc00306ee007c5aa803b021a02c40a786bd13ee1a7201dc00306ee147415e806106ee061c4fb403180e2369a015c2870ced007e0018519003e15ac1ee8c490056092412784f7167e11945e48df88057000c28e801f0ad60a04445401f8006147401d801f073a313415f401f8062000c28e8169057a00ec28c804d025611d414e8c4907a2050c00f85e7073a0e9c1f984d9170e1104148822b049213dc22d822306ee00ac5138afb164e0ed41048b0a805700e433686cd0432120c015403b800600c401d804d0a3a0e7426c8287027500ee01880030a3a0af4367403180060ddc1ef851908ea147414e8c49073a0e9c26c822b006208fc626823507e6038c2f38291049e0ca4124844109ee116c03a86cd090600ea018c0670006147415e839d09b21a1c1ef80e3074e0e54624820102f20ce414980b519e603140f5811506ee00c2030c32315b100c60188ad8805719cc33684bf1bc6171a001c02b0656150c0158003000f2d5468f40038006001c09f800700060a0c6dd400380c213cc001802b000e05b41bb8bc90ca62cfc1ce84d9170e30e2030c02b09ee000c003837707da15ac02ac28500c1000e003802b06560154279842102da0ddc1be8bc91772194c1f6805300062cfc5a08197009a0bb409c829680ab00ac195800700aa315c6dd405589ee05b41bb8a031792146c24f847b0b66080a027c04d191d00ae210807f005613cc003816d00aa01a45aa86531a56013c0ff84d90bc2314202ac00700aa01fe045807f18ae001a045cdbb00ff00ac003816d0a3613cc03f8c83074e01a45aa82270131001655a8a11003229ac0028aa880ff0fbc015800702da01345dc832f073a0e9c26c828500fe2ca41118c5118a6348203fc007005605b41ce84d9050a13cc55e866d160a00e4150866c80c3092414a402b8842001c015807d00aa2d541f8809b051e35ca02ac39d007f013c26c402b8056001c0b6851b19060c9c1d383e1025213da015c3ef000e0e7426c84f7050a092433b4019957629ac12e8aa8800f001c5aa8d1f0031006e24f81f908fd00662108019000e006c0348b55186600ac09486e10a2e09cc1f88291093601fc04d402b800e2d5400c801b186600ac28b82bd0126026c03f849b053100ae0bb812302e1006e0158019000e01a45aa822700aa0fc422880c302e605d400d82bd05261424611806108ee0d5c0458337158a150412b8c0705be045415e810b15b2175410d803e80c3308c15e829316da018422b8d0f004e047a030cb6d09ee116c61183d1035e119421b82570ce60af4030840f0baa07cc6f98b8480c32ad410d8060818701a45aa82270a36320c19383e1025202660768ab4807f00fc576402b8032127c003806916aa089c0a6805507a20fc422882910132145c0b9817517ee0cbc27980c308ee0d5c1018ac5180e0b7c01540298d7e2ac434a802906ba2aba015c6b30056045435f810b081e2b6433185bf04ce27d45878a95036a039a085c02b0d7e27dc55a85bf043a034635589ec81870a445fb84f3093e07ac19e83d106922db423f81f703c237546148061081e2b64331826713ea286c6c88b1080c31afc4fb8ab50b7e2a7c5448a1114d62aec554824100c1026624f851b08f6320c10183270a0213dc21b8652800f001c210404b8d3e2ad200dc4f30975001e1d483dd00960df41ef814d00320fb400d851702e605d415e8299052e026402380931a22062c2798b41047e18341ee8395067a1afc2b58237000e0804232805705d902661f6829706be13da049c1f906a9006e1ef83dd07da370c28d803500de11ec04981cf0036017c05786e08127146c23d83df07ba370c037803507da13dc0e686e30036017c057404b87be038c00c810b057213cc06180b500ca0f740a683ed072a0cf40bb8517057a0a6414b849f013208fc5a08465009607d42b5847f158a0e42025c0071baa301c1014007888607ac08a82df03ee29ac003821d0126012c5514093836e2aa2003c0d11546012c10c8007195e2952003c54b0aa214d429e856d034e324c003809313dd012e5718a4f0d1627c40c0804b03d90346554825d04de10f406880d51465042e08580c380ca0f7c0088175018637e428d410b89ee014c03283ed02160af4679827f035e2fdc14c818b0c1a089426c418584ce35120a8ca8914d6054456041279772136422c828119c2062200cc019024e0ea46be817198460f82055c25509ed006600c83ee807f00fc01589f3160e2c045298a93036e039a04ec0c50069006600c80679b760e7426c8281065100a608a80290d16358c4ed403b8cda00e46eb859d0bf6172c31886650cb500a634a8a5f169629e200cc3df07ba006401d80a1005213cc023806702ea05cc15e8293047e0e9c04e857508c201ba04ec11506ee01d4100822307a20acc33682190d2a) (ReplayFast.packedGroup 6 0xf6c0038067018636940128c831692040422f84b880cf014408585dc80530f5c014405184460012014c3ef000a17740148291044500a600283d90bba019c6248193008a146464180dd07b6001c111828f00520142033c067000a0f6c1ec800700de0c8404a406f82fe030c1dd8c6f0cf9019e00283db07b2001c033800507b60f640038c57023e1a6c04a406780ce0eec0634067813a05e2028c0710d31013e0a786b900f9006e00d816506da25e2023c4851706331a022c0050656280a020c4851702331a01fc1571415006e1b78164802b2874103820b1429004620e8c48800b0104197803f0a86001400883c101ea0efc1dd84f307b60f5c26c805107de0cf41a9860b00ce00542628a4915a62aec014801b159500fe02084f3000a004405a8005002201042798015002203d40f8803f0782011402084f307b60f5c1978377019e011c03781b108c60be40688a48807f00441e080f5077e00140a6833d007e2a2456e8ad313da28445f58e00807f0014008804109e600560b780988023004400a804f077200fa027c015002200140278011000a010427981690131013e0bf828300390056008800500820f5c1f7833d09e6348c0a683ad156a29244f68a6b01da026c0b48a1080230f5c1f78041065e013c2a183d708a2001427983ad002a0ef456680510c160d4c08a814d15b22ad4535848f1586019c0608c110021013e1eb83ef07ae1144002814d075a013c0598075067a01f2027c33d029a013a030ca1115b22a2456581a515a501460e781ff0da9005661981788023180c07f80d51461001632c804109e60f6c1eb832f002a00141a7845100a21194008807f0316354c043844f01be018203fc11f000a0f6c0288011029e0014020832f07b601442a1801100ea0f5c228809080c3045400c807e80a32f24002401b8232065a002c04107b60cbc002806107b6041c00a8041065e001423283d70036007c0a783b9077a010c1f88509159a109404284b7024e11fc11a823709f9006e00a8041065e001423280510696039c21284b7156a006c34f40e7989202560538adc80a30f5c2288094809f0eb435f807c800b047c028804f015a053c02883d7008211442798115039202b4262800480a3039c02883d70082114460a81c9039e13cc5248abb13da2a245548a9f03de092a073c6bf07ae010422884f3022a072400283d708a2305404ac6bf01230cf41d6807d949227b4544818914d501866a9807d0121005608f8041002a118c19783db092e0d4c22081ff1ac202546a984c7029e012a00ac11f0082118c1ed80150022018400c83b902760642030c041002a0d9c15c84f307ae0f440738ad50316315c28e80a700c1039e37c86fd0dee1bec055c3f919c90056020832f0572118c19e84f307b60054048cd5301061b22028c019077204ec0a74015822a07c456c8ab514922aec4f68a8914d617fc0df803d0a76039c2a78acb002a15fa004c6030012156a020c3d9075a03bc1df83c109760ddc05584bb0a860cf41a6805100ea2b240f889ed14922b7c55a8add15a62b2c50881c106c20104086830101d20242028c0b309750106020852d00a215c42d88112832f0104187411385ae0bac18140ef81560f641d680ef097629ac2a18659069a065c0f8803d13da292456f8ab51596044c30181c1017a2c920cbc14d031602cc00c40ef81560f6c1eb83d9075a12ec53580ef032302cc0a740ef8976150c07789dd14f228e430185570a7232c42ca833d06ed03be54489ed017a2fac0f889ed14922b7c30181130382155c2ad80ef0a6614e418c8ad30b2a34b456540ab81562d8a0c5c3b9027506263018bc50b2905760ae81890f2e10543c5418987fa10243c740a7814e106c22287f8830f12243184181890e0d020bec4851bb5034e01680d282eb12b4110417387fa06420b8c2a70b0105964ce836b130d057637d870307f61bf20a9caad0c8e282209dcc6f027d04a620d84450d59048e1568b1a823f0f6c0834111854615ca086cad305d22b2a085c28f0581031e26c82810581030e0bb83bf02f902d60b280988167031c68f409d85060b0204dc6030aae156c29c85471b5e085c1f4408b8116026c3bb83fb0ee1026e1fc84050f1d022e3cb877308221e2a03fcab5142202e40024069809a01f4695828f0285019e3618a99037a2aaa030c2c91571017e5be8b7f1be900ee10c821b103100d601a87970aaa1e2201ac6910aaa0d12018cc650985007e5448a6b02a62b72001c2b90005001e021809c80071b2c00380030192089c02b806907be0f7401a4003800e007c015804f000500ae1a883768007000c0038c331892080400f814f0052133c3d7402986b61ad200fc003000e30cc0bc851d057a007603e8d72803329ac56e815d1421001e00c80030076088c28c801f0a3a0074365802b000e2d5468f80b118421b140a780288033000c01d82230a32007c365802b000e0c9c62483d100d22d5468f83e1035e1afc08881290a3a05341118019006200840024019989200642074031844600c45f8403b8006146400f801d0056001c193847b08ea31241b4820304a606640cd846509ed00ae00f83ee803b000c00e803b003e1464003832706d100860b48c14803b000c28c801f0076001c0158b550a3a007428c8475015e00846ae806700be0a4a00ec281057a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf425b808d04660a2c626885f011204ac06085db020e22f2046c033096e26d449784f1137e0e144cd80e911e608b456885db0176048c4c2405f814a055c02f8033057a03b41458233090a12dc2ba851f09b20fd41bf808902560234663862b0c462e841f2892710a6041e15385ec81db055c076805f80be1214083808c8217099c5cd41078432121466380410c5618bc2e585291b46116c08384fb04ca0b34153810a81db00cc0ab8485011a047c22d845f085e03b4089411f89f6114c6b78df1038e0c1208ecc3302d62b52083c45b132626f41b5845d020d02960528967137e04cc49783310b3e2e4406040a582ae047424285050c5618bc2e58529111206ac052411d890a0474150808c823b121408e82310c8221ea08ec5050c462e845a9811d023e132c68540c181d2030208ec11f0266047428388ab08e2123208fc8b117de249a08ec1dd17de141c09989268227239c47681e311b9042e48f857b1221041e4dd8c0912f903a60d889b481cf06bc4a8408d915622c42bd889a80bf12a425188ba8067041c01980e7051a017c019808d01ce26dc14789c111ea03a44d5893109e208b4133824481d3218410d88f5126213c41168267117e076415385790952164c4e481a31812117c4e640e780be26dc0db89c0811b017c01983f3051e27044c38333011a21841d088be818326d44df8c75133501be1c28bdf16a225d202fc03300de0a3402f88e7123e129468c82191155017e060805f01ce148c4b7886e81cf129407380e9070a165c31c86370afa172c2da85890216350410d8b851232116c1cd891b05ca11c46358af51259042e4248c891059017e06084a509d2055c02f8523104e143431c85cb1ba6116c08988c880bf030407384a509d2369c68c8197105a21ec2cb848903b20abc31c805f0afa116c57a8c091259039e25280e71a8224245d680e98312214a060c06f051e00ca037c06f136a331c3118b2d171a247a037c06f094a030445e8bcd12dd03062748bc7031502ee2ed85d90bf62f2c4e38c091896116c6de406f80660a2c03789b5123e239c155819280df03a4252806f081a180449788f31a7e22f2037c4a5032d00ce0378969006625244a8838109d21abc35884a501822564286861b0c7218dc31e891b0b0a172c2e8852908e211a419a88890cbe08646ce8da3041e34d4169831d037202ec08e837481df2e342c38c8880df00cc077815700de042c430821b129e24c2085c291135626dc64b88f509ca047c45f40ef81de0a9408540ef89d20a94077411f845e351c68d812704ca166c241811f13921cac4e641279a8e363c5f14123890e074a086c2fd02e900ce01980c10219044e6af8bbc821b25a44b78888806701bc08989b712620a7c08689c1070a00cc1f68986822703a467d80ee821703a448f89ad16fa2ce419840ef894a143c31a859902de03bc0998dbe81df329c6e3827880df01bc07789cf090a25a414e89310462043409140ef80de0a74077806f053a1a94093406f80de0fd40858969139e24c408689c116b60cc2085c11302f61294085417b822601bc0bd819907ea1294352850c822701bc1fa8157022625444b38d870c6a14940de8bf512c5044e0ab81bd02f603a41fa8112837b117c27a417b925e0ad4077406f80de055c0bd89b712d2273c498829f162e2c5414c829707620ebc5898b570c3a136c17b417b99f603bc07484a5090a049c61d8635099a16642928b4302170304085406f837a0a6414b825304e21264071806f025605ea0dec15709f106d65b683c681db137c26d88f080df197c03780ed12d22724498848509b608c428381dd117d03b607484a501da122c0da41b7939e1b444ce41b589b630ea0d8c9bf0816266a0d7c959081624fa0d5c901054e22220abc00302ad069e09983e50bbe2ed40b7c27b02dd069649388b1137a112c4c9419d89e208c430a419989d2139c4d94007856e001c5f64197916223b469f89268227129424286010226311a0c9c4df1b8106461528d030a25062e4588c7910a5055e20f8156831335044934179972218b4663416f9af621ea0b2cbb50c5e331a0abc0030281053e53e868d13c105162fa8178820f00d408341418a622b72093cb7d19de13a448f406f80de273a091c5050c462cb45a9827912d233bc480411f8c2a160c27389b682330de41338212822b0e74637410b92ce25a408589588227136c4dd410d938204cc4b4410b8d1e1802083c79712de1ca2080c66f148902260f3828880d701ac04440cd819a374433a40f581ea2b6a011c19d004503fe09186c681eb2b742138ad8811f2a245088155158101ce039808e81df26fc4da8967125e04cc0a040ed92c622e42ae892c81d313a4275891e81cf214c42686611079037e15283b681ab0e1407e40d1845e184a063c21b0625030e0e28c18818310e44b440b599063692059c09705d902364c3808d10c1027652389eb028a2a1a04dcbb51a6502561588abe812304cc3244087971614945b74085857a36aa03fc13f1b5101f6275837a80df259c45e855d125d019e15588fe80a30a846eb404f965a185a022c2670a8900a60758682800f2ce4328400587ae0014014805107de10741dc813b077e01141d683d907b6088c00382b903fa0cf4027405187ae001402881fb0bba0a3c0fe8029084a0fbc284804507b2) (ReplayFast.packedGroup 6 0x11ec50c816b02ce04ac132867d194a0dfc1e1817b065a1ae456c80b505ca23ec03e80eb024228bc5268a5714b6170c12f81b3000105ee5608203033e0e5c47d4137871219f208ac007012e03e45b2829707e204dc08a8d1482eb025c0ba828f003905d604b80f916ca001c0328cb9000a05c61f8838919d9025e003841d01f205d4147817100ca001427a81d519ee00bc0bd83ef15aa025c686417b87120fb468a82db17f105d600380f902e20fc456a838907ae33b41f941719a0a049467b8b20808b001c0228ad482df0a0c14940f9813e001a009c335002503de17883aa802b0054106409f800a13e2031c09f07da03e407b80631a5d011667a8df70089055e6fb83f082730e241e64117884e27a2017c10504e500b6016802f146d04063378101022e28b2091c31b062e2b1a03ec4e300fa0db446f88db11b20aac353407d91ea237447188ed070601f2052c2a50149048627280eb07361634123411587ae0e2409081390471040e1c48dcf0791011607c80f71922040a003c023008a04540038003043213e40618ab4823b088c63f411590d621b43258868820f0d241d540e39b6a019603283e6808b0114003807100650116022810707e2001c14b82bd0a3611e45dc829b093e038c27c84f51be233dc60d806b167e0bc467840e3857a0f7c15c80e3023a04540bb4107800e008c02283ed17ce292408e80eb1422041c15e828f1582088c55a820b112a228c32588a4820f001c02283ed17ce0474149800309f213d467b8bfb0246041c0bb41238a2e05b40498ad4820f009433e4045808a008a079c37701e62b62022c00707e6011406fc00309f101161bb8ad904ca037c01c80e9059e169c2cc804481d30a8444840df86ee2b64147822304b62ad2022c0391a362242003c007008a037c47b8cc70c5e14a4465887301cf08646b440df808a001c06f80e71371037e0038033008a037c1fb89c518c218bc2948d89169a24aa06fc41f15b901160748045000e148c47488e50a56037a074c0330bf2001c022852312de21c206fcb95118d01162988033008a05bc0038033008a037c21685f9073d037e2f18b2d1bd5001e0038022803713bc25780e8800f001c00d88eb11de192c46f401b800e2dcc003801b115e0864492826705aa16ac293842d06da264200dc007020e037c1fb801a81bf22dc4bf848706de037a083c00707da041a06fcd89196d001e06f8523000e25bc435400781be148c0038deb0c7a14a409182ab05a20a3c2f7412392de219206fc0df02460fec45484a502ad05be48e804f1219049e1b7812682af086468c891c8247037c022896f10f1037e6f5863b0a4e10044b78045085a0db443b4007800e037c4758957135e04cc09140df800e129406f88cd0a46239413e8635176d037e00381570872037a027c36d085a17942f18b8b009d055e2528007045e0b8c45483fb02660642091c1131249037e02288fc80370ddc20f801b164d001e00380df11a623bc0998d070bbe2ed46bf887281bf148c09180df12de219a091c52312de21b2003c007024625843258944824f1b04216412385c622dc32588a0823f2dd423485ae820f2dcc08389a30c962622003c401008a001c200896f1bd618d45c5888717be23e2003c401008a13a411782a5000e14445dd8cdb0c6a16942cc82d1059e321413b826d08de11c42748401054a144431c80df029a243c35086a3043d044e14f826706e1041e17f83d309a103ce1b6836f12e503b61fc848506da189204dc2b70136375a04fc09f01e60282074c1a3054e08b4133859281cf23ac457810b124900960128cd8817723841488846814b0abc43a400b89d210341c2800a80a31674028408d806e0cc2037c45f036a115a02fc19b093100ce01187810066055c02f877300de0af45dc405f80461dcc3c0815700be01be3c984f50f16116c052861880bf008c3b984a70ec21e040198157096e1d3439484f10462077402f878b070a0cd4037877d05e61e44241852e80df1dcc19a821903ba129c1f6876d0cd2121c27a845b0bfa130202fc79505421912011c03300be023415e815709ea0a341478bb90a3a13e46d382230a36116c1fa81d508ea2a5c6f8846501d2008c03789b3123e22ac5d988e680470fbc01182ef06a62fc409b839318dd01be1ca83ed00de176c2e085fb0176039c30c80ec817724444168347017503a64de892711622ecc47640e79332260c1a3885c817724641f68908811b02ec0ab80e7123e13e4132808c81cf02ec0ab8107022610ac49f80e701d1044e05d810702ae0e1427c8265034e102c34b4107834a2562076cbab113503a619a838509ea0f8c22d87e2818318246d140bb817625444d68033096e263419a84a7123e0cc414f859d0b0a22ac0ee8b6b1b7206842de89b0817700cc02f815701760a7462484f507ea116c22f80c1070a069c4808889127e258c253821909e20cd424183e30bb617642e58621098220d401c829107da233c4a48685188903064ac8927132622c44dd84a717de08640ee84830b3a16142e58db9192a0d6426040bb977200ca052cbdb17bd02364a889b304c222aa044c4d31aed017e1f880a500be26fc497899b066a02244e5808d11e60a2c42f848902e222f2046c99b136a0bf427889bf070a03a41168ad10bb602ec2e4818f13090226019892f0dba)) (q (ReplayFast.packedGroup 6 0x10e48b8043051e2682021c28b11c203943bd88e10002099c6cc87fa806305bc018870100861c0c0cc8623165a2e54378403182b200c437780430e0605bc0c086f3045e02520c0c0430e06056425980310dde0a3c37582151a321bc2018c03105221baa018c04703d6010c38180310dea129410d89770c0a2cb45c686f080630fb43758031051a1be402386f300861c0c37d85eb0de100c624484c90996010c38184a50436060401883ed0df21bec0ae84e112da175c37f85770c0a18d45c28b8b08b60f8c21d847119a900c610d84c900861c0c29b815d00610606021870309361bd40c0828d0de506660cc8c810de906665958bf50dd61bfc0cc8b4118ee1be20cccc610ddd010e37b804703321bac02187010436129c0dac36d008106660cc828b00861c0437786f10367042c0ac419982b21bcc02186410e0105be37b804707f21bea021c04700e2010c0b784f902b2099410c8ab504460a3c1488198808713641158159008a086427c8ab504ca088c2d0828f0de5001e02180068167010c059408980862e9202ccceb07e1015e09984850a0a188c5d08b530111014e150829f10ed010e029804300ad014e029805906f906c601180468063129401841af94de2bdc1d98afc8093062421140438086012461540578cf6014c02b8219039506ae2538c7a83530fe456841a78446353c55a41718432056201bc29f04620cc4099803682bf057c5f740c189de08645d5817116ea11ac06041a59a3a16ec1cc41a1840215a427a4127890e12a410c812682e704d41fe8b5b02e62e443168b34806f30bc2658036833f0b0c0cdc6c7158106260c48ceb04922ffa0ccc6f31a8e1bba0c4c3ed07120f5c04f8b2101b60eac02d82db079905fe0a68275027e36a408ec18902fe1e04019811d0ec20a8c0cc873d0e9a174c2c785990d1232120ccc11d05221c440c4817f0ec20a8c3c0874d01f608c427885f10b362ed42c8863d04c609940c58b8d0f2d062e02284f8823b0a3c388811d199106263948219156a088c1478291013e1d8439e805d84ca351a023c8070f9e01741fa86fd008e1f7c118829f0312316c406404783161f3c02e87b30952086455a8223051e203408580470f7e116c626816f09e9065e1eb800283171f3c40784a519be0aac31a859903161f7c3448c5c83171ecc40784a50f9e08640c88d190315062613a805d07ea1bf440386890662167c5c886330fd60fb4638801a80bb06443d2805d051e1f3c02e81910f4a20343d9810b031101763ef8de1101e017434484550f9d064610d81eb031f088c55a418b8f4a062614587be82ff00cc37e417b980a2ad20bbc44d0ad100961ce802482eb094426c412980020562053c129014d05c625781a3089103860708bce81b7036c340416b851a000200dc171129205ac00d828d11c5006e48c8177047e05d44d5816b114e212410a81d9045a099c00d817b134e070c4d2417b9a6e162c121417782e22524147816b914e05c44a489a902ee212414588e302d61ff45e88c6082d705dc424817112920a2c0b5417783d6088c63f88a682eb05d43fe816b02e225240bb828d135105de0ba87fd02e225243be800102ee0a2c4244177914e24642758c7882eb1df44cf8415025e229c15d8be90b4a360a0b8c171135624645c686350b321df4198899e82e3011427a845b114e246465f8da307d6181a0b7c3b9000501460ee8953099a12d4028416b80021df20b4c4290bd217942e58b8b0b7236720afcb530b4a039a079c0f312f50566393872101561cc439483fb009d04961518a7c81570564390872906da1c9c38d872509e21c74118812502be0fb439183d30155057e394871909aa1c7a0acc159083a338a0acc71d062a332415f8727027e056453e40a5835202920acc133026a1bb2052c0a502b102be6318769015e2582081c1030ed20a7c3aa415991020a7c4474067854a019a0abc2231565055602d84f8828b094c6cf413784320e92048c29f0121049639787250e3a1c6438d8b790e4d0436276810c824304bc639411597fe016c6fb410597a2331a003c233000d040e1578cd081f3147c08140e98c3222ca071c4a512ba331a05bcb3118d102be0978692814304bc108409b8446025e14580c2807f00fc04b815902be281204bc03f150e0554507403f957e00fc53e40958966026a03ec409012901ce05b807280eb12a403a407b87b20c9203ac2a116d501a63078c1a807303a401c406182da315a004cc25001101160028002800f13fc1444001800e001400380f90002018427a81d5005e01140b480e2808b0004034804480c3001c00080f900c201d427a81d5005e0f3c1e5817f071e0a0c0b7849d1612369203ac00701f201d40828cf716420fc203ac0070002055a034c07501f2001c04b806500d205c465c407581f2018403d8065015d018607c8001028a075427a4001800e001400080f900ca13d403081d50451018607c80651be20df40308001000e045407c80651a5605ac03a8b65050a2d840b383ad029a00261888a49142229ac615800915a5018603080f900fa2b52030c007000a001c08a84f501f20754017800100ca02842db8177050213641e18353001a0eb40a68060822b0004149409781f201f60928c12800305d404b816d01f22d945608007022a0a3c20e849d000a04dc1f784f51b4a) (q (ReplayFast.packedGroup 6 0x660158001027e0a0c00c8c15064100660088223009500360158001001a108401580010022018c1498189000a01fc1f78353072d0036006802b0002008402380110b6e00bc02d8018805f2b7404f84168043011c008851d0026369c111810f0041003601580010022003428e822305260a0c55a8a89060e04bc34f400d805600440008add0cae0014006402d8022088a015c10500230a3c015801102060b04560401180560044148803500020602015c291051e00440158001065100ae0ac8011000613e413280510522028c03883f500560fb4147805d1a8e1d7c3ad838507a602540b4402b85220a3c1f780a300a203bc038826507ea05646a381270ead0046008828f058200441478291005600040818ac0802300ac20e829100020144008809f000a019407a8b5f159d00ae147802b006200b414880a3022200bc09a8769031202bc3ad402f82e21d7a016c291005601441478de101ca027c132807c8057004426b813b052200bc56a8291005e012400980ad03fe07f40168a8914220c2454f8ab5037601dc05c802b15b2001410c836d02aa2b6c0548101019500be0c48be680230a44008800101a20a3c01782bf177100be1488011051e33ac5f3809f000a00046f884f507de04fc56a81ff06a6314460d401181a233ac0098291013e001413284f503aa01f420e8011005e01ea03ec28f014600c40b8875b018e177c29482cf055a01f2068cceb052201240a9815d00861394148800102a613641bf878f01161d2c31a84eb01a20a3c3af415d8522054c000815d02de0a3c3b4415d8522054c000805107f60a3c081864f015e2e443ad84a50e8e2d3c26c847106fe0f8a057c38300a20fec32785150c9a2e4431a83e30b3211c459b87428093063c1478291058603fc53e80af009205744b78158831f0a3c09f418b894e0db410d85ad16f5014e029804f054e23e2033c0670a9105fe2408c1502a105ee11184ce82e3053413a813f1b520b8c0ac40219ace0084233416b8492136206ac3071a9e035401d400d801a03d2096c16b12b604b4404416b825e04cc3f041659252244c496833502ca05ac3e8416582e20594499841d1242244c496864b125105c6496816500e224ca0b5c36d07161d3a0b2c92d12520fec4b7887c82c70fe46ff41538002028a092c4cb03d1028e05181530e7e0fb439a873b024a1d0439b8db3172218ec0454153824a1d0439d8ce70e6904960ac8219156a030c0c5411d8c82056208cc22302f5041611181711569030615380c0800f001c01940a382321cca042c05b17fd01d61588057855224c2009c013000e015c03a8085027e08640238a790446189c1488a05013e028c13288dd127e0ab41654085800e015c03a8047051e369c1118a79182a315c28e8153078a31ba03ac057000e011c0288689025e0a3c14681891b4e088c4768be71aaa006a02bc057137e004c003804700a2360c2d2856302c6266a02bc013000e0414023401380ae004c003804700a222f4458804f051e04bc6d38223113629e42098c15050631bc55983c502a5015e003804700a21214458812f0a0a188c5d08c731135004e0288013000e09d4023813f00ea0a740288057124e05946c94075825a0492009c007008e05fc45e400780a2000403a8085009e05ac62682bd117a0e24003889b11621214009801a810b0144000887b053e021445e80571161021643d82910022207444d88bb03b612242f8859d1b2a22c203ac051000201d404240138256004a042c219002202146d58ab50856240414e82230182069422d8c2712c501d6028807516a616941508219059a09940c5407597de35fc493405180ea121408e876102b21dcc028878a823b04740c88710823b01d4145873d03661d3208cc119067a2e5a08cc33d064503ce6308623165a022e28581590116259203ac11d0f29017602e80750eba1e1c0ca80f30e91017603a878902b2086402e818e80eb12943ae811900ea1c34308874882331d7439c82a502321d2202ec2910e72000c14784f900ba1d720cac48518d103ce3c48b5317de02aa03ac28b0eba01d43c386550e9101d63ae84a50f0206540cc86350e9216142e5859902b217c403a82190e1a068c4bb878501e60fb402f87790efe19fc3c141998c7206565c687488303108c56e416f845e1d5413385a102b104d609f813505860492089c38d04761362077c19709f101fe147807e806b00d420b40e5883a0622027c887111201f444783fb009e220a03ec88300fa222203dc07b05c101f644380e50f5a0db419a807c81cb37b4442864b110d01f61c580aa8093000414782c3009201f40728907025a0a8c63e40e580020a3c21f864280fb00043ea87c30fce318c089404980020a3c16180e501de0ac409f8a7d0d1204bc03e8049008503be1478001033d03962528001058603bc1c180e5033503be00082c301de04de1588ac081df00043e680ef0f7903960ca894c818f1d7c6cb8758812b0db43ac401783aa005a03fc137031d00d60008034808703943bd80430ff600041488847012a031c4d140438ef6010c4a3814d00fd025604a87fb0086251c03f877a818f12940218947054a076c06340e59342010c4a386411149010e4528219156a010c11140bb860e063a04ac01b114a08640388ab5083a088c00181eb051e13e405d805d128d) (ReplayFast.packedGroup 6 0xc5dc81a109f2014c661806794ee2c4a024c0250006146c250851d07ea36ec024836d00c622642428c4100ce181c25f808500023322042c28b0d6d019e043806280930094001851b094214741fa8bb90092121402a8899188212f4043860680ab3104242817d0c12181c5ba805f01d1012606a806301b20cd4620810c804b015428e841d004a05fc01a40258a36147420e804900aa019c25083f5090a021402380790fba0cd41b6844700be1f642e281970049019e03380858a3a107402a817e80cf019c28e841d006a19043d840678a3a0fd420e80490026021403380ef1581021601a8079010e02062f2816280cf121405b40558a3a107404280888093147402483bf083a146c23d806709f10126024804b850a0022024cbb9000a146c23d828909ae08ec27c83cd182e037468a80888077015400e4039807600e201ac03501fa02642e580bb0952011c4bb8049092e028403c836d063e116c21d8c271812012c040803117ce03ac0fd8a38814300d407e80990b9602ec25489770092125c2be8039030e116c21d818d027900d607e80990b9602ec25480350906130c023836d00f102662d480bb01ce02e203cc0c700f2140c31785290f5e039c3e3407980f2031c26e87ef09be1eec1198ceb0fe20a2c3d080470fe6108410d83f702ad01e63eb87f3018e1f1c01bc0370061015615382ab104500ee01d80a3198e18bc2948d8302b100ee02a803b0111015604480a300aa01e420482b101c501e602a80a3001604bc1fe8079010e15842b285290bca051c0a48cdd085a046c18d80bf0cce19ac1ca8099075a0f5400e82691b31026600583fd025e21445a2801c80ab01541c480a900310156051803b10c20ac4426841901c500ee02a80a30076213404c8cc70c462e8405081048077026405183fd007601e62ef862f16dd00ee294856500aa0264051801d055218fc01d8105025e01e202ac0990146015400983fd02e61214312836d106101560518113071231346758bff183a019402a82810162056a054cc4d0051028e242804701321414316852702c61e8204cc099104a137c281862f0a5200741338d990f4600043874099803a028c04c82a71035028e419815f1035026611980990b52169c2fd852517ea320463b83651076010c6048c4b19d6210422d88570c32212a04cc30705a1017e5c585251bde06a2017c485090600ba010c05101320084057847302b2086404880a506da0cd40c58185015602a4051802f184e017c22d80c1012902ae241824c81330474010c051017a1da404c84850eb21d7c0928021015502f604c84850eb22e3c3af407981f6100c0b04067983e315460e404d85160002007c28b0145002e3c7807900ce000411f800b10b201344d7803300562b6c145808907a62d04007404d801621640338001009a00ac1458089168204644e14079800a002c42c8067000208fc4d7802b01120a2c5a08395001f003c4e14067901600340448389010a04ec1628150801f25840268bf50c5e14a4316855f0c462d4c31585f30c52122c26d86d30dae24ac0338b591af6067416882cf00f2077c0988387037e09ac00785210a96159c0788183029610cc21a80bd1a4d046604f826500ce379a005c1eb003200a40058088822f3134088c389011101664fb8117013900260048058820700246ab405580120152080c00905b903f60048d6481df00243f240e58012241206cc0091169035600488c081a3002440140cf801222b2066c0091285032e004898e818f00243fb40bb80121ed205cc0090fa502d60048954815f00243c640a980121c5a052c0090ea502660048766812b00243cd409180121dd2044c00907e1020e004895e810300243ff407f8012273a03ec0090f3901ee004887e80ef002448a406b801224d2034c0091179018e004889e80c30024461405d801226e202dc00912e1013600489c4809700243e0404980121fb2022c009104100e600487a8806b0024408402f80121e62016c009052d00ae00483f28053002414d40259b9604e2010c5030c56172c2e4848507f20db410284b4803b20ac004882f090a20b4282862d0a4e058c414401980120a62005c23319d60a2c0d382230176004455a800b007500460048118801b108c20b8adc80130034146800d00420024008837709360d346d284b7003213e427a814500d10066002802880230084004813f000e004402280f480230044010813f0012088c0b6841d003a009400c8098803b0034010813f02da002428d8475009a050c04180110446007406784f909ea2b041388089016a2b64010813f001200e400340098042002406c8cad010213e2014c37700d60fb423e401982d60032004c0090032008409580110446029416080d51559006e20f814080130064010812b001a004400284f902d60dfc00480cd014a0b045568d4f01fa0c1a004c00d000a11b4010813f009a050c041801d003203d40b3806116c2002200cc02b004204fc011800d000a00642368cea80330084095802b0036004400c899d10c227044b4893103b6024200cc1910022006441a4021805a2ad45448219009e00ac0088133060d00661b1882c801b036c0158019001a2b5200cc0190056000409f801104460a0c1428dbb002633ac03f8ab50d3e0c1c01485ee803300ac00084250031002635c84810011)))) (q (q (ReplayFast.packedGroup 5 0x7c06b80ad014e027201cc035004100de070801e806b007c070801f01ae022401d802b0072022401b80ad003e035c00e8051006a043c0a780f900e900ee044801f0712043a01cc3ab069a03d201bc01d007e00d600182c4803f007c00e4031811200ac1a98d150841009600e8025006205ec008403182f6013a012c27500310076018801d000600943e180350faa042c3db4031806a1214012803109be1ee45c98b8c806300d400e8003008e129424285031c06188c5968b8d0f9602242128114804b009408b801d803a00d43e28cc70c5e14a4013c0e7009d009601280030019009600e87db003a00d43ee804707ee021c2d3804f01ce1f1200ec01d006a19043d5401d806a007414f8231185e350c01881330f61007601a84dd003a1f2401b8042803b00d426d84cb04ea00740b28809006204b4046401d804a007401c8b410055009601a84df0f7200dc3de401d806a011c595862316a617c4248821b0c56172c0d587c68023012400880270092000c0c88823007600746e0802509ba08cc6758816804f01240018041004e069a020c04900060184020804480930a2c0944041804e07ac008402782520a2c01985f903222062012c81303260072001c02502b201240018027000e011c0bc802502b2048444d4027804a22c2001c485004a000c44c84a706da01043128307080e01343d8400380060fd4038400381da331c3118ba1004a000c03c812f07ca0dfc626802710d1000e15e8002809300940ac8069004a0364031833506da192c1c580cf002a00d2013c8d10a7e21da012c219156a026c04f809b01bd005608b800080070054012851b09422ee40248ab51a76071411185530616000c33c8027019207ac029814d13da284461580cb112e01cc320804d1279014e029817f0212023a029c04701a206d403c4049802a00942498015004a086406788ab090a22a402f8080804f031433c4015800602140248bb9095600540d18aa8802b021400a82fd0a3601dc17d8003177212ac02a80490942019c485821907a6137430f856e802b000c5dc84ab010a0154024851d004e005457b8b2303460f4c033890a802b01240128014804f0fd402940159772345c186830b004e01b469d81ad0029000e0128002810b0094001808480cf13e40248025177212ac6618067012e2ad410381ae812f13d427c8d3b0446030c5948c53074605aa042c0491772086455a822315820a84215809709f1015601280071b7501260128bb90006012445d889b188218642fb8b8b17be22c2029cc4100a501260248025000614741fa8bb909ea116c029805501a9014e1b6810d023e1862024c049004a) (ReplayFast.packedGroup 4 0x2e003800b001a012c07f400d800e00260008005800a11b4004400b800e002c04f82651732331a005c00b005e002c035812b0002027c13282cf0b4e16646bd811700b5002e035801f053e007400a805a800f0034003800b00b6040c0958c6c80170034003807f00d601740958d7b0b3e2e44684800a800f003400b80030256001c0088021016a03343258082804335ec0af859f00c62e446f280d8802301ec07282a104f62f846c2400d8256121401085050c56188c316862f0b962d4c2938529001a000c00880230c8221e443b83ff1bfd008e47c893b009d00466bd8026801b008400684850a0a18bc294862316a62e84095800b1a0e24946bd80e70022255a010c02303620084014802f989e2b02014c023002d008602b8017800604fa007c02100060564082801700521d54085800e8053005c01080350209005e00b8021000604140ac807d0116086431c85cb005202540378091005e06ac02840298042000c03e808b0c6e1644052810502b22f940074017804202241c48c4d00520e245ff8b2107ae313401580db020e37c40328cf7002e03dc5b38bf9089a306a01ac0f3001d007e15882a900d5004e00f80d7006e00e40158089007600d4056810f00262ff41a68058806b00d400e82bf007d00ee01a801d00760b1c01f403b8072)) (q (ReplayFast.packedGroup 2 0x2e0888007800e1362004c005029a07fc0124007800a0004124809f09ee08cc00c8235046e09440018ad5011200ac04981770165001600180050202035c00e800702a20a0426c400782ea00b2002c00315aa00c400940038006142c002801d189e04da002c0030a16002400d4003800e002c00180050059) (q (ReplayFast.packedGroup 1 0x94c6618ad506a60d445b884bb15b22ad4279837302462a245358a9f15b629241cb803d0376034a003c003000a000400384d709f2079412b800915a9) (ReplayFast.packedGroup 0 0xf000a002c0198001047e000c015800704aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17788 : (runProg 6 (evenMask 217) (s17788,get4 s17788 0) p17788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h56 h64 h78 h80 h87 h91 h96 h103 h109 h112 h120 h122 h123 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u49 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u113 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u94 := (R (R (R (R (R Z7452 u16 16) u30 30) u64 64) u80 80) u128 128)
  have u110 := (R (R (R (R (R Z7485 u16 16) u46 46) u64 64) u80 80) u128 128)
  have good : Claims4 f s17788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5022 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1120 94),Z6910,(R u94 Z1120 94),(R u94 Z1120 94)⟩,Z2407,Z3806⟩,⟨⟨(R u65 Z208 65),(R (R Z5221 u87 87) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u94 Z1474 94),(R (R Z7300 u16 16) u80 80),(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2753,(R (R Z4222 u87 87) u109 109)⟩,⟨⟨Z517,(R (R Z5424 u91 91) u112 112),Z517,Z517⟩,⟨Z1788,(R (R Z7642 u64 64) u128 128),Z1788,Z1788⟩,(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z4749 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5687 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2086 57),Z3538,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5071 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z7010,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R (R (R Z2449 u103 103) u109 109) u112 112),Z3868⟩,⟨⟨(R Z280 u78 78),(R (R Z5267 u87 87) u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1555 32),(R (R Z7411 u16 16) u80 80),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2806,(R (R Z4337 u91 91) u109 109)⟩,⟨⟨(R u68 Z580 68),(R Z5475 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1851 68),(R (R Z7822 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3317,(R (R (R Z4773 u78 78) u87 87) u103 103)⟩,⟨⟨Z917,(R Z5766 u109 109),Z917,Z917⟩,Z2166,Z3596,(R Z4910 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5140 u103 103) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1302,(R (R Z7075 u16 16) u80 80),Z1302,Z1302⟩,(R (R Z2611 u113 113) u122 122),(R Z3978 u78 78)⟩,⟨⟨(R u4 Z353 4),(R Z5305 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,(R u56 Z2882 56),Z4506⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5537 u103 103),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1928,Z3382,(R Z4798 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z5822 u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2224,Z3675,Z4950⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5177 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1363,(R (R Z7191 u16 16) u80 80),Z1363,Z1363⟩,(R u124 Z2701 124),Z4166⟩,⟨⟨(R u65 Z427 65),(R Z5374 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),Z7495,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2954 57),Z4686⟩,⟨⟨(R Z728 u16 16),(R Z5565 u109 109),(R Z728 u16 16),(R Z728 u16 16)⟩,Z1995,Z3458,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6784 u16 16) u80 80),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2290 u112 112),Z3756,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5030 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1135,(R (R Z6934 u16 16) u80 80),Z1135,Z1135⟩,Z2411,Z3828⟩,⟨⟨(R u65 Z219 65),(R (R Z5228 u87 87) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1499 u125 125),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u56 (R u53 Z2757 53) 56),(R Z4246 u87 87)⟩,⟨⟨Z541,(R (R Z5447 u91 91) u112 112),Z541,Z541⟩,⟨Z1815,(R (R Z7672 u64 64) u128 128),Z1815,Z1815⟩,(R u110 (R u94 Z3204 94) 110),(R Z4754 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5716 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2112 121),Z3566,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5091 u91 91) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z7030 u64 64) u128 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R (R Z2475 u46 46) u64 64),Z3876⟩,⟨⟨Z304,(R (R Z5277 u87 87) u109 109),Z304,Z304⟩,⟨(R u32 Z1559 32),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u56 (R u53 Z2810 53) 56),(R Z4350 u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z5482 u91 91) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1860 68),Z3339,(R (R (R Z4777 u78 78) u87 87) u112 112)⟩,⟨⟨Z941,(R Z5772 u112 112),Z941,Z941⟩,(R u110 Z2175 110),Z3617,Z4919⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5150 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1315 94),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R Z2635 u49 49),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u68 Z372 68),(R (R Z5320 u91 91) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1611 32),(R (R Z7466 u16 16) u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z2914 57),(R Z4546 u103 103)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5544 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R u110 Z1955 110),Z3390,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z5842 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2236 u123 123),Z3684,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5197 u87 87) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1399 32),(R (R Z7199 u16 16) u80 80),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u53 Z2724 53),Z4186⟩,⟨⟨Z453,Z5388,Z453,Z453⟩,⟨Z1734,Z7546,Z1734,Z1734⟩,(R u57 Z3011 57),Z4730⟩,⟨⟨Z745,(R Z5571 u112 112),Z745,Z745⟩,Z2032,Z3489,(R Z4825 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R (R Z6788 u16 16) u80 80),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2320 u46 46) u61 61),Z3761,(R Z4991 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5045,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z1153,Z1153⟩,Z2415,Z3833⟩,⟨⟨Z250,(R (R Z5247 u87 87) u103 103),Z250,Z250⟩,⟨(R u94 Z1544 94),Z7336,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u53 Z2762 53),(R Z4270 u103 103)⟩,⟨⟨Z546,(R (R (R Z5457 u91 91) u103 103) u112 112),Z546,Z546⟩,⟨(R u4 Z1825 4),(R (R Z7717 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨Z885,(R Z5724 u103 103),Z885,Z885⟩,(R u121 Z2125 121),Z3575,(R (R Z4883 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5104 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z7053 u16 16) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2581 u49 49),Z3880⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R (R Z5285 u87 87) u109 109) u112 112),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u32 Z1563 32),(R (R Z7428 u16 16) u80 80),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2820 53),(R Z4395 u112 112)⟩,⟨⟨Z605,(R (R Z5493 u91 91) u112 112),Z605,Z605⟩,(R u53 Z1874 53),Z3353,(R (R Z4783 u78 78) u87 87)⟩,⟨⟨Z970,(R Z5796 u112 112),Z970,Z970⟩,Z2194,Z3633,(R (R Z4929 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5164,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u94 Z1320 94),Z7112,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2649,(R Z4046 u78 78)⟩,⟨⟨(R u1 Z389 1),Z5335,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R u57 Z2922 57),Z4618⟩,⟨⟨Z717,(R Z5552 u112 112),Z717,Z717⟩,(R u110 Z1965 110),Z3417,(R (R Z4808 u78 78) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6716 u16 16) u80 80),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2242,Z3719,(R Z4960 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z5206 u87 87),Z175,Z175⟩,⟨(R u124 Z1436 124),Z7232,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u53 Z2735 53),(R Z4198 u87 87)⟩,⟨⟨Z464,(R Z5397 u112 112),Z464,Z464⟩,⟨Z1755,(R (R Z7587 u64 64) u128 128),Z1755,Z1755⟩,(R u57 Z3015 57),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z749,Z5586,Z749,Z749⟩,(R u56 Z2047 56),Z3498,(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨(R Z1098 u30 30),Z6818,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),Z3778,(R Z5003 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5064 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z6981 u64 64) u128 128),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,Z2420,Z3840⟩,⟨⟨Z270,(R (R (R Z5260 u87 87) u103 103) u109 109),Z270,Z270⟩,⟨(R (R u94 (R Z1550 u78 78) 94) u96 96),(R (R Z7399 u16 16) u80 80),(R (R u94 (R Z1550 u78 78) 94) u96 96),(R (R u94 (R Z1550 u78 78) 94) u96 96)⟩,(R u117 Z2786 117),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z560 4),(R (R Z5466 u91 91) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1834 4),Z7797,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4768 u78 78) u87 87)⟩,⟨⟨Z901,(R (R Z5733 u103 103) u112 112),Z901,Z901⟩,(R Z2159 u46 46),Z3591,(R Z4892 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5129,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1279 121),(R (R Z7070 u16 16) u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2607 u113 113) u122 122),Z3884⟩,⟨⟨(R u4 Z340 4),(R (R Z5292 u87 87) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1571,(R (R Z7441 u16 16) u80 80),Z1571,Z1571⟩,(R (R (R Z2857 u87 87) u103 103) u120 120),Z4418⟩,⟨⟨Z639,(R Z5525 u112 112),Z639,Z639⟩,(R u117 Z1907 117),Z3373,(R Z4790 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5816,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2216,Z3645,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5171 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1346,(R (R Z7162 u64 64) u128 128),Z1346,Z1346⟩,(R (R Z2665 u113 113) u123 123),Z4134⟩,⟨⟨(R u65 Z418 65),(R Z5363 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4650 u112 112)⟩,⟨⟨Z721,(R (R Z5559 u109 109) u112 112),Z721,Z721⟩,Z1981,Z3425,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R u53 Z1027 53),Z6740,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u124 Z2276 124),Z3737,Z4969⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5213 u87 87) u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7295 u16 16) u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u117 Z2744 117),(R (R Z4211 u87 87) u103 103)⟩,⟨⟨(R Z492 u78 78),(R (R Z5420 u91 91) u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1764,Z7620,Z1764,Z1764⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R Z4741 u78 78)⟩,⟨⟨(R Z753 u80 80),(R Z5662 u103 103),(R Z753 u80 80),(R Z753 u80 80)⟩,(R (R Z2079 u103 103) u120 120),Z3528,(R Z4859 u78 78)⟩,⟨⟨(R u94 Z1110 94),Z6889,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2403,Z3787,(R Z5011 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5027,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1125,(R (R Z6916 u64 64) u128 128),Z1125,Z1125⟩,Z2408,Z3823⟩,⟨⟨(R u65 Z212 65),(R (R Z5224 u87 87) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u94 Z1476 94),(R (R Z7301 u16 16) u80 80),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u56 (R u53 Z2754 53) 56),(R (R Z4226 u87 87) u112 112)⟩,⟨⟨Z523,(R Z5426 u91 91),Z523,Z523⟩,⟨Z1789,Z7652,Z1789,Z1789⟩,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z4750 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5688 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2089 57),Z3539,(R Z4870 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5072 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z7013,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,(R (R Z2450 u109 109) u112 112),Z3873⟩,⟨⟨Z301,(R Z5268 u87 87),Z301,Z301⟩,⟨(R u32 Z1556 32),(R (R Z7412 u16 16) u80 80),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R u68 Z581 68),(R Z5476 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1853 68),(R (R Z7826 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3319,(R (R Z4774 u78 78) u87 87)⟩,⟨⟨Z935,(R Z5767 u109 109),Z935,Z935⟩,(R u110 Z2167 110),Z3613,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5141 u103 103) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1310 u30 30),(R (R Z7076 u16 16) u80 80),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2613,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u68 Z361 68),(R Z5312 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7461 u16 16) u80 80),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R (R u56 Z2883 56) u64 64),Z4510⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5540 u103 103),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1937,Z3384,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z5827 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2226,Z3677,Z4951⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5182,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1364,(R (R Z7193 u16 16) u80 80),Z1364,Z1364⟩,(R u124 Z2707 124),Z4170⟩,⟨⟨(R u65 Z428 65),(R Z5375 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1706 u113 113),Z7501,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u57 Z2955 57),Z4690⟩,⟨⟨(R Z729 u16 16),(R Z5566 u112 112),(R Z729 u16 16),(R Z729 u16 16)⟩,Z1998,Z3460,(R Z4820 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6785 u16 16) u80 80),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2316 u46 46) u61 61),Z3758,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5035 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1137,(R (R Z6937 u16 16) u80 80),Z1137,Z1137⟩,Z2412,Z3829⟩,⟨⟨Z225,(R Z5230 u87 87),Z225,Z225⟩,⟨(R u94 Z1531 94),Z7320,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u53 Z2758 53),(R Z4250 u87 87)⟩,⟨⟨(R Z543 u91 91),(R (R Z5454 u91 91) u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1816 u103 103),(R (R Z7677 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z3211,(R (R Z4757 u78 78) u103 103)⟩,⟨⟨(R Z859 u113 113),(R (R Z5717 u103 103) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,(R u121 Z2117 121),Z3568,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5094 u91 91) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1235,(R (R Z7035 u64 64) u128 128),Z1235,Z1235⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3877⟩,⟨⟨Z309,(R (R Z5278 u87 87) u112 112),Z309,Z309⟩,⟨(R u32 Z1560 32),(R (R Z7423 u16 16) u80 80),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2817 53),(R Z4366 u91 91)⟩,⟨⟨Z599,(R (R Z5487 u91 91) u109 109),Z599,Z599⟩,(R u68 Z1862 68),Z3341,(R (R Z4778 u78 78) u87 87)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5773 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,(R Z2186 u122 122),Z3618,(R (R Z4922 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5157 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1316,Z7087,Z1316,Z1316⟩,(R Z2639 u49 49),(R Z3994 u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z5326 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,(R u57 Z2917 57),(R Z4550 u103 103)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5546,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u110 Z1959 110),Z3412,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨(R u68 Z1008 68),(R Z5845 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2238 u123 123),Z3696,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5199 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1400 32),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u53 Z2725 53),Z4187⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨Z1735,Z7572,Z1735,Z1735⟩,(R u57 Z3012 57),(R Z4733 u78 78)⟩,⟨⟨Z746,Z5572,Z746,Z746⟩,(R u56 Z2033 56),Z3491,(R (R Z4838 u78 78) u103 103)⟩,⟨⟨Z1076,(R (R Z6790 u16 16) u80 80),Z1076,Z1076⟩,(R Z2321 u61 61),Z3762,(R Z4995 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5057 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z6965,Z1182,Z1182⟩,Z2416,Z3835⟩,⟨⟨Z251,(R (R Z5251 u87 87) u112 112),Z251,Z251⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R Z7342 u64 64) u128 128),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,(R u53 Z2763 53),Z4274⟩,⟨⟨(R u4 Z548 4),(R (R Z5458 u91 91) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1827 4),(R (R Z7781 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z3235 u61 61) u64 64),(R Z4762 u78 78)⟩,⟨⟨Z887,(R (R (R Z5725 u103 103) u109 109) u112 112),Z887,Z887⟩,(R Z2131 u109 109),Z3577,(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5107 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1268 121),Z7054,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2582 u49 49),Z3881⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z5287 u87 87) u109 109),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1564,(R (R Z7431 u16 16) u80 80),Z1564,Z1564⟩,(R u53 Z2821 53),Z4398⟩,⟨⟨Z609,(R Z5498 u91 91),Z609,Z609⟩,(R u53 Z1879 53),Z3355,(R Z4787 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5797 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2198,Z3635,(R (R Z4930 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5165 u109 109) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u94 Z1325 94),(R (R Z7117 u64 64) u128 128),(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R (R Z2660 u113 113) u123 123),(R Z4122 u87 87)⟩,⟨⟨(R u1 Z392 1),Z5339,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u57 Z2928 57),(R Z4645 u109 109)⟩,⟨⟨Z718,Z5554,Z718,Z718⟩,(R u110 Z1968 110),Z3418,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨(R u68 Z1015 68),Z6719,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2243,Z3729,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5207 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7242,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z4206 u87 87)⟩,⟨⟨(R Z487 u78 78),(R Z5401 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1760,Z7599,Z1760,Z1760⟩,(R u124 Z3098 124),(R Z4737 u78 78)⟩,⟨⟨Z750,(R Z5654 u103 103),Z750,Z750⟩,(R u56 Z2050 56),Z3501,(R (R (R Z4852 u78 78) u103 103) u112 112)⟩,⟨⟨(R Z1100 u30 30),(R (R Z6828 u64 64) u128 128),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),Z3780,(R (R Z5004 u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5065 u87 87) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z6991 u64 64) u128 128),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,Z2421,Z3854⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5261 u87 87) u103 103) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R u94 (R Z1552 u78 78) 94) u96 96),(R (R Z7400 u16 16) u80 80),(R (R u94 (R Z1552 u78 78) 94) u96 96),(R (R u94 (R Z1552 u78 78) 94) u96 96)⟩,(R u117 Z2787 117),(R Z4322 u91 91)⟩,⟨⟨(R u4 Z561 4),(R Z5472 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1836 4),Z7800,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩,⟨⟨Z908,(R (R Z5736 u103 103) u112 112),Z908,Z908⟩,(R Z2161 u46 46),Z3593,(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5130 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1280 121),(R (R Z7071 u16 16) u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2608 u113 113) u122 122),Z3885⟩,⟨⟨(R u4 Z341 4),(R (R Z5293 u87 87) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1573,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1573,Z1573⟩,(R u56 Z2878 56),(R Z4470 u103 103)⟩,⟨⟨(R Z646 u78 78),Z5527,(R Z646 u78 78),(R Z646 u78 78)⟩,(R (R Z1919 u103 103) u109 109),Z3375,(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R u4 Z982 4),(R (R Z5817 u109 109) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2219,Z3647,(R Z4941 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5172 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1347,(R (R Z7166 u64 64) u128 128),Z1347,Z1347⟩,Z2666,(R Z4146 u103 103)⟩,⟨⟨(R u65 Z421 65),(R (R Z5365 u103 103) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2951 57),(R Z4666 u112 112)⟩,⟨⟨Z722,(R Z5560 u109 109),Z722,Z722⟩,Z1982,Z3427,(R Z4816 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6749 u16 16) u80 80),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u124 Z2278 124),Z3738,Z4970⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7296 u16 16) u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u117 Z2745 117),(R (R Z4212 u87 87) u103 103)⟩,⟨⟨Z512,(R Z5421 u91 91),Z512,Z512⟩,⟨Z1765,(R (R Z7622 u64 64) u128 128),Z1765,Z1765⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R Z754 u80 80),(R Z5673 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3530,(R (R Z4860 u78 78) u109 109)⟩,⟨⟨(R u94 Z1113 94),(R (R Z6900 u64 64) u128 128),(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2404,Z3789,(R Z5013 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5028,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1132,(R (R Z6917 u16 16) u80 80),Z1132,Z1132⟩,Z2409,Z3826⟩,⟨⟨(R u65 Z213 65),(R Z5226 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u94 Z1479 94),(R (R Z7302 u16 16) u80 80),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u56 (R u53 Z2755 53) 56),(R Z4230 u87 87)⟩,⟨⟨Z526,(R Z5429 u91 91),Z526,Z526⟩,⟨(R Z1813 u103 103),(R (R Z7659 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z4751 u78 78) u87 87)⟩,⟨⟨(R u65 Z840 65),(R Z5691 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3540,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5080 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z7021 u64 64) u128 128),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,(R (R (R Z2451 u103 103) u109 109) u112 112),Z3874⟩,⟨⟨Z302,(R (R Z5269 u87 87) u109 109),Z302,Z302⟩,⟨(R u32 Z1557 32),(R (R Z7416 u16 16) u80 80),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u68 Z586 68),(R Z5480 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1854 68),(R (R Z7831 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3331,(R (R Z4775 u78 78) u87 87)⟩,⟨⟨Z938,(R Z5768 u112 112),Z938,Z938⟩,(R u110 Z2169 110),Z3614,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5142 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1311 u30 30),(R (R Z7077 u16 16) u80 80),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2623,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u68 Z366 68),(R (R Z5316 u91 91) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z7462 u16 16) u80 80),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,(R (R u56 Z2884 56) u64 64),(R (R Z4526 u103 103) u112 112)⟩,⟨⟨Z657,(R Z5541 u103 103),Z657,Z657⟩,(R Z1945 u46 46),Z3385,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨(R u68 Z1002 68),(R Z5837 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2228,Z3682,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5193 u87 87) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1394,(R (R Z7195 u16 16) u80 80),Z1394,Z1394⟩,(R Z2715 u120 120),Z4182⟩,⟨⟨(R u65 Z430 65),(R Z5382 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z7503,Z1712,Z1712⟩,(R u57 Z2956 57),Z4692⟩,⟨⟨Z743,(R Z5567 u112 112),Z743,Z743⟩,Z2001,Z3467,(R Z4821 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6786 u16 16) u80 80),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2318 u46 46) u61 61),Z3759,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5040 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1146,(R (R Z6940 u16 16) u80 80),Z1146,Z1146⟩,Z2413,Z3830⟩,⟨⟨Z248,(R Z5233 u87 87),Z248,Z248⟩,⟨(R u94 Z1533 94),Z7332,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u53 Z2760 53),(R Z4254 u91 91)⟩,⟨⟨(R Z544 u91 91),(R (R Z5455 u91 91) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1817 u103 103),Z7699,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z3232 u61 61) u64 64),(R Z4759 u78 78)⟩,⟨⟨Z864,(R (R Z5718 u103 103) u112 112),Z864,Z864⟩,(R u121 Z2119 121),Z3569,(R (R Z4881 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5095 u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z7038 u16 16) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3878⟩,⟨⟨(R Z329 u103 103),(R Z5283 u87 87),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u32 Z1561 32),(R (R Z7425 u16 16) u80 80),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2818 53),Z4382⟩,⟨⟨Z602,(R (R Z5488 u91 91) u112 112),Z602,Z602⟩,(R u68 Z1863 68),Z3351,(R (R Z4779 u78 78) u87 87)⟩,⟨⟨(R Z967 u91 91),(R (R Z5789 u109 109) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2189,Z3619,(R Z4923 u87 87)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5158 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1317,(R (R Z7106 u64 64) u128 128),Z1317,Z1317⟩,Z2645,(R Z4026 u78 78)⟩,⟨⟨(R u68 Z379 68),Z5331,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u57 Z2918 57),Z4566⟩,⟨⟨Z705,Z5550,Z705,Z705⟩,(R u110 Z1961 110),Z3413,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z5846 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2239 u123 123),Z3710,(R (R Z4958 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5200 u87 87) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1406 32),Z7221,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u53 Z2728 53),(R Z4190 u87 87)⟩,⟨⟨Z461,(R (R Z5390 u109 109) u112 112),Z461,Z461⟩,⟨Z1743,(R (R Z7577 u64 64) u128 128),Z1743,Z1743⟩,(R u57 Z3013 57),(R (R Z4734 u78 78) u87 87)⟩,⟨⟨Z747,Z5579,Z747,Z747⟩,(R u56 Z2038 56),Z3493,(R (R Z4842 u78 78) u112 112)⟩,⟨⟨Z1077,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z1077,Z1077⟩,(R u110 Z2391 110),Z3763,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5062 u87 87) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1184 32),(R (R Z6970 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2417,Z3837⟩,⟨⟨Z258,(R (R Z5258 u87 87) u103 103),Z258,Z258⟩,⟨(R (R u94 Z1548 94) u96 96),(R (R Z7352 u64 64) u128 128),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,(R u117 Z2784 117),(R Z4286 u112 112)⟩,⟨⟨(R u4 Z554 4),(R (R Z5462 u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1828 4),(R (R Z7790 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z3237 u61 61),(R Z4763 u78 78)⟩,⟨⟨Z895,(R (R Z5731 u103 103) u109 109),Z895,Z895⟩,Z2136,Z3586,(R (R Z4887 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5108 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z7067 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2585 u49 49),Z3882⟩,⟨⟨Z334,(R (R Z5290 u87 87) u109 109),Z334,Z334⟩,⟨Z1566,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),Z1566,Z1566⟩,(R u53 Z2822 53),Z4402⟩,⟨⟨Z615,(R Z5508 u91 91),Z615,Z615⟩,(R u53 Z1885 53),Z3359,(R (R Z4788 u78 78) u103 103)⟩,⟨⟨(R u4 Z976 4),(R Z5800 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2210,Z3641,(R Z4935 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5166 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u94 Z1326 94),(R (R Z7127 u64 64) u128 128),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R (R Z2661 u113 113) u123 123),Z4126⟩,⟨⟨(R u1 Z398 1),(R Z5352 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R Z4646 u109 109)⟩,⟨⟨Z719,Z5557,Z719,Z719⟩,(R u110 Z1970 110),Z3422,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6733 u16 16) u80 80),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2266 u60 60),Z3733,(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5208 u87 87) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1447,Z7259,Z1447,Z1447⟩,(R u117 Z2737 117),(R (R Z4209 u87 87) u103 103)⟩,⟨⟨(R Z488 u78 78),(R Z5402 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1761,(R (R Z7604 u64 64) u128 128),Z1761,Z1761⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z4739 u78 78)⟩,⟨⟨Z751,(R (R Z5656 u103 103) u112 112),Z751,Z751⟩,Z2052,Z3503,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u94 Z1104 94),(R (R Z6838 u64 64) u128 128),(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2401,Z3784,(R (R Z5005 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5066 u87 87) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z7008 u64 64) u128 128),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z2446,Z3861⟩,⟨⟨(R Z276 u78 78),(R (R Z5263 u87 87) u103 103),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1553,(R (R Z7405 u16 16) u80 80),Z1553,Z1553⟩,(R u117 Z2788 117),(R Z4330 u91 91)⟩,⟨⟨(R u4 Z566 4),(R (R Z5473 u91 91) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1837 4),Z7805,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4770 u78 78) u87 87)⟩,⟨⟨Z911,(R (R Z5737 u103 103) u112 112),Z911,Z911⟩,(R u110 Z2163 110),Z3594,(R Z4903 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5131 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1282 u91 91),(R (R Z7073 u16 16) u80 80),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2609 u113 113),Z3886⟩,⟨⟨(R u4 Z346 4),(R (R Z5296 u87 87) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1595,(R (R Z7455 u16 16) u80 80),Z1595,Z1595⟩,(R (R u56 Z2880 56) u64 64),Z4474⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5533 u103 103),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1924,Z3376,(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R u4 Z984 4),(R (R Z5818 u109 109) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2220,Z3651,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5173 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1349,(R (R Z7173 u16 16) u80 80),Z1349,Z1349⟩,(R u56 Z2667 56),Z4150⟩,⟨⟨(R u65 Z422 65),(R (R Z5366 u103 103) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2952 57),(R Z4668 u112 112)⟩,⟨⟨Z723,(R Z5561 u109 109),Z723,Z723⟩,Z1984,Z3428,(R Z4817 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6781 u16 16) u80 80),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u124 Z2282 124),Z3739,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5216 u87 87) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7298 u16 16) u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u117 Z2751 117),(R Z4214 u87 87)⟩,⟨⟨Z514,(R Z5422 u91 91),Z514,Z514⟩,⟨Z1782,(R (R Z7626 u64 64) u128 128),Z1782,Z1782⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R Z755 u80 80),(R (R Z5680 u109 109) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3531,(R (R Z4861 u78 78) u112 112)⟩,⟨⟨(R u94 Z1116 94),(R (R Z6902 u16 16) u80 80),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2405,Z3801,(R Z5014 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5029 u109 109) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1134,Z6920,Z1134,Z1134⟩,Z2410,Z3827⟩,⟨⟨(R u65 Z218 65),(R (R Z5227 u87 87) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1485,(R (R Z7304 u16 16) u80 80),Z1485,Z1485⟩,(R u56 (R u53 Z2756 53) 56),(R Z4234 u87 87)⟩,⟨⟨(R Z540 u91 91),(R Z5430 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1814 u103 103),(R (R Z7666 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z5692 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2097 57),Z3563,(R Z4874 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5081 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z7026 u64 64) u128 128),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,Z2459,Z3875⟩,⟨⟨Z303,(R (R Z5270 u87 87) u112 112),Z303,Z303⟩,⟨(R u32 Z1558 32),(R (R Z7417 u16 16) u80 80),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u56 (R u53 Z2809 53) 56),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1859 68),(R (R Z7841 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3337,(R (R (R Z4776 u78 78) u87 87) u109 109)⟩,⟨⟨Z940,(R Z5769 u112 112),Z940,Z940⟩,(R u110 Z2173 110),Z3615,Z4915⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5149 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1314 u30 30),(R (R Z7079 u16 16) u80 80),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z2634 u49 49),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z367 68),(R Z5318 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z7463 u16 16) u80 80),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,(R (R u56 Z2885 56) u64 64),(R Z4530 u103 103)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5543 u109 109),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R Z1948 u46 46),Z3386,(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R Z5841 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2230,Z3683,(R (R Z4955 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5194 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1395 32),(R (R Z7197 u16 16) u80 80),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2721 53),Z4185⟩,⟨⟨(R u65 Z431 65),(R Z5383 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,(R (R Z7511 u64 64) u128 128),Z1729,Z1729⟩,(R u57 Z3010 57),Z4702⟩,⟨⟨Z744,(R Z5570 u112 112),Z744,Z744⟩,Z2030,Z3488,(R Z4824 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6787 u16 16) u80 80),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2319 u46 46) u61 61),Z3760,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5041 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R (R Z6943 u16 16) u80 80),Z1151,Z1151⟩,Z2414,Z3832⟩,⟨⟨Z249,(R Z5234 u87 87),Z249,Z249⟩,⟨(R u94 Z1535 94),Z7335,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u53 Z2761 53),Z4258⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5456 u91 91) u103 103) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z7711 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z882,(R Z5723 u103 103),Z882,Z882⟩,(R u121 Z2123 121),Z3574,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5100 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z7052 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2576,Z3879⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5284 u87 87),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u32 Z1562 32),(R (R Z7427 u16 16) u80 80),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2819 53),(R Z4393 u112 112)⟩,⟨⟨Z603,(R (R Z5492 u91 91) u112 112),Z603,Z603⟩,(R u68 Z1864 68),Z3352,(R (R Z4782 u78 78) u87 87)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5795 u109 109),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2190,Z3620,(R (R Z4926 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5159,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u94 Z1319 94),Z7107,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2646,(R Z4042 u78 78)⟩,⟨⟨(R Z384 u80 80),(R Z5333 u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R u57 Z2921 57),Z4586⟩,⟨⟨Z716,(R Z5551 u109 109),Z716,Z716⟩,(R u110 Z1964 110),Z3415,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z5852 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2240 u123 123),Z3713,(R (R Z4959 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5201 u87 87) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1418 u60 60),(R (R Z7226 u64 64) u128 128),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u53 Z2729 53),(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z462,(R Z5396 u109 109),Z462,Z462⟩,⟨Z1744,Z7582,Z1744,Z1744⟩,(R u57 Z3014 57),(R Z4735 u78 78)⟩,⟨⟨Z748,Z5580,Z748,Z748⟩,(R u56 Z2044 56),Z3495,(R Z4844 u78 78)⟩,⟨⟨Z1088,Z6795,Z1088,Z1088⟩,(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),Z3775,(R Z5002 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5063 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1186 56),Z6976,(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2418,Z3839⟩,⟨⟨Z264,(R (R Z5259 u87 87) u103 103),Z264,Z264⟩,⟨(R (R u94 (R Z1549 u78 78) 94) u96 96),(R (R Z7387 u64 64) u128 128),(R (R u94 (R Z1549 u78 78) 94) u96 96),(R (R u94 (R Z1549 u78 78) 94) u96 96)⟩,(R u117 Z2785 117),Z4310⟩,⟨⟨(R u4 Z555 4),(R (R Z5465 u91 91) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1831 4),(R (R Z7795 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3257,(R Z4766 u78 78)⟩,⟨⟨Z897,(R (R Z5732 u103 103) u112 112),Z897,Z897⟩,Z2151,Z3589,(R (R Z4888 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5127 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z7068 u16 16) u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2602,Z3883⟩,⟨⟨(R u4 Z335 4),(R (R Z5291 u87 87) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1568,(R (R Z7438 u16 16) u80 80),Z1568,Z1568⟩,(R u117 Z2843 117),Z4414⟩,⟨⟨Z637,(R Z5521 u103 103),Z637,Z637⟩,(R u117 Z1903 117),Z3372,(R Z4789 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z5801 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2212,Z3644,(R Z4936 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5167 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1338 u122 122),(R (R Z7157 u64 64) u128 128),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2663 u113 113) u123 123),(R Z4130 u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5356 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R (R Z7476 u16 16) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2944 121),(R Z4647 u109 109)⟩,⟨⟨Z720,Z5558,Z720,Z720⟩,Z1973,Z3424,(R Z4814 u78 78)⟩,⟨⟨Z1023,Z6734,Z1023,Z1023⟩,(R u124 Z2271 124),Z3735,(R Z4968 u103 103)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7264 u64 64) u128 128),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2741 117),(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R Z491 u78 78),Z5417,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1762,(R (R Z7617 u64 64) u128 128),Z1762,Z1762⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨(R Z752 u80 80),(R Z5657 u103 103),(R Z752 u80 80),(R Z752 u80 80)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3527,(R (R Z4858 u78 78) u103 103)⟩,⟨⟨(R u94 Z1107 94),(R (R Z6873 u64 64) u128 128),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2402,Z3786,(R Z5010 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5067 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z7009,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,(R (R (R Z2448 u103 103) u109 109) u112 112),Z3866⟩,⟨⟨(R Z279 u78 78),(R (R Z5266 u87 87) u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1554 32),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2789 117),(R Z4334 u91 91)⟩,⟨⟨(R u68 Z574 68),(R (R Z5474 u91 91) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1848 68),(R (R Z7807 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4772 u78 78) u87 87)⟩,⟨⟨Z914,(R (R Z5761 u109 109) u112 112),Z914,Z914⟩,Z2164,Z3595,(R Z4904 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5133,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,(R (R Z7074 u16 16) u80 80),Z1288,Z1288⟩,(R (R Z2610 u113 113) u122 122),(R Z3974 u78 78)⟩,⟨⟨(R u4 Z347 4),(R (R Z5297 u87 87) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R Z7458 u16 16) u80 80),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,(R (R u56 Z2881 56) u64 64),(R Z4486 u112 112)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5535 u103 103) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1925,Z3378,(R Z4797 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z5821 u109 109) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2222,Z3672,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5176 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1358,(R (R Z7190 u16 16) u80 80),Z1358,Z1358⟩,(R u124 Z2694 124),(R Z4162 u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z5372 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2953 57),(R Z4670 u112 112)⟩,⟨⟨Z725,(R Z5564 u109 109),Z725,Z725⟩,Z1986,Z3456,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6782 u16 16) u80 80),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u124 Z2284 124),Z3741,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5220 u87 87) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1473 u61 61),(R (R Z7299 u16 16) u80 80),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4218 u87 87)⟩,⟨⟨Z515,(R (R Z5423 u91 91) u109 109),Z515,Z515⟩,⟨Z1787,Z7637,Z1787,Z1787⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z4745 u78 78)⟩,⟨⟨(R Z756 u80 80),(R Z5686 u109 109),(R Z756 u80 80),(R Z756 u80 80)⟩,Z2083,Z3534,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R u94 Z1119 94),Z6904,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2406,Z3803,Z5019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17788 ok17788)
