import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33773 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 918833288956182580) (lf 8117504229121800667168) (lf 548869)) (node (lf 15637881001) (lf 138546787237934) (lf 15637881001) (lf 15637881001)) (node (lf 53331750395977) (lf 9150666050922397696102) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072821) (lf 7969669057857863204878) (lf 2072821) (lf 2072821))) (node (node (lf 13624369291) (lf 1144026464598868044) (lf 7674674293757002055728) (lf 13624369291)) (node (lf 12148170899) (lf 1135006070466183220) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 124804905009178) (lf 14564384969) (lf 14564384969)) (node (lf 140203773386943) (lf 114358739402766) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117657945956486) (lf 94561624244268) (lf 7969930293024530235454) (lf 117657945956486)) (node (lf 4094124077) (lf 8486421110491804434490) (lf 4094124077) (lf 4094124077)) (node (lf 131407277777095) (lf 1022438075651555408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 122055723565076) (lf 3350935) (lf 3350935))) (node (node (lf 4228079631) (lf 1080958476085887020) (lf 4228079631) (lf 4228079631)) (node (lf 5973352521) (lf 9298239989218691383372) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 7010510422517748121612) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 8560289131788860375062) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 102263641554998) (lf 8560036937906308562980) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 139646433263662) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832836805) (lf 1022408384273760268) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 720654009731645454) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174434898054) (lf 117656804655190) (lf 120958090969136) (lf 79174434898054)) (node (lf 828761849185206420) (lf 1035930175722176566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057741) (lf 1044959918857977888) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 693635710502256660) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 810742497369554988) (lf 120959433146436) (lf 12416393365)) (node (lf 8523341879) (lf 9298122885732774887482) (lf 8523341879) (lf 8523341879)) (node (lf 66527500738601) (lf 639588116927201292) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 7969714098252183502870) (lf 3244369) (lf 3244369))) (node (node (lf 6509830161) (lf 9298276000423524368428) (lf 6509830161) (lf 6509830161)) (node (lf 1679563) (lf 138546787385422) (lf 1679563) (lf 1679563)) (node (lf 139654084813030) (lf 7305739392490930634764) (lf 139654084813030) (lf 139654084813030)) (node (lf 3506559) (lf 7969741122048971030554) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1171591) (lf 136348368306230) (lf 120957285662756) (lf 1171591)) (node (lf 1062946280693907596) (lf 98962757828660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 891790799799894030) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641107641) (lf 7674593210272011567118) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11879456911) (lf 138546787385349) (lf 114361557975096) (lf 11879456911)) (node (lf 66524279136309) (lf 131948912164918) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604055) (lf 1022435873809694758) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 90169885884436) (lf 3309861) (lf 3309861))) (node (node (lf 1812111373) (lf 1144008871808253996) (lf 127557308317776) (lf 1812111373)) (node (lf 5570601027) (lf 9298276008120105762874) (lf 5570601027) (lf 5570601027)) (node (lf 892971) (lf 8117234002149041668108) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 7305703369191469744150) (lf 3490145) (lf 3490145))) (node (node (lf 774711505958748292) (lf 117653515976750) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082829) (lf 1117010363385938006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919587504) (lf 7674728317161321299980) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 94566926286892) (lf 8117423161029972967450) (lf 94566926286892) (lf 94566926286892)))) (node (node (node (lf 1253521) (lf 1144016568994218042) (lf 1044926379994873894) (lf 1253521)) (node (lf 11216124826914795094032) (lf 9150503893848021368884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 1022435872601735188) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050138345532) (lf 999877188910546958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 801725406134829203) (lf 1117019160351539302) (lf 999907975236206652) (lf 801725406134829203)) (node (lf 34638710399003) (lf 136347495727158) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738600452128) (lf 124807723647036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473717) (lf 9932603412) (lf 3473717) (lf 3473717))) (node (node (lf 10478164982626674442252) (lf 9298077842039919706156) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 98531217821735768226848774) (lf 9298122895628379537484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 8559982881516640485388) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 7969849206241004863510) (lf 3457387) (lf 3457387))) (node (node (lf 7046766631) (lf 1135009369000722478) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 1117024657037197408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 5903624714399380570126) (lf 2007267) (lf 2007267)) (node (lf 117656670355502) (lf 828750296393383968) (lf 117656670355502) (lf 117656670355502))))) (node (node (node (node (lf 1204357) (lf 98964972798004) (lf 8191327234213792120864) (lf 1204357)) (node (lf 3959808043) (lf 1117010363385823278) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 9372063008604333998182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 82472901722126) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 9060483150) (lf 990888681219260464) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1022438072027676698) (lf 16711885001) (lf 16711885001)) (node (lf 140203706269886) (lf 120955809267726) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3825410071) (lf 963864884029014060) (lf 118760007204926) (lf 3825410071)) (node (lf 68723570810925) (lf 9371864826031473524794) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 1022438076188426328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 7010456384819777716246) (lf 3162439) (lf 3162439))) (node (node (lf 6375530511) (lf 1035922479141126188) (lf 6375530511) (lf 6375530511)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 8523751535) (lf 8560036924712169029644) (lf 8523751535) (lf 8523751535)) (node (lf 3375485) (lf 720660606801412122) (lf 3375485) (lf 3375485)))) (node (node (node (lf 172037) (lf 117656670355510) (lf 96768029491236) (lf 172037)) (node (lf 90673421238057828838834188) (lf 1144040757645852718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564237461) (lf 1022431474018287628) (lf 14564237461) (lf 14564237461)) (node (lf 1144050661371723990) (lf 8191075022739054264334) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1140973581) (lf 6711672837) (lf 891813885987225656) (lf 1140973581)) (node (lf 1098977826827436180) (lf 1144016568389681206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810637) (lf 124805576097828) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 84672327663636) (lf 3195157) (lf 3195157))) (node (node (lf 14564139161) (lf 9297969755648862617644) (lf 118760544075846) (lf 14564139161)) (node (lf 12819308721) (lf 1116994970223116346) (lf 12819308721) (lf 12819308721)) (node (lf 136904835915945) (lf 7969633027961332547596) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473751) (lf 87970996813846) (lf 3473751) (lf 3473751))) (node (node (lf 11208532131) (lf 837768490630152238) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1135033558256894030) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 855760899175579660) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 9060515845) (lf 96767358402586) (lf 9060515845) (lf 9060515845)))) (node (node (node (lf 204807) (lf 139646903238710) (lf 7674638259462424887334) (lf 204807)) (node (lf 34637904994347) (lf 1135006070465806388) (lf 34637904994347) (lf 34637904994347)) (node (lf 103367511432038939215151174) (lf 1044959917650018318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 7674638246268285353998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14026940557) (lf 126452763508836) (lf 127555697705016) (lf 14026940557)) (node (lf 11511308765289750364200) (lf 117654187327542) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332690051161) (lf 124806381404208) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359023) (lf 7010555462912068419604) (lf 3359023) (lf 3359023))) (node (node (lf 6241345549) (lf 837764095133827116) (lf 122060555403356) (lf 6241345549)) (node (lf 1613893) (lf 112156629123148) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 6124994649384040972300) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424613) (lf 828744798835245078) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 131948911968302) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 9372026971011221946454) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085497268139327664) (lf 7969885229540465754124) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 1116987274514333740) (lf 114359544709146) (lf 1116987274514333740) (lf 1116987274514333740)))) (node (node (node (lf 1646745) (lf 112159112298572) (lf 8191210143922015158310) (lf 1646745)) (node (lf 11879686289) (lf 1116991671688085556) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101206) (lf 1022401787874983958) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980541660) (lf 7674701296663068655630) (lf 16980541660) (lf 16980541660))) (node (node (lf 10268876947) (lf 1144040758115811430) (lf 1044949469739221052) (lf 10268876947)) (node (lf 94905178115550791936065562) (lf 1135033558256894006) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 124809334456380) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 8191210134026410508308) (lf 3473719) (lf 3473719))) (node (node (lf 2214813711) (lf 1035922479140945964) (lf 2214813711) (lf 2214813711)) (node (lf 1035937878814244998) (lf 1080976068271931468) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194605) (lf 7674566187574735667212) (lf 7584194605) (lf 7584194605)) (node (lf 3408241) (lf 107762206408726) (lf 3408241) (lf 3408241))) (node (node (lf 3825606697) (lf 112156629106734) (lf 3825606697) (lf 3825606697)) (node (lf 43435743043599) (lf 1144050653250650208) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 8191020979543525720078) (lf 1859763) (lf 1859763)) (node (lf 9060515886) (lf 990879885126238240) (lf 9060515886) (lf 9060515886))))) (node (node (node (node (lf 1204359) (lf 1116991671687872517) (lf 120957017227296) (lf 1204359)) (node (lf 12550758563) (lf 131948912312366) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579089) (lf 9372081028500401651824) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 693632411967373326) (lf 8523800679) (lf 8523800679))) (node (node (lf 918813498284261508) (lf 131950455947342) (lf 8191210149419573297200) (lf 918813498284261508)) (node (lf 33538661720085) (lf 9298276004821570879540) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087259) (lf 1022408385615937568) (lf 14967087259) (lf 14967087259)) (node (lf 3482023) (lf 5903633724897170210836) (lf 3482023) (lf 3482023))) (node (node (lf 3825475609) (lf 1116987273641312300) (lf 7674737355146901635140) (lf 3825475609)) (node (lf 34638576148527) (lf 1035930175722340410) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 15235514460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 8191048005539336503318) (lf 3342663) (lf 3342663))) (node (node (lf 10551960982613844508686) (lf 1144008871808630828) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270277) (lf 1080981565829988430) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 8191075029336124031002) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1220741) (lf 8926298166) (lf 855774093315112996) (lf 1220741)) (node (lf 95119232770189) (lf 1135043453861691438) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443285653) (lf 15234859020) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164280) (lf 738668408241160206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731789) (lf 126452897726560) (lf 7674701319752812838968) (lf 2214731789)) (node (lf 34638441930775) (lf 112156897542198) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 1044959919126413348) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 720657308266528788) (lf 3162391) (lf 3162391))) (node (node (lf 3959644179) (lf 94563234922540) (lf 127556637229126) (lf 3959644179)) (node (lf 104465954111648) (lf 1080966172667314234) (lf 104465954111648) (lf 104465954111648)) (node (lf 1117024664621465768) (lf 5903624713299868942348) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227993) (lf 6789149499130388987926) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 1035926877187244078) (lf 12013854883) (lf 12013854883)) (node (lf 51132458688525) (lf 1144046255204073550) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192074449) (lf 999876089398919180) (lf 132507192074449) (lf 132507192074449)) (node (lf 136348368306183) (lf 855768595756974106) (lf 136348368306183) (lf 136348368306183)))) (node (node (node (lf 1187975) (lf 102263507648570) (lf 7674674288259443916838) (lf 1187975)) (node (lf 34637770711055) (lf 8855274923874838855732) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881991) (lf 1022405086275698708) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 7305739393590442262542) (lf 1024123) (lf 1024123))) (node (node (lf 7674638256168252850316) (lf 136347495727109) (lf 999903577189630012) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 6711672886) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018337) (lf 1044959919931719728) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506479) (lf 828743699323617300) (lf 3506479) (lf 3506479))) (node (node (lf 6241394709) (lf 9297996777246626889772) (lf 6241394709) (lf 6241394709)) (node (lf 13758931139) (lf 1117004865827618892) (lf 13758931139) (lf 13758931139)) (node (lf 1941675) (lf 7674521151578461880332) (lf 1941675) (lf 1941675)) (node (lf 3408231) (lf 855766396733718550) (lf 3408231) (lf 3408231))) (node (node (lf 1035920284480454790) (lf 918836583665713198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 131948912345184) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 118756651761676) (lf 958515) (lf 958515)) (node (lf 98964972404782) (lf 122056126218266) (lf 98964972404782) (lf 98964972404782)))) (node (node (node (lf 9597722763) (lf 1035940073541779532) (lf 114360350015526) (lf 9597722763)) (node (lf 16174686353) (lf 9298122882434240004148) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 124804636573718) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529118) (lf 104463134605326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 1144046255673950320) (lf 1044956066809086012) (lf 1237015)) (node (lf 104466155454634) (lf 1144046255204073526) (lf 104466155454634) (lf 104466155454634)) (node (lf 107598678076773038304280644) (lf 15235317828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 8560172037099036901396) (lf 3277113) (lf 3277113))) (node (node (lf 4228128791) (lf 963864884700430380) (lf 4228128791) (lf 4228128791)) (node (lf 1646665) (lf 1035940071327170636) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 87970325725196) (lf 8389501005) (lf 8389501005)) (node (lf 3539313) (lf 108861718052886) (lf 3539313) (lf 3539313))) (node (node (lf 11879653543) (lf 1135019264605519918) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929432590) (lf 1135033558256894052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131109) (lf 5903633721598635327502) (lf 8121131109) (lf 8121131109)) (node (lf 131948911902727) (lf 7674701306558673305632) (lf 131948911902727) (lf 131948911902727))))) (node (node (node (node (lf 1335435) (lf 1135006071070359604) (lf 747687702123823140) (lf 1335435)) (node (lf 33538393350181) (lf 126450683117614) (lf 33538393350181) (lf 33538393350181)) (node (lf 131955422757008) (lf 1022399588180606988) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798647) (lf 8117261024846317568014) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 139646903238734) (lf 7969885249331675054128) (lf 3154255887)) (node (lf 99517816152213) (lf 102259816349750) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899970202) (lf 1022424878290599968) (lf 14899970202) (lf 14899970202)) (node (lf 3178761) (lf 8191029990041315360788) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 6862999537914772619308) (lf 8191291225207982391364) (lf 10805780631)) (node (lf 69823216705583) (lf 963872581281824826) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642343) (lf 5903597691702104670220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408207) (lf 7010483406417541988374) (lf 3408207) (lf 3408207))) (node (node (lf 270361) (lf 9371981911925203976236) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 6711672910) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 8560081960708442816524) (lf 7449731119) (lf 7449731119)) (node (lf 3383707) (lf 90170288537626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 131948911968261) (lf 7674728330355460833316) (lf 122887)) (node (lf 130303739076749) (lf 918833285130797108) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154915709076) (lf 1022405085873045518) (lf 134154915709076) (lf 134154915709076)) (node (lf 136905775456441) (lf 6494001589552452780046) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436088337) (lf 136347495694341) (lf 7969885253729721565240) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 117653516173366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701903) (lf 124805710315558) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408159) (lf 8191075026037589147668) (lf 3408159) (lf 3408159))) (node (node (lf 2214813717) (lf 1035922479140749356) (lf 8560280156475442823248) (lf 2214813717)) (node (lf 104465954111648) (lf 9298194943326812946490) (lf 104465954111648) (lf 104465954111648)) (node (lf 1117024664621220008) (lf 666609714691473420) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3318163) (lf 8191102048734865047574) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 1144013269854748718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 1117010363385905238) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 7969849200743446724620) (lf 132507057856689) (lf 132507057856689)) (node (lf 837764097616855084) (lf 10335256602) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 1187973) (lf 1080966174076698682) (lf 891803990382575654) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 918833285265195060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 1022418280415428628) (lf 119311441649815) (lf 119311441649815)) (node (lf 68726792364093) (lf 101164599672846) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013707411) (lf 139646903238756) (lf 999906875724562492) (lf 12013707411)) (node (lf 16711622825) (lf 138546787385398) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 1022431476971077688) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260721) (lf 936830091722719252) (lf 3260721) (lf 3260721))) (node (node (lf 4093812749) (lf 918828888426643500) (lf 4093812749) (lf 4093812749)) (node (lf 56630687948871) (lf 963882477154910284) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 693631312455745548) (lf 1859787) (lf 1859787)) (node (lf 3539303) (lf 999881586957058070) (lf 3539303) (lf 3539303))) (node (node (lf 1384489) (lf 102261292744750) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 1080990361923141728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 122055186694156) (lf 811059) (lf 811059)) (node (lf 102263507337262) (lf 747685503100567584) (lf 102263507337262) (lf 102263507337262)))) (node (node (node (lf 10403045515) (lf 1117004866834595916) (lf 127554489745446) (lf 10403045515)) (node (lf 3959857203) (lf 1144013269855109172) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 1044959918186889238) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 115457101795695841518534718) (lf 107761669537806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84023517546404981246148614) (lf 1144050653854679160) (lf 7674737351848366751806) (lf 84023517546404981246148614)) (node (lf 855786745484361882) (lf 918836583800078394) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273252903) (lf 1044959921408114758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 114359142055956) (lf 3440955) (lf 3440955))) (node (node (lf 6375858209) (lf 9150548925446248644652) (lf 6375858209) (lf 6375858209)) (node (lf 7047028807) (lf 9150621000632472748108) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 7231862344203410636812) (lf 16175177933) (lf 16175177933)) (node (lf 3375481) (lf 8191327228716233981974) (lf 3375481) (lf 3375481))) (node (node (lf 12416524453) (lf 6711525422) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412365) (lf 1144046255204073572) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 675618013457858574) (lf 7852564533) (lf 7852564533)) (node (lf 139646903238702) (lf 104464342564896) (lf 139646903238702) (lf 139646903238702)))))) (node (node (node (node (node (lf 155655) (lf 98964972617780) (lf 8191291205416773091360) (lf 155655)) (node (lf 1400875) (lf 139646433083438) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 9298240003512342544486) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 8117243010447808053262) (lf 16980549813) (lf 16980549813))) (node (node (lf 7453250302387237781643) (lf 117656804573262) (lf 101166881374256) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1144013269855141940) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 1022425977399590938) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271902) (lf 8117540248023215046670) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117657878806662) (lf 837764092583591980) (lf 8117504245614475083838) (lf 117657878806662)) (node (lf 68723570860077) (lf 8855355991966666555450) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 1044959922079203408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))) (node (node (lf 6375563279) (lf 1116987273641721900) (lf 6375563279) (lf 6375563279)) (node (lf 7047094345) (lf 9372026965513663807564) (lf 7047094345) (lf 7047094345)) (node (lf 1135039063399170220) (lf 7231871351402665394188) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3506553) (lf 122055857782806) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 112159112134710) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1080990361923141678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443482329) (lf 1022418279878557708) (lf 16443482329) (lf 16443482329)) (node (lf 17114783975) (lf 7010483402019495477262) (lf 17114783975) (lf 17114783975))) (node (node (lf 9664848006) (lf 1035945570965700694) (lf 122057602613296) (lf 9664848006)) (node (lf 1098979476296319140) (lf 1080966172666970166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321741) (lf 15235022880) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 7010456383720266088468) (lf 3326217) (lf 3326217))) (node (node (lf 14563877013) (lf 810742497637990444) (lf 122058944790596) (lf 14563877013)) (node (lf 8523341871) (lf 102261293056058) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205487591464) (lf 7010402336126691033100) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342673) (lf 8117288050842128351254) (lf 3342673) (lf 3342673))) (node (node (lf 10805772432) (lf 9372062976718496792620) (lf 10805772432) (lf 10805772432)) (node (lf 13758980235) (lf 139646433230926) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 7674674273965792755724) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 91269800181786) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 136348502523958) (lf 127554355527716) (lf 1237127)) (node (lf 1062944631225090188) (lf 1035926877187260468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 91268994875406) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14026940559) (lf 138547391594592) (lf 118759604551736) (lf 14026940559)) (node (lf 66524279136297) (lf 136347495546934) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604047) (lf 1022438072832983078) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 6789149498030877360148) (lf 3375405) (lf 3375405))) (node (node (lf 4093861909) (lf 7527109346167288709164) (lf 120960775323736) (lf 4093861909)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 8559955859918876213260) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795))) (node (node (lf 810740302977712260) (lf 6442893358) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112713566560397) (lf 8855473100950141190230) (lf 112713566560397) (lf 112713566560397)) (node (lf 8892402629997261095088) (lf 8560172032700990390284) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 94567060504620) (lf 8191210137324945391642) (lf 94567060504620) (lf 94567060504620)))) (node (node (node (lf 1384593) (lf 112159112151116) (lf 11140562982) (lf 1384593)) (node (lf 11216124826914660876304) (lf 9298077846437966217268) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 1022438071625023508) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 1044913185855340558) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1220629) (lf 1117019159478976519) (lf 13288128572) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 138546787418166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738332016672) (lf 124807857881148) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 7674701299961603538964) (lf 3522869) (lf 3522869))) (node (node (lf 10478164998020239933460) (lf 963864884029276204) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 127008023060679) (lf 9371909871923351961676) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194661) (lf 84671790792716) (lf 7584194661) (lf 7584194661)) (node (lf 3539307) (lf 8117423158830949711894) (lf 3539307) (lf 3539307))) (node (node (lf 3288670245) (lf 1144016568389681198) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784583) (lf 1135039055815114848) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 6124985643284297842702) (lf 2007219) (lf 2007219)) (node (lf 8926265390) (lf 101165807632416) (lf 8926265390) (lf 8926265390))))) (node (node (node (node (lf 1335429) (lf 98962757812231) (lf 118757993938976) (lf 1335429)) (node (lf 11611234467) (lf 1135024762163740718) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 9372081023002843512934) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 5903651735997144842254) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835723) (lf 8926298190) (lf 999895880608219184) (lf 112711552835723)) (node (lf 33538930286629) (lf 9150666023434607001652) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 1044959918455324698) (lf 16711884953) (lf 16711884953)) (node (lf 1148553160883421374) (lf 8560289127390813863950) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5972893719) (lf 94564442816556) (lf 120959030493246) (lf 5972893719)) (node (lf 8389107765) (lf 963872580610670650) (lf 8389107765) (lf 8389107765)) (node (lf 9076870068535266394310) (lf 1044959922616074328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 7674539171474529533974) (lf 3211591) (lf 3211591))) (node (node (lf 6375858199) (lf 1080958476085919788) (lf 6375858199) (lf 6375858199)) (node (lf 14564270279) (lf 117654187327566) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023)) (node (lf 3391869) (lf 7010483408616565243930) (lf 3391869) (lf 3391869)))) (node (node (node (lf 303109) (lf 6442893317) (lf 828752495416639524) (lf 303109)) (node (lf 90673421238059478307602444) (lf 1117024657037197358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443449493) (lf 1022435872064864268) (lf 16443449493) (lf 16443449493)) (node (lf 2039929) (lf 8560009904213916385294) (lf 2039929) (lf 2039929))) (node (node (lf 2214731791) (lf 8926298208) (lf 936849882932019256) (lf 2214731791)) (node (lf 1098979476296204436) (lf 112155421147190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2072797) (lf 1022421580024102948) (lf 2072797) (lf 2072797)) (node (lf 3277077) (lf 6125039689778361270292) (lf 3277077) (lf 3277077))) (node (node (lf 7969822190145161576596) (lf 9371756731943835041836) (lf 8191345269503022563398) (lf 7969822190145161576596)) (node (lf 12819308705) (lf 1135009369001033786) (lf 12819308705) (lf 12819308705)) (node (lf 136905372803273) (lf 8190993956846249820172) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490135) (lf 6125057705276382412822) (lf 3490135) (lf 3490135))) (node (node (lf 11476967587) (lf 98961281417262) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1144040757645852750) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488510992432) (lf 891789696731414540) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 126452897726469) (lf 7010591495007622332442) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 598023) (lf 139647037456438) (lf 96768163708966) (lf 598023)) (node (lf 34637904994343) (lf 1144013269854765108) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151126) (lf 15234875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 8191147080333092323342) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879587985) (lf 126452897726564) (lf 882809985133166652) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 117654455762998) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690051153) (lf 1022425978875985968) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408175) (lf 8117360107336654782484) (lf 3408175) (lf 3408175))) (node (node (lf 6241624091) (lf 837764095402262572) (lf 127558113624156) (lf 6241624091)) (node (lf 55530505150531) (lf 112156897558604) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958125) (lf 675616913946230796) (lf 1958125) (lf 1958125)) (node (lf 3457381) (lf 7674674279463350894614) (lf 3457381) (lf 3457381))) (node (node (lf 56628003282983) (lf 136347495350318) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 9298276023513268551766) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 108861046964236) (lf 974965) (lf 974965)) (node (lf 1135001673023848492) (lf 118757591285786) (lf 1135001673023848492) (lf 1135001673023848492)))) (node (node (node (lf 1646761) (lf 112159112331340) (lf 104464745218086) (lf 1646761)) (node (lf 16174686381) (lf 1135006070466002996) (lf 16174686381) (lf 16174686381)) (node (lf 1108004270018969750) (lf 1022405086409916438) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980476124) (lf 7969849201842958352398) (lf 16980476124) (lf 16980476124))) (node (node (lf 12147925139) (lf 1144040758250029158) (lf 13959299132) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 1144040757645852726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 127558583386172) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 104463537258516) (lf 3522871) (lf 3522871))) (node (node (lf 4228128795) (lf 1080958476085739564) (lf 4228128795) (lf 4228128795)) (node (lf 8486466154191170060422) (lf 1117004865827766348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 8117288045344570212364) (lf 8389501029) (lf 8389501029)) (node (lf 3441009) (lf 7674737329858134196246) (lf 3441009) (lf 3441009))) (node (node (lf 7046832169) (lf 112156897542190) (lf 7046832169) (lf 7046832169)) (node (lf 52232104501263) (lf 1144052852273938528) (lf 52232104501263) (lf 52232104501263)) (node (lf 135256306630834) (lf 8559955861018387841038) (lf 135256306630834) (lf 135256306630834)) (node (lf 126452763508782) (lf 999887084515196960) (lf 126452763508782) (lf 126452763508782))))) (node (node (node (node (lf 1335431) (lf 1116991672560844852) (lf 8560289137286418513952) (lf 1335431)) (node (lf 12550758539) (lf 136347495694382) (lf 12550758539) (lf 12550758539)) (node (lf 131955422757064) (lf 9372081032898448162936) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800663) (lf 7010456380421731205134) (lf 8523800663) (lf 8523800663))) (node (node (lf 918828891447050372) (lf 136347495546887) (lf 104465416306736) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 9372062981116543303732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832722075) (lf 1022413883174158368) (lf 14832722075) (lf 14832722075)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 1135001672419229740) (lf 8191246189211708604484) (lf 5972959257)) (node (lf 4228341815) (lf 1080966172667134010) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 15235530846) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 8559982887014198624278) (lf 3391821) (lf 3391821))) (node (node (lf 10551960982613844475918) (lf 8855473077860397006892) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 15638012101) (lf 1117010363385823310) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 7305703363693911605260) (lf 7449927727) (lf 7449927727)) (node (lf 3506557) (lf 8560009910810986151962) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1351813) (lf 9060515894) (lf 999889283538452516) (lf 1351813)) (node (lf 97318390243469) (lf 1144050653250650158) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184308420) (lf 1022398488803180558) (lf 134155184308420) (lf 134155184308420)) (node (lf 13872496543863466033208) (lf 7674584203072756809742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473613) (lf 131948912312325) (lf 8191210153817619808312) (lf 3288473613)) (node (lf 31339772698647) (lf 1080976068271767606) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690001999) (lf 15235055652) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 7010483405318030360596) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 963864884029079596) (lf 8560262142076933308496) (lf 12550627475)) (node (lf 12752191664) (lf 1116994970223149114) (lf 12752191664) (lf 12752191664)) (node (lf 1080992019110232232) (lf 6051198665889813790732) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3277145) (lf 747680005542428694) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 1080962874132037678) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 1135043453861691470) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192074417) (lf 1044912086343712780) (lf 132507192074417) (lf 132507192074417)) (node (lf 94566925844524) (lf 936833390257602586) (lf 94566925844524) (lf 94566925844524)))) (node (node (node (lf 1253511) (lf 102263507681338) (lf 101166210285606) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 9150422829054728552500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653084887) (lf 1022407285298987028) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 7674674275065304383502) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 136348368306276) (lf 1044939574134423612) (lf 1543675923)) (node (lf 16711622837) (lf 126450683084854) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 15235153968) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522863) (lf 8191183112428646236180) (lf 3522863) (lf 3522863))) (node (node (lf 4093911053) (lf 9371783753541599313964) (lf 4093911053) (lf 4093911053)) (node (lf 13758963909) (lf 1135019264605536332) (lf 13758963909) (lf 13758963909)) (node (lf 1958115) (lf 7969669056758351577100) (lf 1958115) (lf 1958115)) (node (lf 3424615) (lf 891795194289553430) (lf 3424615) (lf 3424615))) (node (node (lf 1035920284480454790) (lf 102259816349742) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 136347495727200) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 8191345237617185357836) (lf 974947) (lf 974947)) (node (lf 3624255493) (lf 127553684439066) (lf 3624255493) (lf 3624255493)))) (node (node (node (lf 10403029131) (lf 1080976069681348684) (lf 118758396592166) (lf 10403029131)) (node (lf 1080961228892078224) (lf 1080962874132398132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 1022431474689376278) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 7305793436785970806798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3691192343) (lf 1144046255808168048) (lf 14764703804) (lf 3691192343)) (node (lf 104466155454618) (lf 1135043453861691446) (lf 104466155454618) (lf 104466155454618)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 107762072190996) (lf 3309881) (lf 3309881))) (node (node (lf 6375612439) (lf 963864884968865836) (lf 6375612439) (lf 6375612439)) (node (lf 4899528773) (lf 1080976068271964236) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 6125057699778824273932) (lf 8389500973) (lf 8389500973)) (node (lf 3359091) (lf 7969930271034297679894) (lf 3359091) (lf 3359091))) (node (node (lf 12416524455) (lf 1144026463994478638) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644899552838074382) (lf 1144040757645852772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 6124994650483552600078) (lf 8121131061) (lf 8121131061)) (node (lf 136348368306222) (lf 7969849211738563002400) (lf 136348368306222) (lf 136348368306222))))) (node (node (node (node (lf 1597579) (lf 1144013270325116980) (lf 7010510435711887654948) (lf 1597579)) (node (lf 26941055082509) (lf 131948912345134) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422724240) (lf 1022401787203895308) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986667575) (lf 8191048001141289992206) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 139647037456462) (lf 108863462883376) (lf 5301985295)) (node (lf 101716973625493) (lf 963872580610506806) (lf 101716973625493) (lf 101716973625493)) (node (lf 14765605018) (lf 1022425977802244128) (lf 14765605018) (lf 14765605018)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529))) (node (node (lf 12416393367) (lf 7527082324569524437036) (lf 8560226106682844512324) (lf 12416393367)) (node (lf 8523341883) (lf 8486466146488078221370) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 6124958620587021942796) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440975) (lf 7231844335302459260950) (lf 3440975) (lf 3440975))) (node (node (lf 794657) (lf 9150666019036560490540) (lf 794657) (lf 794657)) (node (lf 1663051) (lf 126450683084878) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 96766418878476) (lf 16175194343) (lf 16175194343)) (node (lf 3408255) (lf 6494001596149522546714) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 131950321729590) (lf 107763145932836) (lf 188423)) (node (lf 792728653582860428) (lf 98961281433652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134155184144532) (lf 1022413881966198798) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905775325369) (lf 6789149494732342476814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436219409) (lf 136348368306272) (lf 108863999754296) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 6443089974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338127) (lf 1022421580158320678) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 8560009907512451268628) (lf 3490079) (lf 3490079))) (node (node (lf 2214813709) (lf 1080958476085542956) (lf 120960238452816) (lf 2214813709)) (node (lf 12349472928) (lf 9150666026733141884986) (lf 12349472928) (lf 12349472928)) (node (lf 909421) (lf 7010429357724455305228) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 91269531746326) (lf 3375457) (lf 3375457))) (node (node (lf 99517413499043) (lf 102258474139694) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939109294114947140) (lf 1135024762163822678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057660081) (lf 8117423153333391573004) (lf 132507057660081) (lf 132507057660081)) (node (lf 918828890909671468) (lf 7305766421785276301338) (lf 918828890909671468) (lf 918828890909671468)))) (node (node (node (lf 1253509) (lf 1116994971095728186) (lf 936839987327369254) (lf 1253509)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 124804502355988) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 855761998687207438) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 139647037456484) (lf 13153894460) (lf 10403111059)) (node (lf 16711622809) (lf 139646433230902) (lf 16711622809) (lf 16711622809)) (node (lf 53332287299617) (lf 1022435875017654328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 990873288056471572) (lf 3309873) (lf 3309873))) (node (node (lf 6241296397) (lf 918828888695078956) (lf 6241296397) (lf 6241296397)) (node (lf 98530627489893313900199942) (lf 8486466156383682871372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 7010456379322219577356) (lf 1859755) (lf 1859755)) (node (lf 3309929) (lf 1044917583901851670) (lf 3309929) (lf 3309929))) (node (node (lf 2751782949) (lf 1035930175722176558) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1117019159478976608) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 127552744914956) (lf 679987) (lf 679987)) (node (lf 102263641554990) (lf 91270202834976) (lf 102263641554990) (lf 102263641554990)))) (node (node (node (lf 11476787339) (lf 1135019264605519877) (lf 828759092486406192) (lf 11476787339)) (node (lf 3959873587) (lf 1035926877187637300) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 1022405086678351898) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204310388959) (lf 7674737325460087685134) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83573018345606) (lf 1144052852743716988) (lf 8117459209618201296958) (lf 83573018345606)) (node (lf 33539064504365) (lf 7896125300132025040954) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 1044943973456347206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 118757188632596) (lf 3473723) (lf 3473723))) (node (node (lf 1812127759) (lf 9298122878036193493036) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 9298194953222417596492) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 7674584201973245181964) (lf 16175177901) (lf 16175177901)) (node (lf 3408249) (lf 118757322850326) (lf 3408249) (lf 3408249))) (node (node (lf 15637749925) (lf 126450682937390) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434573) (lf 1135043453861691492) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980582645) (lf 7010438366023221690382) (lf 16980582645) (lf 16980582645)) (node (lf 139647037456430) (lf 8117450185926272122912) (lf 139647037456430) (lf 139647037456430)))))) (node (node (node (node (node (lf 548871) (lf 98962489376773) (lf 8560226086891635212320) (lf 548871)) (node (lf 3154485291) (lf 117654455762990) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 9372026979807314968678) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007221) (lf 8191029986742780477454) (lf 2007221) (lf 2007221))) (node (node (lf 1155085) (lf 6443089925) (lf 855780690384879664) (lf 1155085)) (node (lf 12550824083) (lf 8855473082258443518004) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 1022431474957811738) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204243271870) (lf 118756785979406) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1677910037) (lf 918828887084220460) (lf 8191291221909447508030) (lf 1677910037)) (node (lf 8389107771) (lf 9150503897146556252218) (lf 8389107771) (lf 8389107771)) (node (lf 135805324288199) (lf 13959454800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 5903651740395191353366) (lf 3195205) (lf 3195205))) (node (node (lf 6375858203) (lf 1135001672419639340) (lf 6375858203) (lf 6375858203)) (node (lf 7047159881) (lf 9298276018015710412876) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 7305658327697637818380) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 8926117942) (lf 6789194542823244169252) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 1117019159478976558) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14832836757) (lf 124803965485068) (lf 14832836757) (lf 14832836757)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 9597698182) (lf 1080981567239487574) (lf 127555160834096) (lf 9597698182)) (node (lf 1098979476296319124) (lf 1116994970222805046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389402717) (lf 1022408385884373028) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 8191048004439824875540) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 8855247897879028072492) (lf 127556503011396) (lf 12416458905)) (node (lf 17114325179) (lf 1035930175722487866) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 7305550241306580729868) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162451) (lf 8191075027137100775446) (lf 3162451) (lf 3162451))) (node (node (lf 1335331) (lf 9372080991117006307372) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1080990361923141710) (lf 1663171) (lf 1663171)) (node (lf 62129722499121) (lf 7969822179145682452492) (lf 62129722499121) (lf 62129722499121)) (node (lf 8925855751) (lf 7010555466210603302938) (lf 8925855751) (lf 8925855751)))) (node (node (node (lf 1368199) (lf 138547391594550) (lf 792724797909237798) (lf 1368199)) (node (lf 1062946280693858444) (lf 1080962874132054068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 1022435872199081998) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933528) (lf 6789194530728616263694) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715085) (lf 139646903238752) (lf 120958627840056) (lf 10805715085)) (node (lf 66524279136281) (lf 138546787237942) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114587351) (lf 1044959919260631078) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 7010510426915794632724) (lf 3457325) (lf 3457325))) (node (node (lf 6241345557) (lf 837764093925867564) (lf 122060286967896) (lf 6241345557)) (node (lf 13624729795) (lf 9372080998813587701818) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 81373255860236) (lf 811051) (lf 811051)) (node (lf 3375461) (lf 8191147084731138834454) (lf 3375461) (lf 3375461))) (node (node (lf 810742502000967812) (lf 6711328814) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849485) (lf 9298194958719975735382) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919390896) (lf 107761535320076) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1035922481221517356) (lf 104463939911706) (lf 1035922481221517356) (lf 1035922481221517356)))) (node (node (node (lf 1646737) (lf 112159246368844) (lf 7231979452087373643814) (lf 1646737)) (node (lf 11879686313) (lf 98962489589812) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101254) (lf 1044959918052671508) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139104597410012) (lf 9529950222) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 3556974613) (lf 1135033558861054054) (lf 990906273405468732) (lf 3556974613)) (node (lf 94905178124558541550665754) (lf 139646433263670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 124808529051708) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 7969849205141493235732) (lf 3408183) (lf 3408183))) (node (node (lf 10478164998020239933452) (lf 94564443078700) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 127008023044291) (lf 112156897706060) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389533805) (lf 720652910220017676) (lf 8389533805) (lf 8389533805)) (node (lf 3285391) (lf 8191210135125922136086) (lf 3285391) (lf 3285391))) (node (node (lf 3825541157) (lf 112155421147182) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1144046255204073568) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 666610814203101198) (lf 2023651) (lf 2023651)) (node (lf 9060483118) (lf 855771894291857440) (lf 9060483118) (lf 9060483118))))) (node (node (node (node (lf 1597573) (lf 1035926879268028468) (lf 8191345248612301635616) (lf 1597573)) (node (lf 12550774955) (lf 6711672878) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461164236816) (lf 9298276037806919712880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147479) (lf 6125012664882062114830) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552868493) (lf 9060515918) (lf 1044931877553012784) (lf 112711552868493)) (node (lf 33538930286613) (lf 9298239976024551850036) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 15234973722) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3416479) (lf 122055320911886) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 94564711252012) (lf 122058542137406) (lf 3825410069)) (node (lf 8389107757) (lf 102261024473146) (lf 8389107757) (lf 8389107757)) (node (lf 9076870068535266394278) (lf 15235481688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 7969687076654419230742) (lf 3227975) (lf 3227975))) (node (node (lf 6375858191) (lf 1116987273641754668) (lf 6375858191) (lf 6375858191)) (node (lf 15638012103) (lf 117654455763022) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 6789194529629104635916) (lf 7584210991) (lf 7584210991)) (node (lf 3416479) (lf 7674566195271317061658) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 8926265398) (lf 7231952429390097743908) (lf 565253)) (node (lf 97318390292645) (lf 1135039055815114798) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832672917) (lf 1022438071088152588) (lf 14832672917) (lf 14832672917)) (node (lf 66527500640313) (lf 87970459942926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473615) (lf 9060515936) (lf 999900278654730296) (lf 3288473615)) (node (lf 31339772796967) (lf 963882476215304246) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353229) (lf 1022424878559035428) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 6493974571253223391252) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 837764092583657516) (lf 120959567364166) (lf 1269787)) (node (lf 12819243169) (lf 1144016568389992506) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803241) (lf 78074720927756) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178841) (lf 738672806287671318) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 98962489376814) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 1117024657037197390) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225344864161882050265136) (lf 936825693676208140) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 131950455947269) (lf 7969822186842263846938) (lf 131950455947269) (lf 131950455947269)))) (node (node (node (lf 79791760605869320014184452) (lf 918836587491065914) (lf 828753594928267302) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 837768491972378676) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 1022399588717477908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531562716496056) (lf 96766553096206) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14027071633) (lf 131950321729636) (lf 936853181466918972) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 1080981565829988406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051105) (lf 936845486160740400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440943) (lf 8191147083631627206676) (lf 3440943) (lf 3440943))) (node (node (lf 2214764557) (lf 8855274919476792344620) (lf 127558247841886) (lf 2214764557)) (node (lf 55530505183301) (lf 1035940071326990412) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941731) (lf 7010438364923710062604) (lf 1941731) (lf 1941731)) (node (lf 3539301) (lf 8191183113528157863958) (lf 3539301) (lf 3539301))) (node (node (lf 56628540203047) (lf 138546787041326) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 9372062999808240975958) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 8117504218126684389388) (lf 958563) (lf 958563)) (node (lf 1144008872278605868) (lf 120956614574106) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 7379454317793767374980) (lf 112159246549068) (lf 108862791794726) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 8855401024664405458996) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 1022408384944848918) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104597410012) (lf 8117423154432903200782) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12147957909) (lf 1135039056419192944) (lf 14496235580) (lf 12147957909)) (node (lf 105015911276699) (lf 1117024657037197366) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 1859644) (lf 1859747) (lf 1859747)) (node (lf 3211577) (lf 7305793440084505690132) (lf 3211577) (lf 3211577))) (node (node (lf 6375612443) (lf 1116987273641574444) (lf 6375612443) (lf 6375612443)) (node (lf 1035945575462789254) (lf 1135019264605683788) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693645) (lf 8191075021639542636556) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 8117459187627968741398) (lf 3457393) (lf 3457393))) (node (node (lf 7046897705) (lf 1035940071326973998) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465414) (lf 1080990361923141732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 81373390077966) (lf 2007157) (lf 2007157)) (node (lf 131948911902725) (lf 1044923081459990560) (lf 131948911902725) (lf 131948911902725))))) (node (node (node (node (lf 1597575) (lf 1116991671687872519) (lf 122056528871456) (lf 1597575)) (node (lf 837764100167843978) (lf 138546787385390) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912656949392) (lf 1022395190134030348) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800631) (lf 7674539167076483022862) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828891648401540) (lf 138547391594574) (lf 7674728336952530599984) (lf 918828891648401540)) (node (lf 101716973740197) (lf 9372080995515052818484) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966939803) (lf 1022418281220735008) (lf 14966939803) (lf 14966939803)) (node (lf 3547567) (lf 675621311992741908) (lf 3547567) (lf 3547567))) (node (node (lf 5973155865) (lf 1144008871808188460) (lf 108864805060676) (lf 5973155865)) (node (lf 69823216705591) (lf 1116994970222968890) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243941) (lf 15571116136) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 84672461881366) (lf 3457357) (lf 3457357))) (node (node (lf 10551960982613441822734) (lf 9150620983040286703660) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564335817) (lf 1135024762163740750) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 7674638245168773726220) (lf 8523735119) (lf 8523735119)) (node (lf 3539325) (lf 87971265249306) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1613957) (lf 126452763508790) (lf 11006345252) (lf 1613957)) (node (lf 130304007577765) (lf 1144052852273938478) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960776175764) (lf 1022399588314824718) (lf 120960776175764) (lf 120960776175764)) (node (lf 113643491687329514818043960) (lf 8560027918612425900046) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5435957261) (lf 131950321729632) (lf 104465953177656) (lf 5435957261)) (node (lf 34638307581975) (lf 1135019264605519926) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1022413883576811558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 7674566191972782178324) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 94564442882092) (lf 118761215164496) (lf 12550627467)) (node (lf 12752191648) (lf 1144016568390025274) (lf 12752191648) (lf 12752191648)) (node (lf 1117020816129196200) (lf 6124985642184786214924) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293529) (lf 7010510428015306260502) (lf 3293529) (lf 3293529))) (node (node (lf 1351717) (lf 1116991671687872558) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 117654455844950) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 9395732492) (lf 132507191877809) (lf 132507191877809)) (node (lf 810742499852582956) (lf 990876586591354906) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 1384583) (lf 1035930177802911802) (lf 855775192826740774) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 9297996781644673400884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 1022408384810631188) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 7969822180245194080270) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 136347495727111) (lf 12751192124) (lf 10134659219)) (node (lf 136901614280873) (lf 131948912312374) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555800657) (lf 124806918275128) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 101165002326036) (lf 3211569) (lf 3211569))) (node (node (lf 6241394701) (lf 918828887218683948) (lf 6241394701) (lf 6241394701)) (node (lf 918844288368394372) (lf 1144026463994495052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 8191029985643268849676) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 936831191234347030) (lf 3457383) (lf 3457383))) (node (node (lf 126455112851590) (lf 963872580610506798) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960629901) (lf 138546787418208) (lf 130306960629901) (lf 130306960629901)) (node (lf 974899) (lf 8560280119092047478796) (lf 974899) (lf 974899)) (node (lf 8925921326) (lf 6789140497428692369440) (lf 8925921326) (lf 8925921326)))) (node (node (node (lf 11476770955) (lf 1080976069815566412) (lf 120957419880486) (lf 11476770955)) (node (lf 1466419) (lf 1116991671688233012) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1022435872735952918) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 7674728318260832927758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5838675991) (lf 1135043454465704056) (lf 14898937916) (lf 5838675991)) (node (lf 104466155389082) (lf 1144050653250650166) (lf 104466155389082) (lf 104466155389082)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035))) (node (node (lf 4228128783) (lf 8486466138791496826924) (lf 4228128783) (lf 4228128783)) (node (lf 5436416071) (lf 1144026463994675276) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 6789140486433576091660) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 8191291199919214952470) (lf 3424627) (lf 3424627))) (node (node (lf 15637749927) (lf 117653516173358) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1117024657037197412) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 6493929531958414721038) (lf 8389566565) (lf 8389566565)) (node (lf 138547391594542) (lf 8117423164328507850784) (lf 138547391594542) (lf 138547391594542))))) (node (node (node (node (lf 1335443) (lf 1144013270459334708) (lf 7305658340891777351716) (lf 1335443)) (node (lf 33538393350157) (lf 136347495727150) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080978823225868432) (lf 1022405085738827788) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114800375) (lf 84671925010446) (lf 17114800375) (lf 17114800375))) (node (node (lf 79174434898054) (lf 117654187327493) (lf 7969930285327948841008) (lf 79174434898054)) (node (lf 134702591025317) (lf 102261024309302) (lf 134702591025317) (lf 134702591025317)) (node (lf 14899822746) (lf 1022431475360464928) (lf 14899822746) (lf 14899822746)) (node (lf 3227913) (lf 5903651739295679725588) (lf 3227913) (lf 3227913))) (node (node (lf 14563877015) (lf 810742496161595436) (lf 114362363281476) (lf 14563877015)) (node (lf 4228309039) (lf 8855401027962940342330) (lf 4228309039) (lf 4228309039)) (node (lf 66527500754985) (lf 6493893502061884063756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457359) (lf 7305631311597431685142) (lf 3457359) (lf 3457359))) (node (node (lf 6509830161) (lf 9298239971626505338924) (lf 6509830161) (lf 6509830161)) (node (lf 5302231115) (lf 131948912312398) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 828739301277106188) (lf 17114734831) (lf 17114734831)) (node (lf 3441023) (lf 747682204565684250) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 131948911968263) (lf 108862657576996) (lf 319495)) (node (lf 1062946280693907620) (lf 963869282075590708) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 1022418280012775438) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 747675607495917582) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956877) (lf 136347495694343) (lf 7969930289725995352120) (lf 9731956877)) (node (lf 1515577) (lf 6711525430) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 1022425978204897318) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 87970862596116) (lf 3522847) (lf 3522847))) (node (node (lf 4093911067) (lf 1116987273641377836) (lf 8560289163674697580624) (lf 4093911067)) (node (lf 1597507) (lf 9298239979323086733370) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 7231790286609372577804) (lf 893027) (lf 893027)) (node (lf 3408225) (lf 792716001816215574) (lf 3408225) (lf 3408225))) (node (node (lf 99517413531813) (lf 112155286749230) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 1144031961552781398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789224625) (lf 8191210129628363997196) (lf 132506789224625) (lf 132506789224625)) (node (lf 94566926106668) (lf 7674701303260138422298) (lf 94566926106668) (lf 94566926106668)))) (node (node (node (lf 1384581) (lf 1135009369605242938) (lf 990883183661121574) (lf 1384581)) (node (lf 62125695688749) (lf 918833286473154612) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1022425976996937748) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 936826793187835918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013723795) (lf 1080990363332509798) (lf 936857579513495612) (lf 12013723795)) (node (lf 1116994424494424216) (lf 126450683117622) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12986944728738600517712) (lf 1044959920468590648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 999880487445430292) (lf 3375413) (lf 3375413))) (node (node (lf 6241624085) (lf 8855355984270085161004) (lf 6241624085) (lf 6241624085)) (node (lf 98531217785703672605851654) (lf 8855401037858544992332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 8117261023746805940236) (lf 1663147) (lf 1663147)) (node (lf 3359083) (lf 10066821142) (lf 3359083) (lf 3359083))) (node (node (lf 3288670247) (lf 1080966172666970158) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1135033558256894048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 5534689832924518449166) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112159112134702) (lf 8117360113933724549152) (lf 112159112134702) (lf 112159112134702)))) (node (node (node (lf 13624270987) (lf 1135019265209892940) (lf 7231952435987167510576) (lf 13624270987)) (node (lf 12550840499) (lf 1080962874132430900) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 1022407285701640218) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204310388927) (lf 108861181181966) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963853893275631750) (lf 1144052852877934716) (lf 8191246185913173721150) (lf 963853893275631750)) (node (lf 4094124085) (lf 918836585008037946) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563847118798886) (lf 15235334214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 8191345242015231868948) (lf 3506491) (lf 3506491))) (node (node (lf 4228079639) (lf 94564711661612) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 9371981929517390020684) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 90169349013516) (lf 16980484301) (lf 16980484301)) (node (lf 3424633) (lf 8191345243114743496726) (lf 3424633) (lf 3424633))) (node (node (lf 12416589993) (lf 131948912164910) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 1144050653250650212) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 7305586271203111387150) (lf 2040053) (lf 2040053)) (node (lf 98964972421172) (lf 8191246169420499304480) (lf 98964972421172) (lf 98964972421172)))))) (node (node (node (node (node (lf 1138821) (lf 98964972765236) (lf 114359947362336) (lf 1138821)) (node (lf 3959791659) (lf 1080981565829988398) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 9298276032309361573990) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 8559964868217642598414) (lf 2023543) (lf 2023543))) (node (node (lf 5167751181) (lf 8926265422) (lf 936845484885508144) (lf 5167751181)) (node (lf 837768498751226002) (lf 9150620987438333214772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 1022435873004388378) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204243140798) (lf 8191345238716696985614) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214797335) (lf 94563234857004) (lf 114361960628286) (lf 2214797335)) (node (lf 4094074925) (lf 9298077849736501100602) (lf 4094074925) (lf 4094074925)) (node (lf 128108608413863) (lf 15235416144) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 693636810013884438) (lf 3342661) (lf 3342661))) (node (node (lf 4228046863) (lf 1144008871808598060) (lf 4228046863) (lf 4228046863)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 7969741114352389636108) (lf 7584211047) (lf 7584211047)) (node (lf 3219847) (lf 6493974574551758274586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106501) (lf 9060335670) (lf 8560081973902582349860) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1135033558256893998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443449541) (lf 1022425976460066828) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 8117288046444081840142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1144031962157006934) (lf 855785088431390776) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1135009369000722486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 1022418281489170468) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 8559982885914686996500) (lf 3178773) (lf 3178773))) (node (node (lf 14563942553) (lf 9150395803058917769260) (lf 114362497499206) (lf 14563942553)) (node (lf 17047216314) (lf 1080966172667281466) (lf 17047216314) (lf 17047216314)) (node (lf 132506789404873) (lf 7674485122781442850828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 8560009908611962896406) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 98959670804526) (lf 2617548835) (lf 2617548835)) (node (lf 1663115) (lf 1117019159478976590) (lf 1663115) (lf 1663115)) (node (lf 62129454063665) (lf 101164465455116) (lf 62129454063665) (lf 62129454063665)) (node (lf 9060335621) (lf 8117360110635189665818) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 1630343) (lf 138547525812278) (lf 7305703377987562766374) (lf 1630343)) (node (lf 26941189349415) (lf 1116991671687888948) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232641372183) (lf 1022438071222370318) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933496) (lf 7305703364793423233038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456909) (lf 139647037456480) (lf 122058139484216) (lf 11879456909)) (node (lf 11511025036863824265240) (lf 139646433083446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17047478486) (lf 15235072038) (lf 17047478486) (lf 17047478486)) (node (lf 3522861) (lf 7231871355800711905300) (lf 3522861) (lf 3522861))) (node (node (lf 4093861901) (lf 7896044227642150830124) (lf 127557845188696) (lf 4093861901)) (node (lf 1017924579749298371) (lf 963882476215320652) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 614443) (lf 5903633720499123699724) (lf 614443) (lf 614443)) (node (lf 3391845) (lf 96767089967126) (lf 3391845) (lf 3391845))) (node (node (lf 810742502202318980) (lf 126450682740782) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301381) (lf 9298239994716249522262) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367650955440) (lf 7674737324360576057356) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 1080958477495304236) (lf 108861986488346) (lf 1080958477495304236) (lf 1080958477495304236)))) (node (node (node (lf 1384601) (lf 112156629106693) (lf 7674701309857208188966) (lf 1384601)) (node (lf 132503030833321) (lf 1080962874132250676) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917878962077846) (lf 15234924564) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980541676) (lf 7305766415188206534670) (lf 16980541676) (lf 16980541676))) (node (node (lf 10182836929063844724740) (lf 1135033558995271782) (lf 999913472794427452) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 1080990361923141686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 124809065988156) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 8117423157731438084116) (lf 3424567) (lf 3424567))) (node (node (lf 2214813719) (lf 94564711514156) (lf 2214813719) (lf 2214813719)) (node (lf 963880284776317062) (lf 1035940071327137868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 7010483400919983849484) (lf 7584194637) (lf 7584194637)) (node (lf 3375473) (lf 104463671476246) (lf 3375473) (lf 3375473))) (node (node (lf 7046766629) (lf 963882476215304238) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 1135043453861691488) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 7010429358823966933006) (lf 2023603) (lf 2023603)) (node (lf 8926298158) (lf 936836688792485920) (lf 8926298158) (lf 8926298158))))) (node (node (node (node (lf 1138823) (lf 1080962875541815348) (lf 8560280130087163756576) (lf 1138823)) (node (lf 11611234443) (lf 126450683084846) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 9372063014101892137072) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147447) (lf 6493947546356924235790) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 131950321729614) (lf 11811651632) (lf 774698310208405636)) (node (lf 31339638464533) (lf 9372026952319524274228) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967087307) (lf 1022407286104293408) (lf 14967087307) (lf 14967087307)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 5972893717) (lf 1080958476085477420) (lf 127556100358206) (lf 5972893717)) (node (lf 1564735) (lf 102261292908602) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 1044959922884509788) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 8117261029244364079126) (lf 3260743) (lf 3260743))) (node (node (lf 10551960982613844508694) (lf 1135001672419672108) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399365) (lf 1035945568885194830) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 7010555458514021908492) (lf 8523735143) (lf 8523735143)) (node (lf 3441021) (lf 7969714100451206758426) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155205) (lf 9060483126) (lf 101166076067876) (lf 1155205)) (node (lf 97318390292621) (lf 1144046255204073518) (lf 97318390292621) (lf 97318390292621)) (node (lf 16443482261) (lf 1044959917515800588) (lf 16443482261) (lf 16443482261)) (node (lf 13872496543863466164312) (lf 6125057700878335901710) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957263) (lf 126452763508832) (lf 12348522552) (lf 5435957263)) (node (lf 34638441930791) (lf 112156629106742) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353229) (lf 1022438072698765348) (lf 16980353229) (lf 16980353229)) (node (lf 3326229) (lf 6789122476433113088020) (lf 3326229) (lf 3326229))) (node (node (lf 483355) (lf 918828887084285996) (lf 122059079008326) (lf 483355)) (node (lf 12416589985) (lf 1035930175722520634) (lf 12416589985) (lf 12416589985)) (node (lf 1117024664621465800) (lf 5682263784414951669772) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211609) (lf 90170020102166) (lf 3211609) (lf 3211609))) (node (node (lf 11476983971) (lf 98962757812270) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1135039055815114830) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 990868890009960460) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 131950321729543) (lf 101165404979226) (lf 131950321729543) (lf 131950321729543)))) (node (node (node (lf 1106053) (lf 102261024309253) (lf 7305739406784581795878) (lf 1106053)) (node (lf 34637904994319) (lf 837768493180338228) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 1022401787740766228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121530463204868280) (lf 828740400788733966) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14027202705) (lf 131950455947364) (lf 990896377800671292) (lf 14027202705)) (node (lf 12416622761) (lf 1135024762163740726) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 1022431476434206768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457327) (lf 96766955749396) (lf 3457327) (lf 3457327))) (node (node (lf 4093911061) (lf 9150422824656682041388) (lf 4093911061) (lf 4093911061)) (node (lf 11953832472922519257092) (lf 1080976068271784012) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 7305586270103599759372) (lf 1941707) (lf 1941707)) (node (lf 3359079) (lf 101165136543766) (lf 3359079) (lf 3359079))) (node (node (lf 92370185240710) (lf 139646432886830) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306155323533) (lf 126450683117664) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 114358605185036) (lf 958547) (lf 958547)) (node (lf 1144008872412823596) (lf 8560289133987883630618) (lf 1144008872412823596) (lf 1144008872412823596)))) (node (node (node (lf 1006739467) (lf 1035940073407561804) (lf 8191291208715307974694) (lf 1006739467)) (node (lf 16174686377) (lf 9150548929844295155764) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1022418280549646358) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8191210130727875624974) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 1135039056553410672) (lf 999920069864292412) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1135039055815114806) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 15235268670) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 7674728321559367811092) (lf 3227961) (lf 3227961))) (node (node (lf 2214780943) (lf 1135001672419491884) (lf 2214780943) (lf 2214780943)) (node (lf 1035945575395639430) (lf 1144026463994642508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693613) (lf 8560009903114404757516) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 8191246163922941165590) (lf 3482023) (lf 3482023))) (node (node (lf 11342766245) (lf 1080976068271767598) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 1117019159478976612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 5682272792713718054926) (lf 8389599349) (lf 8389599349)) (node (lf 131950321729582) (lf 10737909792) (lf 131950321729582) (lf 131950321729582))))) (node (node (node (node (lf 1204363) (lf 1116991672695062580) (lf 127554087092256) (lf 1204363)) (node (lf 1417261) (lf 139646433230894) (lf 1417261) (lf 1417261)) (node (lf 1080978823225868432) (lf 1022398488668962828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798679) (lf 7969687072256372719630) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 138547525812302) (lf 7674737344151785357360) (lf 1171471)) (node (lf 101716973740181) (lf 918836583665713206) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899970250) (lf 124805307662368) (lf 14899970250) (lf 14899970250)) (node (lf 3383707) (lf 7010438369321756573716) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 810742494550982700) (lf 7969930296323065118788) (lf 10268893333)) (node (lf 4228341807) (lf 1135009369000886330) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 5534662810227242549260) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359055) (lf 720658407778156566) (lf 3359055) (lf 3359055))) (node (node (lf 1318945) (lf 9298194935630231552044) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1144031961552699470) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 8191147079233580695564) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 7010501423015074758682) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 126452897726518) (lf 104464611000356) (lf 1105927)) (node (lf 130304007577741) (lf 837768490630168628) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184308372) (lf 1022401787338113038) (lf 134155184308372) (lf 134155184308372)) (node (lf 136905775456473) (lf 90169483231246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288604689) (lf 131950455947360) (lf 7674737348549831868472) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 1144026463994478646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338135) (lf 1022418281623388198) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 8117288049742616723476) (lf 3359007) (lf 3359007))) (node (node (lf 102264984453258) (lf 94564711317548) (lf 8191345275000580702288) (lf 102264984453258)) (node (lf 12752126112) (lf 8855473085556978401338) (lf 12752126112) (lf 12752126112)) (node (lf 9150666052579047833768) (lf 6493920523659648335884) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342681) (lf 7674593214670058078230) (lf 3342681) (lf 3342681))) (node (node (lf 55528894341157) (lf 1135006070465789998) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140365) (lf 1080981565830070358) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057856721) (lf 7674701295563557027852) (lf 132507057856721) (lf 132507057856721)) (node (lf 94566925910060) (lf 999883785980313626) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1646727) (lf 1035930177937129530) (lf 882796790993616934) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 9371783757939645825076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804250415303) (lf 1022413882368851988) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 8191183109130111352846) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 138547391594596) (lf 936856480001851452) (lf 10403094675)) (node (lf 136901614280857) (lf 136347495694390) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800609) (lf 1022425979412856888) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244337) (lf 855765297222090772) (lf 3244337) (lf 3244337))) (node (node (lf 6241624097) (lf 7896125292435443646508) (lf 6241624097) (lf 6241624097)) (node (lf 1630279) (lf 963882476886474828) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 82472767504396) (lf 1958059) (lf 1958059)) (node (lf 3506535) (lf 990874387568099350) (lf 3506535) (lf 3506535))) (node (node (lf 126455045701766) (lf 102261024309294) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 139646433263712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 120955675049996) (lf 811091) (lf 811091)) (node (lf 3624255495) (lf 90170691190816) (lf 3624255495) (lf 3624255495)))) (node (node (node (lf 13624254603) (lf 1117004866700378188) (lf 122056931524646) (lf 13624254603)) (node (lf 3691421747) (lf 1135006070466150452) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 1022438071759241238) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544365527102) (lf 8191237152325639897102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5838921751) (lf 1144050653250650119) (lf 15570108476) (lf 5838921751)) (node (lf 102816283967642) (lf 1144052852273938486) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 1022438074980466758) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8191291198819703324692) (lf 3391803) (lf 3391803))) (node (node (lf 6375612431) (lf 8855401020266358947884) (lf 6375612431) (lf 6375612431)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 738667308729532428) (lf 16980517101) (lf 16980517101)) (node (lf 3252619) (lf 114359276273686) (lf 3252619) (lf 3252619))) (node (node (lf 11879653541) (lf 6443089966) (lf 11879653541) (lf 11879653541)) (node (lf 44535523156041) (lf 1135039055815114852) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517)) (node (lf 138547525812270) (lf 8191210140623480274976) (lf 138547525812270) (lf 138547525812270))))) (node (node (node (node (lf 1597587) (lf 102263507337270) (lf 7674593222366639472676) (lf 1597587)) (node (lf 33538124849165) (lf 138546787418158) (lf 33538124849165) (lf 33538124849165)) (node (lf 1522263958621798418) (lf 1022407284762116108) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 16712130791) (lf 6125039686479826386958) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174434898054) (lf 117656670437462) (lf 114361021104176) (lf 79174434898054)) (node (lf 134702322458773) (lf 102261292744758) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 1022438072430329888) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 6493947549655459119124) (lf 3260681) (lf 3260681))) (node (node (lf 10805780629) (lf 7896017206044386557996) (lf 8560262135479863541828) (lf 10805780629)) (node (lf 69823216672815) (lf 9150548933142830039098) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642341) (lf 6789041407241773760524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490127) (lf 7674566193072293806102) (lf 3490127) (lf 3490127))) (node (node (lf 6509830169) (lf 9372026947921477763116) (lf 6509830169) (lf 6509830169)) (node (lf 13758980291) (lf 136347495694414) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 7231952416195958210572) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 7010510430214329516058) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 131950455947318) (lf 114360215797796) (lf 581639)) (node (lf 8707655931444491223180) (lf 98962489393204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 124804099702798) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 7305658328797149446158) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715087) (lf 136348502524000) (lf 8191291218610912624696) (lf 10805715087)) (node (lf 31339772813353) (lf 126450682937398) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054863) (lf 1022431475763118118) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 8560027921910960783380) (lf 3195173) (lf 3195173))) (node (node (lf 6241394715) (lf 1135001672419295276) (lf 122059750096976) (lf 6241394715)) (node (lf 4765294659) (lf 9372026955618059157562) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 7674512144379207122956) (lf 893003) (lf 893003)) (node (lf 3473761) (lf 7010555464011580047382) (lf 3473761) (lf 3473761))) (node (node (lf 6641602578041397330052) (lf 5234933806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301387) (lf 1080981565830103126) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367919587536) (lf 104463000387596) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 94564442800133) (lf 7969849208440028119066) (lf 94564442800133) (lf 94564442800133)))) (node (node (node (lf 1646725) (lf 1144016568860000314) (lf 999890383050080294) (lf 1646725)) (node (lf 11215841098488869093392) (lf 8855355988668131672116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1022431474555158548) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675216444) (lf 990869989521588238) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013756563) (lf 1117019159478976517) (lf 972886377069330492) (lf 12013756563)) (node (lf 1531963) (lf 131948912345142) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 15235219512) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424565) (lf 1044916484390223892) (lf 3424565) (lf 3424565))) (node (node (lf 6241624077) (lf 9150503889449974857772) (lf 6241624077) (lf 6241624077)) (node (lf 98531217821732469624815622) (lf 9150548943038434689100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986468854513834) (lf 8191048000041778364428) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3391851) (lf 7674701301061115166742) (lf 3391851) (lf 3391851))) (node (node (lf 3825541159) (lf 1116994970222805038) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1144040757645852768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 5682263785514463297550) (lf 2023669) (lf 2023669)) (node (lf 8926117934) (lf 96767761055776) (lf 8926117934) (lf 8926117934)))) (node (node (node (lf 11476885643) (lf 1144026464464650316) (lf 7305739412282139934768) (lf 11476885643)) (node (lf 12148170915) (lf 1116991671688265780) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 1022418280818081818) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204310257855) (lf 8117504219226196017166) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 963853893275631750) (lf 810742494416715820) (lf 108864402407486) (lf 963853893275631750)) (node (lf 68723570860085) (lf 918836585276473402) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 1022435876628267088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 120956211920916) (lf 3522875) (lf 3522875))) (node (node (lf 6375563287) (lf 1035922479141093420) (lf 6375563287) (lf 6375563287)) (node (lf 7047028805) (lf 9150666036628746534988) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 747674507984289804) (lf 16980484269) (lf 16980484269)) (node (lf 3449251) (lf 120956346138646) (lf 3449251) (lf 3449251))) (node (node (lf 15637815465) (lf 136347495546926) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 1144052852273938532) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114357) (lf 7674521152677973508110) (lf 16712114357) (lf 16712114357)) (node (lf 837768495663366196) (lf 108862389141536) (lf 837768495663366196) (lf 837768495663366196)))))))
set_option maxRecDepth 524288 in
private def p33773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165c32991e1102e204c911849f0cee1e5c34b873b095229d4530819b09c20fe45345279874212a424d5223a4ea0bdc24d82832445459e334866b0bc6459a93bd1d1009949d62ae849a8ddf1ddc377527381363a323afc75f0f1a1c62938c7350de71ce4379526f8d2e1b0a936c5790b7d49ae2f382f0a4d316243385267824a0b72932c7610a91498e2ce8682a4c3153c335525f8c4a1a0a90ec283050a487424e525d8702475292dc68d0f15496634b87890cb948d691a8726a4af178c21b52558bce1a2a920c135074e12728e9d1d309564902929c6530ced4946109813505ed493e032806903454936389868d0e7a1382920d24123c24522925d243148d491e2ca8676a483474c53a84a314c20e848a751d394ea2a442529247152229d492091e123a64432924c59d0d11474e32891e1102a20441928a93148e490c80a8797065a0cac34b90a3218e1cec8e95247833629d2922c09b1cdd490e30a86748e831a4c3a05241936a0c7452351d383d2138426f80bb0702045402691d3059948fe06d8102a47b41dc1598f82a4770734523522d8ae648b43385239a3ba1b2279ac0f7063a073479a51e1a3c229bc25f8a68a3c3478454984b10c4a0c9434352378b2e194c30a831f0ce548d63bf879ca467194c32d86f72463194c308858f0ce548be27384fea45b1bdc330522b89d213b40e852298d2e1d742a452278cc648962a487890f321d72911c28524430e9c90e521f810204cc90ec3a500450e8e1d1839f0045486e28a84fca43347ec3ce521789d613b401152138afa2a449098a7e8e2b1dbc38a52158ad20fec1ce80870779484e2fa865ca42316ac907c78b0f1a1da2906d1590ecd482e2b491f70b561b243cc8766a41316048db52078ca619ca902c1b103ad480e1908a46a4030c5452346f7a3ba1e5a369c4e70a921d7c34686cb0ea21e6c12c84ff07d619e2348c4e70dee1bec34686910d961d443b0825909fe0fa42a446958d2a1b4a8f0d1e114d147fe27e91fd8d9a47ee3bf8752a3f3082412951f7840a097412951f58aae0bc28aed15d0a9147ce1ac84fea3e3185452351ef8cf2475c12951ed8ede1d828f5c27b05c547a61fe825923cf151c1f751e5841209ec17551e3823a03ea8f0c4b914e9477e54986718ca619c28eec7990f11476e329867923ae095a8ecc76f0d9d475e367876f0f3d03f605280a3002e018407e51d5859601348e9c6f123a31d9434f51cf86860da2281c0450a060742155c03303de06a40e142a18542178c15551cd808a07c40e751cb81b217aa8e4c27d05e1471e2f38464a38b114c2f551c38062048403651c18a0e0e348d651bf835207028dec047237146ee0f881ef047946e61a28366a2a345441b6838707120f5a8dbc20d0abd46b602291aca36b035c07751b3826e0bbc24a855ea363035c09080eea35f0e842af51ad83a600841b551ab88ba17aa8d4c3890835469e023838d00d9469680b85a7200d468e017919ea34313a431185eaa33f035c14d80eea33b023c04885810479023e017808e8d7f1e1c35f519b83de01140d481d2a33301140f881d48e131e14384519785d6065435cc6f70f1a1ae28cac3172327026c0c8519185b20b6c03645458ca6185419086788a7b14f433187890d2e1bd43b982e30a8a177229ec53d0a82177417187750efe1be28c7c49d231b0e941b4518b8f321bd220cc65304f6185417591790ce5104e209806508314626256917ca30f0fe41ce83bca30b157424e517f841a0bd28b9c57522e545ae27285f90ade45aa8b3c55105e1458e2bf91538c02199a600c27d0551264e16982a482c3454c6008c0522c6300c8c1849f0336454c6008c0522c6300c2fd84bd230a459c0b086668d6b456439d4161a2fe2cdc2fd86530aa215f42bf8b771326021c1838a8505a609f415282f701c604b457381610c2a1ad433a86950f4545fe2fd917ea30b066c8a98c01180a458c60185fb0cce23742be857f16ee264c7f780871b6a031404a51838bf619a28c0c0f7031d45fe180899322e315fc3335163897a194c8b391630f121a5c3cb9170a2c7458c2fa8beca2c7194c2529162a2fb0e8424d51758bee15cc184865ca2d3194c8ba86970f1245a437b868d0f3619d433b85cb0a7619728b4c2e50ba245a28bdc4bd0ca604bc25291750d2e1e2432f85cb0ba219d417291798f3645de3c686f6a2eb194c37a879705ca175433a5173810e08a28b8c67722db16545d2516584f20b8a8a9d1530be22fb28a9cc0522ce454c59b9165180623748b68a8504fa180c8b885510afa15fc17b8b77132604d404984a3010e12ac6eb5171a2ca300c8b7c4ab0cd945b660284bd0c12194c33a87970d2e1de48b28c0322da18cc1608ae6a2db1e5c34b874508de1804255866d086615842bf834917da264c272916b836e13d28a9d16b180a12f43048653063619d43cd868d0dee04bc8a982e4a2d7459460184ab22d60bf4542516b8c0619b42bf8301132545962529164a2d30b9c2a0865ca2cb301430484bd0ca645943c486970f2e19d48b3c32115cd45962f78c050ca6458e32d856b17d945860cd84dea2bf194c2cb82050ce615243cd915d8f1a1d7a8adc5ef0ae219728acc7990f2d455e300866ca2ab1a4c3d0515384f62b9a8a8c34506dd453e25584968a6312cc1ce835907d914be297806b0a61) (ReplayFast.packedGroup 6 0x3dc79652f18bea15ac32885fd0dba1e643cb92f10cf11b7627287450dba13cc1498513057a191a978c4bd0fc54bbe2fa856b0c2a0c3c967865100661ecc3da87c50b2e073480c865d1d8f09dc27287910f1e1dbc3bf87550dce13fc27e82b706ae144c277828f1d8d4bb62fa856b25d7194432e4825806600bc970804f000e016404e88310ffa1f543db8309036e209404d8e30a5d3062433c52e7809e017400581cf00661fe440d88d910921f3447492e586124b8e0db81cd20314b3e27492cea5c309ac106823ea5bf187477652dda58e3a8296dc4e50e8a1b0c27982230a26096c2e052d9a0563cb415990188dc31b84362c76f0d894b5e81a8ee1051e42ba96ac14118f54b4e01880330bfe3002968c4a51059197e328865ea2cb08248b252cf8a4a187c80e52cd87be1f72965c25b04a54b2675e8d7102823e528eec5250b361702339c65d23ba19ca865d0cb21a51c763b7871ca19713bc86552c7a58a35940a08f88a58b04e40a68d58a3d715ac27285f70ca200bc01a885f23d61fe4104827905c60e6c37a87990e8a1e242788663093e0eb41ef887ea4b3496437a51eb90be1fe4104827905c6164c8f552c3850e17aa95dc65504120c44171474b806200cc95e46d385261d2c3b786e083a34aec02e804f0da6149400581d10fea239401988452583073481152bb806200cc95d92bf90324af616982a0a577235c0178033036e1f2c95cc26b04894ade27e929d05c54ad62ab85c4a3ff476437d42578b2618640e691ff04ad1b263cc86c8a56706dc65446d38da600cc65986d3006a235c67884ef1a293bc60ed8cc49ddb16743424ec7806200d47638eed09f23bc2958c02f006617042ab823e87d308142b781b707d11b4e2fe86d2a03b166c28646d38da623ec30e859d0c8e170419486848da71b4c44a48c3806200d421c843b08de127c26e46d38da612e446146d38da609ac95846d391ae013c005805d0f961b4c472861f0b36073c28646d38ade001c027805901421fd4005805d09ee0744422805f001a013c27b83690c2208142ca8653005e00cc18f81cd07d247bc10c821b1afd0fa630885950ca60c7c0e68e2f203a0fa436952b1805e00cc12247538ea61dfc38d52af89061192956c76f0e954aae2c784faa4d71ddc34e804c8817102c935804c8d37013434d81b8a5531d243bf878ea54f046c0365297a5324a5c32446b18f0a1ac294bc125252d1aa63c386a8a54b0bfc4a452a392560bfc4a952a18dde1b5a94fc77f0dcd1dd63bf87750bb91cc63bb8730a53b480437d46a58f0e1a9294dc2b323a94a660939297819601b294ac31506322732949c30305fe1ed2948c0cd00d91afe45588ad00d91a6e35f869aa51f45dc372528d88fe474602691d10e6549ae935869ca5170e0408984db08fe1034940c73124d71ddc39048db91b2236c036524d818601b290ac12900d9484e138826f00d947c6252928ea3db0d0c21951df850a0a0c1d14a618c46167c34249278c364a023aed26b0d091a3e3bf87268cef1a3c52985510ced1a3e3478a910afa29843ae839d14d11d763478a910a9e1d74258914e8ebb1a3c5488577151629fc2be8a6114d20fec2c5856109ca15fc49382070caa15243ae87990ece16a428a8a870a261d843b7879f0a9a152c8f683570a16181c31191dea3db162c1fd85490ebe0fb28e9c7430e3d1c5e067806c8dff1c0c37f468f8e2e474c493858114c215ec253868f0f221e2c3b7878d0e3a1cf42588a61151629d42098a6907f213841ce858b22760fbc24881691f911c5e8e9892724262a4c8f6868f0f121e643cb91f10af62a2c2c48716a427474c4938a7f09ca15ec545854b0d121a0c92f830f0c0e188c5378a87148e161c13d89b501ee073415d921b0dd248063b78754a3db153c24f8496a3a719542b0830323a61e643c4868f2426129c53051eb8a9247b437d51d386061bd48e951e18caa0c548f551d3840e291c40bc65504f60c4c17146738f2e1bd432986730baa0b8a38bc653240219ca389d18b0f111a3e32a85610cb617d453f46778d1e2a449268677093e455a346d2170abd19de8e9881710264a34926868f152219dc5498a6914ea1c4c54583fd0d191c4e2ce855f0d2f1784333468d8cee2a4c8e98a750d1e2a440cd91e109c21cf434687130e761a5c38b924d098a29bc534921514c212b41929166a42b162c33b8a930a624854543892709d2167c8db524d8d1e2a445348a7523c215f42bb857f2516298454589270336128c9269214a4771e3439e468f94ea48ec34784a514ea29a494585610ca2478453f85f50cb61e2c346873d251f066c270528b87fa0fe4545857914c148ee33b8a9323a613145378a69102e13a42758a8706de0d6467e468fa51619dc54991d3098a29bc5348a7523c226d404d928f0abe16742cf8a8b150e0ff427383590c2e0fc438d868f0ea648ec27f528fa3a6205c409928d891e1254911528b94d216644da52898f12492e3cc8716a3e7139c8f952038d2e1e5c901924aa50f18442c78670a497194c92552858182027a941c55909354a0607b82baa4ff0d6427d51938bc60a0c2198351004519de33b89b48d2715dc33346778646165c32991e123261aec34987a10ced49ee773814f1fe9464e93d8323025a464a93ec6010cd1464e8f08a7514d2066c8c9527b8646)) (q (ReplayFast.packedGroup 6 0x1ddc3b286d70de21bd2958c0bf06da39f237ac65104c60b1c19c917506121e243cc86f50f2e45949188aa3064a2bc2937c36d217547ae0ea853723d6272483c824d1d1e02fc19d525986ea102a8f5c1d50a6e47aa03ec09d00f601f42af51eba0f243241598f85247e040408c810300c247ac80b523b9f463f6c0b48e42a3fb41e42d39070a3d7005c04e91559d1e05a47e9510588e63dea87ec55b0bd541967f790eb09b643b2811c58f09f91c7e329859507de19e48aa871ea03717842f286449e57165c261809b0a8a3b1e8eb8258844715bc0db82229d87164c30886789d5713b42ad81c3047d3a4e1ce83f907dd38be2fe848b0c91360e738824d20d535ce31085fd11b3120c324464f8c4211a2326c64d0bbe193a457c38b07220d1a445c11d02361922428c5fd0bd52036737910507ca43f23c5c5fd09121912373c65124b11b763c487990dea205a027c03100664af4027465d8f6e1ecc18887b883a3139c2c986191d2502863e287b70f661ee427385930c32073410492b6809f074432e8d8301424b7c02787d110121ffc40d856b07d317d410486ce809f028496f81d10cba360c2fb804f0ae60fa43f3885311b20814367c3191ae50fa60e8865d1b06028402792df036e1b741f487d90ff20c5436743e98f160fa236ec1d10cba360c050804f0faa4b7c36e83e9806606dc81b404fa5be1974328804f0fce214c3e088d904d64ac418c859723ba144c8b288c90df6139c308876f0eaa13f40e68830809f17dc96f865d005e013c005803300ba15ac1f481cf259e1b9c3d987d90ff21fac135823f062a163c10186728dcf1974373878b86220c7c42f46e7809e017400581cf259e1974017803310a10fa61f487d48dc748ec3c543e9a5be19741f486dd903e0c6442443e98ad617dc96f865d005e00cc36e86e70b2e09ac11f82030ce6197440f40a183a219746c18651009e002c02e830f0dc6073c96780a10fa220243ff880d0ad6082413d82e3039a18642c9869110050286027805d0016074432e8d830dc6073c967830f0ca238bc2b980a10fce214c464820522ca073430c85930d22222a050c1d10cba360c3718e2f0ae609dc2fb830f0ca200c401a80a10fb2081c17186f50f321e2445740a183a219746c186e31c5e06dc272800b000e15cc2fb804f00ba073c967830f0ca20164017800d006600d402f82051d56459437a87990e8a1b0c3c492db09ea08a433185550b3a127c1dc80a106d20f7c437886307d221fa755c1b7259e00cc96088549c5f013c02e800b039e4b3c187865d0ca238bc3f388530f8223248b2826b09ce073430c85930df64ac43b785130eaa13f2717c2770bee0c3c32e8651005e00cc01a856b1c5e1ecc3ec826b047e080c2ae82e30dea1e643c48663093e129c9664e2f809e017400581cf259e0c3c32e802f006638bc428c6dd0dce09ac11f82030b2e15ac2fb867310a13a4e0e684fc90a3215442884a5246538be027805d0016073c967865d0ad617dc18786511c5e08248b286f50f321e243318e930f8a073430c85930d221ef2749c49f0b3a01640178033006a017c135823f0b8a15741ef84149c5f15ac2fb830f0ca200cc42a8851039a18642c990191d8e12943314d83805e00cc95c92930ffe0c243dc4d738b2e19ce328867291d304348ea4825a4de1bd2371c65d0dc51b9e2fb86510f661ee43e091650ad64962371c7fd061e19442fb881f10621f548b2856b0dea1e643c492d10cc51b7646c87cd04d64ac48ee851323d623a232ed2d3009e017400581cf259e00cc01792e10cba4b7c36e86e30dce0c243e8881b101a0c7c0e6901b043e3602373c03100661ecc3e687b50f8a0c7c0e6901b05223b12371c04f00ba002c0e7802f006600d437388250c2a1b8c3e88809101a165c102831f09ca0734832901b1b0213bc10d84fd1a9347f412946e3809e017400581cf0dc61f9c464831f039a4152371c573036e09dc2fb804f00ba002c0e780330d9e1b8c14982af20451b8e3288031006a1b8c3818795115f198c24f88a38bfa10ea412c0330ff2206c46c88e9036e073418e901a8dcf1944018802f00661ecc3e687b50f821f142cb831f0c2a17dc2b581cd203636047628ec702b6198a36ec033005e4b8441887fd0faa1edc2b581b7040a0c2436e82230faa013c02e800b039e00cc367824b20451b7632886c70e061e548ba46cf806640da32ec04f00ba002c02d81cf259e00cc01792e10ca201640048007061e0c9404e80fb25ce209430a865d0d9e0c243e8880d0b2e08140e686dd1e5638bc6b98189043a47ba36ec2050b2e086410f91ef1a92062468d46cf800e0164027809d006200cc3d987b50f8a0734811828b05223b0c6f18e93065605bc755465d80ba002c0278033005e4b840e792cf064a4b9c18786510cba1f9c40487c11192081413b81cd22ea165c30a87910f1e1e243b7877f0f321b3c373879704b24ba415d465d80ba002c027805b006600bc97081cf259e0c949738615001203ec18786510ad617d497786dd0fa220342cb81cd2032228c3b787910cb9228e10284e5005e00d4367875504a613f410d84ef1b051b7630a830f006609dc0db901925e21fac2cb86dd0c424bcc45146dd8bea15ac32885fd0dba1e643cb8679097a22ba978c2770c2a0c3c019858f039a4bc431087e125e7) (ReplayFast.packedGroup 6 0x12be2be84af0cc9027606681a2812f027404b515d8e82137289cc74123e1027656a89c908362b0406680c30136066c7164097812e2b0425d8ad4812f027404b84c521932724560809b1d1a028c05280bf002e01e480a80fb1fa2059c7c150a59c5a05c4704483983d247523bfc1ff0a650996134826500d90eae06e80fa848f007c07d409795e2025c2618ac0843311a40e5c0db01f5025e4e48af10646194c573877f0f3e457410c8c41012e44e4577409795da272457883230efe1e7439b879f240247642f7875515e218444e483230b2620e4864914109fa13ec887862f03960cb408a8097202e3a3c05c84db0136467a10cd15d15da2724578832315ce1dfc3cd925b0f3e4ab432982470a9615342a7856107562bbc2f792eb24662bb44e48af106462b9c2978adf0a2e13c42799141221e42941d98219064e2acc904893a848f091c8a98aee848f457457689c915e20c8c573877f0f3e4804297824715bd1bd635086db04c5091e30885930a2e1bd427e82472149457e2b884a1246545766b9809c8f2f15ac331409d813a2b9c4e4883f0f2e0db456080f50136030473e47978f2e2b3267dc20905d531060ff85368cbb0304051409784b620fc41d809701820954036820504ca24ea04ec83f013a19746208aed15ce27242c9915f0ac215f42bf852f15be2acc49d8517040a2b3457384e706da2b041ac8ec3073a33ec8ae5129a0e613e489451dba18e18b48a2516f86860daa8afc83f22a60272620c5fb0c3a191c2898acd15ce27242c984e722de15842be857f0a662acc49d8063040a0db456080a306b2026c761839d188245768ae87508cbb20fc04e8ae7159a2724578865309820c8c3bf879f0cba44e68a983ab95da4ab4573859309ce15842be857f0a5e2b7c559893b0be2145c10284f10e920eb41d584ab227119764e48af106462b34573883f013a185c27385fb22de15842be857f156624ec8af839d1581028632e80a0a3270a148c946918b321a428cfc03f24b1467632991eea32f1944916518f8caa465a29ec6510a7901f6020807ca2f7097490551658b2e476a8a8c02f23393cae18e8f2a84af139c12b502381724a2a761c61724fd1e6602391508f1b011c8c74787860a45ea20cc315083114c62c885308f0b139c811477f8ca63b0a3bec14f25891dde32a91648ee7139c955476f8af64ae23b6c57b25c11d962c691f681fb010c07e4763862247923adc65324851d3e1ca84148e8f04848cf42e78caa0b9a278c4e509e113ee27384fa837300ac0dc434f805a0d3a044c027011103e601d80f881cf00a4073435d807e0d721afc03f06bd0d6e01f835a86c300fc1b046758ca619d227ec4e709f91d0e3c687468bbb1e642ee470f8f321d3a35bc7990d6d1b663b286d88e1b1d9438747038eee1c32375c7030dd51b1e38186c68d7b1c0c35e472b8e861caa35dc7430d751ace3a186b28e931dbc93247398ede1db239bc77f0ef91b7e3bf86de8e0f1dfc3a447018e021c1a392c7010e6d1c8e38087228e231c0438847058e721d6a36dc7390db51b0639c86c08d471e1c382441f8f0a107a2eec7730bb915263b18548883f1c9420f404d8d460132350c6a100991a6634c804ca3c7161c273921aa39f194c92342e38caa0b8a175c65505d50b9632a82e485d31954174465b8ca2196a331c6510cc519863288660a2b719448ad46798ca619e2279c4e509e513d627284f4a31b011c8c648af89d622ba8e0c04323c546fe0209284a03b13a480e51b9808a4812281c1f10a0546d602391cea363010c91f51a383de46fa8bac0312361426e0fa91c0907b00c48da475f8242468a0e7c045039d074e02281d283af01140eb436b808e0daa1b7c04706dd0da6023836886cf011c1b3436d808e0db20eac04503a9070601981c0812700bc0494091805e02420d9c4ed03650d1e275834681df00c407740a580820292288c4e90a2103fe02180fe8207010c081410180860402051c0410145027e020809e812b00bc04a40fb808603ea287c4e90a1d1436274850c8a1713a428541bf806606fa0e3c033038d070e01981c2838b00cc0e24355806a0d5228dc65122e9138e022922a813b04045778ae7159a272404e84e30a261a7c576836d158203d41ac80632136075428d906c89c702743af80f500c6138c29b90a48ebf1a7c07a872780c614ca27fc75f0a91138e03191ea813b2b9c566865113922bc4271872709fe027457687558a2e2b7a04ecae709f2027227fc79f0ede1d5430b859309ce13fc3cbc35915811c9e3288ae709ce272457886170b26138c3cf876f0eaa1c9a3b0c21d043235f2393d27f15811bd6918879f0ede1d843cb87990e8a139c328856b0bea13c491985490692127c1d6839b07ae2aca271c32309823b0a226c4731d0903d64e48acd15ce0db456080a301360d6473e409d813a0db484d409d8a261934237862b15ce13e40f08acd0c2e2724328824d04961a7c57884c11d861e5c3ce87a10f321dfc3a1873b0e4e1aec2268ad5013a1bd40cb80bf0322137c73e812d093e46e424d409d95aa2b3407a883d1072027427186f583360db47ff44e3832e138c1c180bb23a91a7e30e869d8bfa191a04ece592176027400d836a8a372b9c28d8acd03d6029c27c824d049649bc958869d022203d4794469d907a20e4026869d0d3e))) (q (q (ReplayFast.packedGroup 6 0x1bbc166536d8cb61bdc33a43ab890617f43108d7308d217ac16d83aaa6d743f417b51f58d0e1a242f391f4a6d3189c2f553438bee15cc9a153678ae22da29b2c61d0d0d4d8e192934f0d11095e04d8256a6c3187c288535f8c3e4d429aec62126a112062fb8480a6b718543078c0ea6b315149ab859713f94d5e2ca8544a6ab18749a85353863a4cd29a8c5ff05a619229a7c55723914d3608b80faa69709f417b53498ae625729a3d21903a14d16313850ca6870c24331534184fa0bca99fc30b151d4cf61898b3ea677084c17a53398a26143220fc41f0d314cde18585f70cbd205e1038303102d4cd604d859904a94cce0b3816b1ec14cc608191b101ba0bca2eec5dd0f114cbe1a18438a65b07348354e9381361664749532b8bde4812994c5ff13254c9e2ae8240a64b09ec1725323823a0402990c31d0626277298fd31f151a0bf459e531f86160c14528531d83e6075298dc06300ce068a98cc54b0aa21d7298bc5df0bc647d43425315a62a0c2c183899ca62b2a341868924a6270494988c1a300c60b72346c13502660bbc346530f80ca0d52986c35508694c2e1a88432a5434a84131530980c21072983c12f05c94c1613e82a4a607046407d52f9897a16548e783f925f23a4a980c32525154bfe10382e6a5fb10ec093839109191e1e18d8786a32749e4254813523254bee10682f0a5f305d427052f784fa17aa97ac79b24b6196a95cc56b0bea196a945c20d239147ae03a808ea19306ec11e41658d66059204bcad523d6025c8645235a29e153c8a9520b8c46167c3414fc785a6191a559c47309bd291691a844a93931cf439d925b22b2196c29d8670907f144c32246338a260d5c2854097958218cc5788097148a12c456a85ed0b2a17f45768adf0c1215ac338879b24b6482a04bcac10c662bc42ca84b1012e2bb430486710f3e1c7456a883f15de12bc5598e930136272241fc5950c1219c43cd925b0bde2b7c2b5920a812f025c30f863309d22b5426385eb1f8e2bbc95c8483107d3f1e56f80970c3e13a42f5883b090612146b986450a263f1a8f7c6f725d53f1e2fa856b1f8e0b4c16d8791255a13c41a4843901b203ba41fd1ef1ae518ce41f8633148b18045774633898a2b3456a84b1012e20fc2fe8aed08e618342f68ac122ba2acc30284a915be2914252856b0c0a17b48a1865b084e4bbc215878f224212349748eff0e6e019c1b3862f0c660084277828d038640d241fcad5098a2b3404b8ac125162bb4239883f15de12bc559841307f244d497784ab091a048c974843b25e70d0c1b3483f898a2b3456a8aed08e6298425885ef23424574559883f25e54576250920507f245743c9528b95aa025c5308623158212c42748adf25162bbc2b585f510a24bcc559920507f244e43c952f384ea0c3c93c812d05da2a8c18292f1a5d61c4c17252ef8b3e188c1c583990a154ba62cf86230a22142c0fa8538a5cf059c7b352e186aa10ca966c1f5039d47be8f7836525994b6e0d881cea59b12bc1aa84390242486e8e5829701dd47be2f5846b01ba4a12240c30b0cc5025e56a91eb0902025c0348065034640160cd90148eab0d3c380804c89032b543aa8acd09022bbc04b8ae71582131c1ac900515da11cc90d838b072a449c30084af07f22aca802cac115aa17ec30e84af1566104c1fc912707160e34322475589022bbc04b92b9200912069668aed15aa120456684730bde2b9c30584e7158216443aa8ec30c5e1de638787788903025c24092cd15da17bc573860b15aa12c40348ac10b22131457892870f3e1e743cd92010e6e496c9028ab323de177c968c353095210ca966cae715aa4b34566809700d601a4032883b1582131c1ac861d0bfa12243c58397234e0e4c893843307f212a455952cd812e4ae641d84858c421214035806900ca17f43c591a707264ae2962c2bd054540165608aed15aa025c034806515ce18042578ab308262b7c29783f90a2e068c0cd9004a58317f42448648a57310e423580d501f54ade92d877aa563036c942c11b01f5025e56a91eb012e432656089c92192026c03080a31d1903d61008532812f12c404b8ae715aa03d457892870f36496c9428fc715de4aae2fd928b895619a2942cae7250e1e7439b8611057a2bb456f85f10a2e18c27e3c2d3148a146c2fb893b240a2acc2c0928525d620fe2b58ade81eb025c262883f01ea080429b483f898a2b3404b8ae715820db41ac8ac1107e20ec16d91911392040404d8f711cfa02fc9378fff02ce3f1a942c83f10760b4c16d9191148a099404682ff0482083455146db8db61a8293fc12101dd49ce1438019026d49be03c80a4a4cb472c0775259a02e402c3168fe2a48f1a8436d8260a3b7476c8a647859ece110c884448783da077c3c240f5959a2bb45738ac106da0d643aa9130812f121c04b8061107e03d2243cad5012e019c030848715da14dc8f592471392028c9398ac0a48f2b0457389c903aa028c04d8e431cb23a3c27c862d1cfa1144742448780ce121c299864ca48701e48df523f80f2027a918c0db026d48b630e8682a4570e842548496a4372bb45738adf0a5e145c8a3520b894a196a902c4a123ef15c432d51efa4f21d5427d862f06ae11bc0e5846a8a630fe429851e5841247928f5c4bb1581479618286630e260b9a8cfc0c30145) (ReplayFast.packedGroup 6 0x86c84554818af21044a3fc0c507b951f605f923ea8f716ec2da855ea8f3130c25e89f6a8ef0c949245475a32201b4296864ca8e7185490353738c4e4dca97bc60525ed51c600e81c2a8df17ec8b8546d8b3614942df546b8ad6145c962546989d2189c9c6546788720f4421b54658b3a512aa31c57726f517268f786708b8f17242a585c69d87139c76154618bf61a4aa2fc57722a5517632d92b70c5d516e00e81cea8b3046c08054578e1e1e22a2ac32523e9514e3c887390b5151461929364a43b12741d3921ca89f147c317544d80e60bd2a25c3250d094a26944865aa8930d647b854478f3a1cdc31754458dfe1e8c903477b8ef613caa21c0f71ea15106317877909f550fe903854305c550f6318943b8e6e1daaa1cc59d24bd50de0fd81c68d1f0e4c1aa444b8ba2172c2e785ed253e1a3c15c844b057a11bc3245435840e0b8aa18c57d26f550ae2c486090a3e4834903541d847a090c1348090935b0e843f4c3a506a91e663f4856528564bb42fa830d06160c1432d849f094e275ca1889ad04fa5074302827d24a204cc3f187e51216284c4f482d3242e0e842c082a310a206ec30f862100461e641a88346a86707ec29954318bea15942c4851f286226b28c0c321230150c6304827d0c0a4b149038671061e12c48e4855d092d4b163cf879d255a1cdc2798631036a4b12a17c5e705454b46968879ea85b1aec0c7542b941a1fa62b287e9094a196c2f794298bea2872a13c7430ed14ef69de879ca717147c278477b8e861dea89cd2ad27151fa63f492050b96159425086610bee17d42018589135e2764a1389a7097a44e49c35427861a09f448692fb061e481c25e9139a2721e823f4c7e90aca12944d7865b0bea2762a12c245048206ec1078022935f129418286608fd315943f484a50cb617d42fb89aea847145427852d18e7216aa3f4c5650fd227d625286608fd327d42b284a5061a196c2fa92d304fa17f416982a5054603b4a1189eb04fa5074177890d0b0206f43f492d100da09940468240a83b0bdc106941ca8474bec48654218bee0bfc97549f5890611bc2b28589094a196c2e589f50ce21e843a09160a83f13e48a549938bfa09f44c949f5896a12e44fa541da4f22412906d20d0b5105860b08bd8a5b707440e687590dd60aea294c52925b61442a0cd4192381506e296804f00d9506606e86378c7a18dc2f541b9851e06e2a0bc11b0c8218eca0ac0ff282703742f553cf823a4f3aa08c0d301cd4d862a5855507b50f8629993610a710f661f0854f07b1503e1ea83c50abd5036141821105ed502e08d81f305b916c62db85b10abd502619f834e8d17167c345540789b64512a02c5372807019c24653f989764fe2a00c0cf08394ffe030848ca25344a48a353fd879a10729fdc0c908354fe625b89f4a7ef0e341b653f58bbe10da9f9c54b0aaa0f729f8c7010d5d4fbe093848ca7db169c8a653eb80d6018c20d53e98c8614da9f3c0db23814f9606e82f6a423159490853e386f249aa9f0c0f711e63dea9efc54f0aba08f21e0c3c1079e157a9eec1e5005600ec0849276a7b712342fe861f0bd54f6621385eaa7af037c2f553d5835a070a9e9c29901dd0a7e0fd801d23960a7c0e153d183de073a9e7c45901fd4f3632182dca797117c1b346c180e60242356c6c10d594f263128684a78f01c405e809ea78b481c9e1d17905c54f0603a80c901214efe0fb81c2a423484432d53bd8e6e18c29ddc60508714ee695484f0a76f0e0468153b5841209528b7c38722dd4ece39b879ca76308cc0e052338bea48ca9d5c3170412465435c82e6a74f494c35ac6b509c13cae0e68f2aa6ef0c349acc5730cc1121625584848ee70a1417b4485a74e131c2428491012e4d643cd925b093e1dcc5f18b9d142212a45b48571090229cc13e860505ee4dac10186271e5607345ec4773890a124404b93590f36496c3cf871d0ee612a49bb93ab175d4dde24f933726ee09f45b982f70cb6198410685ef061a266a3b9c485012e4d643ce929f0f3e480438e861506424e9c31084a91ae6120c2fe82bd05a60b6c322851326ee09dc15c80f108d60d5c1c6877302c213a41b291ab06aa0a140778438a6ef4ddc4d94485a74e12142634e31818a0252479c119020112169d3849117622f940cd8c11012e28bc18e809b090a303c4798a8f04fa0bdc928820d014a267c1868e6491e70c2c1608fef0bff435419590ae890b3044310848526d60bdc92885ff041a08440528a8f17f207144cf9315036e38c2242cbb117ca23cc478827d151e0c2c2548d73090a120c5c1841323220fe483280bf1cb94ebe05f80a2a75b05ec71153ab97023a4c51653a987f22d729d3c491274b0c949cf53a383ce49da9d0c5ef0cbd4e7e17982f50bce155c342539ba4ee4e6a9cec6090ce94e6e399847aa73315c4330539781b603fa9cac27705714e4e1029334a7232c4c1fc8b02a71f18249b6538d8c0a17aa8cec59723394e2e0da84f2a71306dc2fc84f2a70f0c843ad5385864619d29c0c32327014e0e17f8776a703165c9295319864a4c5c98c8666a6ff182c3ba537d8196068a9bdc6030ccd4de62a08662a69315c49a4537794be3a4c5334b738ae215ac5b9537594be0fe4533537384fa43f48e45245a4de49129b8c1cd124d4dbe04d839d04b21a542a446ef8dae)) (q (ReplayFast.packedGroup 6 0x550635d87a0aa7f006c00f8137093554f61fe9536aa770314a9cc073011d54de04d8e80aa6b1594a1045c98bde1722041c20f010554ce1048418aa63160404783d8aa5f51a4077447da4ee1ccc23e552d8462157aa95c3c1012154a61c5806caa4f0f2c04855258b46104aa66c0c92999548e061809e8b6f0e5c2db8538aa430a3c16642458de60b3211dc23b0aa20912a8fc28901cd547609394eea79b04a49e645078a0e074a1b5c38d06d5546e062951987a20242a8bc0c501215456062808eaa270f2c20a5511840201b2a87c38b06cd543603880bd0121542e0fd91a6aa130e5424653e3807e4f8aa83c009002201b214ec007001e01b214ac29d052a17aaa82c39508a20d9aa81c0ef0bfa472aa80c6210c3e0daaa7fc03f067e1d52a7ec295038553ee1008534a9f301d403b855ea9ef1154a79527188fe49c416654f580de0ed4044426d8af609b2a79c11d272d53c605e808ea9df00bc062806c8e170dcc19f835b069e1a8c38554ed8bde4baa115c06100d2106c2bc8414844308842a0822aa9d70e4c29c54e9823a115407f42c78d421bcc16353a38056042c01d83852745539e1b6836f00ca006c04f54e58906538e2fe84388e1b1c3493b800106b5538620d84150af20f7a979c38725e534be0e98019013d1df63be8d2f027a34e2a6fc57f0d2d5366a6c8153027a306aa6ec44318f1536e64384db19091ec6a6387b09de3533c6538cd505223162621c0ab188532762d38c9c996313a453fca7b14fe146453e4cad995a3bc465854d9990204ec61254d799aa054c61154d5806600bc12154bf8ab617a427685e1048208f440594bea9a7338c09e8c82a9a313b49df54bf854a070a543d4bf150d533ea678c5b0516314aa67c28d051e32a2a66c3cd012132b60f381e119491a6e016802b1959069e0d3869aa997532c0a7813d189d532e62d81391901532605880b9185133466688c25029a316a668c14f19a1531e00780510121531614d94b6a987340c26d8d0aa37746ec0e94cd182a6305a65accb519a207746624cb583d6078465a54c198c2136c62f542b993a04e46424c4d98ba110c62646b38ac650aa0b1c2e502c61acc37e54bf8a2a2a2aa5eca7d0a2e2a12a5dc73308fd52e641e80531015012608b8048a96f13b444954b5a96a2f3c28f8bd8a96b145c28c8bd0993313bc64c54b3816e1bd2a58c5e509d213ac1b4846aa95f3454686862d19bd52b61cc85349a03340426d84d91a11340668084d719fd52ae27694a983f6070aa53c1fb047d09b613685c4a94b016403180c9019e3aaa382c7050d41528e6868d0709b6328aa4ec3c729370e3c1aa541784ce08042e0480b8062202aa05c38f01920f2c20e53fd879610ca9e7c79b22ee0b92616d3cf185a053463153cf82a2055460b53cba796327c616814d0276318ca428c88a7974f2c60e813f02a2306ca428c16a79705540a4815b18f6521462851d181924ff28d6c0c90829466e29585be91ef130c5c5489383f2070a405c0d70f6301cc90b4509872e16f4218c0cf08350d8e2c48609240d000e01d80031c110b2e8e8847880970b2c938847a8007312c01f803d1cfa390c02585070a120d8c00186450c8e1164a0b4003800600f4721940b1cb2312c01f8e7d009614241b194130a0e3a3c1558e3708623a14316881529360a3c0778dec886300f47218c4b007e39f4025850906c6504c9e74363807e39f401e8e430096141c74785090006312c2f185fd28160aac72c8e3706c63a149ec842b1cf2202c6f6404b807a390c01f8e7d1896012c0e9801d036210c447b91ad01fd10c601f8e7d007a390c02581d3003a4f3c742919b1c6e000c2fe940b1cb20d8c747838d0a690d8e2fe94a30c5a39e440a8431051e37b2025c03d1c86466c71b803f1cfa01ac033804b1d0a11641b5801f01fd012e01e8e4303e639640fa8e8f00ce000c237862d0c9a20541478ded009303540774003807e39f462580030c0a118ca0980fb007a390c625803f1cfa181400188f703621164033889303a5000e01e8e43007e39f40018363023604748d68e591d0a141c3168e8e80070a24001804906c603b40258ded0e5e1aa4073436386c6181401e8e43007e39f4625949c809701240258119023a38b474293cb08fd0d8e1b1803f1cfa0e2c1c393ba86c701a4302803f1cfa312c06a83631cb20a5c3d84363807e39f41c5806b00d201943028362a94718b427788d490170a3c277880aa93b03fc00f94130a120daa1b1c03d1c8600fc73e8c4b06c6074c00e81b10f6323dc07f43639d0a00f4721803f1cfa010c62585070a12527474794130c5a03fc3d8836300d923de23185ea912700fc73e845f1d1a312c23194131d0a00f47218507293a482c74788930c5a4a1472c489391ee130c44951ad80d2019c8d654a183e6074aa4fc0d5022e03faa4ec5070a1219129e5c03d1c8600fc73e84db09a23a0474683892796117c00f802101fe019c0e7549b822e046c6f6828f1cb1526630084aea92f031c04754959afe0ad46a5549383860aac0fd850ca9230a0c10882f0a91f047c077548d8a224b34285548b88060ff44f25193a4f212a48c954898b02090a796d03120320ad47965487826a4cea8c9c00d04fa178c8c9835108765216091883ca71717c49c5544b8c3a512aa41c0cd019e0cda819cdb12066) (q (ReplayFast.packedGroup 6 0x13a42978d14acc701cca8b56618646481a9e7c595025e0c6c26193cf0cf14f1618c859704124f12b2fd563026d5976097831b279e481ab2dc25d25a155169e485552a8959660bb8e5aacaf09ac19b56558aae0902b29c5950ae61722addd5b92b76125ab28d159231650fab27c595098619c2b26c57b0481592e2c7922e8d9f0c0c10385730d9d3b1e7639206ac93147c5e7564787425512b22c1c30475590e18b809b1cd5177613c85dd284159062b9959e9a5f07c4697563f862e567a5b6c0bf013d29965b68ba107f62f8a52eca6514b958f6aa285552c4958ee87690f70c5a42bab1cc5552c65299653983fb14c958de2629262ac6b55ec7ee85c4ac67131424e5631806600c4154562f8b2e56829b5c62726d558b60e6922eac57165c90348f7898223dab14ce6502ee3fbab00d5632c01589e31284c50d0d4eae09793aaac4b131492f5623a1ea3994b10c1891eb9587e04d8e649feb39b47b1816f1fe958761b2948c8a17167c285561b89621a2ab0cc0bf00f9585e1d38092ac2b0e841ee537f89ce4dfa5bec51716f9584e91085590bd5488613f9220ac23556c2f5560f932214544cc560d8c3e142ab05c045008e1442b04c55d047d57a62c395e8ac0f07343b244fd8b0e146430584fcac0b189423256038a32182c31852c3803e00849615601a7ae04daaffc13b0ef957f603480670a7157ee2b1851f0b51573628695cd0a2157e68ec873904a616ac99cc1c9267157de2cf86230a1957d68ff9334a76b1d9c36493b49c57404c71581891e4d57ce019802f047546be00d801f026d3fa62bc91ae9d93189c80e4227810e15d41134d8f9d923e940a08d8e9db73b6c6d7814d1fd157c67108f1703123faaaf7c15902b63fa2806ce271e46062480655edabda3d640bb8df8abdb05cc0b78e609d233a4475c81891bc135b66b68d190312351aaf5c20d26951de60e68778abd314642d55185a30a487417b55e7981a2fde5fb85171805579628f8c0687870f0c1e9855eabc753e4048541da83a01cc1215427a84e16aa7eec0c701293e1e2a5855507ad3b2e1a483d69d3f3b2c74f81511f0d3e9e2c685aa9eaf397c7f4816f1ead3e1e74f81451f0d3a7e74f813f1d593b2e7ee8ecb02723e9a1b2c04706ca008aaf0c5550939577e0649538abbb1454605470f8e1e1d9aaedc11d01fd576628c8bf2abaf471c8e0846c8ef3182c2c3851909fa1de431855d58ad2089aae9d185243a0be2ae8d201245d573e0398092a273147c2f8856325a20d8c12d879f227208f2ae6c38d0a71572e13595c98af61712ae3c20904f6073415b82532b8b4764374542f8bbe50ba864c20b219101ee93780a500f60bdaae1c1691cc95706a2c8101022e0a92adfc3a10af21a32adec56b0bea13ca910c28124421272addc3a7004556e61d28496ab6f0e8490446dd8dba4baaadac57b2b67083411e55b18a3e4ef69de83629a9307346a4959cab5f15dc77685df0ccd56b61008538a5a316242b183630a3e4b42ad5c61d0d0956a628b81d0ab4f0e341b355418b2e130c04d95410cf14efe2c09489277e0902a1ed43d0b55513604980752899569628f831f2b324ecc1b155a384461b1c3ca55a1a3de481aacfd4210e264e0aacec51503a1566e13c82fd260d50d613c82fb28695666160860f0c614dbe2cc936eab2f08040e15271822a49c2025c1150095506e295941aa7b713a49ed52f58aca4bd2ac4c5652b1154060329500a9ff0dcca7f54bf8a9a52fa386c03f0e1914a62f38528a88b1854a2245c98c12172235ec4c10d79565606a934ca80b0e64a0252db8c324b6a755c54d1d5545ee2c6917aab17167cac554738b1251caab6c3852ad94a460219290a9eb02bca7a553f874a54fa3d8c02f0f6134be0608d2ea82f15eca0b5593823e0272a04c377281150460859410837307940dc53e984024fa2242c4b10909564625e93869d2712ec749557d823a55f2ac7c1fb2aed55761cb955cab1b03ac9dd54fd83f253f2a75c1fb29d54f3610093cc8a0f07d428354a58a9a52929c5c56327153b0e2c88ec2a76307dc9d844878c22121a9a4c56526914d5e26193568ec719543b1474780621d1aa78c07129e1000e01c80028d17188c345518d871246328dac3872369468e01991a2a88b0c54a2291e0ab17188ca4652f5a5ea51caaadc2812ab556268f79472a3af475c99a465f8dfe1e5432f55878c3a498a3aec3250eb956162629438ab0714ec2a093c4ab0309642a383f2a42b07f490a557f83fe14e2abec45b01fd55ee0648094aaf30e241b65577872614d2a80c5df2a0210cc22b9324aaeb00ec085926aaae7030c91f5571822a49aaab7c57b0b8555b608a862d08fd0016002834eaad7031ca9c556981920f343605567a5d214baab2c54b0aae08f2ab1c08100fe157aab0c0cf03fe16f4139555f819a1072aaec5bd1881549e0649526aab709fc0115559804207029e8c1a927a1555e24e95558266008a948c11925214a3e13d82bb251e0b8aaa9c6251dd95546060807c87770e741dd554fa41e16baaa6c38906d14ffe21a84330c0a20f2992c06527fd09562c68254a3031e6c8bb93248f470c8c04d8de68d7b460435e87a30a8954c6a9883d6aa871304aa1554b8f224ab427a5541aa820642aa4c1190395508e2b19422aa8f4e5c24d5545898a125aaa1d3872302) (ReplayFast.packedGroup 6 0x463a59cc4bb07fa47c259bc38d03f614e2597d3d1037a5732592c2ef0d1a50740dd921e963716e42af44fd8aca13f4a2b865a9623146428a8bfa960317f43244aa182ea3a224edc079246121565888b252df22ce442a8b37094a066c25d83fd09c22cbc39e4855964a215425496eb1601215e190936c90ab2c44b7e8b010af20e8493c922b2ce254fc59296f9167212940cd885510ae2a842638b1b1c4e026c4ed4b1ba636493ca40806d06d2047c093811927ea11aa550d6fd160249e49158b252df22ce425284c516362a848d896f2adfb2c94b75cb1109762c941fc96f9167247c4b75873cadf701e409b56f9a8be2cdc2558b250336526458084a30806404489d924f2abd5bde1a48432adeb09acb2656f381ee3dfaa88c3972a215bc6746816f1f055bbe25a861324d15bb6371865a8ce3182433856eb89422cbe92d92b9165d5ba62418468835f07c40d781ceadcf1c741f941a783b6069ab72c10101f61884a0956e3823e20f2b70c6ab01cd3a7e04980952b9e3f74718801700c203bc74f56df8126573c10982f6adbb005c03080ee9b13145c0e68d88a55356f495492b8a82f099ca0b55ef829a57ba8c9c0152325592e308964aa71315bc9c453e987324fa2a7ec1ad29f951ae2fa946aa58b17c496256a9859e5aa2b6dc0630a711b4e2b79389036e1b4ab6bc5790b815b5628b8bf8ad235a448c356c79416289c1ac8a00a53b1acc94e9668ad8703dc5c856bd9d26474c37e56bb8d0e1a242ef854b0ccd5ab610495f52705142e311850a8d73066c09784bb0ec61ae48ca56a983f60a8240bc573102d4c260349308abf706bc0eb55b18b3a572aaccc1f7067554ce28c851714f950eea7c826b292d0bae18982eaa71709ec189816705d54c1e04d84bb1c514aee030841487770fe41dd52618ac6478628f944f287645e28e3c7130d65461e13d8313260d45e62c583fd0b51453e18889b8a273167c286850b03920d5c12c83f110f7474c36847758c4a17ac23691c7023a504c07d46b384f64aea20fc58b07fa57ea1a5d261229d0d061a1835482635af4b6683150c1e478418a96bd2d9a04c43cd91772b310b961fe85ae858b100c2b385ae82635af4b6683150c1e478413d82c50be2183c09883a10b021e6c8bb879f255a5af4b66831524f212a409691792a660b9410185410fea1fdc17e91392dae28b41358241047a02340da81bd09e65b1c28b859b144d0b1609896bd2d9a287c9c5953282630d04135857b04f6183c18a879d253e5b543cd91770e6e1e7c95696bd2b625b3432a887b09ca17c43ba86b30c6218bc16282c308ea11cc8c385f12d8615b40da802b09e208f411d834b0406083c17580910262029c20f46b3ad9a5af43599187ad5227c2359c60f2d9a56c4b5e887b0a2e144c1a0826b04f60c542b6918709461e843a0879f14022ea49e295330d66166c096813d073655bc24e83f52d5712c427051878972128c3cf8715230e0fe43d087410f3645dcb5d84e102a60b921a0d6ad2d9a09ec30783150f3a4a7cb6a96bd06825aaab56d6cd2d7a21eeb548a1e86835af4ad896cd062a5ab443d8340adb30ff45c056d7ad5226da8f0d1e1240d5b1e30284f309ea144c1a4956f0876103cb6356d5807a00ec15d56d38c0a10cc21b83532d8d56c6ad896bd860a5af2b64c1a929511ace272856d0d6556c6b6696a91429566609796c8a71704b493c46b38caa165c10487488c07180c33444078be656621a0c31506c61e7c956879d0c1e09ec32a84e50be24b44ad886b327161dd405d82c50586101c1a08754ada3066c20184a309c15b3e9c5944f069211bc219544f8be2513a5a5c3fd08062d2a52cc40314b15b36255927cad970e4421d56c984f60bac3b1820712255b1e076806cad8b0d2421d56c38be215b427953c18af64f02492c30105fa24929e0c26b0476559411e93c12b955aee1fc96baad8346d423556bb89465aec8c356bf88d2189c8da56bd8c1e17bc2a156bb82761382b56c4030d6547862cb96ac8a8709ec18a958325d6150c8f056b9ad620cea35ec5970d795ade0b286fcad6b0bf44db56b3a35e0da2b58c06300c20b7211ac22d046a157ab57c1471ae15ab62ca8a00ad5728b4b54c12f2a655a9e1938332ad4b473419d56a38b36143aa99c5972a655a8675981571dad4e4e12e9392ad3f189c234539585824e52b1cd6392c4957561048301010e097417188252ba94786ac195a08a871e242a1918b23c145ee28c81cd22f55a761049692ad3704bc978536989d24da2b4cd26f1d121244746569781ba040ab4ac57b0b815a4eb4882e2902f0c0c40b96918e26198ab47c57f0cd556262c49588ad1b082ca54568b9292146c52756898aca196a9b7c31d09ce4dba9a9c20504ba4d4ab43d10b1efe0ad483a568580c209cab41d31b06615a06142813305e559fe09281a2ac3f0c24b0f567d85821de29bdc57f26f545e618a827b092e126c258812d22f219d2b3dc2072889505e0fc9565282d59e600e81368c670e742d4863307d95746a0981028e5357443945379a2ee496c9bc82e2acef1464b3ac763253a0742b28c789060a5942b39c3092b413cae1028f2aace34f1cab983dca5eb162497a536f839a4dbab02c4c52c0959be8e4855126f545e68bc82eaacdb4f9c236566b83ea0752b34c1cd09f9599e3049268accb))))) (q (q (q (ReplayFast.packedGroup 6 0xc845764a13860a45a24c1c14d1b5122fe04f923f26751b0e0b48e6e832323cc19c408b81162ca4b838a1315ae2f841298be701162ca40c88983117e29d4a188b6b0d86575245fcb9f14262b5c5f08191130609740458b2904121ddc37d91d9117d06461298190973f094c5f3808b16520c0417e898326f629d256bc25328be2f9a45fd335173d22f62e892ea917703dc94746e78c2e4332129ca1301162ca4182812f05ce1bfc3ca82528bb318142ac83a72c21175e30284c50c4a584cb1945d389ca15ac91292ec8b9b1e2433042e98dce0ba229ec5d70b9a174c2ec853c85cf082417348b989d214d23b2cbe901162ca49188be90eca16545cf476597d21d943c491592e12481a339c673117217449e148b9a40e172c339476581162ca418282528e0b0c54a3946c384f62b5a291c56525d50d1630a943e84a74bb45e942258a2214341a295a681330c4435981cd23fe094a045c22501162fa4192931905e62f9c13e91de8117022c4c18a1315ae0264917448184020b7215bc1fb03810266112809914ea09f445d88bf0c0a4dac33784c72309026611286c30f36496c3cf91d9255a022c4c18bd30ade22fc45d93890a26026415b85e705ee15449119153093e12045f342b7942641840458983203a2f6a04ccbd30bf2022c4c1856f044a284c361879f255a06dc27a938906fe2b5c13b879d253e476427b8615281a418445e88b90392073c5dc876505760adc0ec80990a4604243824e5f81d603825edcbe127262e7a5dccad70c2a284c2cb808b1306081483081c91d8d2c96141821105f11b0e5928ad6844b3cfc830832517d22b5c30a82250d86284c0968b9f24de130c04d95411cc205542488e5e8d87089479f8a1315ae0c945f491b905da022c4c186c3173e49bc795809b17b634849b495390c0a018c0e346c39e7e0c945f4822515ae2ee48d884c101ee131c7ac42258116260c79f8a13040a0c945f48ad7237206d4186830723de2f9c53a8b6b28c615d40438be104ba08948f186c2a3733cfc1768133026a022c4c191b916d6573c0439233060e29d430293bf054548ce56b94431b3a52cc9a68d4b246603dc159931b023e2ee46bf952f03a952ce6ce8d77054234e41478a74a8874a141959232a77f3cfc09992850116260c5b580872b9e04d41959233061a5b345f352339aca352c0b780a51a4146e679f82ed117622fc0998135242e41840458983246629d430284af24562f9c5e985eb096215cc18685f50cfe46e45f452339e7e0bbc45d88bf026604d490b808b13060c945f48ad7142648cc5f08fe90b3648be9178b9ea4673cfc0458983060e2f4c56b832517d217e4830958929322f9a8f7c30d060e2f9ca188a749e7f48cca4c94911e7e2b5c830808b13062dacae780871b520c1c53a937314262f6c0eb91eea467022c4c18be7061a418486a522f9e562f6a79fcad71e7e2fa48308bb92362130407b84c71ec93cfe830808b13063cfc2ce93c917722b5c8d880f726322f9c1868f509e7f3cfc9178a7526322f9c5098be120c2022c4c19545173e127c9c9923926853cfe56b808b13062f84509825d20c22ee48d880f71e7e490c6fd809b173d48be045898326322f9c18690612392155c9e48ad72362510c5dc52099eba05bc73251f39c9e05bc7a451ef839a36028dcd1ef2371477e5e9949120c2022c4c18a75038a0c240db9030995706dc65551b98eb62b5a866c59123e54186509831d15ad022e0458bd28ebb16743ae408b811606468b18be681172b5c8308be901162dac2b6819114ea129c9178480a0c3022c19292fb0bce519498c8be715ae064453a830b16d62f845cf841307f6433418e8a128117064453a85f9041a52645f3856b061641845f48ad70c2a022c178830f2c5e284a045c191041a22fc45d8283050a4efc0459193004541860c88a7529322f9c1858ad7117e22ec19292fb0bce17a48ef946524122f842cf8a1323722f6c2978515039a4182917c78923c74564592d357173d06469bd928b03222f9c5f0830f2bd604b41928a1315ae2fa430a94730f36496c5e992b925da055caa08b9e833301cc0114191832222fc2bd88bb03322c920c8c59d17d2166c5ed8611173e284caf5812d0986026c9c2879f24022b5c0e6819103a145962b5923283334a2caf588bf117656fa0c8c597270a1e7c900922f06f21e8435d91d9064622f445c9165032209640f58199040a52cc8f18bd2ae13185456b570786262b5a9b9c60526e55c162888b370a195c0e302827d2c622c9299cc58d0aca196c3c891d904ba1d9499c9210ab03166404d84bb2b015c0672c8f4f02de3f8ab7fc03d034d49b62ce926cadfb0c142529692adf304bc25391e4a43f482c90f54418c1a0d642c89440964b2c94af556eb81ee5baab4dc3052d3552362cd948cade704bc17454ed845e525a592cb25251547e68ec91f8a56f4adca7656eb81363822559c19b156559c619089bca883145ca205661a2b248daae6c5972cc155960988ab4a7670c0449f53818c12599c9d9944ea11312f49c042e7862e0b9a2a1c3030a8541768448e5f049a4172a2bc9cb062a277aa0ec0c70d81494e29a85c6a19715ecab285c49d97432c8184729893e3b2a227c729089d1756182812f2b4217549785231862a2b5a90fc52f2299463e2c4925284ab097412a4bfb81ee) (ReplayFast.packedGroup 6 0x16fc138804f072a1fec8c84a8385b2153420585530b8228ba16cc5a316ea542c1698a8309da0b640e185e10a9a199c5ff855b0bd213a45be832905e233b417f90cd16692df62ad854d047a54a45be83091991334e6638cd319dd2df612e952896eb13a45148a2f0a2a288234dc40b0bca1784322869b25451b4e6048af5039a28ca34dc5e90816156c2a685530b820ca417885bf019e09ac13785e10d26179432293b708724ff4369840f1a2a2df45ba80870d363092369ccbb2386011c36953b7881615342a985bf0b82033c1378cbb09d213ac2f0838f19c210dc8e183690da54a8e8a78d14993732fc6794c919922326a8a7d50b09d219b4b6a8c0499cb33941c2838319fd33969db8d0a99c313aca4e4cbf9a0613e465f4c91992213e46504cc18ad617d4aa592b8997713a427694a091d7212c47581cd0ff52ffe2748bfe98db345467884ef1965267e5fc899f151d2f7e8a78a56914f2bdc52582ff15511b4e2748043109623ac3fd94b1039a229c6608c6d088632f2205c40b0c8613a4276820103a61b4c16982db29562f7c672839701ea32ec67092a319dd338651087f919c232ca951c4e9072e03d42de8cd38496334a65dc4e909da08040e98cc697bf17a42748bdf17ae285c56d8a79039a32ec6528311036e2cb497d89868da7102c28982bd0ab615342f082d3065252ac333823d254651d45eb8adb14f22fac4c382770bf20c24369547588160b4ca55832b05b6190c27484ed0402074ca3a94a3198e32cc1cb81cd01ea28843fc8ce0a8eb2b94205855b0a9a0b4c19494ab149608f465981b712814a8e2748bf31512523c4cc52978402179427485e101ea4a5cb054ce588160b4ca5586430ab617a42a685e129460cbc33382f1047a33b49518cb299c326e43fd81b728ea529448a440b89d214bc100934d0a6a01a416e946307320e341b885a32aee13b40e985530ab617a42a695cb0b8a0adc197832929460bc420588618d36269418289528d370c041868b4488171a6c64b8ce719ca32a465c8ce3022602e401e81db009a102c39183e5081a30fca788ce0903b1b1c1144223903a088c430562f8732576296ad2d52c2f053409d8c4eac2708049a655d983fe22e25bec4e92bb226425bac4e916fa2dd2aebc4ed19394a8e95195d715294a8eb0792a2ac23156c2a6826b0479583e184830314ad55de27482012aed519ea338354ac17154c2a685c499c3309467083b519c94ade95b8630ac0b09340c94c3798d230dc0b78c7aa5ab4b5462844e383e2138aaeec06500c622e29fec5530a9a1784b1a83cd27f94a862f285e10c910b2695082c8970f0f2c1aa4b7d96fa2e1a959c309256557664d1851713313266237843891f323ac28b88f8991f32646474bffabba2ffaaebcbff036e2692541c4e91505303e0fd8c0f2bab0e641f055c58b1a161c5144a83950614545445589893e5bdaaa2ccb319a6086c618554189d21c9e0328726aa1713a4a85552989d2583aa85d50b0a3e1454604550b89d257645fe54b38b4e334a64ec1f70381324e6508c9d1925267e0db899ea91f06dc65946e1a8ce5432111c2790bf2081c0db82230dc20a4aa21c5172cc950fe274852f0bca178419d93c98c920e643bf53c38bca13a42f0852f03ea4efe3249393873214ca9b5c39508354d361cb88b8a67712a493c83a10af20f5c1ef84112a714a1e2a885570b8149361ca924ca4334a1c90c964aa5ff404489d84d32291497e808914309b644ea919c641238948c61838818a45f136426b9134a44b120c32245318a621d4c76151ff8ae217bc28c945323ed47be295852d00d944de09b80192b7544ae89b8e8707ca44aa8f1ce8123bf0fac89351b9a27e44bc1f28e8c981b189460651699b9e3f248aac1411df119c62ca8670a19b145442a50618b3e188cb05501da2aa405a79fc3e51c053cae292960c9d8f0c2c2914c0f8066542a5fdd3d104752dfe5bf8bfa981b010c023846c91232244447802297f72fec25e84c317392fee5f28bf589762ec25e9c5e72bad2ee60e8885496ff2dfc2588b13097e2c7410cc6252416497c2aa9633235e2f4c1b48069071608625bfc32516fd2eb690b938c96ff2dfc25891f496ff2dfc25f8b1296ff589c58e4b3b86465502576c091012a15eca7c4a8b852e51a253ac0472a5128aeb58833093370c8419189ca8cdb022c0cd866d16fe48ac5dc8b3b090a266c5fa8a75064a2eb4515926f013639b418e8aec94eb303c53a8a8b14552fd63368b7f01161294a4c8c0c9517303c4cd812d15da4d6caa08bac933719b493c8b7e8cdb2ee459d808b0cda1214545466d8cda266c5fd808717e92fee33683a92b9e585c24e4bf597f63762545c19b0cda266c043808b09460ea45d6841307f2373471890008cdb0ea45dc8b3b01162fec5fa928b15da128c97d94872d02178c0cd8ec70cda12147fb90d12a2e523c6de81591dd119b65dc8b3b25162a2c867830b181a15fc3364ec7863a28aa6ddd0cf1b7605647734bf5a2c62bb41878bfb17722cec0458c0d0ae212841928c0f26b64db42fa8bf497f7022c25d8bac97d30c0404396b7173d2f9e49395c504b12f86b19855527912f6e13d8bfa97a71894b369604977328ac5d6808b0d722bb25cfc30125fd02662c9809896d7165c3394b298ae60c343314ad78636284e0978a1294eb)) (q (ReplayFast.packedGroup 6 0x22a3d3c35319e2147467087a729821eb60a683528f4f33c4216851d86a614740aa87a68a3b147461847ab91be1a6c46847a982aa055c61247a782a633a22b7cc1f298a308a28ec35319e217845c3851d188610dc2ac87fb093514762f08437114233c45c3835325061fec0cc880b008e2d14a6383a90a3a3124658856f11051476023819918ea339468087a70f5a14743918725081a33fc6798c730a43110c23c451d806e148428b851d0f520132290c03709d2232c3d5852100991eb6274851f0a32232a3d3c047033231d46728d010f4e1c8c392847f19fe311467a83e508111e9e2a98047008a00dc0cc8c7519ca34042a684e9166a170c65a804d0f4e1eb43d58c3b19352cd60cc8c7509da4ec46568b35009a055c0158ca898fb4c3c644815719012cd66848caf166a31da450ccf109d246d44504c0587021024940847891430d4c95984eb19e20e4c1aa83a9180a2e1c4508cf319ee408c02a880b027e320a450d2b309d633c41c98355075230141a98b871a0217949d18c7d204632140cc880b08d631cc22188a098fb0ddc01f811300aa07640fd880b18fa00ac165843d0886527c63453a386a64c3e09f813d19d1408e27488b90a6618ac2d19022a56733c46028353170e34042ac92b31016126a959ccff0082011c6228cf507ca222263ac113020e31d2951c443059530ee2d38c3b07ca332a65ec03f007a32f28e1c1130222336a621c0b91885314e014802b18a532c668594dd19f12de62748b7716f2147c5b84a8789d232c4543869b0a3e2a128a7c3d12a190d4e1a98ca29de308048e1435399e23bc4275924f06a60d542ac854d019a51fa866c0c518712a1e2748a8719612a0e541808a9de313ac92784a906a915be68183e519f10fa62b7830307d10d4e1a981a299df0ddcab84cdf949a29ac181891c99ab168c2994cd39a2a52cc6834cc989d246d2663c5530a9a16fa1a9c03509d601a4033805300c2049c1aa96d30bc20d4c21b811f2a0e03ba655c649194b154c2a684e90a5e57642e24b8789d60e3c5c34c9582324e5a649c4eb00e60f4498795188333010c06d819898d7314464f815b183930fe0668c39824e068a605c491086d301627585e10726519a5ffc0c503452fceaca846a96fb057c64b4b75823e068a5a2c5e50086011c2354b35a74652ea575ccc111512a260919508950713a4a5a46658a9a1992514c3cd2af519962f086648ff701043fd4a21817e068a0ccc4ed09d600bc0cc499f8bd2178415294d091f317e42fb898e909717942f093c30c8d1a6e28b85150cd90b6647c816702d230d2111c22319be212c16c82af0d35212e51082d9061e13a427681d719a6273a16cc2d91452267c2f285e10446191c324839910962b942ad85e90a9a13a4333833b15ee049c5448a830a652a262a9854d0b8a0334a0d499f94520b6457282230aa6156c2f4854d0bc2199c57b899f0b8217149a68a8383f608f415189412566292a514c2d91443212442582230bca17a427685e11442191c324899903fe14ac135827100da070409182a31de2292a510c5e10a9a199c57b82230bd213b4676899f04d609bc4a081c106120a8c525499f89d22bac572944315e926662f284e90bc24f2432348f998d605ec61c47fb806213b4275807901ae008a3e7c5650ad62fe2369c2072d250b6616c86d30f9e088c2f485e111f231c43fd959505491fee3fd89b891f3088c66a84e909da0acc47c47fb89d213b43fd88f983ae32e23fdc22319aa0a2427682b318e21fec07d8067022e070ca6747fb8512088c66a84e909da13ac06a94cf2956070c675806b09f20da467147cf8f9e0b6434b87fa91d70c2c17e8b448ff728d418589b88f9f0b643fd87cf09da178411185e905460704033806300d60adcaeb8915061a28d4a4c9463142e068c20e8a2f0336324a3e7c5e1044617a415181b50ab6537c0de87cf297e0bdc51a830513c51f3ea6f84e904b609ac5108a35145e2dd42b595c5284e56f2369c4e905b228a234bc54d0d2d0b6627484ed03ae331c36982d9039a13a447582230ab617a42a685e10cce0cec17b8c0b28fa1f3c664824d187d1f3e11185e909d21784185830d1512266415181bd297d1b4e16c82230bca156c2f4854d09d2178434d88eb039a23e4196866705ee302c4cf82b30f9e1b4c3238649287e4f9c1358c71061a26624cfccd5192a053ca6b880b18b11f3e27485e90ab60bdc11185e105660b0454493052b2a202c6388c6b02a6306216cc7cf09d213b40eb82d9198d23e62748bf30ab617a427691c925f62a244cc81c51955102e2fa840a8f9f153427485e10d3607343338ced060a302a34dc4e909da075c663440b8ad65bf216cc855039a278a111c40b1a2a32ec20585530ab6153427482d91506088c2e0914f180a2bc416981cd296e329411e899e84472a0c16c82bd0ab617a4274825b06520bc447c8223180a2bc459f86190b260c44ae3422383fa1a6c09482dd0bd2156c19482f104b617842a6866708160af42a985bf04d609c402783952426236c47e87cf2c1e088a47cc1fd0d3604a420585530bd2153427485e105a658c48a785bf04e20e5490988f911b52a0e16c869b0252102c2a985e90a9a178454181fd166a0b4cb18914f0b7e09c41ca87fb00d92cd60fe869b02520b7451785e10a9a199c34d840b0aa6) (q (ReplayFast.packedGroup 6 0x1db44264b6b8b363caa5a2c673052621cc40787c70b0223342b58b450fde0c7c41d4b458fde567c42c8731841a5352339c29307d219ca36fc20916d50fa6018802f00661dbc15083e90f6d19ce1498031006620ec15083e985a62d12149c29307d21fbc46685f50d9e2e1c42c45c9863219ca1f4cb8707d2150e3f387d90faa17d42a143e9842e0fa401a933a87d321ac1f4884c852715cc398861505261fbc407831f0b2e17dcb39429380ba002c0e7865700660a4c967804f0af21f74400886b25ca21ba149cc21183e172428d827705820c243c787890dbe45641499237036e1f9a60fc7a710ed1cc660f85c90a361e248ac87a710ee1f7430495cc8b9315cc3e888131002165c398830d0b9130862f785f71025307e41d8657009e15e44114c19806200cc95e9292970f00c4019860518012de696788c8968b1814018802f00662d140988c010f721dbc42c4b45805e00cc336876f0f912cd693486f72d11238e3028fc68a8718542a148df8b1216aa381c031005e1c0c9638eb1006200bcaff48d583924b3a468c5f524091f163e392cf0f8922860178033006a40b46cf821b20f9220e01780351bb644941da91408ff712e433847ad89520f623d5c51911911e9e02c802f006a017c25483a129c20f62399c41b07b11cc6258922a8e4717bc148828f256d1c8601880350c021c82325c05b006200d402f85df0c951c86255843a8e1b177c21c4703806200bc96e46d38aca1982325c625091a10e22b7c18302f63c9228ece2902fe37c2271c03100663abc7ea82911fc111fe01880350c0a10ea206c5df087510267c593ad1e310e1e0978be886c334e4758813b1d410d7610f87b486b715ac2b987c086a715cc3694341870e0d0212fc24d04bd08be21585ea83cf08bc8f54199851e3b7a089c4c5245503d607a911907ca444a07ac3eb07ce4442055c0f50156029c00083490bc230e421c40f58156029c5ba40b980020d242f08438815702ac65140b180020d242f08432815702c405c80ab182a467ca6440b98172310c03880a7013d02e60558c4b2ae601c42ac94cd093502de19f835a800333c4000842108520d4c05b8c6302ae316a05bccf1000210841a98151029e33a2000c35319e213ac28e8ce100020e4c1aa842d07520f4405b81ff0172408c630814d185502de67880010726147467084e9016e582c07a40b799e214746708001072602da05ccc29029a317a05bc5e50bc232aa000c00103ce02dc05c40ff89da32d49d88cac8173000407f81e10172079c1a98cbb18aa053461040ff81720d4c632814f19d502de05b84ed276232ec65a40b98002079ca6280b7997632b2000ccf10a3a10b40008c6106a633c428e8139190e02dc6498c2a816f00041a9814d18c100061a9800109b633c428e8ce109d602dc05c835500ca04e4a6d814d0d8230a205cccf10a3a33841a984db07a21eb461440b786a60004678851d19c210b4a60400183ce33c428e8ce119ca192c05b835302260af4275800107520d5421680b901fe0d74165843d033251646264199816e044c15e835d059601a409c843d191a05346138443272e306207fc51d19e2338467281e70c9613ac00083a9085a02e41aa806900ca02dc1a98113192654340488017033200a409c82cb190610f422180ff18d106666278169186502e66788ce106a6310ca8694c8800333c428e8ce106a602e428e8cf119c233940f381990c96000405b835302260af41b0840906ba30c40268723027610342168c5c881b33842168c5f189e10341f285a71866490c62b440999e2338421683d118be31741f2950d18650d8628e8cf119c233940f381990c9602dc1a981130052013439187ad18620f44165928d09c618ac20685a30a322de21aec0290056009c2b78c16816f32ec65e400186a6044c6788ce1016e0d8427184090e421cc423f8cfd0e064f8c000835d0a2e22a2271c43d06a633c46708cf3088631cc08d9397190a04e42168c5e86c333c467083530173029c62194c900e2546205bc11308f21cb4384870d017202dc6798ccf06c2138c65f470d88f21ccc602870d19e5192e6648cf0833333c427491b506a633c428e81990ff630ba0ccccf9007e0d4c678851d19c2340c05c94c3022633942168c65005206620f3ccf10a3a3384672835309d6470c0f387a70c96342c6818c2f298602e421683d118ca0d54014838719f200fc0ccc2cb1962066409c8c8a8c9733c428e81e70f4e0d4c8e18ce119ca13ac216864b19b633646118c5909b602e41e8802906aa0e1c66b803f0596110c6378139033231fa325ccf10a3a338421687ab03ce1e9c2f285e10c960d4c8e18ce511421474678842d19c20d4c4688cff18c230ac05c8c93110604e4a6d48d18a3a33c42168ce106a6065c316808b09b653046148c9328551eae2f285e10c96154c2a684e90052314c630899f0c5a170c3d548a199e214743d385e50bc2192c67085530a9a13a401c88a10c5a235447185bf0d352286615914f1889220e28e835319e20134392956d18c230ac09c8c93190d079e2ad854d09d213b40ec888303da079c0f08ca7196e46ec0e0488383b213a42768cdd03be074c66247a78a3a1e9c1a98cf10ff705342168c648f4f14741a98cf10f4e05342168c588f4f1e9c2f285e10c9633c428e87ad0ff610b463047fb8c5a) (ReplayFast.packedGroup 6 0xeb4409857f29aa083442d82fd049200940d3946f033215fca6a820d10b60c6446982530cda158c2ab82032be6096c1d688130b2e0fa43bb86070c221becafc88e0834f0664012825307621f240d385fb00b200bc01a805f0cce36d486d857d0f760ed420e90ea834f13cc012819907621f242fd824904a60eb414987c70ac60d742028597006200bc01a82910cce3514779857d09de1eec0d383b5241913ce2a180248763092412983ad06ba101414981b707611016407825d0f690d7612983ad00b20174139802f00660d743da8401a052366c10f908e86bb0164129805d04e600c401990291d9e0a44847429380b201741398033119a1f04404825d205213d48474199875a094c124805b00b200bc019805d0c56066416e835d04e60a4c46687c110120974160907b204a087c6c6429384a609242f8829308020974ad287b48803017402d862b05ba00bc019880f0f8e06dc160902b043a35d2149c05904a601741398249246e1e7439b805b0c560b7418f860925a2203c3e382c105250d760cc813104920c7c1d680250afe57cca6a825b041a10049688852833300940cc835d0afe1cc21aec2490b2e0eb4304805d04a6017c3158539080a016413984f306ba20c227ac031005e087c1488d3686bb00bc01985f10ac6147c813943d1b324234145835c89e7094c41d440584a620ec12d95f3049209743db419980ba094c02f862b0a7218241d68249006200cc200819904b60974af987c10f721ed42f8851f06320fa49de828b051a3afa200c60904a6092442c8401101d066630483ad04920664429880908030bf41f4419980ba094c02f862b0a7218241248597006217c42b1851f25a216aca1e83190ed61ffc383819909e50eb601282530492165c018803326f62e1c15082bd075a1824200883b10621edc2f885630a3e0974a1e440184a6092418f813110b21ee4b2d8852875b00945c3937b0e9609242cb87c91082216c180967a804b00940188033075a009440c8405006200cc27a84011d8113d6012805904a60174339827311ae17e447685630ca610141248597005e00cc4228615246e0fa43cf885d255a1ce40d084f50b5e35dc1da887c880319cc2028249004a00cc14684010652211418f90368ce7194c20280332051194e012825311da17241244405804a094c4768249080a172612d825d0b9115260a08fa8880b1014012803100664afc012825311da235c2b18031006a15243b388df09de3bcc14890da880b009447a802504a623b412488d7080a4b422e4d5f30f95152601282492cc22112202c31f10890ec620283b08a8700bc0198d7d00623b040ad814120823e642489234880b00bc0198760880300c4019902f05223b52129d45f004a00c4019825310320eb630282a118022114169885d026223d2129c025075a094c1449230875b0094a2f83ad11ad0fa613c93c4875b0094a2f83ad1032094c1dec1b7076300cc81a43ada8c6092412982050b2e00945c38845288a2172149c5f10066228481284ef0c61094e012945f005e00cc3b787ca8493009439087f483330a2c0cc4229ac120f6a0d3c6cf0f6506860178033041a5222072c3190dbd009607280250f1245640d087dd246e208a0d0c4a9034100960d0849f004a159402d805900ba017cb4492b90bde17dc46986bf10124b4c4d7885281cb069c07282290f224cac46888d28453016402f80250b460ea420e802f034e100c0728dcf006a44741d78033207e34142c482290aca194c39c87490b5216bc27788d30fce09241b140e5834e00942c482292dde00c401a94e501c908a620185650f3e1e6c39c925b0b5e234412d95f30fce09743e041a78342127c3378031006a069c3b294e504521e6c92d92b9115508a644f8613004a130493441a78fc6068424f80250bde5a243c49159246e20b20d0c0250b46016c02c805d00be06841d4841d045214e44418293034e094a149c4a1080644ea114c031006a228a0d0c031006a228c0d08869006200d421a846f004a21dc304886b24c2218a0d3c51f0d7d068602c805f004a168c01a802f0e6503963f09237105100960728025101e17dc14988b5240a1e248ac87ef246e20ea012c0e5004a19b42f78293116a48143c491590ff6223a012c605051203943f787af052615c4018802f004a002c019803500ba53940e7883b114a48dc3cd87a124b61d0421d8439116a127c23784b509be1984461814f02a606840cf830d080234cc0d38d3484430c242b884e5036e08848b5822926861e4436285430e9108a61d683b9103a1522110c3090ae21d143a6870724521b1c3c7822907624d0a072c3e90ce60a4c2e487d10f661f9c28d81b70f224ab48b59389069a1ecc3e8851b0f221b1438a83090f4a15c4018802f004a00cc04384a722e634cc110854701ca07ac1de87e3080a491a2e4c67307d217243e087b506164bb43c491590d9f48dc3db45c987d21724404851b0f12456491b88308b930c34149808725da1e248ac92370f221b1414982050ae208a40db87fc8a870ebc11443e98ce62e1c1f485430f650fa63398293170e15c42cb83e90f82214c10283030b910fa65c383e9061a17d436792ed0f12456491b881e8ce700bc019876e852700bc01982930ce62d143d387dd10021eec60f83190ed9307e435856b0fba00bc019959f0edb)))) (q (q (ReplayFast.packedGroup 6 0x1acc37f87950cc2013e24f847e801b0d6c0034009970e0282003c0a1170e013c390800d10fa1fd442e8209108a069c35986fb0d8a57cc3e582270e421fd442e8845034e1acc37d9201004a23ec46b80070c46187447295a911e9001e390804f2be61f2c39087f5004a23ec12e88ed1dda069c05080310012001c01982a1065604dc38141a78e422174027802f006608ec18087ca809f013c39081a704d623b2027c25b0e42003443e87f501421f2c5c3885d108a08141808227104a1aca006c721004a23ec0d388ed0af2013c02f805d045214d453080a1006200cc0068329054108a6390802511f602840d388ed0af2013c11488f50b3a235c3fa802f001600cc02e85c10492074c4728517170e09ac42e88450f9602640e68d89043e4082027c721009d08a612d800d806a1c840508605034e23b42bc802511f61674018800b001a017402f96d7009e171429a8623291a482ca828438834f1c843fa85c90e42235c2d1805d00be068429c87210fea163401288fb0142002c02e8b8710ba073c4228209062257dc6a488e483431d2c050419987d23a3a050c3af04520a4c3908031006606640d08a610142069c1d887f50fba1fac2b284050fe6182c781872320850ec6050800b00ba08a40d08a6103a60fa41d840a18452068453080a100ba017c29943e9a21e094483c41a7845206845308199075e02840d383e9080a238428a88d2880b068411480a108090fa6437851510d50ec60038059013e0a4c01880331c6a37ac1488e6283430a4c0d082770452016c00480fb064a0c3c0cc800700b2027c050872100be106c1d887f50fbe1f8c3ec85f70aca0ff417f8f7725e205ec74041b78bee06da1d8c05900be028420d822903420c940cc802f006a1eb41d782930e4221f41d8884c834308a4192819905261c8442287d5077a207a0ccc0a103320fa441d41998142068446682290a2609240cc866d075e21cc202c059005e00d402f95ab08364d821f4c0a10fde08a40d08513049223740e686190e4223b4466856b0ca2002c0038009001a2244149830f064a216410486912705068605088cd0016001c004800d11221fbc2cc805900be106c0d041b785fe5a720d0c035005e0ebc050887307b2127c39088ed0ca21fbc14992a9036e1f1c0d0858110b20f6c17f82090736174a1d7c4050142223c1d78403110d0ebe20283af0f7a0fa412d95f287d3016402f80a10752105c1498031006600d41f490391dde0a4486b43e9880a1c8444a82930142016402f83a9082e138c3b4925b07d1138e20287df0142223c2c68721112a15c42d743af880a1f7c050888f0b1a1c8444a8571052617dc328805900be0ea420b802f006a017410b8205061209741398d95212a33341dc83af244d101605084050fde0fec2c587210fea15c41ce805900be0ea420b82290526002c019805d09c612c427a83e90f221c7439c83ed0b520d5c28984f30a16074c3f584f9203d13d601a911c87d315c42fb92eb0cb60ee41f444f389de1f9a271c0a1080a1fbc1fd805900be0ea420b8229001a482c1b484e323be44fa271c00700b2027c74044058142101427183f91169138e050805900be0ea420b8007013e54da202c05900be02841d48417000e027c01983fb080a026c719440580623be4149829121d50fa6018802f006634fc1488d7a84530a4c0508721004a016402f87f911f623c444c858d0bee1594462841b07fa08a443f92050f221ce41f485ae84531c8401288fb0aca1fe42c6802f006600d41ec849f2d121e4439c85af04b609743e6858104510fa601287f904b60974af987cc877b1594b1f43b18aca0eb6188959e86bb1864ae34293800e016404f88070142203c3e8805f083654f44014221804a1fe428985172bee1faa050c721004a00bc019876f0526013c2a585790142206c40c87b510122004a2585f50ffa1ffc40b84a1100d0286390804f0a9600bc019876f004a028411088fb0f96512c17d885c8443009460c83090f72512c3e640a18e42013c2bc802f00661dbc005805d039e4b3c05088450faa1edc4188823106a194410285930441028602e800b039e4b3c01780330ede1c8405087f50f96235c97188e4814309dc02e800b039e4b3c390804f0a9600d401780330ede168c012865106ba1f343d987c50f82512c0e680a1203213bc82b435d80ba002c0e78721009e152c012805b00b200bc019805f077a236c5bc87e7289607344298d7f2032086c04c4293805e00cc3b7872100b60024005805d0526204c3e488f50612073c16e884111a606dc07d92d8852700bc019876f00b6017414982dd0ffa1ed43908819061a017400581cf00b600248579063056603ec7ae4293805e00cc3b7872100b60024005805d06ba073c16e864b28ca0a4c07d885310ba1ee440f8309036e4b621aec02f00661dbc01287cd0e42009447d830900b60164019805d00be212416e82c1205606dc46d4293801600bc019876f1dda0c3c02d800901f601740e78721052621143ea96410f6d0a4e0038059013e1c8416082930f961ecc17f91f3209a393c271824d065a41ea149c031005e00cc17d92d91b3a3b4410d907b065a05347f042539b36087c8144249801601740e795f68133082404c41a783321eaa07ac0f51cea39dc1f18e728333147c28b88dc804b00940d3946f0332) (ReplayFast.packedGroup 6 0x425c295836c84a74b3c31583f50b8e14ac1b68ccb20fe411c7a08d930c6e077c01e82b30212009c92e909881030cac196800700f2006403980810af61eaca1793512b2618143238525003635cc1b5811f001e47bc053852d03a610a4212854d25ee3254a31828904c21e9c3d687330f5e1d8412947af928a0c144b747ada2763ddc860911d1b9e427c08481e9077218d2399c37507ca382472c8e4d1c6e34b47218109043a1cca3d3d12d02be372a040c01901ae1e9c04087abab260adc2e34081800e01fc040800f1ae6035ca17804f26a217a413e84250abe44dc2ce84c68f4f0904107820d026d098684787a7215e07a431582890b461eacaca96631eba36d408480b3059a1bc436c826104c6086ca3e90351cca09349e890628f5742bc0f4862b0c0a0a242d18ee126520a8408685e704fe0b3432386f103f61b640e0821704c6598c0598db48f4f001c857908f0c0a0a242bc947d1cca1e9c99487030542179c13f8281026e46bc323800f00e6509415b47a7815a07a431585a32b2a3d7408482cd0de21b641308263049a085c831953b23461e966da821b20691e8ea2b831f06322a923cbd6c500011dde2fa87968edb075498e81f50c991d962cf81d28e2f001c1ca87168ea742940c381751e511d36085844307ca30123a5c31317b51d2618e937087db049c1f641b784f206da3a2c03f19dd1cce01596fe8e6317c4a2044f380fe13ca02fc3fb00bd1c8e08c81a2844b155411247218bee3b1a27ec5ef09f902de1b980b68e0f09f402747038c0a4c12154c60505511b7e2628c0c8db71814a5446cf84d656d2363c62322711b16302946a8d7f18149624691aac646ca339c6052b81192e21e93e0854b18141524635805a53fa308c007073207fc94c45f9846655aa2e9c5d31ff240540c68e2c8ba7174c88681751d19174e0bc81771ce1150e92d917704f250842a082e289eb0c148c342e7825e0b9a261cf7f1d1205bc80842278906088200ac015118e226c26188fd00a601440d1819b094a089a261c0150986526444044c3802a226c31a88c68973131c91540158c96011c2e98633002a12e41f28ffe897301047164227808217e200ac4c30c96174c1fe801529320e8424d86330a8612e40238011001e010426c816f02e2136c27a8c471d06473c11384c708a61e6c92d86110af20f5c9ec82ed026d184647792b9119d150e2a184d90c2118ce0298051034518460238041008637c41f28f1c8a87011c02080431e7e3db200ac6730986192c2e983fd10ea015c00a835510da12e402980510346066c2a18611098d17e62fc8e268c23011c02286310c2221e423785f10c66144c28b96a310e1174e348805300a2010c0d185d31eed1a460208e808ce7130c3258635802a015c1d483550c69097e0ee86db04bd18d61fc86350752531c6e783b9223918d602086348c97130c00a8057111a192c44b949906aa219402980510346531c0cd84a31ad640041da8ffa8c97192c3cd8667a4b6194e25292b88c9712f49c388268c6b39fc2fcc04722760f9489645d382de401a261c8890ba6131c2fc84c3115918c602380430906188423544c38986005402b83550c2211bc241808b0be24e0445b86310c671824a23964e8c63011c02285130a2e5a8c4584611808e010c21985fb8bbe11aa2fcc8890b2a130c0298051008e010c02a80570d7e17e423586210c4e20bc04588b10a8a1e7c90095a90fc917e6029805500a2015c35f84c308de120c2fc808b270222da2fcc3a124f2174c008800f008215e41eb83490852109c00091c5026e1f94176809b06461e8c736815d1cb5174e2618047008246e22e4c17502e238122a1c0470082400c71483e51ff913d60238041225513ce00382112aa90a9e30282a688ab115499144e3823603ec0808461282511fe1ba83811b91002e2bc8b6b259e13a48ee946d001606bc8de947a80e301c4a8b4417800e4642202c0072a210fb6927848c87d3369c6ed862d1ba10ec62b1856515c50ebe01380b50d410d76a9394cd08690d6e8c6947a85471884957429384fa51a2124c06500c614da114c4fb0ea60fb2113d0fb1cda0f9488142218bfa10da0d6c5630c1a11cc8f041a18c1a11cca2740a18b161ce438e83fb0c65017e1ce858b07d90176062805d0916068a02ec5fd018a2dd421b405b8c4217f491240599dc205346da404f8c0a0a8a01ac40307f62c32019c57f047609040d581c28063001c036921503fe191a017c00700864a9a006c60506520a8415281f7035a0702005c5790b36103c29385be801300b41da837b0ea9001e050800704ea1814b184007800e00342fa856b001200bc00587d5041200c418b96928017002c018c009060a001a012c54b0aae090a005c009001a001c9768789231600943c7873700660af402e800b039e17d4359860f044218c2012c1a10fe61acc4204009805e002400392b9001900260508009103e068442d860f0fb2009442f8033057a017400581cf000e00342fa8605006200d43c8878f24021cdcad488552bee144c64c8634806702840188033054100be02780a0801b002442980a1004a016c02c8031005e002c019805d00be1f9c00688db2be6073c41882a10ede096c18882bd05a656b446695f70b1a0d74464400d801a1f020d3c6b30e26456a006c00d0142001c18187e71062)) (q (ReplayFast.packedGroup 6 0x1f0e4f1832113751d1625d84b7172d1b9e25e88f68cd3006c01082148c070c8c4d4457792820c4448a440786320c54480408992fa180c4a58577131e1b9c3a286690f3a1e6c94f925b266e248c13e808924f20bdc4ad855b23ee4cac97b890d0ba22634310861f126e25cc3a489888113180c4a58577131e1b9c3a286690f36496c99b892304fa494420389910f8604b4099808903364bdc303890d1676259a3a2c407097a2642334c669061e101c4c8875b126d1b9e37385778e8a1804334830f080e2644257915312b615dc4c584bd0336200435ac4030d69180e203899112fa202420389910cd20c3c4be8803131620043cd91770956180c40348098f0e263a401c4071322200ca30898f080e26443c3897c900f566c4914803931a04c449b4801897a463a3fec9831dad1d1625187fc8dd709fc0e04669900217f4401849f0dd619a44c746eb926e1d144a5827b080e264430a83050dd5200e49b8745129609ec2038991062a185488584ab131e200c254895a900725f420389910ae259444d7474592fa201c4c784a5100e263c2038991126e18543e188030e8a4d0493c84b11246256c47c857110ad201e2559166900724dc2038991064212f48858491221920064be8937080e26444c683212b221e6c92d89671002256c99583f9131e441ca2f841290035264254898f094a442a375c40713224f3c4b346e7894a263a203c90d1002262449b81cd0c32164c20384b1098a25cc4b380f70dce0d6422787590bb61bac3a44801926e101c53083251296082413d8803098a20044b389730392026c07b95f7071a0d9c00d801f014a040c7044803926e252c13d82090b3e188c28881c9100324dc18e8407098a259c4b9859901362f9a3ffc063039d101e49b920b131224342c981cd080e263430e93650d060c3c19289670aaa252c04d820904f609645f386cb12e645dc3b1812d2c65101e486920b1312073430c840728ee50e4924894b12e60c3c10487fe880f18ac486920b131207344c5852f0a3259a483c9201263a075c8d187810362101c02789228fff03dc91a928f060a263a3fed49912b51fe61d285d88cc3138437186608e0b460438247f58c1a47ec39b937f09f610fc31747f38b2658b23f7caf1156e100c56d47eb9d66054c69d41f5839e07cc0fa86468fcf18747768a61277e191a153c1fb04020a9a3f2d6cb086d163e2c7858922d91f8e5ef8315063e26a23f0c1fd03f208ea3efc04f04fe073a118c0c904621f76a7c952a8a43042c1bb85208a870bfc2a143c58a9e15541e294f92a2d1f6619987d583ee013a3e8c115058d1f362bb85c48f970e5c20e47c984ba3e9a1cfc39f068d1f1e19292de8f8b0c949a7944a8f83187432447bd9aae37442218dca8f7701cc09b47b7898203dc52287b68f73031c13947b7898215123dac64306750b9e18282e6800f001c92647b3800e4a5a3d6c00723dd175e00385d68f57001c5d645d9800e17623d3c00714e91d1600395d28e67001c89b46ef800e5b4a36cc0072c391b5600391848d7b001cadd4365800e0d92352c00724411a3600395be88ff001c94843f7800e556a1d7c0072aad0e8e003921c86d7001c34642b7800e3aaa132c00704c90a76003921284a7001c91140f5800e0e8a044c007242d020600391a68047001c011406d800e01b2037c10b25450176003857b2849012e302832d0656012c99487030542179c13f828126a2191c09381fb0a560adc2bd805d053a04da02ec00700a203148d7942480970caca31830f032e04b406b8d73192a020409b832505da013c9e892cf0096131c915808901ea01745558abb158e2b1455f806f157903d65c58b97168e2e3c5c6806f1729022650089fb13ca27e44fb8a0300df17d48af405d81ee1af45d58ba3039a12dc79c404b81ae020409b832b05da013c192832d0512012cb3184a900b9012e9e8947d1ae6325431595930b8e01bc01f804b01120dd41f28df51c8a347471c825303be0b3437983ae811300fc3158ccf21023d0c8248d951c9218dc0ef81090566009c054909d06ee4752025d2cf0a560db42d1804b01120dac07a80ad0166349a1b5c1dd03d2414207ac5a301ea368c8558cd9004e087431b8263217a1b5c1bb957481eb00fc295862b0b46042416686f10de61b641318217056e0084263922b06aa03d401683730d4102267a58d511eaa31cc0f480270166087431b82631ee61d1436b404b807e18ac05d837507ca02241b5804b1bee345c61a82c90c6e0454700436b83ba07a471d404b84a600fc31582c9182a346c68f8637056634a4221804a8593009c130c21d0de9094e08581091caa30f431b40899bf2393c6908e3d03d20424013929a80df4f449678d732b26171c295836d28fa325431585a304a6022413080bb00de338c7a98dab20b242a431b803b004e0acc084925d21bd098686e80891cf63dac0568dc7216e087408486ef04c501be967862b0b460fd405d85c70a560db413083e700de3dbc6a7849102be3db2037c089007202ec0378c271b42361431b81090566093423f87d3248d01be10e806e811307740f4904e80df01bc01380390176098c36b86d50d4a0224a7a83f7000255d437a8637021242e2130ce3f1ca234946fe81dd056608741644253a59e35cc64a95930b8e0984295825306da02bc72342618b8e) (q (ReplayFast.packedGroup 6 0x206409e81391dc1309e6138f951e5205f47fc4c299b36376c2d38dce984f309c7e281711e29309e0b592e6984b015c029848c984330847674c23872a4c242464c219e06169c77c4c1f82d239c260ccc190d09305e89d90a10b4e452a60ac0c7298e00c2463c8c7182a305a60dc5a309d24e4c6694c198aaa126a60bce1d02de3c5260ac16902ce3822060c0c10061303678f8e2502f63e3246bc8d71f5130068038ef902723f225efcbdf1fbd2fc60be8e6897cf20a401a812f062e3f125efcecf02723ea24b2d1a51fbd223e4b284230842223c2f5496591e225925edc15102ae04fc7504bada5ee1dea5a2cf23030e389a55bcff11e3e05f47c646ed8dda2d147034aa995522adc6d7813b1f692aa609e815715512eae0ab81551b592e5e46784a511f92e3e288958b036246825c6c54d0ab20f5a43fc54d0ab20f7a375c6eb05490f4e3cb843b07a6580207ac0f510fe24325c3c79712c92de610980228dd71bac1504b6ba00243940a98dcc96a30fdc1524b4b9e4e404c0bf8f92913300ec44c4b4582e63a2a476c02d004e23b23b2c1a90ec92c4609482dc86c30d849644af185fa0c2c5534adb80d6500a55fd2d5183a585c60b813918352ade0aa813f1ab12aa60a98d5c94f7536453acc9f192e052c63d4a598f76126a522c23b131e26324e7c54d0ab6090a4c8d3b50b5d263e2a6855b0481263609191cb27a608ba4c5c00f026d26264c4898b1b66055c6ea498b82a6055487849899ade3fb40af900e930754c4048497d8a9e4c9a4b9c54b2ca9259e4be896712e634c40af8eb692fb25f40a9814f02ae35024becedb02a2055469c497382ba57bc6b549679aca57bc758438b87160db24b2d3d907b11dee091926487bb16041ee45f18ac617c43bd944e92b70ff4561495395b20ff4562494b9e92429c15a904c847308e4a9649378b4654cc28f8a7a92472a945798a472c7e272a441c883011524361a3802291f71594a2988fa91fb2c44af28bf091f717dc2914853805200b40138d3c83e707cc4294899807e226247cc5a314ba0ff452c48ed91da364247bc0290056009c69948f591ea059c0b68f8091eb3c4c0b98fce91e317843cb4881910242c47af82b320cd22064408f4b055e3cda440c2b1056a4142204c881081116962d280351052097441389612c7e246a275c4eb258515be0be8f88807300ec01c4409881215bc70581871e0923964728eb491df059c0b881731f85228e0ff88a291db370c2d38dc091cb3ab42d38eba807300f401c8df291c301140f8806c91bf16348fc48dd9c9a3ea40bd8f4691b73f7c726816f1e8d235e7ef81671e8d20b63a98e711ff205bc7b3480f901e20b2469cf0d02e23efa385c70b200d230e2d188c3119f231404548818ade22040ba81711bdd233618989ce919323248a08379224d23261c183752261231e7ca8e2d02f63ca2385ce8102de3dda223c4470e15231628c96489187220c28f8b4a917b0e6424648b7a5da17d49dc48b582123a6a455cf4f1f5e05ec72c48a59f92401c0b38f769053168ca45882913d1228e29b906100d90f2e1e5868e9143354410e8f54913f05bc785489b8436022244cc0391bf903e606980f8912f4bcc21d406f807601ba378cf8502de3a3a376c17702de3e02166c17702de3a62002c02d059a1bb437886a3000a49da163c371058d2256125824f1bc51076064841c91234744a0583950871117e22f81028eab00b43aa47d9859e1f62447c54d0ab20f6a446c605053217aa444d05303ba420a443c1e52a411ede30987b68efb0c8cb38436186c2054c3be48838cda100c1fe8b5086c34b1c1b048819e123e2c0b78e128adf15bc0c0816b02fa37c22b7c40902d2059c6fd451d877215bc0b3816d1c090ee61dc856f0a390ee67058f0503123e421d9c3b91102375c1d98dc491030ed41db9120877344746e783b922751e968dc83e707c639f2200c4010ec31d843d245498a92366a1ddc349077521fe1a8802290fb57dc42a4547839a12fc1ac854690ef075c99648758ed645e2439c5e70bc63f1a437d01102be35c2435d011028a3af2434c303040e15cc45e82e290cb04940668404868b462c8ac827b062a0d12374d347246d151e04d8599124e2f9c37485472dcd001e020800690c70424069828d01cd217eaac868e90bb011c1c68ef08a0703241c79512846b06a428180450726468c11a80f50fd1216ea9d80d7023e20f494587ba8bbb19442ee4859812e0b04336456f82d215ba42bc0672d0915de7518f8b029a356a143c019050d101e203857690a706c40e9484d87f225aa424c4ab22a6153c24d484589b63f22413c403104d21061888319156d15de2bb89529077097404c4835828204ec7594831894604bc0cd8be8850f005c143482f8b1a162c2c389fa8ffb3ba486881591b791c7e04d871e8fd71fac6b38fe502b23aca3f5c7fd029e1faa416d407227d20a650883fb13ed209e1fd8964843f087c2778088904b1f8c51b482380ca01ac139481f8c425ba240ed0330ec2428a40dc03527222c9a01ac03515fa0ff457c48199f523f242d38fd290272a6c54c8a9d0a622a5a407c4d309a244d2404c3210646269a2bbc903063e24b2203c4070aed201e016802b004e35e2401c803165a2b6c1888a169007200c4eb831f1539200e18c83151385200618b83231551) (ReplayFast.packedGroup 6 0x41407c46c7823e2ffa362c1fb10bd175e36f85d683df07bc3b2460b8b1a57e212fc5990d8d00f601e825e8bab0c6c2ea45918c161b12114c5910451002605a8008985f161c8ff46d98c4e1b625b7cba307f62dba611cfdb1e7605bc7214c0f86460c6c3e14bdb82e605dc7014a7b94f6441a5d5c4d91eed2e1e0fd81b296d7033420d45238bde148a5a5c24d1b0129661ba91d4933344fc9f690a2931730ec60b47a38f46262c5a1831115e9262e3d18a3293074f440eb827f009d23d65b58bab188523a61768326911f07dc0e343cf879e53e4047484b805223a20e3c6eb038d160e8bf91eb05e9111e2238f951e5205fc80a44478b06059c0b68f82827f44ec7bf9149225a44841f18446804b009409f84250246126406b883d26c61cce4c587328293305c614814910311f9e169833a8f4b05dc0b98e088f2f1e948f191b88e4f1c9c4478ebc8e4f054439346f196560bf453b413f827e0094915413fa64604fc3f3884b0b461e5c012865d24165014378484b8fce049c9be47e7804a482c09f85a3280a1f9c09f85a31846212a376c6ed1c55225e7949015031238b2425cc2f24de225a3f3c13f07d91e5e1ca94008eff23d45a5405980b23fba348cf77227e062474045298a5241b228ec153029e35121dcc3b90a3a160e78a81731fa110367e68eff0282375a09fc4890bfa00949168553241618742d1813f0bd621ccb548532872306247bb413f804a04fc30e85fd245a154c9eb93650bd60bb4939413f804a578491640258b4604fc1c8812301ae1094012840d01de10a42c1842900e610949928a89092a260a2c1c61d09124fec5c692f70f7510360128391084a2f6c1c88425004a10a41ec85a3091210c430e887f2b26048c619833a804b009409f8c57027e0e4401283ed0246123497788bd0b46308ca7b86f0804b04fc1c8842501ae048c30e80250bfa03bca6387b12b9e12240188c33131a1c1c9ef8a5887a750cc38340258b46009409f83910efe160c206868101ae0f4c27486908eff10948c143d3872204fc20683d30912168c29981fb0d02190c012842b084a035c09185830f2e1a42213d2091fdd10361e986430912168c530877f06650f4e1c8842b0c3a191c1698391290a04fa012c3910246168c012864307a61a04206854d0ab655044cc884b181e08fa206c391004a168c244842b0c3a048c2f5840d04761dfc8308264881b0a640fd93d487a7009432184890856187453086850a96155c3f3877f294d0096215861d0c8e009434283d3298a273a1e9c42b0bd653f4194823a804b1f842a980250bd60a6c9ea4391989a4f1c1c843c98b021a421c8c13f092231342d18391072a4fea1c8cb8707420f244789325189a04fc1c8867f0d02312ca9c858107ae109c1e9439187922e1c09f94f7081a0e449f7882c970f0f2462c46f1970e1bc4461870a98b304fc99286c11899315e992923e98a71bc480b4c4d879204fc1f68c3d8922259a5c3d0171186401a44bc9650de2236c2d3870a911f055c770472782ba3fba294c2b31ee10f262fe813f0a5218742d183c90a520e542d1948308350f263408325092223c421d841307925802294c13f0922187461e863d027e23c49eb85290e4e214417687ba8e4f122c5ff8643066914a661e863d0c860e6430e813f0b463134340872718a6223c24888970a521dfc19d4727989a1a042458c3d0c7a187409f85a30922314c5c388970a521c9a62ac0b5017602bc68e4c53989a04fc2488c3d0c7a0c948d7868f08751c9e39381a2989b04fca7b8c4d187a190c24581a301960cca627c283004530f630e813f0bfa191c1698491087623c49ec93d7187a0c949394c3d827e30f4a7b8c4da4de20b22a3c31d0a8d312eadb95389893401c6e7814d1df130f630e813f024e2ffc61e8c470d0a12449f94c478c3a17f41958646988b2aec04d89c2987b04fc30e84910bfa191c1978c172cc630ee614815b184130de7f18f2905663f6a61ac139029e3ee2615c105021a3d3a5edca8908520f6209fd279027d0b6616c8c3690d721ac5ed8c3490d721ac7ca4c198b020f741edc42107b530560a081431b6910367c3840d0d09303675381591ac12fc62c0824097cf3e147a385a71eed29ee2d3910e91470ad415990b4913f0b4c02747b5981a1ed40b4889e8f6b38540b38dfe8bb337fc72982b31c81108e2118f0b1c2a061c7de442388462fc46ff4423830205ec7af441d818e228a09fc423027e1074992842506c2543404880172bb6231a211c3ed083b04fc21184250b461874244848b082610741b08c150676190c615441d8346032c062841c8b4b3a047e4817b1eed107620e83250b46104c8b48035025e3ee475481591ac510762d1841314c24e7c1998be727d220648aa8c28827f04fc992849b25060fb461e413f891612242fe861d0b46169409f8a7b12ce540c1178c3310e60cec19a849b0d0246f461d413f8b46107460a87b5027d1696245861d24fa126c9418c190346153c2ae83a526460cb419293af00a2031412085d92a06168c20988dd0b4a45a23cbc5e90f2e013c0774c439ad2057c7f3413f92ca206409f8c16987b153c2aa95e315532aa44378fee987707fc24584892a0609fc8e683e0986b43cc09e8fcc9867540c14b822e8063031c0184c2f92ca20640b388a511ae169c7c24c2b92ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d43a1925b09e256243314d6b86b243fa2eec5f70bb90f0e04a808f079e503c1e1857900ee0f5a6b4c59b0c513476a658c969a073b847f781391f7120d66da8d1d21e515de2bb88351ace04e469d47278e4e340c879428384220a0c0d94d61a16635847b24d65a4561b04048807709390f6ea40857907b5358615990689abb153c2aa85be82cb0c2c53940858f2602140b2489b913642126accfb11dae05046d44d539a9e126a6a8c109001129ee53d9092912f308444b8c2896d3129c5b44b4b9696363a6a7c54f0aaa0e84af14d099f1205fc78b4bbd9a122ef47fb4d499a3e3e2c0c58f048db7077c0f4904a835706ac36d4d4184d65a5269fc6052ba133960fc81be956f01a4030841a90d3339455b417d82fa39b47b1817b1f8105f64348e1902fa380a469c8d31f1e3fcc0be8f209a7334e469f8f6102f639aa69fc17d0302380269ac001069221fa407c80f1a7d348669a8d3302fa3812422c8451f29203e4078d209a7f203c8054d379a6e3f2a69ec1fb038d226e7659031113636a2130c1e904c134e670b8fbf030e3c3269bd0ed02863bea69ac1811a6534265de8d089a6739bc7e1817b1ec934c688384d5221534a68458e61049a417a361cd2902d61b0a694cfc302ea386a5decbbd11de3c440bc8f089a4f15949b34d258c7e18e42f54d21a02a133c8034d1f82fe061478c4d019f2a38b40c08ff899cb33940b581671ebd33967de81711e152ef60b581671ec9234e99988d28fd344340b88f8286970b346f4429f81620a7c263834a853f0a7c3f4825297474c2c01147e9853e131c8d88135014a1e92352c20d2de9150e7378f6502de3fda14fc29f197d0ba635282a4853f3394263829f092e48ac3f48d010cea43d489f881b14ba0bfc532429f825a131c672829f0fd2125c33a922b2b72150c174808a8fd3181421b80d70e6519d63738bbd097e2e8a2a1c5550a9e335c3f4949b23350ba668b82e91a2e150c33a429f892e48ac14f4a778f3a1cdc3cf92ad2d9d248653b830b061a2482645cc8b061a0c144a44c8b930a0c045954b4599162d147fa49598bea4db2378c6f1060a0c2c527482792b2209c4c040e5860a039214fc26b053d34760aa8fee9a371bbc0484a77930a0c1c53b42e985d22cb22a1c31b0a85345e68d8d1706124a9268dca77149e0c0c4904d17930a0bec59545438c12150a447c233111d08e611c83cf81920f3cabd4d0ba2863dfc221912c9a133e440be8f248fc30b44036476f84d615ec3b782410fc2082c0e1486f90de054c0ab8dd69a0b1eec11d4d038e4e40440a78efe924b24944a6830714a134061d0841299ff0bf458b48a7914e2bc467f8319134d23ae4758a57060a2a5267fcaf1146d23960ae815711c933f606486c099370194b6d4c5b96aa326a3bec4030ef9200618e880096df316c5b74b87970e0f82466cda51aa60acc6c347c3919a1f0a67ac8090fc6292a679d3510bce4ca2678c38f07120d1a637c57318dd33be2de833a99d30c3448c4ce5898e13225c2cb072aca2e1266ed29519b933862f7938e99bb0c8c4f0491b85fe0c0c48d429f8af615541d293df12fa2bb411880612ade1a3c21984350bbe181414f80ee99b75ad44f04cd996aa2f92662c4a316c11336266925e899313246624cd78bfa10ca667c7ad0c893336208840f00d9332e03492ba9993082c0114cc5a022450c2689148997f131c24c4cbda212135c7fc4cb781ae597a266d22f2016135480344c98992405426b914489931324266900a97d72fac5954cb59c52061c7924cb18a9e15542e24caf95065992656cfc31dd205046de4cab9e0237640a69014994f3f446ec81411e0132161e085c497af2f5c591813115a12fae6428bea994b189ca464ad597ca2c9c0988ad499372e0c1fc8bb098b70c6c62d4b4b99362d2c125824f1a352d2e5a58d22993722540a089f393e6092c1278e0c93e7384c1268f9e912b2254762824d1bcd21064f9884116112de60708b2516f20be264ccc8724a5324e2a9854d194a16fa53cc59d2b91261e897914d09f241da434c181030e3c3a174cbeb14f20ba44c3467596562524b298b0c8a8719d43cd917724b6324c64c854310d2248264cca77286a2612649d68b16550ba62f7857304f2081c1744c8b991605c40b78e6c99173d8c0ba8e02991338241268f3a990f0e641ca85c686e700041bf837319f132160988ad899071314ac34c81a25a507c83a4c7f894a4cda371c4a50dc6137a63ac5790b891b8e371933698e70c94b134c6f8ad60222634c0192cf1316e19189dc96df2cfc18b8a2e818301040604b5598b62dbc1fe8b5481cb15940724c6585623b52631d2ff0997132c80384cd227d132e26584d920292f6e8068bdb1efa05bc7434c618aca553c3694c5f8306388a62ec313063e1f0a62dc40316dd31666c1824b049e390a62bc18b031a3822621cf6718864432384ceeb1b7e05047e245498a923b3a0fac1f50e1205f40c08e088e1338740c38f1483eb39c47b3817b1f8906c60d881f486bf1c241af4c4d8036029244bc14110311e963d28896989756544b34c438312062c7384c3b97ce20640bd817d1ce11e963d296f09867442c7bf81871d1128862f79210930757b4af848b7a63a260a443c56b116d217e08688868e8b12f43a247c98ad21f223b2c11914411b7e2b2917881f3) (ReplayFast.packedGroup 6 0x13548754c358f9a1fbe6818c351c1a3af210acc3d06c100ce01982151c72324c8ba92790fdd324e0198c93098a516410a93c70f9a231a649c327066d30ae70386f0912f379471047cd89221c9a2bfc17102d63c1a1e1cfe51ea2059c7d84319a4f210e41c78414842b00cc9898214856f23ac18c8daa842b358c0199175029312446c84033867600cc36383c32d4e131492793ef042a0524a8a8e31003600641b3924f16d64c6ca4c958b0a6e30aa0a4c33b0066031439193c7042a07d419d8033018a0854b538681029246242bf8df482935a9c19d80330d8e493c1e18b6b098a4fbc98d82150a7230aa019c33300660524b53833b249e0f0c5b584c527de085433f8849104a37245ba8dd72a82334c729403382925a9c19d924f07862dac26293ef2636085401982b7249e298498d853716d623cc71e8e5516e90ade15b867f0a72375c44b8e5282935a9c262833b249e0f0c5b593ef042a212466e8b751936052472943c38676493c98d82152d4e16743e680c51aa6393c53c83c31c611f3619996a7042a0cec262924f27de39ac2ce867f1cda29e43e68c93104a375c6e44e6d813a49e46654e6b99ba047c24d809d196138ee1e684129a6b0294b6e80a2842b5a9c19d924f042a2dac26291af06ce4fbcb71931b18d21244ac585371b2254ecb478e53182e30840ae8b9721ed08ae614815f182d0856b5384c5235e0cec927836727de5b8c98d8c6909221674ac5925306ba31a404e822b1996170469a8fe91c76558c10a4c2b9ca6308440c81431855398e0628723278e07d272ac0bf03e9394e336931f2c7534c669891089ca3396c7a8817b1f61354e9418d529c9f0f348d64cdda49e54fc301d27926190c6618c8cdd0616180a724cccb01390d76039835c971315e4b0a4b85970a2e22723c5c50b8e166c29a4e458c024b82720d6e3067536a693c8da8981b035c3dd48c39b9238d48b488c3181938fe0658b749b270cb41b04d639ac6364a71ec8971c6b375471a87089c7708ecb468240806700cc98d833a878747acb6b88b9078538e6062967e92971bc44d283fd0845249698f894b012d226e5b78925113538ce8698f5b030e398a3f7d27f002e38ca3bec8030efa1fba71ac859012e0c4c5284cff802e49fc67f4e33ad6202423d3c46d0f4e11a2716c4ef17a10a8ea7283410545198e40786629c0b381489a4e2b88562eb2203cdc9080e1c22615d0eb211e169c87b48b5985622d2713c029005a3bca712c2b520a5358e6b196af1f29358e09e81531ac5051676b8fb1028a433a6f9d6e31b2336446f98e1982be05746a24e17841a47aa6f9cdb502b63b826b8d58f0b8d252e6f9894b1ea20acc82a4c35986a050c7ca451d8a3a01622bed68f0cd615f474f451d8a3a35c40ac8ebc9c2b43ac6e781471f91384604586f12c75383609e8ea89c0f0ff44d24e058b4e451a4cacecf1fbe05448504099927a253c48880991329361e6c389d298b33164849904b04a23932701c83d1c0301846b24dfd904a37226e9c5512569350e0638dd2981b30340a181471a8537ce4a582b1055e3cca6e9c1e72bc5360693d90ce8ef7114c3bd4d4f82b63b5a602cefd02b2374a3eec0c90fb9229e1da8c048f1b119c23486270f191f8e3d187e3114d33fe05c94f88fc70b043f14ce988ce11a4313836894d715646a749a59b0233fc53540e1850a0382494c5df08d1115e22b85ea86ff24a46f9913306fe445a494c3811bf9209649489a519d105360a68f16880f101c1808307104921067de81471b6d1fbe42088030fde100c99e4dfd86f60e0c88f4df386fa0e1488d4d4b9fca3ec409c8ed6829b3a540a68d4a9b5b3ecc76c81411b593366a6f8df298b7316c66c4df98a32147c50c4df7809210942344df5a9be578a6f5c381059537966f281391c2129766f58a5c94d73604535403d815a00f26f9c20d0afe25cc4be855e9bd723e49ba4de3871e2daa6ebc42f1b99079e06381e7281d375676a8faf0282369a6e4cdc91f71373608f92649b97047ca814dc9982a3b824a9c95315dd33162528cc49b8f12942518ab490eb47ec29f88749b870ff455546b5896a1ad4b774dc19b822d1c2018b909b830ff49d446df8a325a2490786de907f17f441f4777a0e255e483647138e261dda6d2c25d18c1301e1fc96d890772d044d0866d14622bcc41d8c0699b70c2c98f82fd19b62bc45a08da510a92cd630485ef166933a61828ce89b67100c04391352af637426d7c597232d36ae66d830b060a26a2494c9a5125229524d2c30705fa0c2c4a8492b934a0c34185892a9b53024cb6e80948feb14643fa4da58be659f26d1cbcb05822b3a6d0c5ef2d11367ea4a8da89b3b55843264a95a2ea1c9a4d2ca95060e26926ccca6b060e25ba515c2691455257e4af8131125d17c628f85f09b2b181452a4d939fde36d409d8fb89b23375c87981591dfd363e47e95e692530bf418089289b1b527c21c462f8bde18ba6c4c2650fcd046e08d94148def19c437b93a09b0f280c4ff8131137d36165af81311559360e3cd925b0f313606185830514991c3e38795e88feb59a438787c8855b580c15687f49af71c3c2d4460b8df6167c3054d798bce1922220d0ed1eba110487a4d77955e0fec55d40a18ace0282114c359045135d62fe86449adf4bb497585730111198e56a808a89e3)) (q (ReplayFast.packedGroup 6 0x50c62841b38126025430281b32b2a138c38141b3812656540d987ef0473036c3dd41b3906a12446254093962206cc2ce8093018e2bb42bc943a812706cc26282390366167463a823903662c442ce8aed00ca018cae492530126006c00c83672b1508e60d9859d162203245769279012a167411c835d0b3a1f941e0423980e6167409b8c0d092a0a0415485f904720f020d9c1b316220254133827d2bd649e4b6f46a581920f34576426783662c449e38327081106ce04a86050d4a09f458884c7238a124403984332a4e00540d9956b018e099c68d41b396221a943e680d7092201cc04a8605098e09f48e284332a4e005414991ab116e0cec3af95b52b9e0d4407a84f303651f96135956a8d4b2c4403980950c0a124409b91af181a00441408b51086e1f9409486a4963737840ac8d1896232c446b148ad811622b428b88b0962312442b74a8798da55140444a7d813a1712492c5530a9a24942e048b980ae015445c4925ac26171247bc8f303e9222697e8436906b56541b04773a8224fc4a0446f5a20e136c88446df8bde1b7a36dc5b316351a968e2848c8aff4c8404b43d78aae154465b40e18922231a04ac0e1012a17a42ad803305ee0f5caef85530a9a55ac274953900c6019429a85c32dbe1784257857e87af0254a6f83d70aff13a46769665150e0c2c6c743d78aa6584413594ab2d2902560b280e1012a1b1c02483d5a78e231a04ac16500660f5c07093c7012a0f342bf83d50fde4c6c0628723034615242d295fd0d490f56070816500660f540638583065a1fba1eac3d701c202541ea83cd02ca374c64285c70b361fbc927931b0a6915fe1eb80e1012a0f540198165281a45fc3f7931b065a070cad943198db6222204ac0e1063238c404a8fdd2d710c661eb803301c205942bf93c7041a0bdc2f1831911221fbc927931b018a0cb439185390b4a1a9624288dd103230842d3814321ed0c660b28033041a0bdca0686cf04d6178c18c833b26364f5218cd4172b2e5ac458883190b8d05ae680817502d638721ebc3d702ca45f22bfd17f28990f5e07081650066531c12943c18b8a57242bc95ce86bb577c67e820d07810596070857f2cc654ec2c08165092219aa0b2c491006603842bf953b17fe049cb718165064a495c97d41658afe493c1ae8b6b00660384a9d8bff024e059461e96630b020f5c1a480c51c2e4c6c92796e3032e04b492b853925f60cb411e81b50dea1a9404b8c11145a2ebc9ad8b3a8deb12941858c17198229f20b2c0e12a7600cc5ff81271c724c6c92796e30116495c29c92fb2c760cb40b286a5982e0574610416582ca2f8a1aec03301c215fca9d80c51c2e598c36784951fd2166ca9d826b2cc60314039835d1ae254c21aecbff024e5b8c1ae43d7892a0f5a2bfc57f01c24f1c3e68049107a45d4a428427092201a403380610986055c20d8539099a4964045457f80660384248857f0d9e09ac393875f067515feab596b92a7110be6188ca3027632321b2c42f24c903861b280e10afe00cc352924f263638fc08f8b75013a02fc08f80ef050a012417b85a511ba49d424285a70a723a3c40c817b17cd1a961b2857f009234d446343658afe00cc9d28925263615fc019931301c20d948bf83330a93032c1394365a63615fc0cb830f065a2124019857f281a59146c884851b22127c2bf8dc9096224ac4908589274e0ff445140e181c215fc9d28032837f272c4e08473138503862bf80331856038471f811f01de02741428dd305ed038626380330afe503461580e105e60bd441a85e30bce0a1410982710e4630e40d1846b00a64cbc01140e1806615fca06931b249e0cb42a480e1037e31ac34985e30bf60bdc92883650a6a4a1a2a4c47f0232374c3b980fa837f15fc01986a5065a503498d81bf039e168c2588c6b061e23dc9898dd5032e30b49d78dc90072386449588a30db610042a48d37116a16549d38c5507021bd2635d31b187211440668ca5193130b64908dc8985715fc6b1494b80d20da2492c57f06c124766688c1d192e056462848c3985a31aa2bfc4910afd228e6cc830b061a2472440c0cd235120d698d9267066515fe6f9856f90de20d21e1c3c30afe15bc78b4845908a3f2a3bec57b0b3a578c064826c8afb41ac4518f66880f18d46714033880e15f43be8da9006638fc6b1457d8efa101c41e94852dc630348d7849100d215f441288348efb101c024803304d22dd444093c70efa231a440c407006609a45ba877d1ac51f8e2128d5315511df6203803304d22dd4135883d290a30348d7849100d215f420d84cd0de220d22bed4991c89101e0198407186a032c391857d278e0cb40fa4407880e00cc61a832f0afa032c61c8723065a4c6c9278d910efa29840518b6b0a6e37243f184ad11851f8e4a58e528efb101c6c880330afa30d4197832d249e1f8c256955f0e1245a43be8e348fc700cc61a832f0afa375419687090fc63722203c033186a15f4196826b080e56bc6fe4407806609ac61a857d065a101a2becc350066032c61c8723065e0cb498d924f04b6124463481492ad601cc2be826b013e324c5308b6b0a6e074c4928e11187a36ac6158cdb033244d444090c10c5a291a649c033029255ac61a80cb04d6096c248857d18720cbc196931b249e2dac29c8e111a620adc61ed0f321da) (ReplayFast.packedGroup 6 0x49c646738002504a332c00128311946000940e8c6f000431b463580024f6203ec00100f917ae00088508bd300048e245e5800246da2afc0010abd178600085ea875700041d545d5860a5a422e5c09b04121d2a2e1c31d2659161e0e68c228ab70c74b0345538aa2155c2df454d860a0c344a744ef874a12720a6c18b0299088e11187ea89db0c142ea85cb0ba25972274c32128e5011e2ed804689a70d84a86889689a32d0418089a0889f46c4416442f84ee151a203c0ed02550ab62f796890f1e1cdc32885870a320ab427e43cd8a2a2b8a090c0010242486c69243c180024bdc93243739a8e3c7c1da8f1a86970d2c74843718cba1ed2111c22319550d7e3378c0e85d7197446342d99a1205b40b98f0681632ef40588d4911de3c22148caa7127e04bc5cf42678d165acc5f0422382f2063458d8e20843f05e46a44181843e06040c28179031a382a0c0c21f0d863e440c08e28843f087c1118c5f1f15088e0b681771c25087e3618ff683c317dc90841db8bc635e20cfc2371fb905ae187816a820f04b469040ffad2e19ca05cc2bd116902c60b68d1e815709ec175406f84fa1eaa023c617089d00de057874c80630ddc037400183b600c461f8000806300c401b8cc6806302e43328037043e00c42748d15150612946c7403783b600041e68c38800302e40188001069213a4276826700aa011402388b9006e327c6488ca11162232c64781c129be1294473403784ce011401888b900020d2405c80b1184a10f401b810709d222b40f0887f01fe0ea4055804702ae067c20341e18946088a083c267008602ac01888b9008e011405c8001069231e467c810703c20ea443f80ff0c6907861338031017202c4612843d006e014400780910f5100de01888b9008e0dcc02180ab008a00dc05c8001005a31dc6618cf71a1e041c0f0833f09f20d7c34c42678172087c478826705222df460e42918172087c47887a904cf02e41e04223806213a443c88710a2e21b210fc0b91a21076e05880b9843e02e471f8291044602e4133803105b210bc36081da85b3154c2a682d883b752bc0ed808a8523088c10f8267006257641c685e508ca154c3418370843f12ac10f4223884a02e210fc0b9043e047c04e822304ce134a111c0b9043e0f345ba421f8ebe02e413380310aa615342e08ca3084a344c68a8d0d09a22a0a05cc4ef052202e4111832f043d0a4611184ed276210bc27785530a9a16fc14844ef8172088c018924f2bb1134e2a685530b8600c42748cd30cda344c68a8ced17ee0c145bf422384ce134c01885e50aa6153434185c10446344c68a84bd1505134e05c803109de4c6c9a640b98172247210fc99f043d076e6898ca309a2343205cc26703b602e42a9854d09a628a416cc5bf05b1134e13381db085e09ac16c40b9806258bc05c442f819210ba1e6c0312bb9076e13385530a9a17841e684d30b820a440ed8891131d134e01884e90a5e584c677442f84ce35921e6c5530a9a171416cc031195e344c68384d319450a4668a803100020d242f484e918da0aa41488a7e84cf099c018809484cf099c16c832f0bd238fc15242d9892210ba133c69704ce0f3408f809d0ab6099c1e684250a9a154c2e0803119a619b4a5794c50d8e0b622adc267079a00c408f85530a9a13a453e852e879b099c212855b0a9a1d7c19d94c5047a0f3451482d8879b156c2a6823d0aa6170466994a317a22f8c4c0830d07991d7e01884e90a5e249419d42678172099c093875f03b62ffc4c741db8bd213b40ed81c48ebf00c42f482a90129099e24882668dcf53ec19d46c1a98a087a277c0310aa6153427485c50a5d076e0ed82a4885f328c676813d19190d4e1818352879b000465484ef19d5087e4e7800119da3454618821f19650a466768c67052232ca1e0c80b25050b662ad854d047e00041a48a8685ab0b4c68b41db89da07e40e0403183b600c4093809d00620b5471f854d0aa6171416c82d303b617942f484e90bc20f0432342d985aa00c436382d885ab076c018812726fa17a40ed8031219a13b44c782d9054a0aa416a81c085b3263c2a9854d0b8a00c40ed8001069217942ad85e909d213b42f081c526364e4c60d864706560bc4ad5889a8063076c360842f03b61b0421282d90bd200c43f385f9113d0b6663e8a748063076c3608031019252e43f1403183b617942f080310c8e1b0416c82d307990b6636085e50bc200c432382d305b11b060ed84830d82154c916837186e2088a360c267092223c22acc425092d00c60ed8553006248b4111848306e31b9c689403183b600c41b8842f884a15ba1e6c42527950f0602781fb27250dc616c81db00020d242ac842501d62e343d8849a85b3076c2ac94b9084a126a018c3c103b623c424584a903b60e642f285530a9a1784a63950d00621714aa086c10122005ca7482d886bb07ec02741db8bca1784324875f0bca178432480b903b60b4c8ba41dba54210bc94180b9024217942f08645079a528c34b94c5000200b42a9855b0bd2153465d82d3009249fc67f80ab00220bdc1ae86f1018e525c1328c9719ce31c46548cb910ba0dc4a6981db00dd0f361e680c9298e10123afc75f00ca014406687b320351d7e2f285e12cfe19221e0c8c309222afa1aec5530ab615342e2954122a1099e68e94cb18f6))) (q (q (ReplayFast.packedGroup 6 0x90c411885710aa040432e84310559090e1968325065208dc04091990d02090cb12865d10aa0ab422a81012362040c034801f18820d9c1349128855b308c61b870b039a277c4eb89dd13aa13641564269a476407427c81cd217618b44ef424384d255748cf82432b2a2adc0e587ee86e32adc080424390aa46a4b808c2318a613e42944081865a0c94194920b0cba020428595f72d4a007422f8c69118d020604088232afd02060ff832d064a197413482430b0216dcafe80812b16007407d881b0e15090e194841d06e2090a1e4c4510049090e13486230b3e482cac58511003a082c9e882432afe01a440583c901de079a20ec6230b3e07c4afb851106e30e34abf41f183e22bb212bc70f2cd108de19282570c462154312867f0c0e177c194832d061e08dc13582710d2625445a089e1164208140e6859301ee1114366929f272a295407f88b4846f0c9412b862310aa19fc194832d046e14bc1b8869b0b0e2cc21b8c77f133e1bb211bc2570cfa18942ef8325065a0c3caca91b10202215c8b8823684af0c941b8920b0d06152c187832d0a2e096c8a9885513c22c5c6c7825686e310741b845878a321454599441d8d0256540f384912c7a46c20f3c32d10d6364c0cfc89703ce067a11bc86b1b26225c11b80c7167a27845a0882310ae254420e88e122f621f228bc1b324c50dc6192832d0a2e215490583711682024c32e866d2416022c3fb8b0508061c2ca0083970712142a1b8c32d064a145c42a858706e21f6a3fbd43101290dc690594991036104c1b8849124f91f6e2cf8b3d2c4a00945908b2b01ee44122c3c32d064a145c42a80932415145e192832d09ee161c4f089df13b2145ca2f852f0cba314a2c3c4f723320cb432e85868577059c7d14045864a0cb40218041008a418415d88550fb6161c41042bb86520cb4187891d05761fdc9558305108d1fde83082bb106e0104021805500ae210c29a88330a2e314a15dd061060a014402a88e70576255c3fb48e780a2015447389578c021a4c8b882728577082413d8619039a164c22286cd0d964a7c8bb82bb19f60114020938b02f6387a48ec043065a0104213429d9c5e4b0414e488b91161f92222c33506760c3c965443f888a10fc7bd48778ce6040a3e5c02526a9197e31085e08b9b0c848eb935686c72d5c1b18cc516c2197c52d830b0b9a255c48e878922b2462c3e58afb10ee2d8cac88aac90ef0d8c5b08a5b06162d5c662832510ee2d7c04a94770d162d745ad86df168d21de5ab8363198a2d843e389e716ba370447747cb84f2081cb7945cd86c62d8452d830b0b9a2d8c3e58afb14b62d5c1b18b6118fe1e248c584f515591f2e5ab8363198a2d84106875d16ba1b4c3c98b471b821afe3a084bb23e117361b18b6116ae173463f878922b24e1c556465f96ae0d8c6628b610d7e255c32f8b630b9a1e1c57d928b061e2ab45ac86150ad6256232fcb5706c633145b087cb155a4c0457d83050cbe461a3e5c3630f962d8235fcb5706c633145b086bf15f62ab440b87cb8bea2d6235fc9e706c62d841868b57198a1d3430386bf16c617346d746bf93ce0c945569491063a21da2e6c4bd16ad0d8e1b1916312ad0d8ea2f8b5d25562d7c5ab87cb16c615a45c68b590b9a147c304966f04fa0c3c35f8362971b1f2c5b192ab16ae296c04a8307097a43d23e5c7cb28be2d723e5d31915f64aac5af860122e2255c1808b570b4600945ac851f21ee326cafe87cb0346419243bc9e7155a298443b8b5a8b9b2bec5568d850c2a0c5413d92ab16c20c146628345ab060d142e64b7d8c4217aa58dc4c5246909663ac92db0d2a05ec12c48bb8412185c0e688ba9623068c463464b81ee3dec32591b101fa402c7e581691d0915362fe87c088d309fc23444d18a9a13424e3c9cb138a27044e38731137d2bb69e887de915b0b4c4564abf865e20b2512c15f02ae35b250eca1d0d36288c28f8a24950f360c2744a1d943a37e450d4a8384f6269a53fc20f199129f653e8eb91bc2060c74e4a7d94fa37a40b48ea494fb05dc0b68dde94eb17bca2e49cfa18e3f8c0b98f4e933f490c19d498fa64622d645a8446931b462c173495fa78e1e92492d10d1ff205cc7b347c390021f0a10fc657104902c65de821f016117962bd85e488d306ec027424788ca55341238468923b255c9a18a5a91e3183c9ca48ef8b1a3692465cd9d0675230e4af8942917316743be963485b30b647db48b5a47e1e92114c617045122c68d784ee915b09ac19d471f86461c7a3f5d1b10f4905363f5814d19551a9619482f08003000435245b1800216c236dc0010db5059600081648fbb00043ee436580020d923bec0010ef9226e000961887af00041eb40938002024a0d9c0010365115e000845683cf00040f348978002350a448c0011c5522360008dca8ef700043bd487f8002373208dc001023521e60008bac90e30004692486d8002223242ec0011a7d0f3e00083ce90a30004b2f480b8002578a1e4c00107911f9600094148fc700044c647b58002580211ac001046908c60008230878b00041e244e38002138a1adc00106b508be000822e8f67000491947b180025b923bac0010ee91eae00095628f5300047f4478f800256da3afc0012aa11d3600092f68d870004a8146c180024f5a14ac00105291a66000947a8d2f) (ReplayFast.packedGroup 6 0x18740068eec834f280c18e8ac681e33dd485f82b320dd020607d87a680c3390c1598e08801b0204006804506520cb418780610c3a35cc2fe8e2f25820a7408087c10182099401292ab04b606b4175812d034e0c0c07841a792d6069c48741ad84b62ebc51681a7025a0baa0d3c2092bea1d8a0d0c555091e48b2030c32d001a020403081a1098a12c40d38329012a066c0f880ff186d069eb668a1517422eec104809b025e1d2a0d0c65d00c202040068329064a0cb490581a1034e022c3d29235035e2f7450a8be30de24a720d3c65d034248ac209832d101e1e9499193e72c710686138832d116a56142ce95952362079a078d629035a131487a406181e200340408329065a018424f83050da61e248c584f480c30c14b1e806105d604b44cf81a080c358f40818101002e018404f81ac81e30c940df959501e258f40809323236254fc034860281e306dc0df8325001a02040ff80f10952087c33689b3034e297a10fd595043d03c624f959501e20034040827b061e17dc9bc86e511e219b410fc59d2b0a067c8d88d9283ff195c98f826b043d06fe19681bf0cba1e920dfc1b701020034192832d098a19740df842705fe29b44d996eb14cd06fe258826b118e04b4213865705fe0c0c0ce8cdf0b96247a0dbc00d06520c94196865d060a109c0d7d59501fe0a94b129639098a0a045e9859f039646bc4a541ad9fde570c0d0cfb92362109a0cec2ff060623fa04cc67323810206040800d06520cb4187819d01321874ac38097035a35cc01240998102003404c865d035d02660ce920b065a197404c81a1101e06dc3129585156e091a0dbc32d01fe1e920d0c099033a0ca419681a1004a4c9404b922b24c61d3c2f382a5084a318a0d0c65d033a0cb40db40998cba0674040800d06520c94196830f013206840dbd63927ce1e920d0d20b004a4c9404b922b0b3a09ac3a784cb264a48ac3a78adb08de52b491585bf0ac2271c0db8917106228e204cc65d2416096c264880f093e14240df809704d656140d082790bee0bfc1a9963b013106860d08a46837f0fd424f882f060a31820cec0810cae00341948325065a0c3c33f84c50cba067404b8565004a06b40d781ff1246068417f83bd037e43b20d0ca3d034211320ffc65d098a011419680ff098a00944638491099a033c9f586ef082506be62283051cc906b612d93550c9219342f685130a1206b44e18abb2d5a28fa0d6c4cd20ca127c17f92110b1a269a0cec67f008a0ca414e819c8343269c04d8a3a833b0cb40d94081801a0c94187808128be09ac12d89cd04122b1499a86cb22ee0a42040c00d04b60c3c04b808125562734104858d158a026c99a86d10d2a474c3b88ad912a612ec1f7853f0b5a144c12f83cd15d102060408111ad9a2b62040c097001a0ca4196825b061e02042a085610a7614fc2b385630222273456289530976026c99a887b07dd044633584ad1561020612d8081012e2af44e2859901360ff44c84081812e096c04089cd15e608242c6851f0b561d9c36493351589020604b80811396163412d811112b616ba088c9cb0412096c3b386c9266a2b0a040c0970a3e02043e987d7034227040df80250c1a43b48a3900b218617c4abf8111033a0a2c0f282c68343147c4df84bb098a487a040c51f04b616342d5876b0ece1cdc364825b0342082499a8b1b157100360228329064a0cb412d830f001a26ec54e8081154e4aac5528a9f035a2a8c2c685630a3e16ac3b386c924962a6425d809b07fa479c99a41ada5561a4c2ef8516810326ec12d808104d609c4137892d040a15cc0d6849f035e2a942f7865b0f22476499a8a98835f24b40d78a9f146e4d0c18495a2835f187411b41ad810209ac4968a9d094a0c348794081953a26ec12d8aa30b1a020455281af03fe128454b964715362a640d68a9e83ff288486285130a3218b442a914324160f2428541af8bde15944dd858d04b6127c510865b0a2614643c888550e72167c31193392bee0b1449693d1035e2a5c328948881032a8c040849f15462a744dd865d153212ec04d83fd2d323a04b1c8371118d020654e963d004a193428484cc801b0ca41928081044a00340ff82690cba0ab4121cd7304850ab64ee894d14a2587c58942438c3a090a134c08125560c9411281ff167a278459588230cba10c4a9e8b1683ff020402283290c3a07fa121c025160107fe34e8b01073238bc132400d810218740228329065a18149aa8647073200347178d88801b0204194861d0c0a191c9aa822503fe1ee4ab08665064a0cb400693551ae600942148b27163a10941ec80f71606066c1b942378c0a4d54375864702461eb2112c04501020ca430e829c81030ca4192832d010209ac11b8855048656141124257ab2a231a121d20b2d4a131400e810318d20baa112c6230b3a57dc28882250a4e0d9c33486da846f13dc8cc808104d608dc192824313be253c0e6830d20c5090e12184f7233202041358329064a0cb412b81cd0b263f6c82982c104d2081422286cd23f6074431690732646308c79d9243057509a64a3891901ee03fc79d425793a6275c4ea84730e622762121d585010308dc192832d01022154121825b04ae09a425d900484af2c9c045825713ad09a64e98b151626095e2b2825684871a04b128325046e0cb419480812332)) (q (ReplayFast.packedGroup 6 0x43ba22fd0f5083f3c040ac8dd885732cf430e82b9160e01b62fe806d24f10ae6050841f05722a9a20fcc8316790ae659e861d1dda0c3c59080f70c362c5c5958e93083e1c6c34e929f057a117c15c4619ad9a2d021afc5ef08e60d7a308d6cd1641107e28985250a6221521afc4b322b901fe03f92788143107c30880a113aa0d7c4eb84730c322784a3189dd0c5a278c9c089d88c5b0d7c4eb8611083e18644f0946313ba181405089d508e645c40129431120636cc4e846198c32275c252835f01422acc4ea461993ae129439e925b25722762308c0a113aa0d7c4eb8473135212dc0cd86110dc62782308c35f0c56162e04a9234883f02844ea84bf13a5028605089e1083e2c6c4f1441f81422784a2f89d313ba0d7c4eb841f0ff502864eb835f0b16277405089d1095248acb2384b113c6274cb33841f8f3e1ce420f89d88143275c1af858b13ba4cac25084030f221e24617915910aa189c4e987fb13c6167c25d80a08b17275c2c5958513c5162e308879b24b6162a308c35f0ff6274a1afc9df0862278c1af8431064e4aac4f0843113c6275c4e984bd239e1e6c92d910d098e1884241935113b24ae4468849f197a274411396e322f9162e32989d8886310c44ee89d30756275430e89bb01ee17f42f5888b03624b3c42a83bd289110c621883ab0c3a00942c5832b1601162e1d580250b46275c4ea861d26a226ec07b864b0bfa17ac44582871e52004ca9184d7082612a4261443193ae274c1d5858b25be277401289d5086229841a988552af235aa2c5c9d313ae4b7c4ee83fd07560094218861d0bfa441c5808645156e03341d1443187560c3c96f89dd004a27544eb861d13a60ff42c58a610d0a21542a583590c2e454c2fe89e10c8a159428984308c07050c7f545f182ba260a2e5cf8b02863aca2dfc4bd200916de49b81148b5f35041cb95ca8b5b3a049d780fd24de22922cbcdd30a764a1a2c3c5570aa2030c03e457384e209ca1b9d59506e5158e93c81352326003a2b0c60514ed0b8e13d82e2891f0484110406d8b3a15e4776806d0f69003e007848e889b003c22643c9801e0f22123c00f048d15060078a7e85d3003c174453b801e219227cc00f174513ce0078cce853f003c14f44db801e3332265c00f16f113260078b508837003c48640f5801e03d220bc00f09e51016007871680bb003c02e43f7801e54721d7c00f0c210e8e007840486d7003c7784273801e1eb2037c00f00dd094e00787f881c3003cb814093801e1bba048c00f0da9023e00786bc80db003c3464057801e0fda02ac00f075d014e00794ee80a3003c1d14045801e0daa021c00f04a5008e00780228083003c0364015801e105a009cf7b1e52136c7bb4011894a1982007c05300a2068c0498055002609cc19b8051001e004c04780150996014c0d184f9002219fc3a680ef0429004e02084c9002a13e433f868109960144007801300aa1e3c3a680912c890106265801500a601440d180110082010c0229301081203bc29d8726802b024c02880570836014c02881a309f2010402180e1002914ee24884f88a5304dc46344f98c6613e228fc1871e21024e3198092845f08bc1524093812613e602080430f49024e27c8043012618c4263451782e6388a27cc05300a2010402181a3118e010c27c805300a2068c04992df0c3a0044007813705da17aa27cc05300a2068c0208043077200440079477026d13de2ce855e89b33cec836844320e5134e1fe91408997014c0288011001e0104021813716211326029805103460104021882c890321c424044ad906a111a1d5c4c507550b962c582e488cb4fd421a834108c912ae30c87f2891f037c627813688bf09d413b8d950bc111563118b8e84f309e4541444d8c0a0fdc2f0420b8b02082c2af4445860a471c4d744319af613ea20ec30d11dd0fbe2ce87a8879b3a4c18b871922ee33ea1e4c29f2dc608821dec38b27ee191211bc9170606292208ac237022a2a4433b9156846f04542558a90822b26d411b866d0aca022c08a8a53048b26bc4c68788846f08dc549808b022a1e1c529423781160454529859d2c4a291c53784b7136a04bc08a8a5304121d2c04d8a68822b26d404a96cd28aa2a4404584a5033602544088815152612f419185972406405488693a70e760cac19684df218e055408a81e90176091411b437388ce24a4b5f843281030194034806b01010dc61af87c286a71bd47fc42eb9ff2307c7e242d9817e2dd2163c87917e50b161dc959514f90aee7c88fb7029e054c7528d5f2b2a4f1c1dc429185b23e247db959505210ab698188f3053b189433940998132116c991429182ee134a147c48300490a2e262802484d309f444f42658232565407d82810549091e19994830fc108de1c081150d4107fe9e38d6282ab05547ef824703fe23747d480bf16ea08dc84741ff82aa3f7c1238f4703fe124485081551fbe423c0ae815f1d9e1b1c6cd425f8a024fda123d08f2a923ea4aca823782863b3a112c06b03b20d9c19e875483ff428c0c4817f1c9a51f47d441e7aafa17820aac19703fe3d1c46b88db02e6428c9e38d9b02aa079a10fc021295107fe0ff90a302da3ea406d9285032e0cea0ffc1972b2a26542488bde83cf124485041bf81a64f7414796e0836f12a4b3141af8b1a14646bd9668835b) (q (ReplayFast.packedGroup 6 0x1640028ee1278e51f402641f7816e43b401f8f5d0886438c21e837d03ed059e0f2843d016e00fc220810f1cca43b47ae844321c600147708105005200ec0b390af037e40d40bd8fb909223644b3185f9075205540f492f3251a436cb1d8755067a569a0b3c03f02ce3d720f2c03f1eba0b2c0f28e65084e059e0c3816683cb07941bdc0bf2cfd0cfe71c849100990b2e0f180b721da00fc7ae80051dc20414014803b059642bc05b90ed007e3d740028ee1020a11e4396872f0d621aa407c82bf2821078e05b90ed000a0e041be8385084643ac86d90f70d1e0f2c1e38d9082cf0cac86a410b8566002205bc1e3000a3b840b380b7024e2ffc6da815b0215059e01f8f5d1f720cfc0b38fee867f3ee401f8f5d02f64ebc73241e5800a01669e38058836f00a493b80950d56547a085c49121e5001605b80052b2643aa01bd0f70013426c831400583ca02dc5ba80b7021643ccb7186050512002401f8f5d00ca029c06580bf018a05547328db5076e00dc21490db07da0dec31582d3215e04240f48004806f0fd401f8f5d21da30f401b90e323da0d9a086c0c51ac9042e212803f02161244220410b816e10b486d86c71b6a0ed400484a906c5002605b811f03ca043400496e30c0a10cc04e90eb036e36d401f8f5d21da042c86d843d034602fc732833f092243d219fc0a9099e0f9c45341e588c23ee2004c10d21b6078c22890e3067e10ac2f48453007e3d743bd87e3052e40d4857810903ca02dc01f8f5d0076564c36390eb001236d20f1c0b703c6164473241e3a1ea00fcb10410d885204346da843d21da00fc7ae847d03c63ee40bd84591cc9078e013803f1eba042c05b803b2dc6564c8758e3f016a37ac0aa823503c60a6c81a447d816e564c2168c3c88c302dc01f8f5d02f62dd405f8e6488b30b6405b410d8d8e02de086803f1eba3fbc22c856f092202da22dd57308b3059c7dc41f7a5e6436a087c03f084d043601f93c7084d02de01f8f5d1fde05cc87a403f807e3fbc23090f52c5205b47dc92b1133d00feaca803f1dc24f1c05b404d982a3ee201fc04d21d6118487a80031cca02bc01f818d21a900fe01f90ed1dc2043c014804d21d60e0423090f5099e23cc21e832b065a42bc0aa81e9059502de60a847c809b0334391403f8232027423090f52646116487190eb07c60dd4aa4803f08b610f48e0959501ba3b840148681065a055405d863521b602dc388832b215e07dc086804c8d0343d47dc818521a9164605f8c3883ef42bc0ef81e903ca418c84781f7206914868cf90ea88c31484aa484608a431184aca8ee11f723054062872288fb55247dc4235a15e079411a903488c3565461a4235a15e077c0f481ed20c6423c87b96c9046a0a0407582a488470ddc1be90e30686436a0fbc1f728b5098e15987d084bf0b3cacc804e8307116c34b417d8dae098a0a8cee91d2e06246f3413da1a23d440c48e5a82775a840a8815d1fc9036e06d813b02e605dc6a693c71bf504ee2a193c71b79036e7fb8f191ace06249e38e228107020c315813b027a060c784803b01b61b1c5ba8e3f1ab6029c06680bf1f4a009c211817d1a72042c1c0825f087a188423e888d03d20b4c7d5425f810604f406d813b030611840be84c70bfa4d5430e887e82fb2dd405f86c71ab610940be815f1f61036e09d81831e1204f4927931b010618ac7518591278e38e41fb83ab1f5634e406d825f1f761484221873515921bcc159885f1f3e4f447cb425f818a4f1c1d580db249e4c6c1fb8e3914d6193412f849b033e0cca2c8c13b1d46356c0ac8fb08307020c2c8813d827604f4aca8290827b3e2c20493c71ab6054c7d8413b830604f42bb95951ff2059c09d8d4c8b9712145934183827a020c0c18591823217f43d8418383ea02fc5ba81831a76050c6ac4183828e356209ece63278e0a44aca86c70811020e0c1809501064d0407f8591025e2c6454e80f71ea2051c0a1813d1a9a3a5c3638f188b233ec42c893c71ab6054c0ac8f8b05b23a8a2c8c183012a020c07f81f4830711842c885cb03024c6c927811900a632b47e281831bce050469145cb88c24f1c3b285768b230eac9e3870888c356540588b75017e0eae699836986d2060c0bf8dfa86d3384c0c48f088107022c04084b1012a21249a08beb06d256540758c272b2a02049a08beb1c7e1b1c5ba80bf1ca2322c182897d010608ec4b98b2d16460a640dd86d9273a164442a4369812a4d04302884901b61fbc05f967f0e4630e415286e10872179c1408d59233e11ac4208c8b060a0d0c2a096f524f2206a06dc0db0fdd0a466a585cb027a053c75140db81b617f40fa81190f61036e04a80db08c207d206dc6050bc20a0498181f48103589c14883250c4a1314931963d24565b3404085d71bee1bc406d408187560a44262832511620034312926324565b3493786810de2322c302844d0d821dd4039808112e608ec59783688d03036caca89828523131419288b10c4a493cb1c920b06d2552423640db801a0c94148926f1306036c33ed28506750a462098291180219de097881a8ce75b3450a466b8bfa158c2f04669826a003a332c61f0bd51196237935086e70dcc23244bf826a008a023c54701ee12fc1ac80468ca35b04219463388e64402318c605055903863c780e080df4944037462d980a) (ReplayFast.packedGroup 6 0x124421283608147144c409807d25b61d5c07b91d316323a4c585407d8a2614945dc406d8fce0cec412805585b61674005805480b75a4c13a85ea80ab29e4b4a81c901920e8a00ac61d00d9002e0d680150016011619381668017016c0f6803304e2005413592ab098e028c00580450cea01543268573025646c44908feb1cc205a47db4055a64624844c14045931e037a005c00b04e2016c01984c7014607b4057826b2556527c4c18425101e2482005c04500b6131c00580af078e0efc207869906da0844109839f00a90116138826f002a02b4034804500b600cc138826f002a034ca71812b06aa007c0814045815e016c138826f002a527c069864d0b7215cc2d980e900fa07c42498851008a059a0f8c033118d07b600a81ed04e209bc0698cf283db09bc13880ed015b034c05641b18bc606c20f2c59f08a9078e1948abe83bb0c7445d41d9862a1c1209dc13b1b010466208811883930b4c3b741b78b3a35020d2c56516e5059e1998033066905960598260827b15ac2784119818a0f6a087c231079d01860308e5881bf232c40740af84e209bc05780d38912122c02040af8066016c14f401584e2005429580d30aa6357416d8329015e524417882f50bc6179c06f84f3115e12fa057c2d304d602ba069c271002a14ac16d82d30652016c1378033080a16ec2da838f0ebe17f43c58d8d0e1a45d4204405b84e235cc00a852b00b502be955813c813f027c32b810f06120bfc496409f927e2a9c17d8a488067034c197832d006647d40f281b7012900ce05780cb16ea034c197832d00660a8415285f90bce364424886868067034c002809f00662bc45248305146d02be19680cb03460464057410f846e28da069c1dd000a032c197832d16ea05941b8810f1dd6042ca3e815d01a6310c24881a482cb5b340658b7503ba001404f832f065a1c0c0b392fb22fe22fc0f68165188606e457b830b1495059e19780cb16ea1c0cb668005013e0cb40b3892b021606e619189cd061620220dbc32f065a5244945827d193a013a0d2d10b19ea3bfc14690c48327064c18293b2832724b41868aa682a3206c0988c5a815b15cc326409f9c7e0cbc196809f015a524406e91cd0af90376aa48150815b06dc0564033865a5aecad792ab0196068c42b937b006502b604f832f065a42d400280dd013e0764197832d015a078c1468a4f051a064c52b8a6123324cb442a4193851a065c30a9591097a1e8435d81a520d60acc0c9809b1499069612d81c927a247348ce9037003a0694102930303723d9c3568862815b076406e809f065a09ec0f880ad03920892056c0ad2a92050c7e24225851a096c0a18cfb104a0c1437d826b11be2a320f8c09f065e0cb40f140dd813e0cbc19680dd036e00146d581e383e2099405641b7a63618040db40dd813e0cbc19690b4813f032c197832d03c60894002822d2a924c0c00b80dd013e0bcc8298faf1cb20b8412880a0845b0cb419781e3044a08b20f2d3170c3a07943e0422d9c4a3d3a112d1cd2332524453081f798ba1f0a0f6c1db0bc6179c0f2c3af0c8d078e0ec81e3051a00120f1c2af05620cbc19681df0e06524440491cd063a26e49cf95491e75077e189831d014107660ec81dd81961c8a0ecc32d1dd63a6c1978c64837f0c8c18e8af4836f45c43498548815b02b47b34167aa76160a0a8c2f3050a4c0a09ec8250009043e7e281431dd5042e6df81591dd503e609e815102b2039e6de8d2303123532069c88f054102be32e81f4815b0acc83540a981520c14180899c815325341868b3c80b3186c947404d81f60a74080403fa78e103416c8aa8806f188446c4005801202dc00280371cca02bc05480ad21d636d4847803f0a0610d201fc19f0b6a38ea01bd3c7001236d405a8520801302dc876804d021e43ac26790f5070200fc7ae80051dc2034c082803b00b210f4221847321c600dc0738289012a03e4857864d0012042c42540f9809a02dc0879065000a3b8487690eb099e43d419f8c3c801302dc15e81df0012193201bc0b721da00fc7ae80590886438c08790eb070200147708105005200ec3559277006e42bc0df81df03da40d483190f70352141a01bc03f1eba00ec0028ee10052041405b90ed021e43ac1c086ab24ee016422190e3087a0134832832f02aa07ac0ee803680b302dc876804d021e43ac26790f50702419402c8e65007e3d740028ee101a6041401d81b702ce1a9c35786b10e4a03e423d8187058617fa0b3c03f1eba00ec0028ee1020a034c05b90ed009a043c8758381099e43d40db906500b239940738289012a18ac23d872d0d6203e40c382bf0bfd043e02c803f2c46016401f8427009a043c8718389016e43b401f8f5d000a3b8406981050076033444084150af20ea40b3843d08e24bcc1b39579237a436c19e859b044a1d541a7855f00821c0409286af215e039c0f481ed05124b5c84790f7045a50da0b3c10f21c6220406680b721da00fc7ae80051dc2034c082803b03c606dcb3f90af03d207b484785bd21ed043e02c8e65016e43b401f8f5d000a3b84069810500760ddc221818921ea06dc08780cd02ce436c72483a928121dcc35182890e5e0254315847a836f00a49cd862b036d059e1c781d9046a04940204059809a02dc01f8f5d275e3fbc22d9064809b00140f281f702ce))))) (q (q (q (ReplayFast.packedGroup 6 0x73a01ec10d000725f424b8091036a08ec00182ed27aa53f4b4140038392037c048820d2c9a08ec5f8848b0912120c0da94850842214c1558133238218ac09c82df042e18dc2f593db0c76055419d8c392abe02fc053800303e20e2c05c803d11922dfc33a93f9107247f4126806083930724106823b29fa0bc4195820d04760724a7e82f70e8e14720e4c33b01be0834b268973047619340ed81fb05ee06d4aa482ab0386193c01095a7249e0f820dac0df0fce037c169827d0c0a06d41178648836b037c4c9823b05a606f4106964d12fa187c92785330ab2193206fc23b03da4f440da8703041a07242f382f7040656544be926f007206f4144964d05be081c19d811f02aa0c6424b8425085a027492780df0a720dfc70288ed17ce098c8fe403da47a37647c190771d1a448c0138109049a00f44de834d1389081e04b8b7f2479080e0da81ed0e0608ec10681c90bce0bdcb268bf105be4f4419d811f28fa02740aa9053218e430472c824d10522dfa0f6c20d0392179c17b81b51c82081c10681c9036a0cec11d82ab03e2001410181392c9a2fc44b981ed03564d141f6870c83db0834b2681ed185205646104207841a59345f88412840708340e4823b055659344b981fb29d62cdcaea870c83931d340e481b5041a08ec720940d05ee070c2f18067078107260da81c903e300146d381591da907260da8703041a593409c823b055625ccb8281c903db19b404b8859151e52f454286e9136507260da8703047625cc106964d05565c1466c81c91b1e16dc0eec30b000907260da8703047625cc106964d05565c1429780051bb6056478141b584760834a7e82f105ee0cac0d6d2b124de1e920d5d4eb0682143a09cc973064a04e20cecbdb144a260a0b4ce91059a37740b9834a8273495497d40d9a2ea49fc06c82f2801700cc00581b304e204e4aca88b4827304e4019826b2ad6147209cc033001606cc32e83b92b2a00cc3f7412b85760b1409c860281d3002c19c40b5816a296206fc0bb0166373a069c6090ac2599a057c62528c902b618a827b0c2a0d12046c60526161814046854101d610da046c581047a09040de808d0125028e143800e813f44fc8cf8e8c810f0af40b3407d8a22569c286406d9006020a02dc2ff0009016682d9087049a397202ac00b0fcd00563e3809f0a4a4aac96f830f00aa065c289801500b6016442a85a3057202841d48e312cd60cac036830d010e35fc0e68d73102501b6496894900fa1d5c8e98e931289016602c806d094e04bc1828be91202022438984f480db01b4253838680db31bc04485f52df101660368059127e01644188ad880db2854418891280b700541d48055013e4b7c195800b0af629e49e0877d048203340d58c390f810166097827b00b22f741e68ba8802b015404f87c7002a14b496f832b0c3a1674005806d00b62a5a036c7c72556168c00a82b90142144c296807d0ea21d0c92d806d15fe2bf42fa95bd094a06d459493c1128501b602a92df065618742ce800b00b715e402d85c4802b015496f832b0c3a1674005806d0029016613d82090159005600a805925be0c3c955809f0a26149405140ad8b2607340e882592ce9028e13d8209025e59d45bd8b6708162dc200ac05925be0c3c9558015156a2ac455785f50ad604bc6e391e4813f015462392de80b3015496f830f0c3a167400592ab00b226f44e689c5138615e41d085f50ad617142af80cd1872080c9a882792df9016602a92df065618742ce800b00b201b62bc96d70b8a14b402dce2f09b5016602a92df0656167430e92ab13e227ac4f485f50d3e38bc139809d094a09b440b890480ab187400a9585014601641b180ad00aa26f44f680f706b217f444583bd1ee1015605680150f8e561402c8363014601b400592ab00b61f9c19d8055013e246c13d854716f5016e0368209002a561402c83630146187493184b125be0c3c95580af156a2ac42fa856b00b6016400a8aaf2556371a057c2090d66077407b86f916f62dc4225856b0db902b600a958500b20d8c051806d13ca2aac05681dd16990166051806d2b0a016405680af171627dc5cd81dd157502be02c80ad014601b4ac2861d24c6005400580af01a615ec53c88ad1172332c361821481a7241c4b1893103ba25a2056c06d0f8e002c95587e70676015466f82ff05f625ba02cc06d0f8e002c955805909ca15b400287e70676015416a80df033a244c17d89b68147561400a859d00161494b0692cf0b8e0e241b3841500421ffa02cc06d2b0a4b7c187859d00164aac05180ad00b215c4044857b2d2a477428980d3094214f406f8a050a62286206fc39d0caa0824749859909fd034e5688bb5141a07745e74059814601b432a958525be0c3c1038575015e2b445da8a0d26de03dc02c88d5179d02be03692df061e20c2056cae317aa287cb5e86b2814701b400592ab0fce0cec02a808906060bec540406d815a1f1c955800b00da028a056c7c70142561400a92df061e002c54b8afd15f20d8c056852500fa21543ab8759039a0d648e986952b0102b654b836301ee028457c809b0b8e467c66581011c11028e3e392ab0b460ae405095850c3a498c00a92df061e002c2fe85eb111609d40d892cf10aa028c2e3878b0c8a21cc8cf91ad015a293c54e8b19085e2c32056c4a11eae) (ReplayFast.packedGroup 6 0x6ee57183b12c7e29020cec12315ca271456883fd0136131456585ad08e6467c742401195a2048c57285a314c22b740088ae10a5e146455e89c50136134c8cf8e8e80232b440918ae525564d5457183b114822af41fe830b033600420c1ca9f02d70c14002412383061624302819d15c60ec42768a9f04fa048c2f78ae116fa2b2c0b584c115a21e6c3d0819b094a496c3a0937709be1ad44c98269011211bc55880eb0376494425484f8833b4aac5708ad1097a599c3d0874128625b44558418395a229040c18ae32556162a0c1c4bd0336159418584a50cc20ff455e412382461e248ac8ad1211227120b5cacb2dde2b42091d689094a2b42064c089061a35ba035c007019201ac0058dd303060b44203406b84fa001c00585c700d6032402a812304fa001c6e982f70b8e32c42bd95c9219625cc864859b2b1e01cc29a958d071a106a091c007022e09f400585c700d6374c17b81230b36149c2e280410af2573c93780d08247001c064805504fa002c6e982f70b8e181429a8393071a10cc9dd95950bc218a42488466822f001c0058dd3064a4722035c06b00c6045c15340c9800e002c064842500aa32c424b827d000e048c2e386050bd222f208bc04106d60d72064c00b190e015413e80070b8e0a94153812900824c94a348c988187053c0b440078192030c003827d01fe045c15282a9059e05ac14f819d2bd650340e0419daae605be24887a482d700cc19585972391045eac9919f018603fc06484c70f49033e16882cf0081032613e83250eba4d040b387d929061574168804119e2105a061c27d0192045c067816b019a030c17b81cb03661e920b5c11704fa05ac04e825e82d7045c13e80cf05ee072c302800700820e3c1c48467092210ca067c11704fa1574109820d042205bc067816b00820704678804f0552008c19480d7268105be13e85570aa2045c0b7819d03da0334195804106ba4a1a0f6c27d0c0a43f431385570aa2067406486e7250d06761cb85c082df045c04e8336822f0b440b3816f0b0e0bbc1688703022e047c463416f84fa05bc9e882d1009d05be13e818305ee001c1688703023e33bc19d8ec90d320d6c0b7418384fa0bdc95881170e0505be24a84668193032416b8703023e0152064c2d30192001c139864c8193033402a400784fa0324994839504fa03241528129055207e402080cd000e181424685e903061e92064c39504fa1814091816f084a07b40208007019a032454485e9030606720f6c27d2b26097a0b7d59300a905ae0fe87d4818f07fc463402d82d60baa015c207004e00a40638d451c4e181401583d106a210dc93c922b00e6113402b8453054a1c9c1698888805700ac4338029018e009c6a28e271166502c77c83fb110900ae433802b005a518c46084a715d5031e00280c70f7e0c340fd40c78056031c10381ed005a05bc9bd88a91182330424f80330add081e4028005061607eeb6688c0818f07b40fd81ed02de031c002804f04fa213c182830111824dec3df40c78c0a031c2fc8233053247ac7ee800505ee12bc64541ed805600b40f68207053640ec002829b085a41040a581571f323f5c195885a840f07b48ba804901460f520f6c02b004e35f414d802d1b8a10b40519175155105be0b781ed040d07ee9e386c70092231c3d29485107a025424881db037238ba0b7c1ed004e00ac6be80491e5e1b1c9e38fd702de38da0f6c1ed004e00b46e2833b085207ec9ae935f113a527c8b787bc83f7009c0168dc50852047c0158d7d0532022c1f4839303f614d443680eb0a0a54bc13287bd1139081e01382ab0092081c6c58da71aae0acc4154207840e1b1c10f808b012a086c4e7421f885a10a458081db0371086e40282c11055081e013802d1b8a07b6363833a83732df430e829e824b565443540a3824a028a0dac21f0d1d061626a8dd082b70f9c1f18e6681bf0da40c5818d030a37ba06cc62d1dba056c6d840a397fe027401980a301b2171c06f81b5037218fc0f64203892208820f6d6e3181506e604a80de836b190c04a40df814607b4019832b2492171c10081b501b25b8c16e954901bd028e0f680d92dc60cac988954901464d940dc837101f106e619580d92dc607b498892ab2a92028c9b28033007a06e206fd2ab0371028e988931b01b25b8c19580330406027405181f12622080c06c96e30656037c98b8033013a12444c58643086d037e195949119ca4c4498d80df01b24aac0f696e3006600140aa8761021631644958321120106e600280f9037224aa051d1af0922262c051848084070364aa4931b255607b4b71832b0066081c10d82252922037c6728485040508966348491039e3394101421ba556081c04b823b12e64f44ad58d9f03e22dbc2488d4f1b75081e98a931f03e35244b2241eda8fa036206ec9f31f49036671c80dd03da0cac01980d9000a209411d93d11b5607c405f8c5881bb07c405f931b05ba07b41958033000a081c06e81f4840f20946d5823b12e64f44ad582b7169507c698d82dd03da0cac0198207043600140f8897322fe56ac15b8708843751c493f4207806608ec00281f183da0cac0f84203812e367c79682030436243c44a815b20b9080e8428f3d056a41120dcc321037107c641280dd117e07d20f6d2ab262106d64b996950a76572a06fc32b2922)) (q (ReplayFast.packedGroup 6 0xbcc8848f7b02e2061c805947d1d090e362f38362856f021c3128025056e025a0ebc33728fa3162043c38d064a06041c68325010e188c31291b12922075c2529686871b0c94a2a84910bce0bca043c38d0cfe19ec13c85df07a2021c07b83b287a318741e8831d05950f461c685e704f21874312847307a2516403d80f70ea60fb47bd43d18cfe059a1c6d477064a09e430e86250bbe12dc07b819b071a0c7414e82cb004a11cc7bc82ad20110e362ef8f65055a3fda18fd5fb1e6909e631285e704f20c7c4b88363864a4bea13cc2790c46187431286070bce0c9497d82b7063e086c4bc897512ee2424199c5190aca59a40d781cd240213f43c084d50c5d0c7e13c830d00090ade30e8117066509e630e862505d60c7c13c85f3071a0adc1558333812a51da15bc6230c4a0adc1a2861d05d61de4199431f8c4a179c19292fb04b2188c15b83450c3a0bac19981170fea0aaa147c261152d098e1408e5e84c3098458480a1063e185457c859504c62bf4903879b24b6194c57f426184c22bf2023c1cd0b26011a130c261160a0a3c1b18473152e192c1478363152e03dc25b93231f060a3c0128b0304c20fb40d943b38d1242d42718f6684c30054130428fab0a09865818afd15f2168c1fe84130142026c74085ad24de58e209fc28f26a9032e5ba8065023e032c24640d59cf206247b440cb884a2dd406280cd08520f6421580cb01aa22441d98a450fc600142008943060a098206acb750bce10ac06a84250852187426380cd018a0f6405f95b92a021e5c1d982711692129409f43cd973a2f645088547176d0ac60c48516855f380407740e7a922073c15790d121223584073821d04350abe1e582b11eb23d1479c8f4d043a0abc10d42b1830e392c72b8e61043a0ac410d43cb9aaa061c6954041873204a402043c1853209ec154406f84fa01ba1dfd6cd10c1064eb668192876f5b3426843b5ad9a20921d8d6cd17090eaeb668daa87535b344d243a3ad9a301a1ced6cd12a50e5eb6688ea872b5b344954393ad9a228a1c7d6cd10750e36b668da287135b345f54387ad9a322a1c2d6cd14c902a6b6680a886ff5b34490437dad9a2e5a1bbd6cd11f90daeb6686f086d35b343d7435fad9a5b1a1aed6cd263d0d6eb669314869f5b345ea434dad9a2ba21a5d6cd154d0d16b668ace867f5b345134335ad9a26da199d6cd14150cb6b668b16862b5b345ca42fbad9a268217ad6cd17650baeb668bca85b75b345f142d7ad9a2f7216ad6cd13990b46b668ac4859f5b3457b42cdad9a2bca165d6cd14610b16b668c1285835b345d042bfad9a2ea215dd6cd14010ae6b668a34856f5b345e242abad9a2f1a154d6cd15dd0a9eb668bae853b5b34516429bad9a304214cd6cd16790a36b668c0284f35b345384271ad9a2d4a137d6cd170109b6b6689f084d75b345314263ad9a2c1a130d6cd12c1097eb66891284b35b344bd4241ad9a261211fd6cd12a108d6b668996830349d4592849b05f20e941d38285004502c60c080b1066e46fc00b928502cd08ce08f86c726fa593203acdd300ea53b201fd47d007d086e49a80898436022431282332c6e24ea119c23304375b3449f821b0f36496c252823484372504844890081130224119893a8113086cb668933127e022449784a126561e4c3a084b715650226498922b011215e4315859d0c4649e43d5933b012a0d4422640899266086c23989390e62022211ec79b24b608d211bd359046b4ae40444233ad9a24c41fe893f04661afc3c94233ad9a24fc2b28233122e12944d7865b125a17bc3e2893c84675b34390893e84630ed41b1422f8042006422640c9904e03244aa83fd12b908b63a2867482b7179c31d82a4823b04743f240dd901a056c73483eb21f102be05780dc844b5ac40668cee843f1bf407b84b7025e066ca16421b802a24f2108c82d24de309a103c59f00f907fe1c9956683fb04b4aa141fb860a4eaa081c03300790406080810300ce007c00e81cf00f907e6aca870883db07b43f4901483db062c0bc8f2883cf36f46db84cf1b7107067728ee3099e3ba20ddc55703de34bc11f4107820e0eac28f8e1a833b04a432188bc81ab03540f34183a60619f2091c09b16250326201884c815f27cc7cd82511c1d027e0c180c9013e2b2c0088adf015e2b440cd830d0616022452095eb0e9a2af4096860716762712064cad1013e2b2c0088adf01922ac425093990f221e243c9871d22b21d0409180af815e2b92091d2f91579032604f8acb095248ac2b1964709622df455e8ae5094a1bdc570409f813e2b8c56880c915ca129425a861302462b842f789c91565048e04f8ae315a2032457281230f0e2a7a091c01115be027c57180c9001610f4002830d0616022452087e7098e00f2064c123013e2b8c568801115be0054570860d08e60324ad881b707ea144c31787830e8206ea064c09f15c6004456f801515c217bc0f68513033a0fd40e0873d24b603220f6c09f15c631bc56884730c1a129453a41c195a2004456f801515c211cc09181bb813e2b8c25284dc833b004456f801515c2027c5718ad124da2ac41af8abc824712dc568409fa556004456f94630b1500465688011138a2af41fe84bb0136027a008c12315ca0a2c258812315ca004419289c5153e0674955935503750676570819d1579) (q (ReplayFast.packedGroup 6 0x9ca28822d264600ec0658703024e068c06280bf2636493c019802900420e94adc84ef08420d1c1c593db0c3e0bb40ef80e680530fb40139451045a049c0d180c5017e4c6c927809d0066543c0208637133200a2020c66900a100a6a28822d0076032c3818033024e18dc9ed85c70052000c1ad402980660754118402787da17f409381a3018a02fc04e80330076010463491af2456543c013869f002a009430e8637012e1a0c96681e504ea25cc04480a9269208c45bf83cd048a4fe2013c22d0082325409381a3017e46bc04e950f113248ac09683ed0c56031405380cb00760264013816d218e3c046ec912f006a2d5405c81e9005205640ec80b4804f032c04c802707960c9c6de4027913218ac065803b004e02ec05b80d902b23b4c77b8ef506ea059206cc0d921c242b4873842106ea07a411791d481773a640ac8f58816f04240828ed2813300cc7668d9702b2422a026d10d1d1a061c7c1404187da049c0d180c50196126424e81a1045a329a01dcc3f007608141f6403b81460b4c302812726fa010419580b7009a026401d8a61263a4ebc62c403b900200ea04cd37326824c740eb403b824e4df40aa85c7220e443c53d809901760e0c0f580971ece00ec9be815501e62ffc1648dbe809b055430285c7009a042c883910f14f6026405d838303d6025c3f687f11ece03cc923410b8c0a0dc49a0827d0bd2115ca3e8797137e0c840d3404d8c0a049c530804d275e28748878f85030e3a3a029c28f060a0ec2020c2010732049c0298643033a0ebc195804127d20b74149800514c2189c14a8a8b080208ec0858139043501061008041024e190c1cc819d075e0cacaa98cb10232014c2cb8155000a593416e91c9077e0e1c0c981f7220e36fc10e836907f2230a118cd291cc2439c87083e513f908be7ac90e721b236c407b82308373179c31d81b8842f00ec013810902c9081616980a281c31d346b480e083db0b4c0b341738e9a48ac3358094815b129418280ac82db44fc0f6900702e63ddc0b694f31f9107b661c80bf1d024c8c1c841df847625cca4941dd83da24920dfc491108904e619083be822f008c07584c8822b590c07e926f275e234a072c6df10a902ae32e93c70475027e14984c6810b081405580e5010a027c0df831d0116066c25281dd000a0c2c08a86052bd609f40968bfd25721e443c492010d6e04e4ace811726d230220eec4a503360c742c6947325ea08dc3ce87a10bda17442fb85f50b4e4a7c35d81150dd209fc13e811726d22fba0dfc0e5010a027c10280ab058a18540df95eb025a022c0cd8b3b05e906fe07282c5040a02ac12d808b012a00f42df40e5810a027c18e80ab040a096c0729301064a022c04a803d03363fdc25d82f481cb02ac10293010156027c0428205022a0c2c18e825b011602540cd803d064a3f9204fc0ab010a081412d82cd013e4c04192808b012a04540cd803d061609e204fc2cd0aca16340df8af503ba0454af5812d0266027c03785f50c0e58acad0879b24b64ae40ab8b3b158502ae04281df0f460c9c10b80ab059a039457a40ab825e08242c680ab08321bfc1628795060a4bb45fe42178c322d0c552808b28e61e843a084bd094a5b4488584a904c1077e0ef816b0116129410b87890479085e0ef808b094a066c0b5821704aa045a10bd24b042e02140ef816b154a022c2c68625045e0adc12681cd10aa562c58a835709760ff41f842b781162a9418e8b1524961b242c6809b097647a210bc21703bd09fe18e80f7096e5814493421783ba04520efc0850c320b3404586b905e904e607b84b7031d0216165820504b6077c10b9301064a022c04a811522fe04e4252819b18fe0c2c096808483bf272c16580a10aca077c13d94292d3509e612d8fe5049e092c7108fd9278e2fea12acb1507fa12cc270873d24b608f695c8b32840b081412a89a305f6022c2528911047a422212ac08b040a0bec12a80090e9a045463f879312da1d0459c42558116081417d85651222253c222821a837f266c0df8a32842f28cc1658a871395081610b8005061a0b3416582c504ba08142e682f4842f095416f827f011615a410b85a304f2188c1808245071d09e612a827f011615a41808279094a11144ad841c84f3095416f827f040a09742b482170b460b341c783110c160b8a12ac27f04f2022c15b8b1500121d3412a42b784ba15a417287670d921da492d82b726a60b3215bc30d13e9095608a808b04aa0af404a868a84ab081412e856905ca026c3b4876724b61b2428d82b704a90af62b482f515862e9c18689f52472156a15bc31d059909fe165808b0ad20c344fa87930e820b2c0458b3913fd09e6006832502aa097416580a10606001208bc08b14120bac08b878923160b9c58f87930e8245648448bcd05d609e43368b39172509e60049464846f12f49d3411785d6129495c8bc081eb0a0413f8057068603d2088d0111542442a044c2ab012e0a741538047051900b6227802c810f23dc01640098c3a002404580870bde188c2f3832506c6515404a8117000a059c18682bd126a25fc4c087791215021e00486250c4609e42f3832502220b5c1789331063e19ca004c009056e0c941d94009810e0e3404482790c3a11cc166830d094a08dc3c98741096e47c456183ff00110ece31293310bce) (ReplayFast.packedGroup 6 0x22424e83a104de3a4c14e4089853a04b416d80430536025c30a82a703362cea021c0bb0086131414e8097063a0c945f09245054d010e15482ab00860a6c16d84b701320c9453080888133030414c404381320aac021829c81330aac260861b053a4e143cd917706420a641e0812f19f5010e04c812d0086036624280908133130430d93850f421aec19080f701320652060c097055604bc14e820901321d2a05dc09705320a7415386b905b5017e05d805f1cc205d486840bb9fca38840c68fea810f00340b3405f82f25962016c703064d0036019800d0027358c9e382570fdd0036019800d0a3a1c9ca0e849124550036921800d065200cc009802d00be12442b7829f0bf21c1ca42405fab2a1e92016d59501ae490c00280330f7605bc43740138066490c009800510de56540b74013865217e403980d7026e1c1c1578d730129004653092df0c3a589c0088013004a281c5e18acd01fa170a009c61d00264d44b13936501b208449d780872dc6080a009c0332c4e00b2008c0e7002602ec530876d0b86004c008835901ce18749a88a3b000a0c2c168401181ce29843b680c10026017c05d962726ca004407990ff20da092c12881550cba39f2079c0e70c3a29843b680c10026017c05d96270d0a155cabc94e727ee0ef462c864d0332178c01986a50a2a0d4c55e8311161d004625883fd0212145400881cd0eed0306073861d14c21db400980bb2c4e4b7c060810506b22b040e685fd01e62c02060c61d14c2589c0604105a0da073404b40fdacd64c7434e40e7ac4e18740b38641023a009c1084013ac4e004c073819d02cd039eb1380130c3a298496f8025174a0a34237805f01764d9425888e3150a17dc8ae8b77051a238c5428bed15ce15ac1d6866b10a9004e30e85fd0c8a144c58080e700be02ecb1386850b0a4b7c530935101fa046c082824b02aa142401984cd0026127c15a8ae7069a078452140fd8c7e03ce08d876d09b1039e02f80bb2c4e1874342855726ca2984abc94e706de4fdc1de80210c9a178ca508c5900661a941a984cd000a215417081be80bf589c30e8a610182298402f80bb01e6039c87f40f3ac4e298496f805f17b200945cd80bb0136039c8848e71088603f47b340e7863a2b4a02fc0bb0c3a1a142c2936509624b7c530805f05b60b041ac80e721fe03cc2898ec30eae47ec8e9876b0f92090408885ab0a7e0fcc128810a8223152c125824f20da39f49e381ba81e744c428a834e81cf589c96f82db004a2984a73836f27ee008432694a1069e14540cc405fac4e1874530805f01834fdc073405f80be127c060854d0c3a17f42478644818303cc05d96270c3a4b7c5308025173a0d6487f91310c7a06741cc8e2f0182042eb35906c81e702ecb13861d0d0a4b7c530851301e60d6407390ff02161a74012861d0a26039c32081290f16030483681f303de18d481e8e2d22290306125825102aa030473e410b8a2618746ba40e78f160db202fc0bb2c4e4b7c530805f2216039c28980f306b244b4a73836f07163a24010864d04a2528483a40e7a2964fdc896835901cd017e05d96270c3a4d9425892df14c212a4693805f0bfa0ef408580e781ce1d4492d92b91731042e209861706b23b0c89387510eae496c395865b0b9e17dc224846514b9017e96f84a91a4e589c30e93650962144c07983590216009428a864516ca17b4944805e82174b7c30e962701e6144c05d93651aea0d64530838b21fe0c5c2e540f3973a14545cc40e783a22aea05dc0e70c3a02ec342854b0aaa19cc5308a0f13ee03cc76187510e86496c9b284b106b21d5c8e9805f13d216142b291fb0ed616a41fa8a0d257217d4394942281e7145450640bbac4e039c012861d0d0a16149b284b114c202ec05080f30216044441f810882230ff419f89b105fe20fc47d410bac4e1f2c073410987fa08a443a8ec281e7187405d80a12c4e039c342858514c227ec07987cb135504163c290fe81e70094079861709ce0aec2b2861d2a6a17743c8920109f617f4445843e81e714544fc40bb81ce589c30e86850aae4d94530810506be0aec1fe80bb092203cc251866b04d90416073861d094a04143358828820b039c30e93652c4e009434285550aae4b7c5308105092202ee17c96970175041689d8ab72af2551c68540bb810e4ebc05d40f3a25a55e489d40e7ac4e4d9496f8a11053a039c0508485030249bc2528111192a30ca073c2df0c3a4b7c4fe8a6114460d64b1385fd077a15fc87f40d9a8b2064205dd19f24de21a205cc39d063a0a7433983fd057502de0a28ee702863f0205ad67f02cd02c625e839480b30c8418e891480a3490c19b40419eb243440b88fea806f178c19c81db006e009a016c65d005900a601980b12486174a013c03b004e131c014832502cd00a61f68027098e187401d869f0c6e06c400a8025012e4c8c25881270346031405f931b013a032c01981970afe00a412980510082306437540518bb201440918059060a026604d82a680a30284503829d01ee0c147aa4041903604bc020805113fa0fe450840518ec61bf435d91952d86063a020cb4f13de07ec137402987da009c2638015004a187401d869f0c6e06c404b85fd2646049c0d180c5013a032c143835d09d6003c93c8dd5005219dc6d640299e0e0acc7ce402787da)))) (q (q (ReplayFast.packedGroup 6 0x2cba088c5a32b59042eae58010820b3bb400841018b4653aa07ed481002103ce2d1940a81e3168c97440e7a4c60042071c5a30a6d036e2ce801081b315ec00840c98af20042060c5a30a7102b62d1852e8153171c008405980b2086a052c0a5015212f433940a98f321e248ac84bd09d2270a052c01f012f285c25d8a0281131d3404a401f8112007c0048325012a1a1a03ec32b004e1922020c63f0081016e0c582b0808f002c8ee4043898a099a020c6390241004603e804700220104915801f0129010602d80410086004433685ef012e02b4593405b8082010c008866d0bde02a404b805b014a2c74056c27b06265a6a052c09701ee00443368473008e12a4054927923623dfc7bd9325004e4dac5d58f2880fb02a425c804680b7011c91584b100b600240b94047808e02a407e80430082004433685ef00fa196c3c987410f12462c04b84f516fe2acc58e407d808e03f40208043002219b42f780970baa2c9a02dc0110086010433685ef094a196c3c987410f12456405480972b222acc5e440478022010c02382df16fe010433680a90bde1294b7684a5156637048f84047802202a404b804717ca00243a68a7304ee0c9404a868b0799011e16f8b7f00820044336809700860c8407e8ce08083010c0d280050152010c2b58bbf012e03dc93c91b1095219647bf401f80121d32008c0110152022400f80d9197d007e023861f002204d404b80a92362022400f82df16fe0104006805b004e493c98d832b2dc6538c1e481d50c9a546c2548485036a0724aaf881d019203c202dc041001a004402385e70112187c0b081330152007c2fe82df16fe016c242833b0c7649fc438931d087245bc4c3405b83720cea020c011008e025c05491b10112007c16f8b7f00b6010424281b902cd016e02385e700224bec00f9491038a022416f8b7f0152025c01980272dc654ec02d83c8808f0044044801f0bfa0b7c5bf80a9012e19ac2f582ed008e00cc013931b10fe598c21c8645079207c40da805b890a207402c87fc808f00442f582ed012e02a48d88089003e0b7c5bf8047090a010602080c10642036c0a98ff6808f00442f582ed0cd602a48d88089003e0f2444880fd12ce4f1c5a2401f80221d3430f80090152025c0218161003e2f245db8321094a45945df401f80221d34004861f02c2025c13493d10152264ca4f82df16fe010c07b801f17ca28bc25281cd1efe121479c401f812e00443a680090c3e05840218321003e284425291651435007e008874d0c3e163c30382df16fe025c19086790f3a4a7c3cf920101ee00240b0826927a202a44c9949f05a60a2431581cd03a212ac3a48f391e620de42ed8485090e1edc65f8f7f24e2135c0fe4011815a010c00882d3003e10c402d89b2803f038c00882d3015a025c30e80a9163a2c4c2fe85eb008e13ac0d8820710a9004605680970c3a02a40088b1d162602842fe85eb1602011c43b81b1004e21542cf807d0036007c0528528802302b404b8011061e02a402180e3140e02ec50840e3812e09ec0738097015202b430e8bb701ee004400681550bd60f340d880e281cf02a402180e701e62e42073c043012e02b4008830f0175038e2cf810100fa313464440ad812e010c0568b7f167e2c9c9c3879b24b6129495c80e6815b025c5b780a9008602b45e48be50177087c27a40ad96de02a402180ad176e130450940ad812e02b402140a9812e041408580a90176158c5be804324f204d409983a1095205cc04a85df0c4e114c22e800509f20584297830d0b4222dc1058c81094a260205dc10b020a02ec07e80950e9a0a4c242845d02c222dc2978c808177042c05d8485044d02ee2fe86210906042c1638341090a335a054c097015204145b7810b0962010c05d875b0f421d040718305164e206c8f840e3822202ee05d86210bd609d40828b6f00862f945c18bb1167e1f3c252819b060a04bc8c381630df6038c38a83bb29c9044605d84830c4217f43228513020a2dbc08584b100861d6c3cd813d01cf010c598878717a102a604b80bb090618842fe86450a26042c2588105008649e425486c10442335caca83490ca211ac28088510b0202a444380e717f102ee0828b6f008619b42f780bb167e1f3c08840bb820a042c3368ad5008612c405d81310f36199c598411184f65a6a085d22b020a010c209810b08de120c336935b0bde044416f8b7f227e316c19080fd19c227248b08d26822319b42098ad50222054489f4111897a2fd2085d22b082604141b9849f0216207cb4f84670cda05841ab81111162198c9278ce88223104c02182df16fe44fc62d832119c248642b881cd13dd042e9158373093e104c08280432b2a0444336810b05be2dfc89f8c5b064233848868d272692003401e880e82175654088922b0826198caa4810b0939044691582a282170e9c91580332a2e00144be80a882134ac40b3410598e6131410c40fd808612945b440f3833612ec0fd40bb8cda4e7418d80ba81cf010c56b8b3081834cfc0214087810e0cea05dcb1316fe19c204cc58107ba378c1ef4089864a0042021c2db008612ec153404380860a6c15380970c2a022409682db03362cec14e408981120a9c16d8043053602ec242849b22fa0e6c1d180970c2a1c7c14e408980860a6c1538595012e151416d879f0e3a) (ReplayFast.packedGroup 6 0xbcc142830f00ae016407e8309078603ec94280bc80a30c3c0618051061e04243a980c38186007c0028057061e028c186928b00b1030e1878166817b04a419840af840a059a055c129290e5a04a4b80ab042a07b407740ab80125654111405780ae0ae418e82ce814f002c0d9832b2cfe4724b58407fa6be0654326406faa920132036c6210e9901a660b80a880b730340019538809b013462b8e7103123d9a02bc32306420b52027cdc3155d006e09283d51551004619781b28013016c00840018036000433f86230c4a002430e85e7005e007493791b10f4a002c195924f26360a94ac9817480370004311861d0bce006c0279279001605940b987d9249e39240ba404f809e12440b2404f80020024a9f801b0bbe036c027843701d6015c064885080af006c00085df009e10dc0758433001218741aa924f02e61cca027c0010c4a1874013817302c9006e0008009005d000605586050e9a094c00d8001009e175c24d849d10ba015c43684250f8205cc16c803316ea4c6c3638045014e1f7c4038039000a0edc1c3819300d211dc23a88ab058649ac0aa840102f901a646681471f423eb41598f0c80af181421c8027002a05ca027c01b0c0a015c027811f01ce131424880cb27fd015e00086050bc20a04129874d00ae03b407396fb0f760f5c0b9869d0236062c0c780d080af006c302804f809e10ea000c01b0c0a178414b843b08720004027c49101cd000601d80db0bae0d840ce8001033e02a200dc6050bc2094c027801b09361274216842100ae01a4169817280d30cac0824057893a18143e081730542392498d8121038d006e30285e1009e1d3400d91af0d1d006e30285e1009e036c341805700360d54927878b02e5015e30285e105021d3409b404f81ea01fc0d8402985f215442ab889a80470cac132401d893a030c06780bd074e13bc98d8033249e2db40488499005e094c1e2805700461e34318946908c61884aca8069003a074c1b8832700da03740f381c11b0e05040574023812200bc1d38b6d249e00cc05e84ef06ce23cc02b85550aba00a4131832b00460584027806f0352058a067c0cf09321094061803b05d1030e22395950fdd01a6aca80fb238201a406180cf812200ba061c605135a10e205ec54f0aba15543ee83a1199602742564015802a1f2c055c01f005d016e086805b1bf605dc78c402981be041a008c0cf0a85000e06180290962003400193c7017a0834043801101560ee2008c011017a021cb58802909624ac445a40c3817a00a4258801122fe28ac91f85d2817b00a425881028053004404a80bd001a00a205ec011012a00f400193c70256380c80a80bd0186260a05ece01039502b68ba8e4080f717c45ed406f933220640bf8be6802308348e495eb001a04cc03781830022043c05e8491027a189c03d80ad09860df4629413dabd608348e4800d0266060c08780bd024f007c26340bd916a1e9405e8002821f0044af5813300de04d410691c9001a007c195803d0e061c1c2348491023e1b1cac993d112e62fc408780270c5206ac9ff410f800a1b64056822a802357ac099806f041a4724006801f01b200440038127015201ac31381bd249e14d207ec80914960c744dc40cf8b9232d2022c02f00160364927931b031a033c71c8045054206d407e810e819f0634017924f02b2083c09e80cd019e13248d79279082904f6005897302790636005811f037202742ab813c81574f949424097a8f2025a02fc05f06160c1c12f405f91fe0c3419a402f80be028c98d924f005e011404a8005076a02ac1cb920b0a6a068a055c0ab0cde0c9a017c05f000a0dac927802f28fa0eac1d4816f2a7905e653d80a8815702ac02f406789220884113802680bf019c017817900be0dac0cd818d24860eac98383a8831b019c19b4179805e124454a8086829b002c19b405f80be5bec4ed93c701ae0532033c02f00ce05e410a9175010d05e60178c0d0f9a019e01780670472257a033c067005e5bec0a9c0d70a39019e006851d005e31a4024883d1306019cb2283b4821b016c0bc818d1be103869e680a88157028c0b3402f800a02ac01780a301c20254022c015008903f606d804481c30ea41b584bb005e0eac9d7809b1c36051c0868d2a805f0ed405580e10242036c00a81a3233e021c0d281bb040200bc0b983b881570ea41b584bb24f202acb68873f0e3a3a4c1d540e1864e054a055c28f060a0bf4135409382e64c6c07e8c39012501ee9d7807b015653f404340998b46026205cc5a3017100460708010808f011c00841bb844a00420dcc233002101d603a8010836f168c0ff41b59c8e00420d5c5a3035506ce2cb8010800f001c00841b187de00420d3c4f7002103a6074801080d701ac0084015802a00420d2c5af0021068e0db8010834317940084199915a004202ac0550021002e0058010832b168c1e941918b462202000c0010021063e2d8801083171b6c0084187971200420bad253002105ce0d9801082e3374c008416f8b462daa0b6c5a31b810596924801082c7168c5c34161996200420acd6f50021054eb2b801082a3168c1c2413dab92004209cc5a32abd04c62d18882825f168cab341298b46215a093c6cf0021017602e80108247168c124404b80960042090d5b1002104769438010823709cc00841198b46)) (q (ReplayFast.packedGroup 6 0xf6015801f002e00bc30282ad004900ae0068017000e0054927802b003a00fc0b795490079003e003802f00f202fc16c800f2cfe0a9201ec49f28fa1a44254803c807f005c003802b003a5524002947d007e012401b403f802e493c0b7402b802e493c0b78017000e00c40158005009200fc01b4049801a005c003801500664c6c927803507ee013201bc327186500d6003802f0c0a057c21b86c7030a373a018c007005e181427182648057005c0038491064e00960b3837b03e9005e0068025010e0254302801709c612440634025803a06b404340178ade006c9e3800d000a00d439380032b2a016cab595df09860194031815701822592006c017010e005c00682d3009245d40634017840a090c0038327015d00360068007005e081415285e70c0a005c6b9807c802f02bc006c7ef000a17f400b84a912ce10dc21d807306a203cc012802f001e105c31b82f1001a2394034402582b6113200bd5250fde001404382d3005e0024176800d10e2005a00cc07b02d1005e4b2814f1841005600a802f002e0064011802a8033005caca802500321fba012c0172b2a007411c851c802f015c00a80250062005c00e87a52df654340a94017803a46bc634808b005e493c98d80330656598c0028117070e005c047805d009e0304674822d23b500c602b80590062493c98d8033000a011409c80370922598c026c0c1045500de02b80590062011400280332636493c09c80c110322f9c01b814302f601c43638dec806300640634025802a0094015c0332636493c0178005048e059c1c38e3912e6042c401811102f100960ee8c270033124401a401580ae020400c801d00020054a92802528fa4f1cb7d80d71891009600e80812362013400e80012a4a02048d88025002a46bc63480612cc6493c98d80330656373c1b381cf02aa00ac7bb91350166449c18c803080c3007404087ea8033020402b802f00020064a9280ff00c216949e38e1480c300bc0009525051600643028491235e10dc2198c0d11ea493c1aa4059870e001202bc02f0c0a015c040922b0742000493c801509520a2c21b8433181a4bcc0db850b119e262404c9593070e43a202bc057165a022c01783a1245612a42588bd701a6024a02bc08b02d60e2201ecb55097a00f2027c03b084a0074b318c39000e02fc017826510060a9447480f8807b04c420183fd16aa2cd4138403986d20c34180832c805b0b441828a98804f00640898015802a006493c801f004e124401680358ade3034393402d804e000400f91af092200bc30283f500664c6c9278367005a19fc00286c103ca1eec071822a805b009c000801f235e00649278367006651f4248802f01fe0094016808b011a04bc0788387118a38ca016d47d09220fd46988c33094a02e2013d22b0033000400c8403009e0064013849f0002100c1fe8271005a04c46d087892316007c27a8034805b000400f813f005d0066000801f006a054400c88f91aee0c148c386ff0f2a148c045813f0001009e000963d02da100c1fe8271003e00d402783130175006600f8289005d001e004832b0032000c00380270e0e00b4a9d96e308be0024002832b004e1c1c00c8003003e02c41bf402d800e0072013c00927a2001c00c80030656003400f80272b2a49045b69593249e48ac0aa8005005a00e47469077227e09344144039814a0974644821b03120182016d3d106320554915959500721b1c05481610d8a125c212802d012e08b406a8c8919d2062419e8d2d1cb23544740402da18e37647c1913f228a0e0410b402780120cac00f802d000e00640018005012254ec1bf80b1083d001e00c8003007a54ec00482ed065600340038005012a181438187072b264c6c9278491045604040719369004e10ca003c01900120cac00387070129001e004803d00320cac00680950e06001c08f80a9012a000ca9d8491030e1d3436293ff08a60fb201ec00900320cac006801f012a4c6c927827d0e060bdc363811f013a05c40028037013e038a01bc819028e30a200cc019003a00241958d73024d006600482ed16fa006413496e30012003400f822d006e00f4a9d845e806f002400c82692dc60bbc0068491026a3644062915080334c6c00c80090656007c01b802d038500de004924f06565b8c025806d004e01fa00cc00905da0cac00c96e32636493c025806d0bd6009c30f8cd50c99006600482ed00320a0c98d866503a9006600c8009001a00dca8a8067007900de004832b006e05240814037a636071a004c037015e002419b4051aae600a643880a8801300dc014800b00124a2c92180aa801300a4028805702ce4ac48ba813b0922002202bd243005100de014803702ce4ac492181e2806f0cdc01b80a702cd00de01b8029066e552400f8051019a02fc0bc804d0246022431384c6806f02d419b402983024d0400e80950052002c02b80a3006e0bca02bc01d268200a4005809500a2020c8bf805701d203841a94029a68245fc028802900660bcc14881290bce0d92014d341003a02548bf80510052015c051931b249e027461f8191027211fc08f81db078e0e7c265402980a2020c0cd9341003a02548bf8059014600dc17c8029042607d4a8a81f880b3059c1a993cd12c9015e51485772b2a467c204405181860c3c0a6830f003e030c028917f2682) (q (ReplayFast.packedGroup 5 0x240b9800300aa00ba004c003064e077400892b102ce0c9c001c0130006003406c8011001201ac17782ed010e002c056926f2b66056402392b1002e0064263865f0f6621c444985fb01520084aa6401780220034ab4802880270034008806b00260254043800b015a5ac4958923f002d004e009800d0022002403582ed010e002c05692b1002e12444b395df0051005e4c1816906fe02c402f814f1c52026c1c94013801a004400482ed24860144043401180260034008802d2bd60112008c01100464d2c00b8027064d005e00d801706c200740188024802f0044011934b003600340098e312a2a032403b81a7000a064c1df8321064e12a400b4023803600bc00387ee8023008c2ab800d00220f3c03a40118022358a011c011005615742ab800d034206640174011803615742ab800d002206840114011802200b6003802e8023003498d80110dd500ae00d800d001600ac016801d012a06cc08e8d3d054100b60068173003900ae006855d0006008c0b9849c80470034022401b80360074006802b02e6009c0168425233e131c32e862100462c02016d595118e00ae00382d92b2a00340fa8001064d008e00680410151006e011801a804f003400040238936003408f8033013a058200bc145016e052c0ae8ea2801b00b4002800d002e00ac00f802f004600e49278015004e0a2c9d7816f0b4a124401a913a8073493c00e947d004e05bc348402d802e00cc006802d010a0552016c005001a00ac00f8015002e00e4016803d0d160ddc1fe924f263612ec0b780e3227900f601c802d001a00ac00f8015007a0d2c262828b068a11cc08a82d4807b00e40168017249e05bc015801f005e1814156800d002a0ff4262803d0142184404d80f7275e37fa01ec313220d00b6015801f002e0cb40168027007a13144798315249e03dc189816f1ebd00f601580270d1648ac15f82710ace06bc15d4039807200ac00f8017060a00f454c8033007e0074006802b003e00542528da10f261d040178605002e065c25884e107ea493c98d82ad275e030461d403f802e00cc307802b003e00bc302800d002a028419988550c46167c08c86c11a0900f6006802b003e00542528da10f261d0400b819707fa00fcb0d84e080730034015801f002a005c0cb803907fa00f42528da1007e1e4c34587412d5500f6006802b003e005400b803d007254ecaa48193009208fc1fe8033003e493c0b7804d01ee18442628625008611b2026c8a11e850126015801f03260c04096800d002a005c01c83fd00921314145924f04b20c4c0b7863280931a2c11a967704bd00fe006802b003e0054252830501c9) (ReplayFast.packedGroup 2 0x4002801f000500160038001801a0024017800100220034169804b02cd00060068001064e00448d78005001e01ba002c011001601cc03c84912a9200340008d91000a564c0c38053002a128c01b400b802246bc248802f0c0a04dc06b84c9007610da004c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33773 : (runProg 6 (evenMask 217) (s33773,get4 s33773 0) p33773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h91 h94 h96 h103 h106 h109 h112 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s33773 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4266,Z7475,(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R Z5266 u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2041,Z5863,Z2041,Z2041⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6912,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4512,Z7637,(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z5406 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2270 106),(R Z6254 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3257,(R (R Z7026 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5058 u87 87) u91 91),Z7782,(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1508 14),Z5527,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2645,Z6658,Z2645,Z2645⟩,⟨Z3613,(R (R Z7171 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z719 15),(R Z5174 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1836 4),Z5703,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z6809,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3862,Z7290,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u91 91),Z7499,(R u65 Z33 65)⟩,⟨Z1097,(R (R Z5302 u87 87) u114 114),Z1097,Z1097⟩,⟨(R u106 Z2173 106),Z5978,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R Z6936 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4596 u112 112),(R (R Z7684 u64 64) u128 128),(R (R Z330 u87 87) u103 103)⟩,⟨(R Z1335 u94 94),(R Z5426 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2362,Z6342,Z2362,Z2362⟩,⟨Z3357,(R Z7058 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z586 68),(R Z5081 u112 112),(R (R Z7814 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),Z5557,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2681,(R Z6721 u94 94),Z2681,Z2681⟩,⟨Z3691,Z7197,Z3691,Z3691⟩⟩,⟨⟨(R u14 Z773 14),Z5190,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5736 u103 103) u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6832,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3885,Z7327,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4358 u91 91),(R (R Z7563 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1126 u94 94),(R (R Z5321 u91 91) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z6075,Z2196,Z2196⟩,⟨Z3094,Z6965,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z366 68),(R Z4665 u112 112),(R (R Z7722 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1398,(R (R Z5460 u91 91) u103 103),Z1398,Z1398⟩,⟨(R u15 Z2420 15),Z6430,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3495,(R (R Z7094 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z657 14),(R Z5101 u91 91),(R (R Z7842 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R u1 Z1668 1),Z5584,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2725 53),Z6744,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,Z7231,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5213 u87 87) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1954,(R Z5804 u114 114),Z1954,Z1954⟩,⟨(R Z2907 u128 128),Z6857,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨(R Z4166 u114 114),Z7366,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4420,(R Z7595 u94 94),(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),Z5360,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6150,Z2234,Z2234⟩,⟨(R Z3182 u64 64),(R Z6998 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),Z4698,(R Z7751 u94 94),(R Z436 u105 105)⟩,⟨Z1450,(R (R Z5496 u91 91) u114 114),Z1450,Z1450⟩,⟨(R Z2478 u64 64),(R Z6538 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3568,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u14 Z674 14),Z5136,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1790,Z5678,Z1790,Z1790⟩,⟨Z2753,Z6777,Z2753,Z2753⟩,⟨Z3806,Z7260,Z3806,Z3806⟩⟩,⟨⟨(R u4 Z980 4),(R Z5233 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R Z5847 u112 112),Z1976,Z1976⟩,⟨(R u121 Z2932 121),Z6886,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4218 u87 87),(R Z7434 u94 94),(R Z4218 u87 87),(R Z4218 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4290 u114 114),Z7480,(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z5282 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,Z5867,Z2052,Z2052⟩,⟨(R u57 Z3000 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z251,(R (R Z4528 u103 103) u112 112),(R Z7648 u94 94),Z251⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨(R u106 Z2282 106),Z6278,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5064 u87 87),(R (R Z7790 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1518,Z5531,Z1518,Z1518⟩,⟨Z2659,Z6674,Z2659,Z2659⟩,⟨Z3642,Z7179,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z723 15),(R Z5178 u114 114),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1851 68),Z5707,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2808 53),Z6816,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3873,(R Z7297 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4334 u91 91),(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R Z5306 u87 87),Z1101,Z1101⟩,⟨(R u106 Z2177 106),Z6006,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3050 u91 91),Z6943,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4649 u112 112) u114 114),(R Z7690 u94 94),(R u4 Z335 4)⟩,⟨(R Z1339 u94 94),(R Z5430 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6362 u94 94),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3413,(R (R Z7067 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z592 68),Z5086,(R (R Z7826 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1637 96),(R Z5569 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2701,Z6726,Z2701,Z2701⟩,⟨Z3721,(R (R Z7201 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z840 65),(R Z5194 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5745 u103 103),Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R Z6839 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R Z3950 u114 114),(R (R Z7342 u64 64) u128 128),(R Z3950 u114 114),(R Z3950 u114 114)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4366 u91 91),Z7572,(R u4 Z145 4)⟩,⟨Z1131,(R Z5325 u91 91),Z1131,Z1131⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨(R Z3101 u128 128),Z6976,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4674 u114 114),(R (R Z7732 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1416 u32 32),(R (R Z5474 u91 91) u112 112),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2455,(R Z6454 u94 94),Z2455,Z2455⟩,⟨Z3536,Z7109,Z3536,Z3536⟩⟩,⟨⟨(R u14 Z661 14),(R Z5108 u112 112),(R (R Z7850 u64 64) u128 128),(R u14 Z661 14)⟩,⟨Z1712,(R (R Z5656 u103 103) u112 112),Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z6751,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3778,(R Z7238 u94 94),Z3778,Z3778⟩⟩,⟨⟨Z917,(R (R Z5218 u87 87) u91 91),Z917,Z917⟩,⟨Z1962,Z5813,Z1962,Z1962⟩,⟨(R Z2911 u128 128),Z6864,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z4178,(R (R Z7387 u64 64) u128 128),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4486 u112 112),Z7602,(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R Z5370 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2238 u105 105),Z6170,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),Z7003,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u106 Z470 106),Z4706,(R Z7757 u94 94),(R u106 Z470 106)⟩,⟨Z1472,(R Z5501 u91 91),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6554 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,Z7142,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z707 15),(R Z5143 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1814 u103 103),(R Z5689 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2757 53),Z6787,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3827,(R (R Z7271 u64 64) u128 128),Z3827,Z3827⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5251 u87 87) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1990,(R Z5851 u112 112),Z1990,Z1990⟩,⟨(R u121 Z2943 121),Z6898,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4232 u87 87) u114 114),(R Z7449 u94 94),(R (R Z4232 u87 87) u114 114),(R (R Z4232 u87 87) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4301,(R (R Z7485 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5294 u87 87) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2072,Z5871,Z2072,Z2072⟩,⟨(R u57 Z3010 57),(R Z6922 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4540 u103 103),Z7657,(R Z276 u78 78)⟩,⟨Z1305,Z5415,Z1305,Z1305⟩,⟨(R u109 Z2325 109),Z6298,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7038,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z563 4),(R Z5070 u87 87),Z7797,(R u4 Z563 4)⟩,⟨Z1564,(R Z5537 u103 103),Z1564,Z1564⟩,⟨Z2665,(R (R Z6698 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3651,Z7185,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z729 15),(R Z5182 u114 114),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1859 68),(R Z5721 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z6821,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3877,Z7304,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4346 u91 91) u114 114),(R Z7522 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R Z5310 u87 87),Z1108,Z1108⟩,⟨(R u106 Z2182 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3074 u64 64),(R Z6949 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4656 u112 112),Z7699,(R u4 Z345 4)⟩,⟨Z1347,(R (R Z5448 u91 91) u114 114),Z1347,Z1347⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3422,(R Z7072 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z5091 u91 91) u103 103),(R (R Z7832 u64 64) u128 128),(R u14 Z605 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5573 u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2714 u114 114),Z6733,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3727,Z7216,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R Z5203 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1933,(R Z5749 u103 103),Z1933,Z1933⟩,⟨Z2891,(R Z6845 u94 94),Z2891,Z2891⟩,⟨Z3963,(R Z7353 u94 94),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4394 u112 112),Z7582,(R u68 Z160 68)⟩,⟨Z1146,Z5336,Z1146,Z1146⟩,⟨Z2220,Z6110,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6985,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z384,(R Z4681 u114 114),(R Z7738 u94 94),Z384⟩,⟨(R u96 Z1432 96),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2461,Z6486,Z2461,Z2461⟩,⟨Z3542,(R Z7118 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u14 Z665 14),Z5113,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u106 Z1743 106),(R Z5660 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2741 117),Z6758,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3786,(R Z7248 u94 94),Z3786,Z3786⟩⟩,⟨⟨(R Z966 u87 87),(R Z5223 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1968,(R (R Z5839 u112 112) u114 114),Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4190 u87 87),(R (R Z7396 u64 64) u128 128),(R Z4190 u87 87),(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4496,(R (R Z7622 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),Z5388,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,(R Z6194 u94 94),Z2247,Z2247⟩,⟨(R Z3232 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,Z4718,(R Z7764 u94 94),Z493⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5505 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2581,(R (R Z6626 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3585,Z7150,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z711 15),(R Z5158 u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1818,(R Z5693 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3832,(R (R Z7277 u64 64) u128 128),Z3832,Z3832⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5256 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2002,(R Z5855 u114 114),Z2002,Z2002⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4239 u87 87),Z7455,(R Z4239 u87 87),(R Z4239 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4306,(R Z7491 u94 94),(R u65 Z29 65)⟩,⟨Z1087,(R (R Z5298 u87 87) u114 114),Z1087,Z1087⟩,⟨(R (R Z2080 u103 103) u112 112),Z5962,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3014 57),Z6928,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4550 u103 103),Z7668,(R u15 Z289 15)⟩,⟨Z1322,(R (R Z5420 u91 91) u103 103),Z1322,Z1322⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6318,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3351,Z7050,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z577 68),Z5074,Z7805,(R u68 Z577 68)⟩,⟨Z1568,(R Z5552 u112 112),Z1568,Z1568⟩,⟨Z2671,Z6716,Z2671,Z2671⟩,⟨Z3682,Z7193,Z3682,Z3682⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5186,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1864 68),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z6827,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3881,(R (R Z7319 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4353 u91 91),Z7540,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R Z5315 u91 91),Z1121,Z1121⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6042,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3087,Z6959,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z352 4),(R Z4661 u112 112),Z7713,(R u4 Z352 4)⟩,⟨Z1364,(R (R Z5455 u91 91) u103 103),Z1364,Z1364⟩,⟨Z2409,(R Z6410 u94 94),Z2409,Z2409⟩,⟨Z3462,Z7079,Z3462,Z3462⟩⟩,⟨⟨(R u14 Z653 14),(R Z5097 u91 91),Z7838,(R u14 Z653 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5579,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2718 u114 114),(R Z6738 u94 94),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3756,Z7224,Z3756,Z3756⟩⟩,⟨⟨Z885,(R Z5207 u87 87),Z885,Z885⟩,⟨Z1942,(R Z5799 u112 112),Z1942,Z1942⟩,⟨Z2898,Z6851,Z2898,Z2898⟩,⟨Z4134,(R (R (R Z7361 u64 64) u94 94) u128 128),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4406,(R Z7590 u94 94),(R u68 Z164 68)⟩,⟨Z1155,(R Z5352 u103 103),Z1155,Z1155⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨Z3178,(R (R Z6991 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z421 65),(R Z4690 u114 114),(R Z7745 u94 94),(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R (R Z5492 u91 91) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2469,Z6510,Z2469,Z2469⟩,⟨Z3548,(R Z7131 u94 94),Z3548,Z3548⟩⟩,⟨⟨(R u14 Z669 14),(R Z5131 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1782,(R Z5674 u114 114),Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z6769 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3792,(R Z7254 u94 94),Z3792,Z3792⟩⟩,⟨⟨Z970,(R (R Z5229 u87 87) u114 114),Z970,Z970⟩,⟨Z1972,(R Z5843 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2927 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4198 u87 87),(R Z7413 u94 94),(R Z4198 u87 87),(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4504,(R (R Z7632 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5402 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),Z6226,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3237,(R (R Z7015 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z517,Z4728,Z7776,Z517⟩,⟨(R Z1499 u125 125),(R Z5521 u103 103),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2623,Z6646,Z2623,Z2623⟩,⟨Z3593,(R (R Z7162 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z715 15),Z5162,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1828 4),Z5699,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),Z6798,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3858,Z7284,Z3858,Z3858⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5262 u87 87) u103 103) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2032,(R Z5859 u114 114),Z2032,Z2032⟩,⟨(R u57 Z2955 57),(R Z6907 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4250 u87 87),(R (R Z7460 u64 64) u128 128),(R Z4250 u87 87),(R Z4250 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4270 u103 103),Z7476,(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5267 u87 87) u103 103),Z1023,Z1023⟩,⟨Z2044,Z5864,Z2044,Z2044⟩,⟨(R u121 Z2979 121),Z6913,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z225,(R Z4520 u103 103),(R (R Z7642 u64 64) u128 128),Z225⟩,⟨(R u121 Z1279 121),(R Z5407 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2271 106),Z6266,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7027,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5059 u87 87),Z7783,(R (R Z545 u79 79) u91 91)⟩,⟨Z1509,Z5528,Z1509,Z1509⟩,⟨Z2646,Z6666,Z2646,Z2646⟩,⟨Z3620,(R (R Z7172 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z720 15),(R Z5175 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1837 4),Z5704,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2805 u114 114),Z6810,(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3863,(R (R Z7291 u64 64) u128 128),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4322 u91 91),(R (R Z7500 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1098,(R Z5303 u87 87),Z1098,Z1098⟩,⟨(R u106 Z2174 106),Z5986,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3036 121),Z6937,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4602,(R (R Z7686 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1336 u94 94),(R Z5427 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u14 Z2363 14),(R (R Z6346 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z587 68),(R Z5082 u114 114),(R (R Z7816 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R (R Z5566 u112 112) u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2691,Z6722,Z2691,Z2691⟩,⟨Z3696,Z7198,Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5191,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u117 Z1907 117),(R (R Z5737 u103 103) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,Z6833,Z2859,Z2859⟩,⟨Z3886,(R (R Z7331 u64 64) u128 128),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4360 u91 91),(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5322 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z3098,(R (R Z6970 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z367 68),(R Z4666 u112 112),(R (R Z7726 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1403,(R (R Z5461 u91 91) u103 103),Z1403,Z1403⟩,⟨(R u15 Z2421 15),Z6434,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3527,Z7096,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z658 14),Z5103,(R (R Z7845 u64 64) u128 128),(R u14 Z658 14)⟩,⟨(R u65 Z1689 65),Z5585,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z6746,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,Z7232,Z3763,Z3763⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5215 u87 87) u91 91) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨Z2908,Z6861,Z2908,Z2908⟩,⟨(R Z4168 u114 114),Z7367,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4470 u103 103),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),Z5361,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,Z6154,Z2235,Z2235⟩,⟨Z3183,(R Z6999 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z440,Z4699,(R (R (R Z7753 u64 64) u94 94) u128 128),Z440⟩,⟨Z1469,(R (R Z5497 u91 91) u114 114),Z1469,Z1469⟩,⟨(R Z2479 u64 64),(R Z6542 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3570,Z7139,Z3570,Z3570⟩⟩,⟨⟨(R u14 Z675 14),(R Z5139 u103 103),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1799,Z5679,Z1799,Z1799⟩,⟨(R u53 Z2754 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3809,Z7261,Z3809,Z3809⟩⟩,⟨⟨(R u4 Z982 4),(R Z5234 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1982,(R Z5848 u112 112),Z1982,Z1982⟩,⟨(R u121 Z2934 121),Z6888,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4226 u87 87) u112 112),(R (R Z7443 u64 64) u128 128),(R (R Z4226 u87 87) u112 112),(R (R Z4226 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4291 u114 114),(R (R Z7482 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5283 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2055,Z5868,Z2055,Z2055⟩,⟨(R u57 Z3001 57),Z6917,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z264,(R (R Z4530 u103 103) u114 114),(R Z7649 u94 94),Z264⟩,⟨Z1299,Z5412,Z1299,Z1299⟩,⟨(R u106 Z2284 106),Z6286,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3263 u125 125),Z7034,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5066 u87 87) u112 112),(R (R Z7793 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u14 Z1519 14),(R Z5533 u103 103),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2660,Z6682,Z2660,Z2660⟩,⟨Z3644,Z7182,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z724 15),(R Z5179 u114 114),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1853 68),(R (R Z5718 u103 103) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3874,Z7298,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4341 u91 91) u112 112),(R Z7512 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,(R Z5307 u87 87),Z1102,Z1102⟩,⟨(R u106 Z2178 106),Z6010,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3052,Z6944,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4650 u112 112) u114 114),(R Z7691 u94 94),(R u4 Z339 4)⟩,⟨(R Z1340 u94 94),(R (R Z5443 u91 91) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6366,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3417,Z7069,Z3417,Z3417⟩⟩,⟨⟨Z595,Z5087,Z7827,Z595⟩,⟨(R u96 Z1638 96),(R Z5570 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2709,Z6728,Z2709,Z2709⟩,⟨Z3722,Z7202,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5197 u87 87) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5746 u103 103),Z1925,Z1925⟩,⟨(R Z2881 u64 64),(R Z6841 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3954,Z7344,Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4368 u91 91),(R (R Z7577 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1134,(R Z5326 u91 91),Z1134,Z1134⟩,⟨Z2212,(R (R Z6098 u64 64) u128 128),Z2212,Z2212⟩,⟨Z3102,Z6979,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z377 68),(R Z4676 u114 114),(R Z7733 u94 94),(R u68 Z377 68)⟩,⟨(R Z1419 u32 32),(R (R Z5475 u91 91) u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2456,Z6466,Z2456,Z2456⟩,⟨Z3538,Z7114,Z3538,Z3538⟩⟩,⟨⟨(R u14 Z662 14),(R Z5109 u114 114),(R (R Z7851 u64 64) u128 128),(R u14 Z662 14)⟩,⟨Z1718,(R (R Z5657 u103 103) u114 114),Z1718,Z1718⟩,⟨(R u117 Z2737 117),(R Z6754 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3780,Z7242,Z3780,Z3780⟩⟩,⟨⟨Z924,(R (R Z5219 u87 87) u91 91),Z924,Z924⟩,⟨Z1963,Z5814,Z1963,Z1963⟩,⟨(R u57 Z2914 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4182,(R (R Z7391 u64 64) u128 128),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4490 u114 114),(R (R Z7604 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),(R Z5371 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2239 u105 105),Z6174,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z7004,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u106 Z476 106),Z4708,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u106 Z476 106)⟩,⟨Z1473,(R Z5502 u91 91),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6562 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R (R Z7144 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z708 15),(R Z5144 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1815,(R Z5690 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2758 53),Z6789,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3828,Z7272,Z3828,Z3828⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5252 u87 87) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1995,(R Z5852 u112 112),Z1995,Z1995⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6899,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,⟨(R Z4234 u87 87),(R Z7450 u94 94),(R Z4234 u87 87),(R Z4234 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4302,Z7486,(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5295 u87 87) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5872,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3011 57),Z6923,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4543 u103 103),(R (R Z7659 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1310,Z5416,Z1310,Z1310⟩,⟨(R u109 Z2330 109),Z6302,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z564 4),(R Z5071 u87 87),Z7800,(R u4 Z564 4)⟩,⟨(R u15 Z1565 15),(R Z5538 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2666,(R (R Z6706 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3672,Z7186,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z730 15),Z5183,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1860 68),(R Z5722 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z6822,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3878,Z7305,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4348 u91 91) u114 114),(R Z7528 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R Z5311 u87 87),Z1114,Z1114⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6030,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R Z3075 u64 64),Z6953,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4657 u112 112),Z7702,(R u4 Z346 4)⟩,⟨Z1349,(R Z5450 u91 91),Z1349,Z1349⟩,⟨Z2406,(R (R Z6398 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3456,Z7073,Z3456,Z3456⟩⟩,⟨⟨(R u109 Z644 109),(R Z5093 u91 91),Z7835,(R u109 Z644 109)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5574 u114 114),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2715 u114 114),Z6734,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3729,(R Z7217 u94 94),Z3729,Z3729⟩⟩,⟨⟨Z859,(R Z5204 u87 87),Z859,Z859⟩,⟨Z1935,(R Z5750 u103 103),Z1935,Z1935⟩,⟨Z2892,(R Z6846 u94 94),Z2892,Z2892⟩,⟨(R Z4122 u87 87),(R Z7356 u94 94),(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4398 u114 114),(R (R Z7587 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1151,Z5337,Z1151,Z1151⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6986,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4682 u114 114),(R Z7739 u94 94),(R u1 Z389 1)⟩,⟨(R u96 Z1433 96),(R (R Z5489 u91 91) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2463,(R (R Z6490 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3543,Z7125,Z3543,Z3543⟩⟩,⟨⟨(R u14 Z666 14),Z5114,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u106 Z1749 106),(R Z5661 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2742 117),Z6759,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3787,(R Z7250 u94 94),Z3787,Z3787⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5224 u87 87) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,(R (R Z5840 u112 112) u114 114),Z1969,Z1969⟩,⟨(R u57 Z2920 57),Z6878,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4193 u87 87) u91 91),(R (R Z7397 u64 64) u128 128),(R (R Z4193 u87 87) u91 91),(R (R Z4193 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4498,(R (R Z7626 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1231 u87 87),(R Z5399 u112 112),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2248,Z6210,Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z7009,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4720,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u15 Z499 15)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5506 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2582,Z6630,Z2582,Z2582⟩,⟨Z3586,(R (R Z7151 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z712 15),(R Z5159 u114 114),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1822 4),(R Z5694 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),Z6793,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3833,Z7278,Z3833,Z3833⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5257 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2003,(R Z5856 u114 114),Z2003,Z2003⟩,⟨(R u57 Z2950 57),Z6904,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4242 u87 87),Z7456,(R Z4242 u87 87),(R Z4242 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4310,Z7492,(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5299 u87 87) u114 114),Z1088,Z1088⟩,⟨(R (R Z2081 u103 103) u112 112),Z5966,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3015 57),Z6929,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4552 u103 103),(R (R Z7672 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1328,(R Z5422 u91 91),Z1328,Z1328⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6322,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3352,(R (R Z7052 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z580 68),Z5076,Z7806,(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),Z5554,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2674,Z6718,Z2674,Z2674⟩,⟨Z3683,Z7194,Z3683,Z3683⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5187,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1871,(R (R Z5733 u103 103) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2833 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3882,Z7320,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4354 u91 91),(R (R Z7545 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5316 u91 91) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6054,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3088,Z6960,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z353 4),(R Z4662 u112 112),(R (R Z7717 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1367,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1367,Z1367⟩,⟨(R u15 Z2410 15),Z6414,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3465,Z7080,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z654 14),(R Z5098 u91 91),(R (R Z7839 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5581,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u53 Z2721 53),Z6739,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3758,(R (R Z7226 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨Z895,(R (R Z5208 u87 87) u91 91),Z895,Z895⟩,⟨Z1945,(R Z5800 u112 112),Z1945,Z1945⟩,⟨Z2901,Z6852,Z2901,Z2901⟩,⟨Z4142,Z7363,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4410,(R Z7591 u94 94),(R u68 Z165 68)⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨Z2225,(R Z6130 u94 94),Z2225,Z2225⟩,⟨(R Z3179 u64 64),(R Z6992 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4692 u114 114),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R (R Z5493 u91 91) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2472,Z6514,Z2472,Z2472⟩,⟨Z3550,(R Z7133 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z670 14),(R Z5132 u114 114),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z6770,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3799,(R Z7255 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u4 Z973 4),(R Z5230 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R Z5844 u112 112),Z1973,Z1973⟩,⟨(R u57 Z2928 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4200 u87 87),(R (R Z7422 u64 64) u128 128),(R Z4200 u87 87),(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4505,(R Z7633 u94 94),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5403 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),Z6234,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3254,Z7016,Z3254,Z3254⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4730,Z7778,(R (R Z540 u79 79) u91 91)⟩,⟨Z1505,Z5523,Z1505,Z1505⟩,⟨Z2634,Z6647,Z2634,Z2634⟩,⟨Z3594,(R (R Z7166 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z716 15),Z5163,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),Z5700,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),Z6800,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3859,(R (R Z7286 u64 64) u128 128),Z3859,Z3859⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5263 u87 87) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2033,(R Z5860 u114 114),Z2033,Z2033⟩,⟨(R u121 Z2973 121),Z6908,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R Z4252 u87 87),Z7464,(R Z4252 u87 87),(R Z4252 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4285 u112 112),Z7477,(R u1 Z11 1)⟩,⟨(R u53 Z1027 53),(R (R Z5279 u87 87) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2045,Z5865,Z2045,Z2045⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6914,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z228,(R (R Z4525 u103 103) u112 112),(R Z7643 u94 94),Z228⟩,⟨(R u121 Z1280 121),Z5408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5061 u87 87),Z7784,(R u4 Z548 4)⟩,⟨(R u14 Z1510 14),Z5529,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2647,(R (R Z6669 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3633,Z7173,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z721 15),(R Z5176 u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1838 4),Z5705,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2806,Z6811,Z2806,Z2806⟩,⟨Z3866,(R (R Z7292 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4326 u91 91) u103 103),Z7501,Z35⟩,⟨Z1099,(R Z5304 u87 87),Z1099,Z1099⟩,⟨(R u106 Z2175 106),(R Z5990 u94 94),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4606,(R (R Z7687 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1337 u94 94),(R Z5428 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u14 Z2364 14),Z6350,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3373,Z7065,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),Z5084,(R (R Z7817 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),(R Z5567 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2697,Z6724,Z2697,Z2697⟩,⟨Z3697,Z7199,Z3697,Z3697⟩⟩,⟨⟨Z811,Z5192,Z811,Z811⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5743 u103 103),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2875,Z6834,Z2875,Z2875⟩,⟨(R Z3907 u87 87),Z7334,(R Z3907 u87 87),(R Z3907 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4362 u91 91),(R Z7568 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5323 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,Z6082,Z2204,Z2204⟩,⟨(R Z3099 u128 128),Z6971,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4670 u112 112),(R (R Z7729 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1404,(R (R Z5462 u91 91) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2439 109),Z6442,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z659 14),(R Z5104 u103 103),(R (R Z7847 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R u65 Z1698 65),Z5586,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3775,Z7235,Z3775,Z3775⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5216 u87 87) u91 91) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨(R Z2909 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z4170,(R (R Z7369 u64 64) u128 128),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4472 u103 103),Z7597,(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),(R (R Z5366 u103 103) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2236 u105 105),Z6162,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z452 14),Z4702,(R Z7755 u94 94),(R u14 Z452 14)⟩,⟨Z1470,(R (R Z5498 u91 91) u114 114),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6546 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7140,Z3574,Z3574⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z5141 u103 103) u112 112),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1805,(R (R Z5687 u112 112) u114 114),Z1805,Z1805⟩,⟨(R u53 Z2755 53),(R Z6783 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3823,Z7262,Z3823,Z3823⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5247 u87 87) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z5849 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R Z6891 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4228 u87 87) u112 112),(R Z7444 u94 94),(R (R Z4228 u87 87) u112 112),(R (R Z4228 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4294,Z7483,(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5292 u87 87) u112 112) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2056,Z5869,Z2056,Z2056⟩,⟨(R u57 Z3002 57),Z6919,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z270,(R (R Z4532 u103 103) u114 114),(R Z7650 u94 94),Z270⟩,⟨Z1300,Z5413,Z1300,Z1300⟩,⟨(R Z2293 u112 112),(R (R Z6290 u64 64) u128 128),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3331,(R (R Z7035 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5067 u87 87) u114 114),(R (R Z7795 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u14 Z1520 14),(R (R Z5535 u103 103) u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2661,(R (R Z6686 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3645,Z7183,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z725 15),(R Z5180 u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1854 68),(R (R Z5719 u103 103) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),Z6818,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3875,Z7301,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4342 u91 91) u112 112),Z7514,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R Z5308 u87 87),Z1103,Z1103⟩,⟨(R u106 Z2180 106),Z6014,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3072,(R (R Z6945 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4652 u112 112) u114 114),(R Z7694 u94 94),(R u4 Z340 4)⟩,⟨Z1343,(R Z5445 u91 91),Z1343,Z1343⟩,⟨(R u109 Z2382 109),Z6370,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3418,Z7070,Z3418,Z3418⟩⟩,⟨⟨Z599,(R Z5088 u91 91),(R (R Z7829 u64 64) u128 128),Z599⟩,⟨(R u96 Z1640 96),(R Z5571 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2710,(R (R Z6730 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3725,(R Z7205 u94 94),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5201 u87 87) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R Z5747 u103 103),Z1929,Z1929⟩,⟨Z2882,(R Z6842 u94 94),Z2882,Z2882⟩,⟨Z3958,Z7348,Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4374,(R Z7578 u94 94),(R u4 Z158 4)⟩,⟨Z1135,(R Z5329 u103 103),Z1135,Z1135⟩,⟨Z2214,Z6102,Z2214,Z2214⟩,⟨(R Z3103 u128 128),(R (R Z6981 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4678 u114 114),(R Z7735 u94 94),(R u68 Z378 68)⟩,⟨(R Z1420 u32 32),(R Z5477 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2458,Z6469,Z2458,Z2458⟩,⟨Z3539,Z7115,Z3539,Z3539⟩⟩,⟨⟨(R u14 Z663 14),Z5111,(R (R Z7852 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1724,(R Z5658 u103 103),Z1724,Z1724⟩,⟨(R u117 Z2738 117),Z6755,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3783,Z7245,Z3783,Z3783⟩⟩,⟨⟨Z935,(R (R Z5220 u87 87) u91 91),Z935,Z935⟩,⟨Z1965,Z5815,Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z6870,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4186,(R (R Z7394 u64 64) u128 128),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4492 u114 114),(R (R Z7617 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1224,Z5386,Z1224,Z1224⟩,⟨(R Z2241 u105 105),Z6182,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R (R Z3209 u94 94) u125 125),Z7005,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R u106 Z482 106),Z4714,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u106 Z482 106)⟩,⟨Z1485,(R Z5503 u91 91),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3582,Z7145,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z709 15),(R Z5145 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1816 u103 103),(R Z5691 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2759 53),Z6790,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3829,Z7274,Z3829,Z3829⟩⟩,⟨⟨(R u4 Z990 4),(R Z5253 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1998,(R Z5853 u114 114),Z1998,Z1998⟩,⟨Z2946,(R (R Z6900 u64 64) u128 128),Z2946,Z2946⟩,⟨(R Z4237 u87 87),(R Z7451 u94 94),(R Z4237 u87 87),(R Z4237 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4303,(R (R Z7487 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),(R (R Z5296 u87 87) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5954,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),Z6926,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4546 u103 103),Z7661,(R Z280 u78 78)⟩,⟨Z1316,Z5417,Z1316,Z1316⟩,⟨(R u109 Z2336 109),Z6306,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3339,(R Z7043 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z566 4),(R Z5072 u87 87),(R (R Z7802 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1566,(R Z5539 u103 103),Z1566,Z1566⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3675,(R (R Z7187 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z731 15),Z5184,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1862 68),(R Z5723 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),Z6823,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3879,(R (R Z7306 u64 64) u128 128),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4350 u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1115,(R Z5312 u87 87),Z1115,Z1115⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6034,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3076,Z6957,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z347 4),(R Z4658 u112 112),(R (R Z7704 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1358,(R Z5452 u91 91),Z1358,Z1358⟩,⟨Z2407,Z6402,Z2407,Z2407⟩,⟨Z3458,Z7076,Z3458,Z3458⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z5095 u91 91) u112 112),(R (R Z7836 u64 64) u128 128),(R u109 Z645 109)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5576 u114 114),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2716 u114 114),Z6735,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3730,Z7218,Z3730,Z3730⟩⟩,⟨⟨Z864,(R Z5205 u87 87),Z864,Z864⟩,⟨Z1937,(R (R Z5796 u112 112) u114 114),Z1937,Z1937⟩,⟨Z2895,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2895,Z2895⟩,⟨Z4126,(R Z7358 u94 94),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4402,(R Z7588 u94 94),(R u68 Z162 68)⟩,⟨Z1153,Z5338,Z1153,Z1153⟩,⟨Z2222,Z6118,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6987,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4683 u114 114),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z415 65)⟩,⟨Z1435,(R (R Z5490 u91 91) u112 112),Z1435,Z1435⟩,⟨Z2465,(R Z6494 u94 94),Z2465,Z2465⟩,⟨Z3546,(R (R Z7127 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u14 Z667 14),(R Z5127 u103 103),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1761 u114 114),(R Z5662 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2744 117),Z6761,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,(R Z7251 u94 94),Z3789,Z3789⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5226 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1970,(R (R Z5841 u112 112) u114 114),Z1970,Z1970⟩,⟨(R u57 Z2922 57),Z6879,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z4194 u87 87) u91 91),Z7400,(R (R Z4194 u87 87) u91 91),(R (R Z4194 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4500,(R (R Z7629 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1235,(R Z5400 u112 112),Z1235,Z1235⟩,⟨Z2259,Z6214,Z2259,Z2259⟩,⟨(R Z3234 u64 64),Z7010,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4722,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u15 Z500 15)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5507 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3589,Z7155,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z713 15),Z5160,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1825 4),(R Z5697 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),Z6795,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3837,Z7280,Z3837,Z3837⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5259 u87 87) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R Z5857 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z6905,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4246 u87 87),Z7457,(R Z4246 u87 87),(R Z4246 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4312,Z7494,(R u65 Z31 65)⟩,⟨Z1090,(R (R Z5300 u87 87) u114 114),Z1090,Z1090⟩,⟨(R Z2082 u112 112),Z5970,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3026 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4593 u112 112),Z7673,(R (R Z328 u79 79) u87 87)⟩,⟨Z1329,(R (R Z5424 u91 91) u112 112),Z1329,Z1329⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6326,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3353,Z7053,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z581 68),(R Z5077 u103 103),(R (R Z7807 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u15 Z1570 15),Z5555,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2675,Z6719,Z2675,Z2675⟩,⟨Z3684,Z7195,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z767 15),Z5188,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u53 Z1874 53),(R (R Z5734 u103 103) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R Z6829 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3883,(R Z7322 u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4355 u91 91),(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5318 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨Z3092,(R Z6961 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z361 68),(R Z4663 u112 112),Z7718,(R u68 Z361 68)⟩,⟨Z1394,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1394,Z1394⟩,⟨(R u15 Z2411 15),Z6422,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3467,(R (R Z7081 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z655 14),(R Z5099 u91 91),Z7840,(R u14 Z655 14)⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z6740,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3759,(R Z7228 u94 94),Z3759,Z3759⟩⟩,⟨⟨Z901,(R (R Z5210 u87 87) u91 91),Z901,Z901⟩,⟨Z1948,(R Z5801 u112 112),Z1948,Z1948⟩,⟨Z2904,Z6853,Z2904,Z2904⟩,⟨(R Z4146 u103 103),Z7364,(R Z4146 u103 103),(R Z4146 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4414,(R Z7593 u94 94),(R u68 Z166 68)⟩,⟨Z1186,(R Z5356 u112 112),Z1186,Z1186⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨(R Z3180 u64 64),(R Z6995 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4694,(R Z7748 u94 94),(R u65 Z427 65)⟩,⟨(R Z1444 u91 91),(R (R Z5494 u91 91) u114 114),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2475 u64 64),Z6526,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3563,(R Z7134 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u14 Z671 14),Z5134,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z6775,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3801,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z976 4),(R Z5231 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R Z5845 u112 112),Z1974,Z1974⟩,⟨(R u57 Z2929 57),Z6884,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4206 u87 87),Z7430,(R Z4206 u87 87),(R Z4206 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4506,Z7635,(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z5404 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6238,Z2267,Z2267⟩,⟨Z3255,(R (R Z7021 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R Z541 u79 79),Z4732,Z7779,(R Z541 u79 79)⟩,⟨(R u14 Z1506 14),(R Z5525 u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2635,(R (R Z6650 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3595,Z7167,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5172 u112 112) u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),Z5701,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3860,Z7287,Z3860,Z3860⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5264 u87 87) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,(R Z5861 u114 114),Z2038,Z2038⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6910,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R Z4254 u91 91),Z7471,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u112 112),(R (R Z7478 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z5281 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,Z5866,Z2047,Z2047⟩,⟨Z2999,Z6915,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4526 u103 103) u112 112),(R Z7646 u94 94),(R u14 Z248 14)⟩,⟨(R Z1282 u91 91),Z5409,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z6274,Z2278,Z2278⟩,⟨(R (R Z3260 u125 125) u128 128),Z7031,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5062 u87 87) u103 103),(R (R Z7786 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u14 Z1517 14),Z5530,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2649,(R (R Z6670 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3641,(R Z7178 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z722 15),(R Z5177 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),Z6813,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3868,Z7295,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4328 u91 91) u103 103),Z7510,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5305 u87 87),Z1100,Z1100⟩,⟨(R u106 Z2176 106),Z6002,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3039 121),Z6942,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z334,Z4620,(R Z7688 u94 94),Z334⟩,⟨Z1338,(R Z5429 u91 91),Z1338,Z1338⟩,⟨(R u14 Z2368 14),Z6358,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3412,Z7066,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z590 68),Z5085,(R (R Z7822 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5568 u112 112),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2698,Z6725,Z2698,Z2698⟩,⟨Z3719,Z7200,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5193 u87 87) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5744 u103 103),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2878,(R (R Z6838 u64 64) u128 128),Z2878,Z2878⟩,⟨(R Z3930 u103 103),Z7339,(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4364 u91 91),Z7571,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R Z5324 u91 91),Z1130,Z1130⟩,⟨Z2207,Z6086,Z2207,Z2207⟩,⟨(R Z3100 u128 128),Z6975,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4672 u112 112),(R (R Z7731 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1415 u32 32),(R (R Z5463 u91 91) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z6446 u64 64) u128 128),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3534,Z7099,Z3534,Z3534⟩⟩,⟨⟨(R u14 Z660 14),Z5106,(R (R Z7848 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R Z1706 u105 105),(R Z5654 u103 103),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2735 53),Z6749,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3776,(R (R Z7237 u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5217 u87 87) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1961,Z5812,Z1961,Z1961⟩,⟨(R Z2910 u128 128),Z6863,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z4174,(R (R Z7382 u64 64) u128 128),Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4485 u112 112),Z7599,(R u68 Z171 68)⟩,⟨Z1221,(R Z5369 u103 103),Z1221,Z1221⟩,⟨(R Z2237 u105 105),(R (R Z6166 u64 64) u128 128),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7002,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4704,(R Z7756 u94 94),(R Z464 u42 42)⟩,⟨Z1471,(R Z5499 u91 91),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6550 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7141,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5142 u103 103) u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1813 u103 103),(R Z5688 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2756 53),Z6784,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3826,(R (R Z7264 u64 64) u128 128),Z3826,Z3826⟩⟩,⟨⟨(R u4 Z986 4),(R Z5249 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,(R Z5850 u112 112),Z1986,Z1986⟩,⟨(R u121 Z2938 121),Z6892,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4230 u87 87) u114 114),(R Z7447 u94 94),(R (R Z4230 u87 87) u114 114),(R (R Z4230 u87 87) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4298,Z7484,(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R (R Z5293 u87 87) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2068,Z5870,Z2068,Z2068⟩,⟨(R u57 Z3003 57),Z6920,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4538 u103 103),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z275 u78 78)⟩,⟨Z1302,Z5414,Z1302,Z1302⟩,⟨(R u109 Z2323 109),Z6294,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R (R Z7036 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z561 4),(R Z5069 u87 87),(R (R Z7796 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1553,(R (R Z5536 u103 103) u114 114),Z1553,Z1553⟩,⟨Z2662,Z6694,Z2662,Z2662⟩,⟨Z3647,Z7184,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z728 15),(R Z5181 u114 114),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1857 68),(R Z5720 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),Z6820,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3876,Z7302,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4344 u91 91) u112 112),(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R Z5309 u87 87),Z1105,Z1105⟩,⟨(R u106 Z2181 106),Z6022,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3073 u64 64),Z6946,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4654 u112 112),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 Z341 4)⟩,⟨Z1346,(R (R Z5447 u91 91) u112 112),Z1346,Z1346⟩,⟨(R u106 Z2391 106),Z6386,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3420,Z7071,Z3420,Z3420⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5090 u91 91),(R (R Z7831 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1649 96),(R Z5572 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2713 u114 114),Z6732,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3726,(R (R Z7214 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5202 u87 87) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5748 u103 103),Z1931,Z1931⟩,⟨(R Z2883 u64 64),(R Z6844 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3959,(R (R Z7352 u64 64) u128 128),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4393 u112 112),Z7581,(R u68 Z159 68)⟩,⟨Z1137,(R Z5333 u112 112),Z1137,Z1137⟩,⟨Z2215,Z6106,Z2215,Z2215⟩,⟨(R Z3104 u128 128),(R Z6982 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4680 u114 114),(R Z7737 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),(R Z5479 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2459,Z6470,Z2459,Z2459⟩,⟨Z3540,(R (R Z7117 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u14 Z664 14),Z5112,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1734 u42 42),(R Z5659 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),Z6757,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3784,(R (R Z7247 u64 64) u128 128),Z3784,Z3784⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5221 u87 87) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1966,(R (R Z5838 u112 112) u114 114),Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4188,Z7395,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4494,Z7620,(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),Z5387,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨(R Z487 u78 78),Z4716,(R Z7763 u94 94),(R Z487 u78 78)⟩,⟨Z1487,(R Z5504 u91 91),Z1487,Z1487⟩,⟨Z2576,(R (R Z6598 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3583,Z7146,Z3583,Z3583⟩⟩,⟨⟨(R u15 Z710 15),(R Z5146 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1817 u103 103),(R Z5692 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2760 53),Z6791,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3830,Z7275,Z3830,Z3830⟩⟩,⟨⟨(R u68 Z999 68),(R Z5254 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2001,(R Z5854 u114 114),Z2001,Z2001⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4238 u87 87),(R (R (R Z7452 u64 64) u94 94) u128 128),(R Z4238 u87 87),(R Z4238 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4304,(R (R Z7488 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5297 u87 87) u112 112),Z1076,Z1076⟩,⟨(R Z2079 u103 103),Z5958,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3013 57),Z6927,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z281,(R Z4548 u103 103),Z7667,Z281⟩,⟨Z1317,(R Z5419 u91 91),Z1317,Z1317⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6310 u94 94),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3341,Z7044,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R Z5073 u91 91),Z7803,(R u68 Z574 68)⟩,⟨(R u15 Z1567 15),(R Z5540 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2668,Z6714,Z2668,Z2668⟩,⟨Z3680,(R Z7192 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z758,Z5185,Z758,Z758⟩,⟨(R u68 Z1863 68),(R Z5724 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z6826,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3880,Z7311,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R Z4352 u91 91),(R (R Z7538 u64 64) u128 128),Z88⟩,⟨Z1118,(R Z5313 u91 91),Z1118,Z1118⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6038,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3086,(R (R Z6958 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z351 4),(R Z4660 u112 112),Z7712,(R u4 Z351 4)⟩,⟨Z1363,(R Z5453 u91 91),Z1363,Z1363⟩,⟨(R u15 Z2408 15),Z6406,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3460,Z7078,Z3460,Z3460⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5096 u91 91) u114 114),Z7837,(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5577,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2717,Z6736,Z2717,Z2717⟩,⟨Z3732,Z7221,Z3732,Z3732⟩⟩,⟨⟨Z882,(R Z5206 u87 87),Z882,Z882⟩,⟨Z1939,(R Z5798 u112 112),Z1939,Z1939⟩,⟨Z2897,Z6850,Z2897,Z2897⟩,⟨(R Z4130 u91 91),(R Z7359 u94 94),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4404,(R Z7589 u94 94),(R u68 Z163 68)⟩,⟨Z1154,Z5339,Z1154,Z1154⟩,⟨Z2223,Z6122,Z2223,Z2223⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z418 65),(R Z4686 u114 114),(R Z7742 u94 94),(R u65 Z418 65)⟩,⟨Z1436,(R (R Z5491 u91 91) u112 112),Z1436,Z1436⟩,⟨Z2467,Z6506,Z2467,Z2467⟩,⟨Z3547,(R Z7128 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u14 Z668 14),Z5129,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1765,(R Z5673 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3791,(R Z7253 u94 94),Z3791,Z3791⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5228 u87 87) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1971,(R (R Z5842 u112 112) u114 114),Z1971,Z1971⟩,⟨(R u57 Z2926 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4195 u87 87) u91 91),(R (R Z7410 u64 64) u128 128),(R (R Z4195 u87 87) u91 91),(R (R Z4195 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4502,(R (R Z7631 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5401 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z6218,Z2261,Z2261⟩,⟨(R Z3235 u64 64),Z7013,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4727,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u15 Z512 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5508 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2613,Z6638,Z2613,Z2613⟩,⟨Z3591,Z7160,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z714 15),Z5161,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R Z6796 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3854,(R (R Z7282 u64 64) u128 128),Z3854,Z3854⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5261 u87 87) u103 103) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2031,(R Z5858 u114 114),Z2031,Z2031⟩,⟨(R u57 Z2953 57),Z6906,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4248 u87 87),Z7458,(R Z4248 u87 87),(R Z4248 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4314 u91 91),Z7495,(R u65 Z32 65)⟩,⟨Z1093,(R (R Z5301 u87 87) u114 114),Z1093,Z1093⟩,⟨(R (R Z2105 u42 42) u45 45),Z5974,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z3027 121),Z6933,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4594 u112 112),(R (R Z7677 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1334,(R (R Z5425 u91 91) u114 114),Z1334,Z1334⟩,⟨Z2348,Z6334,Z2348,Z2348⟩,⟨Z3355,Z7056,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z583 68),Z5079,Z7810,(R u68 Z583 68)⟩,⟨Z1571,Z5556,Z1571,Z1571⟩,⟨Z2677,Z6720,Z2677,Z2677⟩,⟨Z3686,Z7196,Z3686,Z3686⟩⟩,⟨⟨(R u14 Z771 14),Z5189,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u117 Z1903 117),(R (R Z5735 u103 103) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z6831,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3884,Z7323,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4356 u91 91),(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R (R Z5320 u91 91) u112 112),Z1125,Z1125⟩,⟨Z2191,(R Z6062 u94 94),Z2191,Z2191⟩,⟨Z3093,Z6964,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z365 68),(R Z4664 u112 112),Z7720,(R u68 Z365 68)⟩,⟨Z1396,(R (R Z5459 u91 91) u103 103),Z1396,Z1396⟩,⟨(R u15 Z2419 15),Z6426,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z656 14),(R Z5100 u91 91),(R (R Z7841 u64 64) u128 128),(R u14 Z656 14)⟩,⟨(R u1 Z1663 1),Z5583,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),Z6742,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3761,Z7229,Z3761,Z3761⟩⟩,⟨⟨Z911,(R (R (R Z5211 u87 87) u91 91) u103 103),Z911,Z911⟩,⟨Z1952,(R Z5803 u114 114),Z1952,Z1952⟩,⟨(R Z2906 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨(R Z4161 u112 112),Z7365,(R Z4161 u112 112),(R Z4161 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4418,(R Z7594 u94 94),(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),Z5359,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨(R Z3181 u64 64),(R Z6997 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4697,(R Z7749 u94 94),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5495 u91 91) u114 114),Z1447,Z1447⟩,⟨(R Z2477 u64 64),(R (R Z6530 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3566,(R Z7135 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u14 Z672 14),Z5135,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1789,Z5677,Z1789,Z1789⟩,⟨(R (R u117 Z2752 117) u125 125),Z6776,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3803,Z7259,Z3803,Z3803⟩⟩,⟨⟨(R u4 Z978 4),(R Z5232 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R Z5846 u112 112),Z1975,Z1975⟩,⟨(R u121 Z2930 121),Z6885,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4210 u87 87) u103 103),(R (R Z7433 u64 64) u128 128),(R (R Z4210 u87 87) u103 103),(R (R Z4210 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4510,Z7636,(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5405 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),Z6250,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3256,Z7023,Z3256,Z3256⟩⟩,⟨⟨(R Z543 u91 91),(R Z5057 u87 87),(R (R Z7781 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1507,(R Z5526 u114 114),Z1507,Z1507⟩,⟨Z2639,Z6654,Z2639,Z2639⟩,⟨Z3596,(R (R Z7169 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z718 15),(R Z5173 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1834 4),Z5702,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),(R Z6808 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3861,(R (R Z7289 u64 64) u128 128),Z3861,Z3861⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5265 u87 87) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,(R Z5862 u114 114),Z2039,Z2039⟩,⟨(R u121 Z2976 121),Z6911,(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨Z4258,(R (R Z7473 u64 64) u128 128),Z4258,Z4258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33773 ok33773)
