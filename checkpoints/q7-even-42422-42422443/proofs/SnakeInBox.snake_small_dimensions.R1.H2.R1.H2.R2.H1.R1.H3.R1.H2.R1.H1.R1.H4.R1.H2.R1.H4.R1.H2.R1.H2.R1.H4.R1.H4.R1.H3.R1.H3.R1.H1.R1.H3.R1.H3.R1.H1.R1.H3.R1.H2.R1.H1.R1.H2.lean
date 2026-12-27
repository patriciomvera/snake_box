import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s43312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1153025969352065062) (lf 90117)) (node (lf 3825606697) (lf 8926216256) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 8486529196882861523002) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040484) (lf 1022435876628267088) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1384581) (lf 3408207) (lf 1153035866164822072) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1135043454465704056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1144040757645934694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 1153024868095590412) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 3375485) (lf 1153043564356943952) (lf 11879456911)) (node (lf 33538930286613) (lf 13690945612) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 1130494776001740822) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 8117504219226196017166) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 16643981319) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 94565516918828) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885015) (lf 936845487771353136) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887647) (lf 1153024868766679062) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597573) (lf 3408175) (lf 7674692308155511570480) (lf 1597573)) (node (lf 3020251171) (lf 1117004866700378188) (lf 3020251171) (lf 3020251171)) (node (lf 8486466157489704943750) (lf 7516930112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 1044959922884509788) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403029131) (lf 3440987) (lf 8117504244514963456060) (lf 10403029131)) (node (lf 105015240155307) (lf 11677368366) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629901) (lf 1022424876948422668) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 1153049057351761932) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 11543085061) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 125358687682646) (lf 12819259559) (lf 12819259559)) (node (lf 14564352149) (lf 1130506870898262042) (lf 14564352149) (lf 14564352149)) (node (lf 8523800663) (lf 6789194534027151147028) (lf 8523800663) (lf 8523800663))) (node (node (lf 122058542596238) (lf 94566926204972) (lf 122058542596238) (lf 122058542596238)) (node (lf 69823350956079) (lf 1026916379263500334) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369947) (lf 1022431476971077688) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 1153024869035114522) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3326265) (lf 8191246178216592326704) (lf 565253)) (node (lf 12550758539) (lf 117656804606038) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 8486529206778466173004) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 6051198665889813790732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552868493) (lf 3424615) (lf 8117540274411494113342) (lf 112711552868493)) (node (lf 35737416622125) (lf 13825065012) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 846754801915494414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 6493947546356924235790) (lf 8523735143) (lf 8523735143))) (node (node (lf 1252047976952643590) (lf 524295) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94300641436780481642561560) (lf 139653278580836) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 52232775721031) (lf 1022424878559035428) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904768684216) (lf 1153024868632461332) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 55528894341157) (lf 1116988373152940039) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 1144009971320356910) (lf 35738356228145) (lf 35738356228145)) (node (lf 140202699579599) (lf 972880880249536572) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204807) (lf 3195205) (lf 8191201146618365050936) (lf 204807)) (node (lf 103915460059301) (lf 139646903238746) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 1135020364117442638) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 7674593209172499939340) (lf 893027) (lf 893027))) (node (node (lf 13892706443) (lf 3539313) (lf 1153049061109858372) (lf 13892706443)) (node (lf 97318457409704) (lf 12483166266) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125297862) (lf 1022418280415428628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 1153018271159943182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 729113) (lf 737287) (lf 729113) (lf 729113)) (node (lf 103916399648939) (lf 837764092583641132) (lf 103916399648939) (lf 103916399648939)) (node (lf 122609976631495) (lf 1022424878693253158) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224653533) (lf 1153006177068728342) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11342766243) (lf 138547391594548) (lf 11342766243) (lf 11342766243)) (node (lf 14161633475) (lf 1135024762163740724) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 140752723623998) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 8191291207615796346916) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 1153035864956862502) (lf 286727)) (node (lf 11879653543) (lf 136347495432197) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 113255738097728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1022439175163199568) (lf 1892455) (lf 1892455))) (node (node (lf 1646737) (lf 3211601) (lf 8560289150480558047288) (lf 1646737)) (node (lf 26941189349415) (lf 102266124582956) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301387) (lf 1022395190134030348) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 1153029266142167052) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3473789) (lf 1153043564893814872) (lf 14027202705)) (node (lf 64324987297813) (lf 136353133035596) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 1022425977131155478) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 1153040261392826382) (lf 1728691) (lf 1728691))) (node (node (lf 14966546583) (lf 16912449543) (lf 14966546583) (lf 14966546583)) (node (lf 68723570810925) (lf 1035922479812231212) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711884953) (lf 1022439173015715888) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118554302) (lf 1153030366324899862) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597575) (lf 3260721) (lf 8560136023695180660784) (lf 1597575)) (node (lf 3959808043) (lf 113258623877198) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1135032458745249856) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 140752723886174) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3318163) (lf 8191327249606954909756) (lf 11476787339)) (node (lf 131403519221927) (lf 113261375242286) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 1022438071088152588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7231790287708884205582) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954128038) (lf 138552827412566) (lf 104465954128038) (lf 104465954128038)) (node (lf 14832836805) (lf 1022431474957811738) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543863466164312) (lf 1153018271562596372) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 158333969563664) (lf 1135001673023848492) (lf 158333969563664) (lf 158333969563664)) (node (lf 1564859) (lf 7600977388355065577518) (lf 1564859) (lf 1564859)) (node (lf 16913244364) (lf 1044959920468590648) (lf 16913244364) (lf 16913244364)) (node (lf 3326211) (lf 8191327230915257237530) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3473723) (lf 8191291214212866113584) (lf 1613957)) (node (lf 33538124898317) (lf 1035945571099918422) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638077641) (lf 1035940071998275660) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 8191020978444014092300) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918828891447050372) (lf 3342697) (lf 8191345265104976052286) (lf 918828891447050372)) (node (lf 35737416605713) (lf 15435874356) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609573945543) (lf 936826794463068174) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 7010501416418004992014) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642899) (lf 13690830855) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 936838890701586468) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 1153029266679037972) (lf 1007707) (lf 1007707))) (node (node (lf 125905692565667) (lf 112159112134708) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575929) (lf 112155286831156) (lf 4362575929) (lf 4362575929)) (node (lf 139652943757518) (lf 1022438074309378108) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326221) (lf 8117396144929766834212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3342661) (lf 7969849224932702535736) (lf 335889)) (node (lf 97318390243469) (lf 125353251962980) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 9150611998930776129622) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007727) (lf 7674638245168773726220) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 3473779) (lf 1153040265150922822) (lf 1187857)) (node (lf 97318323159184) (lf 13690830912) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125265038) (lf 1130511268542185492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 8560117990604973473806) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 15301640199) (lf 14563877015) (lf 14563877015)) (node (lf 102816351084699) (lf 7896044227642150830124) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917878962176150) (lf 1022435873809694758) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153060609606910172) (lf 8560027923010472411158) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 127005338427555) (lf 927843786745823290) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 1144039658134208564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022435875822960708) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 8191345250811324891172) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 7010591507102250238000) (lf 548875)) (node (lf 12416524453) (lf 139646903238720) (lf 12416524453) (lf 12416524453)) (node (lf 118211393151171) (lf 1135020364117164096) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 140751448006736) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 7969849227131725791292) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 1022407284762116108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 8191291194421656813580) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 3383707) (lf 1153049062854688862) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 13825163342) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 1022439171270885398) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 6789077440436839301140) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819030159) (lf 17046683655) (lf 12819030159) (lf 12819030159)) (node (lf 138551150198956) (lf 1135001672419770412) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398212635) (lf 140754334122032) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304359002361) (lf 1153042460952985622) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8117423173124600873008) (lf 1335443)) (node (lf 11745468587) (lf 1035941170838618119) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1144040757645852736) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 5460875833932270125068) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1153049060572987452) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 126455514972206) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 140754333827084) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484301) (lf 1153002877996924942) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243022085866012676) (lf 1089588) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 104465551376534) (lf 917594) (lf 104465551376534) (lf 104465551376534)) (node (lf 120960776290500) (lf 1044959918455324698) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496542763149099064) (lf 8117396136133673811988) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476967587) (lf 927837189676056622) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 927837188266770478) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1022421581634715708) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 1153049058291286042) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3309885) (lf 1153040263674527792) (lf 319495)) (node (lf 33538124849165) (lf 1135024762768031830) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 963883577471844430) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 1153003977374351372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593089371192508422) (lf 3506539) (lf 8191246189211708604484) (lf 9961593089371192508422)) (node (lf 62126769446929) (lf 17046683700) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609573945487) (lf 1022439170734014478) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 1153011674090078222) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 13825064967) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 138555109113976) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 1022439172210409508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 8191291198819703324692) (lf 2056379) (lf 2056379))) (node (node (lf 1026913085091496068) (lf 8926216244) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 125351036977204) (lf 1597507) (lf 1597507)) (node (lf 778321) (lf 1044959920737026108) (lf 778321) (lf 778321)) (node (lf 3260687) (lf 8117414159328276348964) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3260743) (lf 7674728341350577111096) (lf 598057)) (node (lf 130304007577741) (lf 1135032459349426276) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 126451354222682) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 6936804511016068513804) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 3375481) (lf 1153049061244076102) (lf 5435957263)) (node (lf 3959840787) (lf 15301640256) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 8117423154432903200782) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 94564040310828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 140752723427366) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 6936768487716607623190) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 1116994971095728186) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 1144050653250650164) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 1153049058962374692) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 8191183127821809025072) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 112159112249420) (lf 15637881001) (lf 15637881001)) (node (lf 7896134315035445444742) (lf 117655261069376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 1044959922616074328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3277145) (lf 1153029269363392572) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 11543642156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 846753702403866636) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 1153040261258608652) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 136353267253326) (lf 12416606359) (lf 12416606359)) (node (lf 14430134467) (lf 1022407285701640218) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 7231862348601457147924) (lf 8523817079) (lf 8523817079))) (node (node (lf 104463940632718) (lf 94566925991980) (lf 104463940632718) (lf 104463940632718)) (node (lf 16912982188) (lf 918829986595995694) (lf 16912982188) (lf 16912982188)) (node (lf 104576584816600607743361050) (lf 1022421581366280248) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249059068) (lf 7010510430214329516058) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1089541) (lf 3211577) (lf 7674728336952530599984) (lf 1089541)) (node (lf 11745452195) (lf 1135020364721520718) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 1144052852273938496) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 6789041407241773760524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 8117504245614475083838) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 139649654702126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534031) (lf 1022407284896333838) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211047) (lf 6936651389728249266190) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 126459138850916) (lf 66524816023593) (lf 66524816023593)) (node (lf 120960776175764) (lf 1022418281489170468) (lf 120960776175764) (lf 120960776175764)) (node (lf 136904835801273) (lf 7674692292762348781588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013887651) (lf 1026916381478387758) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 52232909938767) (lf 891816086956720188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 7231916400593078714404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3408193) (lf 1153049059767681072) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 125353386082394) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214667) (lf 9150611994532729618510) (lf 5302214667) (lf 5302214667)) (node (lf 9150634525732254580904) (lf 6936714439023520940044) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96216999387275) (lf 3441009) (lf 8560226106682844512324) (lf 96216999387275)) (node (lf 91882494649641645356941328) (lf 117660227125306) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609439694991) (lf 1022401787740766228) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129454063665) (lf 6789194530728616263694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 14362001415) (lf 204821) (lf 204821)) (node (lf 94905178115550791936065562) (lf 7600842279266732589100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 846767996055027750) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 8191345242015231868948) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 126452897726516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 113257214492724) (lf 13356277955) (lf 13356277955)) (node (lf 729169) (lf 1022424880303865918) (lf 729169) (lf 729169)) (node (lf 3195157) (lf 7674701308757696561188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3391821) (lf 7969930289725995352120) (lf 1384583)) (node (lf 130304812884109) (lf 1135033558861054054) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468997) (lf 9150621013826612281444) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941731) (lf 8191183108030599725068) (lf 1941731) (lf 1941731))) (node (node (lf 401425) (lf 3473785) (lf 8191345275000580702288) (lf 401425)) (node (lf 12550824099) (lf 16912449600) (lf 12550824099) (lf 12550824099)) (node (lf 7583965257) (lf 140752723279892) (lf 7583965257) (lf 7583965257)) (node (lf 811059) (lf 8191237152325639897102) (lf 811059) (lf 811059))) (node (node (lf 1270064574753816586) (lf 917511) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 35738222026797) (lf 8486430109994477797420) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 1022421580829409328) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529086) (lf 8117396137233185439766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046766631) (lf 113254932676615) (lf 7046766631) (lf 7046766631)) (node (lf 15369609413) (lf 7896134307331279798330) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 1022438074980466758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 6936804525309719674918) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 7674728331454972461094) (lf 155653)) (node (lf 7046832169) (lf 125353251864640) (lf 7046832169) (lf 7046832169)) (node (lf 56630151012419) (lf 927853678659469376) (lf 56630151012419) (lf 56630151012419)) (node (lf 8707908163813707907236) (lf 990906273875329104) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1646725) (lf 3440975) (lf 8191327247407931654200) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1144050653250650119) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9372063008604333998182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056431) (lf 7674701295563557027852) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 3391869) (lf 1153049061915164752) (lf 14026940559)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 1022418280549646358) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 8191291195521168441358) (lf 2056371) (lf 2056371))) (node (node (lf 102264984453258) (lf 16644104312) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738221977645) (lf 1144008871808548908) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564384921) (lf 1022435874480783408) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 7674701301061115166742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1138823) (lf 3457327) (lf 7969840213335401267248) (lf 1138823)) (node (lf 3959791659) (lf 1135019265209892940) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 139646433181760) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 140752723869788) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3473755) (lf 8191291220809935880252) (lf 11476770955)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 1022425976460066828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 6051198666989325418510) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 11543814188) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 126458199326806) (lf 12819259543) (lf 12819259543)) (node (lf 14832787653) (lf 1022421579353014298) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679))) (node (node (lf 999903581216882830) (lf 1026915281966759980) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 69823216705583) (lf 95665028333614) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718605901) (lf 1022435875017654328) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 8117504225823265783834) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3359035) (lf 1153030368069730352) (lf 1155205)) (node (lf 1417261) (lf 1026938371710943318) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1026932872743518284) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 6936642381429482881036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3457383) (lf 8191327250706466537534) (lf 774698310208405636)) (node (lf 62125695688749) (lf 14362001460) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 1022420479036063758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 7010456380421731205134) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253527) (lf 1105984) (lf 1253527) (lf 1253527)) (node (lf 16711622825) (lf 15435956326) (lf 16711622825) (lf 16711622825)) (node (lf 52232775720983) (lf 1022425978070679588) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058409375531192) (lf 7674701299961603538964) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88253503491431971867082756) (lf 1135002772535476270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 102258876825652) (lf 4362592313) (lf 4362592313)) (node (lf 14967038159) (lf 1022435875286089788) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3227973) (lf 8560136028093227171896) (lf 335879)) (node (lf 95119232770189) (lf 139647037456474) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1144027563506401358) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 6789194529629104635916) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 3359091) (lf 8117504250012521594950) (lf 113811198697611)) (node (lf 797232803100295312) (lf 136351925076026) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191291231262545068174) (lf 846758100450377748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 6936804512115580141582) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5973155865) (lf 1106010) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 94562295382060) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 6789140491931134230550) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745435815) (lf 139646903238708) (lf 11745435815) (lf 11745435815)) (node (lf 8338874188302428700867) (lf 7516930100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 140754334236734) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 8560226089090658467876) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 1153040263003439142) (lf 548871)) (node (lf 12416524455) (lf 136348368306240) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1026933971449659456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 1044959922079203408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384601) (lf 3359063) (lf 1153043562746331192) (lf 1384601)) (node (lf 34637904994347) (lf 11543248940) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082829) (lf 1022398488668962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 7674737324360576057356) (lf 1859755) (lf 1859755))) (node (node (lf 936845489248256140) (lf 3506557) (lf 8560289170271767347292) (lf 936845489248256140)) (node (lf 93089501971846011145191444) (lf 138552156323916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1022431474689376278) (lf 1728595) (lf 1728595)) (node (lf 137454121795762) (lf 1153042460416114702) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12819062927) (lf 16912539772) (lf 12819062927) (lf 12819062927)) (node (lf 11658900736126696718380) (lf 9150620983040286703660) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1117012018962432152) (lf 1044959919931719728) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153061709118423230) (lf 8117504223624242528278) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1153024870511509552) (lf 1204363)) (node (lf 3154468875) (lf 113258758094926) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 1144039658134208576) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 140754334498910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3375457) (lf 1153040264479834172) (lf 13624270987)) (node (lf 105015240155279) (lf 117659421818926) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1022439170599796748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 7674512145478718750734) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 11677319175) (lf 1220629) (lf 1220629)) (node (lf 104465954128022) (lf 139652339056726) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832836757) (lf 1022435873004388378) (lf 14832836757) (lf 14832836757)) (node (lf 13872496543863466164280) (lf 6936804515414115024916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1335331) (lf 1144008872278605868) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 918829989012013102) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 140752723574840) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8191345245313766752282) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8560226095687728234544) (lf 1105927)) (node (lf 33538393350181) (lf 117656670568534) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 9150621000632472748108) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 1153002877862707212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891648401540) (lf 3359083) (lf 1153043563148984382) (lf 918828891648401540)) (node (lf 62126769446957) (lf 917556) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967751) (lf 1022431474152505358) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 7231862345302922264590) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 13691314252) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399019) (lf 16643981424) (lf 34638710399019) (lf 34638710399019)) (node (lf 47834326425623) (lf 972867686110003236) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 7674737328758622568468) (lf 1007675) (lf 1007675))) (node (node (lf 125905692598437) (lf 113258623778868) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575921) (lf 113254932676660) (lf 4362575921) (lf 4362575921)) (node (lf 778333) (lf 999902478013808700) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3162439) (lf 8191210153817619808312) (lf 598033)) (node (lf 130304007577765) (lf 1117018059967332357) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1144031961552912470) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 8117360102938608271372) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3506547) (lf 1153042464174211142) (lf 1140973581)) (node (lf 1466419) (lf 13825065024) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1022425976996937748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 1153022669206519822) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 837764096207568940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 1022438072832983078) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606910140) (lf 1153011674626949142) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15503515811) (lf 963872583764852794) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 126451354222644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859779) (lf 1022438074846249028) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 8560280132286187012132) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 7674674293757002055728) (lf 286739)) (node (lf 15637749925) (lf 139646432968711) (lf 15637749925) (lf 15637749925)) (node (lf 127007486173379) (lf 1144027563506122816) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 140754334384208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1138699) (lf 3178841) (lf 8191210156016643063868) (lf 1138699)) (node (lf 34637904994319) (lf 11543461932) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 1022408384273760268) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593222676) (lf 125358150811726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 1044959918186889238) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 1153003977911222292) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966513807) (lf 17046757502) (lf 14966513807) (lf 14966513807)) (node (lf 16912982202) (lf 1144008871808729132) (lf 16912982202) (lf 16912982202)) (node (lf 104576584825608357357961290) (lf 846777891659677752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304291885304) (lf 1153043560464629782) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1597587) (lf 3473717) (lf 8191210149419573297200) (lf 1597587)) (node (lf 11611234467) (lf 113258624057422) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 138546787516480) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 5534662810227242549260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3514795) (lf 8191246185913173721150) (lf 1155085)) (node (lf 7010555477762724118670) (lf 11677859886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 1022398488803180558) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 6051207674188580175886) (lf 16980484269) (lf 16980484269))) (node (node (lf 1243022086067363844) (lf 425991) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1515577) (lf 16643981402) (lf 1515577) (lf 1515577)) (node (lf 120960776290452) (lf 140752723329050) (lf 120960776290452) (lf 120960776290452)) (node (lf 141303956185305) (lf 8560117993903508357140) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013838499) (lf 963865983540641797) (lf 12013838499) (lf 12013838499)) (node (lf 1564847) (lf 9298086850338686091310) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 882808887701962812) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3309887) (lf 8191345257408394657840) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1144031962022789206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 9371909873022863589454) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129425608) (lf 6051225687487578062860) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 8560181070686570725444) (lf 81605370723237347941498886)) (node (lf 91880723694654925561987088) (lf 12482773050) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967695) (lf 1044959917650018318) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 7305658328797149446158) (lf 17114718383) (lf 17114718383))) (node (node (lf 204823) (lf 13825531982) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665770) (lf 139654620758136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511405016791359471638) (lf 1044959919126413348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072701) (lf 8560226080294565445652) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284114751620) (lf 125353251864628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 138546787123252) (lf 4765294659) (lf 4765294659)) (node (lf 6241853521) (lf 140750105632828) (lf 6241853521) (lf 6241853521)) (node (lf 3293455) (lf 8191201135623248773156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 8560172056890246201400) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 126452763590758) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 139646433362010) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 7010591487311040937996) (lf 614443) (lf 614443))) (node (node (lf 139277) (lf 3408249) (lf 8117540284307098763344) (lf 139277)) (node (lf 1532083) (lf 15435874368) (lf 1532083) (lf 1532083)) (node (lf 5436465225) (lf 1022438071625023508) (lf 5436465225) (lf 5436465225)) (node (lf 974931) (lf 1153025967741452302) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 1035922479140831276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973401673) (lf 1022418282294476848) (lf 5973401673) (lf 5973401673)) (node (lf 69826975096895) (lf 1153018271696814102) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2751782949) (lf 1135009369605242938) (lf 2751782949) (lf 2751782949)) (node (lf 15369543875) (lf 927843783054721082) (lf 15369543875) (lf 15369543875)) (node (lf 64328208785445) (lf 140754334285892) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244315) (lf 6789194543922755797030) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 8560118009296671146032) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1026932874152804428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 1135024762163740736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166999238) (lf 140752723837016) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2885902347) (lf 3342681) (lf 8117459208518689669180) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 136350985551916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022420478901846028) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 8191345237617185357836) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 138552290541646) (lf 12819308711) (lf 12819308711)) (node (lf 14430134419) (lf 1022408385213284378) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7674584206371291693076) (lf 8121147495) (lf 8121147495))) (node (node (lf 122056126677134) (lf 918828890909671468) (lf 122056126677134) (lf 122056126677134)) (node (lf 1564735) (lf 927837185984954414) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1022424879901212728) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059064) (lf 7010555466210603302938) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 106501) (lf 3227961) (lf 8117450194722365145136) (lf 106501)) (node (lf 12550791339) (lf 1144027563976278094) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 8412643151291691417676) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 7674485122781442850828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797121270329483268) (lf 3457381) (lf 8191291221909447508030) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 12482723892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 1022408384407977998) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 7305586271203111387150) (lf 8523751535) (lf 8523751535))) (node (node (lf 1252013892092182534) (lf 12482723847) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11511056563710483300376) (lf 15301738596) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761367) (lf 846766896543399972) (lf 1761367) (lf 1761367)) (node (lf 140754200363224) (lf 8117414150532183326740) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 8338730055520019054755) (lf 1035923580733145134) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356260921) (lf 95665028546606) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364451415) (lf 1022425979681292348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7010609525898806263864) (lf 1630343)) (node (lf 97318390292645) (lf 126452763508826) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521091) (lf 1035941171509903438) (lf 6107521091) (lf 6107521091)) (node (lf 1117020816129196200) (lf 7674584201973245181964) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745239183) (lf 3457393) (lf 1153035866970128452) (lf 11745239183)) (node (lf 97318524526761) (lf 12482986042) (lf 97318524526761) (lf 97318524526761)) (node (lf 131406606491847) (lf 1022407285298987028) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577312605488510992464) (lf 6936768483318561112078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 14362402902) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 783720899202629676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881991) (lf 1022420480646676518) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675216444) (lf 1153042460818767892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 8926396468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 1135020364117164084) (lf 13624713411) (lf 13624713411)) (node (lf 1585318752055656528) (lf 936853182742134846) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3227925) (lf 7674728330355460833316) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3457357) (lf 8117504242315940200504) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1144040758115811430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 9371981942711529554020) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056429) (lf 1153022669072302092) (lf 2056429) (lf 2056429))) (node (node (lf 663569) (lf 3506553) (lf 8560280156475442823248) (lf 663569)) (node (lf 12550824083) (lf 17046683712) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1153029266276384782) (lf 679987) (lf 679987))) (node (node (lf 1270064576834265106) (lf 1106032) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723839311931) (lf 927836088755142700) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901657) (lf 1022424879364341808) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 8560117995003019984918) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288670245) (lf 117653516058629) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 927843785336537146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 1022439174492110918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1153030367398641702) (lf 90119)) (node (lf 7046897705) (lf 125353386082368) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 112157702848576) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044961022799544484) (lf 1022438075651555408) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1253521) (lf 3457359) (lf 8560280143281303289912) (lf 1253521)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 138001326563388) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958091) (lf 8117423153333391573004) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3416479) (lf 8191345279398627213400) (lf 11879456909)) (node (lf 33538661720085) (lf 126457528238156) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199888) (lf 846759199962005526) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 1153035863346249742) (lf 1859795) (lf 1859795))) (node (node (lf 10403111055) (lf 16912449541) (lf 10403111055) (lf 10403111055)) (node (lf 68723839311925) (lf 1026915280557473836) (lf 68723839311925) (lf 68723839311925)) (node (lf 136903762043033) (lf 1022438073504071728) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358756543) (lf 1153025968278323222) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204359) (lf 3211569) (lf 8117414165925346115632) (lf 1204359)) (node (lf 3020251147) (lf 963883578881130574) (lf 3020251147) (lf 3020251147)) (node (lf 4899528773) (lf 1035953265466703936) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 140754334482524) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3490139) (lf 1153035866433257532) (lf 13624254603)) (node (lf 105015240155303) (lf 11677466670) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 1022431474018287628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 6789068429939049660430) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 14362214486) (lf 12013854871) (lf 12013854871)) (node (lf 14832787605) (lf 1022424877887946778) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 7010555462912068419604) (lf 2039929) (lf 2039929))) (node (node (lf 532505) (lf 94566926385196) (lf 532505) (lf 532505)) (node (lf 1432179870104240174) (lf 1135002771931004974) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 8389369933) (lf 1022438074040942648) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 8560226083593100328986) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3391803) (lf 7969930285327948841008) (lf 1220741)) (node (lf 26941055131661) (lf 1026938371845161046) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 9150611993433217990732) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 7231790286609372577804) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918813498284261508) (lf 3211625) (lf 8560262132181328658494) (lf 918813498284261508)) (node (lf 62126769446959) (lf 737332) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609573945547) (lf 1022424877082640398) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 1153006176531857422) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429659287) (lf 13690830853) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 136354877866086) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254343) (lf 936838889090973732) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 8191210134026410508308) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 102263507337268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592305) (lf 1026922976333217844) (lf 4362592305) (lf 4362592305)) (node (lf 17114587351) (lf 1130522266342981692) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 7231952429390097743908) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598023) (lf 3260741) (lf 1153024871048380472) (lf 598023)) (node (lf 103915460059277) (lf 1035953267547095140) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198019) (lf 117655261102166) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 6936768482219049484300) (lf 892971) (lf 892971))) (node (node (lf 13892968591) (lf 3391859) (lf 8560226107782356140102) (lf 13892968591)) (node (lf 97318457409680) (lf 138550948364346) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781587041621250719886) (lf 1022420479438716948) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 7231952417295469838350) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 15301640197) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 94565516607532) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976533143) (lf 936839988602601510) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224522429) (lf 6936714444521079078934) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503532199) (lf 102263507386426) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 138546787336244) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022425980218163268) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 1153035864822644772) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 1153043561538371622) (lf 155659)) (node (lf 15637749927) (lf 138547391594560) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 1035941170838618176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 140751447810128) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646745) (lf 3424599) (lf 7231979464182001549372) (lf 1646745)) (node (lf 26941189349391) (lf 112161729380396) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1022399588180606988) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 1153030365653811212) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 3539325) (lf 1153043565162250332) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 1022435872735952918) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1153043559927758862) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966546575) (lf 17046683653) (lf 14966546575) (lf 14966546575)) (node (lf 139100906021037) (lf 9298194935630231552044) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 140749300326448) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099197104318) (lf 1153035863883120662) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335435) (lf 3375413) (lf 7674701315354766327856) (lf 1335435)) (node (lf 3959775267) (lf 1026933973664432206) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 126451354222656) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 140753059471464) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3408225) (lf 1153042463503122492) (lf 11476885643)) (node (lf 131404458762415) (lf 11677679662) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 1044959917515800588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 8191020979543525720078) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243006692703223812) (lf 11678048302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101167016493206) (lf 15301640282) (lf 101167016493206) (lf 101167016493206)) (node (lf 14564237461) (lf 1022438072027676698) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466033208) (lf 7010591491709087449108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 95666437619758) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 7896134300734210031662) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 140754334187576) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1153042461221421082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3522875) (lf 1153035865627951152) (lf 122887)) (node (lf 26941055082509) (lf 1117010364258517078) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 963883575995449422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 6051207673089068548108) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3391851) (lf 1153049060707205182) (lf 1171471)) (node (lf 62125695672337) (lf 16643981364) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858267791) (lf 1022435872199081998) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7674584203072756809742) (lf 16040911055) (lf 16040911055))) (node (node (lf 1761431) (lf 13825064965) (lf 1761431) (lf 1761431)) (node (lf 34638710399003) (lf 16912449648) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641372183) (lf 1022435873675477028) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 1153030366190682132) (lf 2072827) (lf 2072827))) (node (node (lf 774711505958748292) (lf 113258757996596) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362543153) (lf 117653516058676) (lf 4362543153) (lf 4362543153)) (node (lf 6376071249) (lf 1022439173821022268) (lf 6376071249) (lf 6376071249)) (node (lf 3211535) (lf 7010609514903689986084) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3211591) (lf 8560145035292481929272) (lf 335897)) (node (lf 103915728511117) (lf 1117018060839911524) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 1035953265466703962) (lf 44535388921925) (lf 44535388921925)) (node (lf 909355) (lf 8560081960708442816524) (lf 909355) (lf 909355))) (node (node (lf 139279) (lf 3539315) (lf 8560289158177139441734) (lf 139279)) (node (lf 3959857203) (lf 14362001472) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 936830092997951508) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 7231970431693979353102) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 15435874309) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 918828887084367916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999917878962077846) (lf 1022439172344627238) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153060609606779068) (lf 7305658333195195957270) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15503581351) (lf 1026922978548154426) (lf 15503581351) (lf 15503581351)) (node (lf 11953940561512800755716) (lf 1135033558256894004) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859747) (lf 1022439174357893188) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 1153042461892509732) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 7969822198936891752496) (lf 548883)) (node (lf 12416589993) (lf 927853682350473292) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 117653784674368) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1022438076188426328) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1006739467) (lf 3211609) (lf 8560145037491505184828) (lf 1006739467)) (node (lf 34637770743823) (lf 125355869110316) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724033677) (lf 1022413881831981068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8117540246923703418892) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 12819308723) (lf 126457662455886) (lf 12819308723) (lf 12819308723)) (node (lf 1728707) (lf 140752723296278) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841495) (lf 783720902088310828) (lf 14966841495) (lf 14966841495)) (node (lf 138551150198956) (lf 95661807009838) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825608357357961242) (lf 1022420481854636088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304291885304) (lf 1153049058022850582) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1597603) (lf 3522869) (lf 8560145030894435418160) (lf 1597603)) (node (lf 12550774955) (lf 113258758275150) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 139646433361984) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 6051171644292049518604) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 1153030369009254462) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 136351119769646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1022399588314824718) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 6124994650483552600078) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268876947) (lf 1105972) (lf 10268876947) (lf 10268876947)) (node (lf 35737953542185) (lf 16912449626) (lf 35737953542185) (lf 35737953542185)) (node (lf 118761350267028) (lf 1022408385884373028) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303956185273) (lf 1153022669609173012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11476983971) (lf 963865986695086126) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 963865983809404974) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1022424880169648188) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3350935) (lf 1153042462697816112) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144031962157006934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214723) (lf 113257214591054) (lf 5302214723) (lf 5302214723)) (node (lf 1117020816129425576) (lf 6789095450437302304780) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9961593105863934074886) (lf 3375473) (lf 1153030369411907652) (lf 9961593105863934074886)) (node (lf 91882494582086001678942224) (lf 112162668904506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439695047) (lf 140752723230734) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 7674593210272011567118) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038389123694614) (lf 140752723410980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366109) (lf 1153035863748902932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1026915284316102788) (lf 125351036878855) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5033730115) (lf 139646432968756) (lf 5033730115) (lf 5033730115)) (node (lf 761945) (lf 140752723607612) (lf 761945) (lf 761945)) (node (lf 3326223) (lf 8560136017098110894116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187975) (lf 3342663) (lf 1153029269094957112) (lf 1187975)) (node (lf 130304812884133) (lf 1117019159478976517) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1144050653250650202) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 7674674273965792755724) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 3424633) (lf 8191327260602071187536) (lf 3288473613)) (node (lf 1466531) (lf 917568) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 1022439171136667668) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 7305793436785970806798) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 917509) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 1135001672419377196) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 846773493613166640) (lf 8120901719) (lf 8120901719)) (node (lf 69826438225983) (lf 6936804516513626652694) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288670247) (lf 112159112134720) (lf 3288670247) (lf 3288670247)) (node (lf 13758963909) (lf 7600977394952135344186) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 8560081975002093977638) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1153022671488221232) (lf 1204357)) (node (lf 1400875) (lf 1035940073407561804) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1144031961552699456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166999206) (lf 999920070199853148) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5033385995) (lf 3359067) (lf 1153030368875036732) (lf 5033385995)) (node (lf 91277957943850287122137102) (lf 138550008840236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 1130506869958737932) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 1153042460281896972) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 1105925) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 139651802185806) (lf 12819308695) (lf 12819308695)) (node (lf 14832836819) (lf 846761398985261082) (lf 14832836819) (lf 14832836819)) (node (lf 8121147479) (lf 8117306064141126238228) (lf 8121147479) (lf 8121147479))) (node (node (lf 122058542629014) (lf 927836090164428844) (lf 122058542629014) (lf 122058542629014)) (node (lf 35738356244527) (lf 963865983540789294) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 1022425979412856888) (lf 1810525) (lf 1810525)) (node (lf 17249042680) (lf 1153018271965249562) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 172037) (lf 3277113) (lf 1153029268558086192) (lf 172037)) (node (lf 11745452171) (lf 1144027564110495822) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 9150512914241415659596) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 5534689831825006821388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3359079) (lf 8560226103384309628990) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 524340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1022413881966198798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 1153003977508569102) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 136354743648356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 1022420480512458788) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200363192) (lf 8191201126827155750932) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1351717) (lf 1035923580867362862) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 8486529190285791756334) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364451407) (lf 936852083230507068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8117360116132747804708) (lf 3326217) (lf 3326217)))) (node (node (node (lf 57349) (lf 3547567) (lf 7231970454783723536440) (lf 57349)) (node (lf 103915728511147) (lf 8926396506) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521035) (lf 9298194954321929224270) (lf 6107521035) (lf 6107521035)) (node (lf 1117020815994978472) (lf 8191093036038052151308) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13892722831) (lf 3482023) (lf 1153042464039993412) (lf 13892722831)) (node (lf 97318524526737) (lf 125356808634426) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609439662223) (lf 1022408384810631188) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992432) (lf 7674638246268285353998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 737285) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 9297942734051098345516) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110881943) (lf 1130506871703568422) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050138345532) (lf 1153043560330412052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144904496058220550) (lf 136348368306228) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624729795) (lf 1144027563506122804) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1022431477373730878) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 8191237164420267802660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3490125) (lf 8191291218610912624696) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1144040758250029158) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 9372063007504822370404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 7010609501709550452748) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 3187075) (lf 1153042464845299792) (lf 5436219409)) (node (lf 33538661834773) (lf 113263388508236) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858316945) (lf 1022407285433204758) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 1153030365788028942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064576834265098) (lf 16643981317) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064504365) (lf 9371873825534146887724) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691900403601495359512) (lf 936845486160740400) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544365527102) (lf 1153022669743390742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 117656670355520) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 963872580879171642) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 8117414160427787976742) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8191291208715307974694) (lf 155655)) (node (lf 11342766245) (lf 8926396480) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 963883575726948416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 999913473130086480) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1384593) (lf 3490127) (lf 1153042463234687032) (lf 1384593)) (node (lf 1433647) (lf 11543150636) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 127558583541864) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 8191237151226128269324) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3441021) (lf 1153042465382170712) (lf 14026940557)) (node (lf 64325524299797) (lf 13691125836) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912791167120) (lf 1022424877619511318) (lf 114912791167120) (lf 114912791167120)) (node (lf 1859763) (lf 8117540248023215046670) (lf 1859763) (lf 1859763))) (node (node (lf 12819062935) (lf 16912523388) (lf 12819062935) (lf 12819062935)) (node (lf 68723839311917) (lf 9371972904725949218860) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 999895880944042032) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118554334) (lf 1153029266813255702) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1335431) (lf 3244337) (lf 8191201142220318539824) (lf 1335431)) (node (lf 3154468899) (lf 963883579015348302) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 1117018059967332416) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1044959923018727518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3539291) (lf 8117540273311982485564) (lf 10403045515)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1022435872064864268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 6936642382528994508814) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 11677319173) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 136353804124246) (lf 12819161239) (lf 12819161239)) (node (lf 14161584277) (lf 1022425977399590938) (lf 14161584277) (lf 14161584277)) (node (lf 66527500640313) (lf 7674638249566820237332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 532497) (lf 1116987274514333740) (lf 532497) (lf 532497)) (node (lf 12819325103) (lf 1144009971319963694) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1022439173552586808) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1153035864151556122) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3440955) (lf 8117504237917893689392) (lf 1351813)) (node (lf 24741897609229) (lf 1035945570965700694) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 9298185946023162839116) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 7674512144379207122956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 1153040264614051902) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 15301640244) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858300559) (lf 1022425976594284558) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 6789140487533087719438) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237139) (lf 13691297868) (lf 1237139) (lf 1237139)) (node (lf 136351858360472) (lf 138553901154406) (lf 136351858360472) (lf 136351858360472)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 7674728321559367811092) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 8926003252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010417) (lf 102262098051124) (lf 35738222010417) (lf 35738222010417)) (node (lf 17114587343) (lf 990895278759051324) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 7674674287159932289060) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3293509) (lf 7674701319752812838968) (lf 204817)) (node (lf 103915728511141) (lf 1035953267681312868) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 1144031961552732246) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 7231916387398939181068) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 1153035867104346182) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 139650460008506) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 1022424877485293588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974965) (lf 8191183109130111352846) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 15301910628) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 837764092986343468) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176198) (lf 1022431475763118118) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139104127525053) (lf 8117306065240637866006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419427) (lf 918836587491065914) (lf 11745419427) (lf 11745419427)) (node (lf 11953832472922519257092) (lf 1135032458745249844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 1022431477776384068) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 1153040262869221412) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 6936804530807277813808) (lf 286731)) (node (lf 11879653541) (lf 139646432968709) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497987) (lf 113257214492736) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 140752723771472) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646761) (lf 3473751) (lf 7674701321951836094524) (lf 1646761)) (node (lf 34637904994343) (lf 113261241024556) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 1022401787203895308) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 8117504218126684389388) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 3359103) (lf 1153049062720471132) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 117661569302606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 1022438071759241238) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 1153049057485979662) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966841499) (lf 17046741118) (lf 14966841499) (lf 14966841499)) (node (lf 12685099180) (lf 9371981911925203976236) (lf 12685099180) (lf 12685099180)) (node (lf 51133398278171) (lf 140752723509296) (lf 51133398278171) (lf 51133398278171)) (node (lf 1148555359906676926) (lf 1153040261929697302) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597579) (lf 3391797) (lf 7969849220534656024624) (lf 1597579)) (node (lf 3959775243) (lf 1035941172919189582) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1117019159478976576) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 140754334580840) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3473761) (lf 1153043563014766652) (lf 13624369291)) (node (lf 131403519221903) (lf 125356003328046) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 140752723214348) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 8559955861018387841038) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 425989) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104465954029718) (lf 15435874394) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832672917) (lf 1022439171539320858) (lf 14832672917) (lf 14832672917)) (node (lf 13872496543862660726840) (lf 7674674278363839266836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11208532131) (lf 918829990421299246) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 8486430111093989425198) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087631) (lf 855787289937690684) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 1153043560733065242) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3195197) (lf 8117540266714912718896) (lf 188423)) (node (lf 33538393350157) (lf 1117010364392734806) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8486466157483194499150) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6789077436038792790028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 7674737355146901635140) (lf 9961448974183116652550)) (node (lf 62126769446953) (lf 16912449588) (lf 62126769446953) (lf 62126769446953)) (node (lf 131406606508239) (lf 1022438071222370318) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911023) (lf 8191093037137563779086) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 13825515598) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 17046683760) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 1022438072698765348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 8117504222524730900500) (lf 2089211) (lf 2089211))) (node (node (lf 8412490009117514285188) (lf 117656670355508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 6040322100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778329) (lf 1044938474623098940) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 7674692301558441803812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3227975) (lf 1153025970560024632) (lf 598041)) (node (lf 130304812916909) (lf 1117018059967332359) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921869) (lf 1144039658134208602) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 1153018271025725452) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 3252619) (lf 1153043563685855302) (lf 3288473615)) (node (lf 3959840803) (lf 737344) (lf 3959840803) (lf 3959840803)) (node (lf 5436465229) (lf 1022431474555158548) (lf 5436465229) (lf 5436465229)) (node (lf 1007735) (lf 1153024868229808142) (lf 1007735) (lf 1007735))) (node (node (lf 14564139161) (lf 15436128358) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 927836086473326636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917328870719638) (lf 1044959919260631078) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 1153012774138593302) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8486285992611741450374) (lf 102263507779642) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931139) (lf 1144040757645852724) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 1044959921273897028) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 1153043561404153892) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 8117396151526836600880) (lf 548899)) (node (lf 15637815465) (lf 963882479369502796) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 1026938369496236096) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 1022439175700070488) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3227993) (lf 1153025970828460092) (lf 1812045835)) (node (lf 34637770711055) (lf 126455380754476) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 1022418279878557708) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 8191327223218675843084) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 12416606375) (lf 13825343566) (lf 12416606375) (lf 12416606375)) (node (lf 1728659) (lf 140754333909014) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 7010501419716539875348) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966841487) (lf 94566925893676) (lf 14966841487) (lf 14966841487)) (node (lf 138551150198956) (lf 837765195719196718) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825608357357895706) (lf 1130506872911527992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304291885304) (lf 6494001596149522546714) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 1153025970023153712) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1117005966212005966) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1144050653250650176) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 6493893502061884063756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 7969930293024530235454) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 1022401787338113038) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 6789077437138304417806) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 12482723845) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023605) (lf 17046683738) (lf 66524816023605) (lf 66524816023605)) (node (lf 120960373522580) (lf 1022413883442593828) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956054201) (lf 7010609506107596963860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013854883) (lf 963865983540641799) (lf 12013854883) (lf 12013854883)) (node (lf 2089151) (lf 963865985285799982) (lf 2089151) (lf 2089151)) (node (lf 8523604047) (lf 1130511271226540092) (lf 8523604047) (lf 8523604047)) (node (lf 3227913) (lf 6936768495413189017636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3375425) (lf 1153043562209460272) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 125353251864666) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 1144027563506221134) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 6493992581253686394892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 3408241) (lf 8191291225207982391364) (lf 9731956875)) (node (lf 91882494649641645491159056) (lf 113262180548666) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 113813078204559) (lf 140754333843470) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712428351662) (lf 1153012773601722382) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5972893719) (lf 14362386518) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 7527055302971760164908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 1022413883576811558) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347548) (lf 8191327227616722354196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 126452763508788) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 927853678659469364) (lf 5033746499) (lf 5033746499)) (node (lf 761937) (lf 140754334220348) (lf 761937) (lf 761937)) (node (lf 3178773) (lf 1153024869706203172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3375437) (lf 8191246182614638837816) (lf 1253511)) (node (lf 130303739076749) (lf 1117019160351539302) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140365) (lf 1035953266137808996) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 8117396131735627300876) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 3449251) (lf 1153040265822011472) (lf 5435957261)) (node (lf 1466515) (lf 16643981376) (lf 1466515) (lf 1466515)) (node (lf 7583965261) (lf 1044959918052671508) (lf 7583965261) (lf 7583965261)) (node (lf 811091) (lf 7674728318260832927758) (lf 811091) (lf 811091))) (node (node (lf 1270046982567772170) (lf 1089648) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 35738222026805) (lf 1144008871808335916) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973401625) (lf 1022420481317765168) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902529118) (lf 7674674279463350894614) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825541159) (lf 113258623778880) (lf 3825541159) (lf 3825541159)) (node (lf 125907840344261) (lf 918836586081779770) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 1153018272770555942) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 7010609521500759752752) (lf 1335429)) (node (lf 3154485291) (lf 112159112429644) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 125351037190208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1044962122311188646) (lf 1022439175968505948) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9597722763) (lf 3391835) (lf 7969930291925018607676) (lf 9597722763)) (node (lf 97318524510375) (lf 139649520484396) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1022421578413490188) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 1153043559793541132) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 138547391594503) (lf 10403111059) (lf 10403111059)) (node (lf 12416508055) (lf 14362034262) (lf 12416508055) (lf 12416508055)) (node (lf 14564352197) (lf 1022420479841370138) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 1153012774004375572) (lf 8523800679) (lf 8523800679))) (node (node (lf 122058542629006) (lf 963864887183458348) (lf 122058542629006) (lf 122058542629006)) (node (lf 69823350956091) (lf 95663551938606) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 936849884207251512) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 1153022670011826202) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3309881) (lf 7674737344151785357360) (lf 303109)) (node (lf 12550758563) (lf 117656670388310) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 9371873843126332932172) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 5682263784414951669772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 3408231) (lf 1153035866567475262) (lf 112711552835723)) (node (lf 1450033) (lf 13690830900) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 1022418280012775438) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 6125012664882062114830) (lf 7584210991) (lf 7584210991))) (node (node (lf 1252047977019793414) (lf 1089600) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11511308769138242289688) (lf 138553766936676) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 48934106587159) (lf 1022421580024102948) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200232120) (lf 8560136008302017871892) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 55528894308389) (lf 95666438012974) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592317) (lf 1135002771931398190) (lf 4362592317) (lf 4362592317)) (node (lf 69825364418639) (lf 1022431477239513148) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139271) (lf 3178821) (lf 7674692312553558081592) (lf 139271)) (node (lf 97318390292621) (lf 136348368306266) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 9371981930616901648462) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 3506545) (lf 1153043563551637572) (lf 11745222795)) (node (lf 797232803100295312) (lf 126456320278586) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131406606491791) (lf 1022413882368851988) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225344864161882050265136) (lf 8191147080333092323342) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 466969) (lf 1089626) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 9371729710346070769708) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441649815) (lf 1022421580158320678) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852565098911132447113276) (lf 1153049057888632852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 136347495333895) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 117655261069364) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1044959920871243838) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 7674737337554715590692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3359055) (lf 8560226100085774745656) (lf 1253509)) (node (lf 8707655931444491223180) (lf 138547391594608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1135033558256975974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941675) (lf 8191201122429109239820) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 3219847) (lf 8560289163674697580624) (lf 9731956877)) (node (lf 33538930286629) (lf 117661435084876) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199944) (lf 1022408384944848918) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056419) (lf 7969930266636251168782) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 16644087928) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 963864885774172204) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384969) (lf 1022431476434206768) (lf 14564384969) (lf 14564384969)) (node (lf 115457101795695841518534718) (lf 8191201127926667378710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 117653516058631) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 963872582355566650) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062977070778040516) (lf 140752723689542) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178789) (lf 1153024869840420902) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p43312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e02b805906614a0638b88e791ee239c37e482f920a20ba44bc8ef112d49fe3fb927d91fa1f2a93dc8ef0ff546d6391854f236a1832444c88924f323fc3e05277832a0cb293ac05700b20cb2939c4470e752f161c2837b178949c63e088ff0fc9296652c8a57012149be03981c524db20043da526b918620ca934d18f0a69499e02a82bc900723bc40152658206024288ed11d079d498e0b78090a4c316042b4525f84da0e5292cc35724b2166a92ec6a7070e1d7292dc2fb05f211828fdc74f0da647ea92cc84d10ba229a466c74f0d961e22446c8f7111919d635e84f10cea233425e52579166221a92ad0df0be23fba929c1090121494642e884c91872374461524f85820a6a487c90f10861de63a387790dea0d4a926d14f1201492e36e82bf0569492633d8677076e1e3a923c50d0b5a164a922c1090a12490e04782e8a4832414456523f920221fe488887ea36f17848db523d8e3e1b043bb51e5880a1832458c8b123c948ee31286dca473195491bc215068d48d622f84a2a467111404847ef91fa1fba918c7fd0f731ee4039522f8ff620ee477883aa45b084c32d48cd919a2414440483f915220fa915c50d0aa148a60a180908f631ec440a52178d76485a913c6bb0eed233e46786748f571eac481522589e21b828e1c2f3238547463a484530d4a4742911c23b0d2548862308692a43f0394273521d87f2128a90bc7491162485c8f251af846a46ba90dc5130ad148663a883af0da61e3a90bc89d0eee1ec437389010ead4856488889ca3cb1d242cb85950cd647923bec7470ef9484e20b9116a4231b143be514ba29621fa458c745121e244c3d887ab1202227c90847ad8f5a22c2898c75122614676039919d068148462cb85950cc61bac3ab520f848206048f0c3a923c146be3a882f3235d48363a882f307520db28fec6a723fa1dda172c5150a2e00da170c2e5010e0b82905c75107561e3a904c14d0661481e44e87b111aa1b82902c46708ca00da901c7470e3e1b043bc46118bc21842900c5e90d9a105c31051ff88be47528fed1c10eb947ee1d78788a3f30ed43c451f78bd217b40f748cb8f62232c33a51f58cea240448888ca914b1eb445251f38d4a168c8f8c5bd0e8e47bc3ab89010f622274487885aa3df16f422b86c50e8e1b9c37587770a0a164a8f6c905113d11862318461006d1416282889e87c302bc1f08127006d47ae1c686b304f947a615282e6a3cf46f448a51e58de61dda8f1c5eb0bda00da8f0c75105e60dca8efc7210b7e1dda43dc8dd10f5477636e91db9206241446b51d9a23623528ebc5130ad546e634e91b90dba207c48888d4a3ab1ad48bd51d388a61d1c8e8c9130f56227c48787b11202168c3ab86eb0b25473e3a38778a39b0b2c37051cb8d5a1a4a8e4c5e70d5618028e3c0e504760eb415c51c584760ae28e1c14d065547068d1890ea37f1c242b751a18e8e087c8d051bd91ee23028ddc229053146e610f82c30531449e8938674a36f101430851b59186237444751b3820a0b9a8d0c3a105821dfc8d08298a36319d445188dd119d46be1d4836aa35b199433986e1051a13023bbc7470eed46ae2c98483113a244443b51a982de0d1a8d3c229058a0a628d2c89d23472444480482391ba208a8d0c82311ba245a8cfc33f00e6467641e87b991a61ee28cdc2f70e16048c195519987b2106a30ac0590c2a0aa40f75197808e081c0d781d08187010c13680c2a32b1f640bec8ff0ff105ee0be800d02f5464e07981a8823b047408d870aa323011417b8136a31f01140b58090a31b17a430c8692a31706bc0e65189835e073a8c3c4c50a01461602c8231046607ba8c1c5e70bd60fea8c0c209040e09f28bfc6ad0cad45f621c843b094545ee3a882350d2545e6366845f0d2545b6118916ca2ef016410580908003003c00081fd038545d608c816b026d45ce2b0870aa2e310ec8b7c4c90a0d45b636782b6a2d7016c21f8090a2d309b417451678bd245963a7870aa2c709cc8ae5161823204da8afc4490e6a196a8aec0430185200647f8800a2b7003c00081c30d46071a8acc011000a000403984070f6621ae47e886aa2af08d4141827d06e2028408280c4a2ab1d34355876aa2a7112404846618cc21d7c48087b11086238c1a986710df9198633086650dfa0d4c47388f7108d234643e86750f5a23428a8c6d509d5453e4888842a29b44fc2ed514b922222aa282c7ab122513fe27f80890a09068e0a681a2a29313bc2288482a25f177c38b86a3225d451e0a68568a28b0674155819a8bff179c2ff51438fce23bc3e74fd183823f4242dc7470d8a115c3bb86f30b251ebe3d7885aa2830bcc385513fa23622aa89ec5e707f2181a89dc7150d4e0e243ac51358ea20bcc1b5512b8eca1e62422c747226a1ec4480912b108a1eac489877b0efa1b9c32f8758a2570d54376912aa273244c89bc905108944d63a38843121e0d5437a877aa2670bb41a9513185e608ec1b5512f838217e2896c4ef0bb544ae1ab86650eb144a63a3889d113e1ec43d5890112261d5c32f8776a24f241446651258e1a1a943ac51238aea1c74890c711066e1cb288fc2c10d8e0e841e78779223b215c88dc911121d44663d68918a22f17a436781ed0c4144561ee8420a22716cc228840509791956042808b05d1194e329808f0ca9) (q (ReplayFast.packedGroup 6 0x165a16cc7b510560b628fec5750e510d6e114835aa3f3085c32d51f78da21e1a8f2c88323a722342a751b9843e233a271c68509c546d61ec841ca35b449c45f51ab80764a9a8d0c74b24b119d62288674a3171b248d651878e9246aa8b4c74523f9455e3a891568cc31d1433051338bce4b4288fc5e1236944663a29296a2270b0c8dc5095808e462a633c747223d2f0e39191e492231b1c8d049058d32474a42dc5bd10b523fe361911291fb12248c348f78bc2446247ac387178523be3a791f891db1d4495448eb8e9644ca474c04f18cd23762f09294854b016415248db8e8e4252469c749248d22f63a2925c916f04148b443578e960d5a2fac5df0be918362f0860c838b00fc0e241c7807e071a0e1c03f03850fa602083e887cf01041f343eb80820faa05cc03b017102d601d80b4816f00ec05b40bb807602ea09ec04f027905060278140827f013c09f413b809e04ea097c03d025d033e02680ce81a7013406940d1809a034206ac04d01a9076e02881da83bb01440ee41d980a207620efc05103bd04ce01e813287db01041f64131807a04c2096c03d0259102602984088817014c205440780a6101a206c05308191dee3a3877a8c1f17843074817920a205a43cc90510f122ce48288b68f7724443dd488b922222f2438c91111151e9646987a490cb234c432480f91a6203a402c8d310091f1646987c49053234c41447d191a61f42437c8d310e11e8e47787a290c723bc431480d91de20323f3c8ef0fcd1f6e47787da90bb23bc437483590ba20d240ec85d10392246459889090fb22cc43e48cf91ba233a464c8dd11b522e647b88f4906323dc418486991ee22e242ac85510d1231e42a88c89137215444d487590aa21d2454c8a9118d214e454885290a322a4428482b915220aa408c8a91021201e45488068f4323fc3d0486191fe2182427c8ff109d1fc647f87f08f3f23f43cf480991fa202237ec8ed0df9238e47586fc8f7b23a437e47bb91c61bf2039c7bd00e51ed63dd80728f671ed403947a98f6601ca00cc7a900311e963d280188f4f1e9c00c47a38f4600623d0c7a100312136426885d12361dfa44fc913120a227c2cd51eb8e8e48421a9c74b06a50d6e3a5835a86ab1d2c1aa43598e960d623abc7450ead1d7e3a2875e8ebb1d143ae51258e8a44923bfc7470efd165e3a485968b371d242cd45938e92164a2cac7490b2916663a485988bef177c2fb45f98bbe17e28efc5eb25891856104861481870414061519980b646628e3c23523d5462636a91c6a3071b148ef5175840e46228b0c04522e9457e0229160a27708648af41ef80b207ba20ec05b0839108602d84208837016c20d441980b6106220fc05b083d445602d91148f171d3c3c547898e9e1e223c6c74f0f191e1e3a787868f1f1d3c3c741cf808e073a1b9c75106e51db63a6876c8193010c06440c5808603120ddc5ed03750f8e2f583e2826f011409b40e780aa039a310c5e90c41031e02180c68197010c06546018bce1802302c5e70c09187e2f4861e8c3b17a430e461b8bd2186a0e6c0470399075602381d483a3011c0e841d3808e074a1fdc04907f50dae3a8836a86db1d441b6436f8ea20dba1b8c75106e130ce3a2913a8c07179c30146078bce181a3b7c74d0edd1dae3a6876a8ed31d343b44027808e009a5dfc05923ed2e9602491829723093c1258e5e8f3f1e7c00c4b7581561a4a5aecb9116ba2e941618b7496bb0b141658b5c972330cc5df82c117214b7e20e85eb07be1c2a96ec70b02524b6228dc5190a3600da96dd0a50bb242aa96cc68b0d1202c48f15277a4ee0ca296bd065079a40aa84dc033005611a27fed09b0c163ff288cc6c10c1d221e3a386c509821dfc88c8886a5ab1a8c0e08252a5a70bcc1d49208a5a317b434581d104fd4b3e22884ef09814b361e6908aa0033bcc1489000a57b0d1495e4145868a051419652cb8b021cfa964c5130a694b1e23380e101614b1621e844307c54b0e0b481670e7d4b062c2856aa57f148c38552bd86860242013c079004e074295dc5870e75490688d88b492074904481490f8e8a243a421c15b233d1ec63d88842a5731c4c34f87598e8a1d62419c8331037237440d475b8e8a1d6a899c2292265468e12e8692a12b14342dd8594921f1d648d1890ea11b423484a488591ba2212846c5f121194ade2dd8776a567070495952b585da0c3245dc30d1176237441952b38e2e177c35182c1043e0e0c2fb8253103322e447b8818a53f0b0494f52b18e1214d2957c8231091207e488881ea55b17c471652ab83e635ba945d28b00e54aa615182ab06e54a9e039928b01754a96343827ea547453c42b52a1808a012429a85370ae216742ed529f843e0a6244ec89d122222ac2ed48c1918223dc441529d85e60ca294dc5810acd4a6646e88baa52f16842d891fc8f97013447e87cb01a14a56360860c8f6f23bc3db8072a4db01cc93681c2a52722e447b8906a523059c04842a5854a07ba947c55b0abe06823f1c8fd0fc54a3646188a291cb241447286fca3e316848f84b6797862d9c1bf8b6297870e041c48bc2a4f749ec3f347d991fe1f62945d2790f694a260af919ea50f20ac45487d298cf043c09e4c538b5a16bc2d88c5298af319c2d98c56989b16d42db8c4c8f831624048417d82fa1f02942c401233d) (ReplayFast.packedGroup 6 0x1c541bf8758a93b47643bb549ba8822a92a4cc4f70b4a176aa4bc3f90a6d52568ec86daa92713fc284810309d5524614b81d8a91f03b41e481a882471ce418f861c8243048c090870aa91b117c36a94528fab21d43ea548b8d9e0ad2256c6770d0a129a252c4ad0cfa1292a44c4a1091e1a4aa43c2f9047e0dc2a42c12f29070ceca40c83f0fbd51fe1589452a8fb182c0ed547b8d5e1802a3cc0f30076056409987dd0f8a1ee400280b6a8ef1f8c09d5475807603dc3d4547381e600ec027810f28e31ecc3ec812ca8df19fc34884a8a8db1124284546b8e6a0d1aa24c44b289101b643087d900e201b40968133002a06fc1f544e990ea1fb2271c4e309d120ae365878e85ab1ed441582d4a2131764884546991de0b9a3e4c3e710aa1f22a33c65b28cb022c2c5546382121422a30c0850b15517e24c8508a8bb041c28353b781164edaa2dc13b00260762a2cc2e7042a085c3a15457887e107aa2ac6770d0a12a2a29c6b5271d514636c9110a4df00fc316862524dd513e04780870a0d51361db878aa89718941f454498e72196a3e5c0990f95477634c91dca88f1744826544588561edaa21c1090a0e023c17354418d321c541c28758a37f05348df9208a87f1b3c0f6861ca87b19f4348827ca8771acc3b7543983fa00fc02781550f7105760ae810f286f151c09e54358a3e1c2a092c12501420d8c0c15433824a1c2aa18c10f025950be0d981d0a85b17f432e47c780de01ac03881c3100e1f7c3e3942b825e50a600680b4a84b01bc035800f00265092a13c3190e15509605a93bf0259508e088812ca8430284062541f812a034405b941da4f21f32a0dc12f279a04f2a0cc2f7006d505e93c80b681a7025406953f1a7e21f3aa0ac11302f204f43f387f28ef3446c8a7877890b3216442b913722361de2a09c707065950463a5940f119e212448b8778a81f1bc437c940da39e502e89c8352a813083c0e851dda3ba1d5aa03c211039d50160a993f302261f3c3f3813ca46701249194ce9807a01046744d0180a2013c680540391721caa9acc5bb26b150061bb88eaa7ff1c742ba85ad0a9d42a685485d1213d4ff63dd88f0a7f74a4c2fa53f98dea0d4a9fbc11302754fd60b58346a7e7026406853f18fce04ea78cc03d008200fc78c53ef8a2e1c2a9f6c4331c154fae0d681dc9153169c25446458f6a22a432253e98e3e480c8f388dca7cf08a414d51b5887246d29f2c8b912294f8e0d681c2a7c309a40e74b6799ee0c146a94b6196c20ddc1be8a8a96c32a241c18ad291eb2d9c47a837b070a2d829efc38715794f761c28a8aa7b70ff42aa53d98d4e1d729ebc68b0e1545063a89140a7ab08d41b753d3a3821d729e8c2f327694f3e0f58620a79b1f643f253cb85e60caa9e4c1ff0f714f1e386875aa7470bcc1d593a327494f161b786870f114f0e17983ab06d94f0605a93bf8f8a1f729dec2ed06ee0d529ddc37515c20d541768acaa7732b849b08a98a76f021417353b5874e08ec1b953b18f724ec29d9c7190ef54ec644c857ca75f1acc1c6876aa75b07b41984889911202e29d5c6f30cd6164a9d4cbfb09de2fda9d3c6d1274b0eac3c453a38d0e0dca9d0c6b30ed54e7e36684170c354e76225865ca737070438b85f6a7330dfc47553978d8e1df2477c6d311dd4e5617a81eea72708c4140539184620ae29c7c2310d254e36289870a970b1a7c3538b84a717115c36484c2a7130d8c38553878cde164a9c2c7150d4e4e12979c6a70ead44a635292f2916344a4458538587121d7a8dcc6c923714e0e120836ea703188c30e537f819a0ae29bec7bb12014dee37b88cea46348c40d453798f6e1f3a9bbc70d25d54dd63488280a6e7188c30053718da61e229b7c08907f54db62898566a6d7144c299536987de14c29b3c0850a114d963ec87b2a6c71abc303536186f2088c1ab535f8daa1a4a9aec8b9108d4d6e11a836aa6b31c64386934aa6af1a7c3898756a6ab08fc9a9c24105c94d4632392e6a69f1b2c3c3534d8d4e0e1c3ac534ba252164c331866b0eae47043bb534985d6459a9a3c8ad11561eac88d87570cbe1dda9a2d11b0b2619ac3bb53438c461cea9a0c6ab0c8e1da439d85290bfd4cfe311933d87fa186a99dc8a50b294ce62b88728a66f47043ac53358d9e186a999c1b303994cc608182b8a65f0f6420c532d8b4a4bac27792a7a54e242a98ad3150c354cae365843d0896186a994c6cb0c42186c106865ca64f144c29840d9847a036415c532590da21841f45323a3da164a990c3e7263f2154039531d8d561da298dc43d087e1cea98ccbc30e524c5e44588f0a62b22e4311872887ef1ab41fb85fea6272394489531184760af2987c6ab0bfd4c362c3873ea6171eac47953098432195a983c70f0c4e1caa982c8b911414c0e3da881103b14c062a7888d11414bfe0fc87b6a5fb05ac09b52fb84760daa97cc5e707f214d497bc11d026d4bd63da882b05ad3e167c28547218d4bce8d2875ea5e31f8c3d445858b0a1cfa90ec6ad24394bbe2cf845311a54bb62cf9294a5d71694974c6a50ead4b9e35683f90bfd4b968d2875a91ff13bc47f52e38e1a4b8635285a3252e46943ab52d1910a228a962c6b10b4e1da2954c55b0b154a9e3d685daa52f14342d1929588a6164a92ec20f03a9496610b8656a48f115c2c9521188a6))) (q (ReplayFast.packedGroup 6 0x181c10985fe975313dc27a8ba8aa2b1ab41f88606aa271ad4141551182da457aa54c70f2951543e0828109094d5436286859aaa17160439d425984b22aca9a4c7210a1a4d22894d2970b4644a2a79d3370eed526e286950ea69316849a54bc38bc22f0a12ccaad29e64d2412c949b15721b4455485b92a1953ce9a485ab29e54d2612c850b29362ae49a09349156a542c55486bd09ea544455b8791154a4ebc54282e10d3a0b2c82686e109fe235c35891ed0ed2167492355118d32543e2d091a58eae4694923550d8a262aaaa85d49b1572542636885c724154d26a4d8ab926922adca848aab0e3a15d4a85950d1552171ca79550d954a096428593410d7a13d4a86859f154e541435894f90e520e3447c8a8511925392a86c89d248d542e38e93410da21b2c5549319156154262898258a9e7526c9058ab8a6931c9412c850b29362ae49a087530d3216843ab8901242a491c55486d126922aac2e0879d23ed4d269a086990b421d5c483888d294a4d249ff54c5a69a476ca7254a58e3a16842ba875726161ca29a4c3fd0c4618ac30d8ab084b3096455b86992a122aac556949b15724d2428693410b5a16843ab8901242a16540b893c2a6930dd4a4d8ab904b22adc34c8aad2a122aac286874926821d443ac8907120248542d685a10b261654337817129e6239c175870b0d161eee1d5837284b32ab4a848aab0a1a1d24a4d8ab926821d44552934929e64ebc54282e10596363c6c6870b05d623943dd8aa111ae20541c1902b06ba096435b8788a693526c55c8aa5155a5424555850d0e924d043c88ab50e3a15d4a528aa1066e1cb447c88f31036232412c86670d7223949a48ab0a94b5424555949b15721e4455a8575154a2ab42d694a5150a0b8416583b12a16171c55484f5298a176c2ce859f0ede1ac4553550ba0660efc8135509a9362ae42e29508a94b1acca525509a9362ae41d5878f0d024502a83c60d0e520ff42b88566a9e71c8ca798ab0aa0b188c3199504a98b1a7427a86bd115e2324a6286e0aa0b4b9c55753198d7a17843159318aa071b443c7488b91162402a80c90911921b6aa7fc4170acd4ade39092b6a9fb1eac3ac54fb88a212f2a79c5e92281538e27686230db553263198728a9670bfc2fb549ba9361c7c558872129e62aaaa4dcaa50d7652cc3bb89130f56526c55b89171192206c43d825929c62a9c27b869b0dc20afc1658a850d6608d4140876f01661674a648482a9c71aeca598777122e206c46489130f56526c55b825911531ac4a7c425986ea0e345428aa105961a74a7286e10c4613b427a84f715522a9c358845f29c6096405988a8a9f3169c3b754f789ea115c25e54f38bd253c62899140a2f317a48bc54ad8d460cdc0e094aca9df189435c94e4a9971f0c05a54b781ea0b4c05a9279104952963928aa50f362a843b794a5155e53bc31185ff07ca169c55384f70d36532c43d94b6a9df1dbca5b94ef0d3653c2a77d4a5155e1dbc2ce934110f62324a7781bd29e61b6c372866d0cd61adc35e82bf1552169c553848301660a0411a8aa305da0ddc95a882d229e0d4c1cd94f58b8e1e3aa77c60729de53ce27b94f18b4e2a9aa77c3e5119221ec2ce86db0dca19ac15f847d050a127455354a58ede16749a086330d2e169c55384f7296e4a6446485f70db606f433594a4a96f4d04a5b54a590f6232424186e501665292a76d1cf0cda0d4aa75c72b29d322e446c54e78596094a95ac3372569539634e82cb0db9538e0de81c10c022abaa70c8cb1029537e9f291cea9bb0cdc17688e511e61caaa6dc21303a9536697e873ea9af1aec1cf9410a9ab191c3a054d1880a460c2df8917110a12f29a0d341156e1c5455054bf8b42491ca5ac8a512161d729a0d4b515724d0433b86b10d661aac5538a85155e2acc38784f7156a1e443c38aa505c20b2c82685c709fd4d06a5a8ab9297e2ad43c887690b3a2a8438b8aaf26824b142f38ab1154e2ab4a688aa929a7171c8fb54d188a652d455c874f0dd613bc36185af25da228c90a8885115623fc25e85db15560ff42b885132596509c2b552a3a5460f3aa67c3b70f1d52d6a5a86e70dd62ab42d892ed114a24649138ab2a99b167c55654cb8b3a11f4a64c4531559531e35d869b09ee1b6aa5ec22306a552d6a5e89130dce2acc35d94b4a97b2a9c8f694bd155953161658aa4a987188c15f86dca97b1eac89b85b10dd6531455b94bd298652fc55a54c38d621dbc1ba92c50e9a16c437686e7125224b4a618aa515662a8c1cf86bb0ef60d4c48b8665044623245428aa10e2e2abc2f392e707f2188c39986070db614e40e4827309da047423084a8a98b526c55954c38b621b9c3758aa515661aec3bb8917122623248f694bd25da2a9c358876f071a2a14550869d05961c5c36e8aaf2983188c97354bd8b3a52f2a5fc711154152f62c985a708a62a9aa5dc1ef065152de47c94bb15561c742ba94b70e5952ee2e294b7297a1cac31594baa97b171438d94bb956252e61db882aa96f0cdc55054b58eee52ce2d88aaca90f1aec38c8633292a473a9a9c709290e4d4c1b854b1a942245a459c8b311ad500ea018914a95f18cca56c5f7294e1caaa55c5130b1552a631985f4a94f22cc47949058d7616c44828776a94b0afc142549ba9362a82a51c6250be9528646486dca93f) (q (ReplayFast.packedGroup 6 0x1c142f485eb0ad615a4264841aaabf38b470d87271b5549be00b926f0e4a17a42f386532a9e38b2937c0170e4a1d94502926f2a9f553caaec5e70bd22d0c3138b3aaa9f179c2f4945f8c5618cc59c526f9c4249a62eb8e0a9c2b1c1c2f485ed03de0ed41954a058bce17a4329496f8f0a1e6a185c30b0bb2175c70a430b9c0a1754700401786161d94aa78a052abe0c2c3b2955d140a55a4359954f24de005c934873f0a56517c57a8df11aaa4b1457484f712de33baab4c5e70bda084c0e8545f8d16179c2f4865724b2517cab3c21304fd49a6382873924d2009403b81370a6949a610c87390e0a49a2502d54f06161d9400b85e70e7a281404782112aba55966aa8df11c5a17c457855638b5a14342ca4a05aa9e005c937830b0eca179c2f681d10e76161c39e85e72aba35546f88e2d0be2281450192bca4df0c2c3b280892aba49bc6f8555da58a2e92937c30b0eca179c2f6808703a21accab08d55002e553caa9852b19f22af457883030be236ac39c8e2c92df179c55e8af1060617c46d087391c15005eaa7830b0eca179c2f686b3048625bc044808701d24c6c0e8873b0a5655842948f19034a35547168df10bce17a421885f103fe2cec59c896900e649bc42a8e0f002e5572ab0c07d010e041c084913292df1acc1c6830b0eca553c4b7931b2abf49cc2259552a637179c2f4930924b254824b7c5e70bda1cec29581a7034a25bc0478423263649cc22181d11e32179c7168dff1be2383c6aa805307a607fc2f887b316762184aaec4f707d125be0d3873b0bd217ac4b78dff0836556c2578e290ba2383c284945f099a11ac657941f19a925be39e873b02de17a4aae896f0d0238b43058d71063645dc3c48de112720e7c4c7555d8d1617a403c808104160854a9c945f1c5a35c47078d8f0c161b645a1555b8bd217ac2ad841caab30a4416a5557a4f202d24b7c96f12e60242aaac931126a0242aa7c30b0eca553aaa9ce1b0bb2383aaa8c49108820feaaa7c5e70bd2194caa48e2ca4eb1c1c93a4ed1808a3b429ddc7070bd217b4195832d076607ba185c6b30ed20c2c9dd554d9aa633dc1818da8a7771e6c9dd95498bce17a4aa2cb3d169618945a253bb8bd2179c3298e210baa172c2eb8e191c4e382c2e385c50b1f111ca30850686171acc3b487912a8a0c2c0d281a70bd217ac121858f0e6e1ccc2c385810b1254f46d28e21083a09b413382052a9637e46548d4f0606014c215803b19e61ee409b87e9021a045c09d8d0e8b1f06940d387050bd217ac29885331c2a176470284412a8e2e94654846b01761f0c44b858f1c421d0421b92fd0afa045c29d8d0f083a151c6fc458f8bce17a439a92592a790c2e35987690f225514aa487470d661da41c683750bba179c2f481a70baa172c2eb81a506162d0c5708acb16761c7c91e839f05da1c5c48a891311ce44dc9dd858f16610c2eaa787050d16179c35d95512a9655341cf82ed0efa554c48a8913057e0f3410182c5106244dc9de8353045e555429885331c02551c095827f037a0c2aaaac5e90bd61cdc2c38581083a369c6cc8d9d032a065c029842b1a0632fc06781130f9e1f6c3db812d007e0c2aaa6c5e70bd25532aa9c6bb0efa245c48988c9226e1b84332869715ba0bb41a955518d76386439b8da907860f343be91d90dc5553e38285e70bd21cd43998da30a620f3422292591b05553656f862515b9552e2f385e915962b243128ac6aa93179c2f48b4915a22d045a786b90e2e189434b86890e0a175c36d88d910d217d41f285310e6e1ccc2c395411c1609b42559462aa8f110408384950a11551657d85e70bd22bcc57a8af10c4a1a5caa28e210e66551aaa2c6c10b96175caa24355922644dc1aa55478d7638542e785d92a8b525491e55438bce17a403d80790cad55066d483cd1b1554fe69c85f11b3554f66d283cd1b0954ee083945eaa7305bc0489537842a084413f5535820e1402a99c5810b9149ce2249272aa6308440e8552f82b207e4a39552d8bce17a498455219b560f346c754f58bce17a432b530d9bf6385c2a38d109de7083432b4ed1823202848f14a6f8bce17a4046808b0cad277e453925106a9275622489c18212141a420c6d129e9158e35d8719239d07962da8bfc80cb013c0328ebc824719dc33f82b880cb014c0288efd1dae158c30b861900ca1cec091873c80cb335466b80511dae014c77e85630c2e27540328f09064a0794a1a85ff0c0a1abc84a406593aa17bc0288ed7063e3bac0298efd0ac6185c787860900c2019403187270c86231c4208327067e3bcc46689c093ab014476b831f1dd6335466b80531dfa158c09086171e1e465c76889d51e121c9c4ef9521060604dc75849d580a23b5c8cb8ed119aa335c0298efd0ac6185c78783250e1650d42908efb13aa3ac22b1c0511dae014c77e805719ae3354192831f0ac6014c77e91b51dd6014476b8cd725be023c21e843f261a3c24537952ba32e4254a94c6af0bfd29be7878efb1da218145375527822e04da537c7270be229ba541c8651131275618185f113a927060288ed700a63bf430b81ed1e1e1c9c54183a11381158e2b1870aaa4b3b841e68eeaaa470c7c39f552182ca059c75883031dd5547e082915caa3b082410b861ea7ff14349ff551b83a2465c109861caa330be411f836aaa2f) (ReplayFast.packedGroup 6 0x10421787b89cfb02640674e739ce60f241e18e7c9ce739c41df8e72a9f336641e18db0871709f414181050189005e3598017071600aca7c868b0bce17b442880c5010e0414ae255db8a8e344aaecc3c5077e35daac6d58d1aee0f346ca55c381e602eaadccca50bb2329aac6c3c9079635ca6ccc3c9077e36621c5c6b3002e1dbc2d3838a8f8338642e78e2687171acc00b876b07161e4434595d50ede1a0434487050bce17ac3e095bb08861114220843900f60224047874123c6563413e828305ce027c27283b3057a0c7cadc558daade1d02ac3c37715a955ee05391e2a80b03b4a0251819a56176469448518d16570a3e0c6b3002e1dac1c587910d1657543e0828104fa563c8f1809f017a55bcab486b30d16005c140958f0ed60e2c3b787912baa1a0434487070bd217ac12187530e82161c2c085890a560244284841d03e24604272832d2b2e1724ac395d110a25634aa548519ba2382cabd88508f831f040458343042e083c09b95b72aef552cabb8da88f831a2caea95d92b1e0414aed85870f81576e382853525fa1d045378136abb31a2cade8282abaf0aac1538328aba7015403a82bd05cd56e62b585c91c2d56deadc8d391b2a0c14670558dab6e0c04ac68dbeaba336842e88da6ab9f03b466555cd884654ec95555c3850656f414055c18e0a0f9429a55b188ea03dc05d55ad8602056c09755ab82a2569e087813aaa7f18ac6124c4b8c4a312a955d5ad1bde10b47054ba5ab624aac6a9484f860a4f8a226c16102b233c21c5c01704861d4c2268a052b4e2e94ae0815f2b860f24ad58d8b1a6203e4a9f8d132af60e2c42795c78ff206a2abdc3012a4e33daa9fc15f022649beabd81a8974b1c1c00b844d2b8e09a434595a706e217ac2f386b30ede5744add8a0524de2e946e88d5307925732937c5e71b2a36a4a9f926f2b560ddc56e55c7940a113435980170d160a0c140820f2b9d569e00b868b0d66571cad38283041e0a02ad3c6b3002e571c04395a70edd571e2f386b3002e1a2c2f695c72bae0414ae955d78d66005c3b795a70d66005c2f3868b0bda574aaeac04700860a0aae9c1d10505571e34595c6aba3023c502844d2b9f573caa48da8ab9f005c50295490bce17b46e883c903a2354cae6c2ff1579572e07995c9812e02d2ae3c5e70bda57160e8827cab8737446bb83cd2b5557066ca8d731b520f2cad555bf9b4617646d055bd8bce17b4a0454f98d66005ca7c55bb8b4e0feaadcd5b919ca0bfc66d55b986020c0c69e55b79ab60c0466e444d8bce17a4329844cab6b36fc2ec8dc2ab671264062526f8bce17a49378accab6307fc0fc8d34ab5f010401f8d40ab5b10d42188de6a4db06b493655ab8bce17a4ad4caf715e2189c57955a78b4e5082ad0d5a10f65569607980fb1949568e3db87b30f8650ae3ec942aab431f640995571960a189c581444d8d66005c3b785a70d66005c3b7868b2ade0a0cab8827d042a1dacad0852f020a0b9c340958f284203148c7809f0a561e6c22683b509fe0af4257831f2a9237f46898d3119a603b4a0285471c3156862f385eb2b0a0d1c0b79599093a0feaacfd5472a76111c29a559d807a0104673559582020aac173485182b200f407d8dfd2b2a109c42887b4ab1b17a46e88d771b9a36ec36c958cab1f008c03a80c4ab0f1a0434484e12b1e33d2ab8c6b3002e1dbcab89586ab37382c2ec8e18aae3016c34585e90bd610ec20e953b05060a040238211021254e4ab88090ab331c1429a559780a2013465d5593813e039aac3d5932b0e1744aad95491c4d561eac985d92b0d556636c95589aaf355c6c581f51add355e10181f91aad56566c58dd107960e2aaadc43d2ab5564eaa48e0a9c2f385c70085cf1c11385e2ec85d11c2d564667885d919dd563e2f48cf719de337c66e86d919d65636259860b18b5562eaa48e2cab13021c0428346ab0f552470c5585811a023c1a355839c0a1b646c254878d2e521aaa4c5e70bd25522ac0c15302b23434a938cf0aabb16346874c2f8c4a30baaa4d54928be5572abfd15f00ee3b425d2cba52a91549e0b29526aaf751dc3fb55778bce17a455e8acb15922b1c56883cd07861ae49018697296155be2f385ed2a6120b68a7882caa9f1c9450254799b42366c23a8c9688031c142984017802e1c942f385e90ca610029fac4cd083549be5648627158d2e962f4955d2a9618ac19b8af2880349bc9fa8447002e1c942f385e90bda17acabd8ba50a5a11ac24a956f0b161074abb808b02de0744aa78cf71aa655346568dfd1b5207f4a3c8401159155de39285e70bd2162c5618b2115da2c8c0b783370c4e36a2ab7d3f52ade49bc22386b30ed25584abb8016aafb465ca09557b8d6655bc3b4926f27ea111cab080170e4a1c1429b816d2aee162aabcc8650fd155de392954f0a0e1e6c71085c10b96389aab7d26f27ea111c35995612ad90b6607c82d8aa6f014c0278d08a7eb49bc00b93f5011e11242209578a7eb1acc9379561002e1c943828a052aee55bc39393f52a6e14c4ab6c5a70a1154de34586b3174a169c24a95372ad94fd6ab787270e4a1c14abc8ba50b4e14cc9fa956caaf31c9438285310a6a1d949fa955eaaef005c3928a052a9e3862abac0c52ae700ac09b556faade1d94716557182ce55aaab7c5d51c4155b62ea8da4aad7)))) (q (q (ReplayFast.packedGroup 6 0xba2b89c6072a2e073290fc6d5243d4c8e95b850d0b764c8c489571181420322b87d4e52e1b232c46a570ba53223242fb824b0db95c260f6943f0652188c199872aa9871b3c15a94c30c395c1e16294b0ae0b08e40f381baad231afcb4841eb83d606eab81c6b509555c0634b863325322324a5484730db55bfea018562adfb561410c865ca9631aec34b85630c6652c2b7dc377038252f441692b4adf30e0c160821f25a95bde9d286872db9492e367943f03da188c92556d9920219b4b6c56f5846a44d2b79d117287e5bc621f8418a4770b1491d54098d6a544ca048280a9c30b0c10f94e104a953aea7586dcaddf00b4119838aaddb4f942b156eb8712087c1618c33103b4b5440e890ca66f4cdc8e7524da93e49349cc54bd85da0df4a5e561d82a65872b74c5e90e155aa610b96a8ac2b1094b0a566d82aa59b2af6c1f92bd9574e03c95d2a97f16bca5f548582b6521298cc723263152b638b94aca5bf016c96f46758d3619d28c3c453230d5b6e1bb96da950710a454156b5886e5ad2b51c0eb2d454d3634c934cad231a64b4855f586f257d20aec42902b959ee38c967aacb7044cb2d562581e658920f2c5b103c951ce0a99472a91f057ca4754d18d8a5342a24c2192891519e2259466a81f199ca0751338cf244ca889c6bf22255a9e0ad96a6abe7056caf9560781e2581ab01c4312c0550de0ab9436909f07cc427558182c25602aeec1012bb953e619994f8adcf0564096541f81d6507aa3ec1f928f94f761c493dca60f1c6c98356cf820a5b3ab5bc2132d6d59e62319678ac5b03fcb16542d842650b29f1c1f327c5558633c9560a9531a5ca5448518cf221425e1c6c31785034e07580d2a7c3083c9f04b858d322e1247bc71f11ed23a60a888e891bb1c7c46e42a584120a9245bc215116d2a8e12c8aa2ac03027cb0040a9820202a2032c04d00c9564e07f9592adcb0edc420532f88724cba8ccc439233145d60239174adc71b5407282bcadc3191c3cd56df86ee0b14b6d56dd875644d295ac71125695b6e1ce92a32bf15b668a78352adaf16f42cb56d58a0a1dfab69c65f0cca5032b68c5c51055498e10a9262818f0fec01780c6ad9f083c13482e8ad9b083c0e656cb842e1972541c15707a6151c1f58a830af95b2621980fd0f515b1e08380caad8b10ec264841e8a4f149c38556c3811e022417356c18bfe073ab5fc08f01120ba2b5ec1f90be25aee0d681c496eb040407380a916e95ae636a84e4ad6f17f40e856b5840a5ace0b187b6ad63010443187b72d5f002c1f356ad820a59fab55c6870d2213aaa14c12d048650a2a12d4250f8d5aa6a31913d0cb95a9e1818132ad4b041c24c9420ad4711eca0f56a18fba04bab4fd3290ca55a7633b868704f95a6e41487fcace3040c0735153820e59c23e5c7cb0fad02be10b9152815b02bc0568692ad3302bc23455b3820e56cab4bc4d102061402b4ac45108f94d36165934d2d27476c3705691858a1b72a30c43b08354fc69f9811327e10aee044946085670aec34382b2ad1f1afc14d568d8da21b4c3658baead17178435c88caad13191ca1f56878d561dbab42c91b0ef959d6b3a84a2ad07478c1ec870b05f200daa51c69729455a062a3909cacff02848ae567d8d32527ab3dc70d29e559e605f9677846e02c2b3ac6b522ba1292b39c1c11f6d447e2028627223d569e08795a6a8630544a185671892a031ab37c24303a559b619e95df027559ae17b8128acd31064b08841caccb0254b3256678ca644f6356913caccb03ac05b566384c61a4ab30c1ad03b1597e1e9842507cd597621e8090ac0f0264b03565b807603ec0a9804f0509596621d84cd083156ce24a80c4a867041cad94127824e50ca142c7b90fd204ea13dc27b0cfe0a12b2bc05328e159562668506aca714ec09e557989d2102a0aec3d302ba55e41f55651abf60faab27c16f2c51593621f841cac97112c2c55649839a591ea9481d0ac8b12740625643892a1402b20c097016d58fe2e09502ac7b0864048563b82aa081409d833f2bbf20fc3f555a782a2577cad35639812a03ac068522f835248bc19f563782de45dab1ac3230e1558ce21e8418ac63027c07f80c4ac5f0c54385562d875a564ab12d27910c25892b15c521284d1e36368878cac5308641a35627888e162ab12c47b07ce004405b544580a65112b11c01d004a0242b10c01b00460242a15d27928555206a4081328f930054006847b0f9202dab0fc47b016d58760279230ac370f6c1fd5619888e13242ad8418ac2f003405b561580a60f4c990561384321962b08c6cd0c39583e0ac9422ac1b049c0c1560b814602943495609852e033a84ac2072129581e25a80d0a8e300f4a38560595ba2b1c1bf8b3eac070f4c3058408ac0303fc8ae48898a2615ba27dc42d01e211d404a888909f5131e26384d30d2557fe2238508abfb10941e9840707ce57ee430886cabf30ddc1ce88eaabef1c343ac55f5873e088c3bc51f78b8247da151c2a3055e1a4aaf9c111060604baaf8c08b011a185c32d55ef83ee0ceaa16c445285957b6028842b0c161ed4af5c81103b957a601f8157009e10dc9e455e7883e1084044802f01cd57960f981ad038d578e10c82110c01578628985810a69577e9e6812c815302a415180e6a2a704248a955dd854e07bc01680e6ab8b) (q (ReplayFast.packedGroup 6 0x19c645088a711ce49443388358b11b47b4469455380a6013c2a9588b8d565ed2c44c63330fd621e072915091a3114446858858d2e620e31994c929d261fac40c8ad0bb561fe35e84f50db561f635c86dab0f70264a0a587987ca188c98758778bbe4ff4a645875985618cc61a541b821e506ac39c22906a5489634d9224aecf1af427a9766b0e34a4c3ab586f86ee0c32c36c377158961ae1bb8aceb0d30f641fd58678dee4bb2c32c4f50dc1618e27b869b0dc1618635d86dab0bf1b14ba454fb89de53eab4dd69b03514ce697383f90c464ce42984b8f8db62e3c240585d835e5adabcac6a52f29616e34284aaa9ff170ca7f58598e96088c34e88ceb0af13d425e54c98e1e5322c2ac8b9108d30ee27a84f718752f5e27b8bd6b07f1d34c1f57ebb08a16f4bf5572784625c9ac24c6d53091614e36a9390b0a315d42ed584f8cd6166ac26d1990a69612e2d892ecb093039415b512d8b6e44b2c23c4170add611636285bd0efd09ae12d826b0d25610e1fe84bc87e3146c23083f1006d6106b699336b07f1b549c7583da29e23aabb1c6332ec560eeb9a8620b06f19dcc1b58398d321d5ac1bd455095611042835835842a463ac19c41107c560c602b8055033160be43a8018a67f114436d933f09794e1e483890111ce48549c354c38472530ac16c4490a0160ae1149812ae931144ba458298c561832c13c719244d609646d85058a0a4adac11c6bb256d60860568182afef1d243bb89152fee244ac0fd197065d60762f486531c59206640c92d4a81b0e8c36382292819606e2828594b033239c4508592b02f033415e5815a29e22d2c09c6c908a2232abc9c4572f25604607281a0a4f749ec09f51d3a3a62452c07c68705011bf617686fc87e35cd41f883e2a9db446c8a794ec8c231b04308580d8f3a23329bec2ed26fa527ac05c697119d577610495dcb01306cc385541985ea5062422c39f1089601e85590b10e4e4192c02d5f510295fb619b87192fd9600eb949068af3b44dcbce9126b0031e743c557ff87425fcabfec90b25d15fee3cd876c83470ecc0d157f981ca0acabfbc8e723da4e1a37ec7470df95fd634e91ccafbb1d2c89b97dcafe71b1c8e757f18bce4502bf7c6bb0d324cdabf6c38318cd5fae2829246908f211cbf546fda81e1bf447392512fd72454a76540f8ce2503abf4c1a1033a029c073456d8ad215b428c841aafcf082416f57718bc2115cbb852238e9e1b4c91157e58b8a1e2abf1c8472bf15f861db8788af435e841b957df86ca1a4abeed79d11c95f6e2448692afb3117c25357d7876e5f562e2878eafa7175c82256f5871a5bd2be8c1990f0a066abe7d6e5151d5f361dc8840af9702b4a5757c9adca2aa2be3c2f307560e349ad57c585825b6a37ac3370de95f0e365861aa71f1acc00b938ea2630b1489857c1a13e1d9487948d191a25a52ba9c6d32ea55efe46488aeae2f1ae4315871b2e2d5ef63558606af6f0b14bdb57bb866e5b7abdcc34b119d5d4e2e29752af6f1afc37057b58092011c30346f587061bd2bd9c5ab2ea95ec61db814d0b8a0682bd7c2c50d7e481abd6c1af04fd5eae43d847caf5317843618457119d20d641a890caf4f0bcc1d491e103024a0c0bf91e2af4b059c91b57a3a29e5e72bd0c23507315e7e1d9924aaf3b19c437c8352af371e7c3df54c383d2530abc5c39906dd405ebc59016af331ab42535797a51659925c7c62307ca17fa5c3cb870c4a2e3a14ec051009a0a72bcac451119d5e4e36488ceaeff4fcc0af977eaf231b4c3c7578f80b2016c310578d8d2209fa301c6031371203e0ec880f0fd15d1635c974497772e041608bbaaf170f0c8185789835e07babc3c2390375180e3578602af0b18ac38d872aaf071ab430147bb846a0bcc3dd574185e65d02b8fc3ab2e3d5e0611a96dcaeff10d49bc575f8bc25d7a3d3c8110f4d5c1617a9704aefb13c4b4a577b87664eb21abc39d04520d5abbcc8c317855dde06d810aaeeb1c6c3065773829a066a914c19f033a036c91457718d86232abb7c03507e25c4ab8bd71729c95d9635e9764aedb02ac23452b586ee4ad2bb5c0a103055da618d82b8a95f049c0c146f58d3a070431994af0bee1bd445d57678d2e18cc36d576589e21b6abb1d4a9116722cc36d52a386f24a8ca5e5761873a407abafc72311cd4e0641188c905321b740eb9380aebb075cb71575b8d961872bacc67d0d220a0ababc047008609eabaac6d32ea70ed43c7575188de1b82ba7c3791539311e34d8697188d5d3622f84a8a82f505c3d9574b86ea2e4aba4c6a9119d0f6e1ed8468ae8f062419552258d7a4892ba2c62b0db95d0e1c18337201d5d061d583730d0e482ab9fc48d093e1a4aa57c697295d5cf6b0580c4a023416c1e59010ae770e348d75739820a032ab9bc6770d0a128a898c6bf0db92f06323861c97270e9c8984b5f97822d7c5c9573580b6105401b5673870659cab99c20b03dd5cc6083967eae5f45d415a82bd041e5c52a77c6970c4a53bc459939aae5b07b4a45572b842e0ba25e0c2cb05822f02b94c3c32e5131ee3158c7aae530f1480a5727850258c49c8572580ae01540d0572382120ba25afc2c516bd5c86a8b865b0bfd5c7e89a86870f1d5c7638d86b90c56183c98b872aae371a7412a5719894a12a40248460ae2f53a439457158202) (ReplayFast.packedGroup 6 0x1c1caeb59938bce17b41339875841e073aac1d5831c4130de39e85e71c5a37546d583c930ea30da419c2ed0e2e088c0e092d510660c32cc8cd4f0be237aacc7c4430a65628e6508d2501e60564c51598d801a5b9acc5c0170725662639f844b24b155ee08f957ab30f1cfccc2c44b0cad660e0438656b3031a0434581e3056d65fe2238506b2fb179ca784bf1889264da5f4cbf117d2189c5f7597b96a62d043138b48b2f32d245a9862b169d65de079997582b206a2afbc45308ae300a308c5690ad616ac1fe8610a4cb111c9324611a47a479c3084b9f8d4e57da5b8cb9f05862dc2c91d0fd0ba24432883d1070bb243f2bd0d2d32f4e53c2a84d04d1fca093474951c3af420db22b6c3a923860534a8497532da21714bf28737324615b2969c3a900fe011402492d32386082caf08346b2e7175c2ea90f6b2e30b0416589beb18b6314478596f86f61d72cb6d4190e1565ae47f88c117854dfe46b88810d7a489496782bf26fd4d662869358b2d31a94386862b2a024ba2cb3cf050976439acb2d10121de12d4786590d8da2117c27558818b426204c65d1ed0f564bb4375994ab10f227497754d188a25342a50c6c531953a0e365978e878f487cca0988687771c3434c86bb0e323a0c1e383bb077a53aa1e3ce830e1a1a6435d87190ac65bfc48b83c729413a0e34c870d321a57da73ac6cf03da64bc9c74e619cc23a0c18d8e74b2c704bc00981c6b2c316d42d88c64a49f087c927595f8d5e0724b77595d80ae016c2b74a35946a28cc01b595b85ea1c2acacc5810f39655e1e583c5212d597602d965cb2ab12bc2d984ef09fe43d2ca9c4ef0b4a43f2c0bc1d7302d4a3622b88d3251a46da421c2f327a206249d645f9922644dc48a8831122e206c94c86a304460bb41be94bd0e2e07049cd8253061a095c188839f0bf210c410188428f6357e43d896f8b2a31d24a5f86f72f25243e363890eb29f485437b9246b29b05c4c12594b8b464ba2ca4c1d7065d651e19481870659651622b98a725a2130aca1cb0909ee2d2a423c831108d650621d841ca36f1c8c8db477f8e3e1dfac9fc51331e964f61619224b017177cc05593b876e5f92c9cc39d206d5c3e34e970eaf471d2c3ac890912025e8cc8151f58bbe1a7c8fa92b88cc31bdc37486f10df21982242c10728d911fe242866308fd64de2f485e70cb164d694c939aa8170e7c487c90f326a1bb4a055935a39e1b9c48759338d321d62c98c8a51232229c928839f27f164be310861d07ba5bc2c96c213039d64ae17c823f06e564a6b0580c2b24f1e6c962584fa236485428685bb309e4ada8dbc6c3236d4dce3b193730db94d2e28685bb0e424d2ab6bc4572dad6106106832eadb3028401b484d8ee21e6a1adc6fb0de60e8c426835aada71bec37986eb06f60e7cb6998412db21d62c92c19d014e068262bcc5318ad648e04497e8b243174485b5023a0461d94827511f8a9e48ac20484e902751e8e361911e80c31f6c3d18061025d647e2e2879d269d49b6028926cb23b476cc3f591bb0fe53a48fe59198df6166a8fec71d23f9645e21f841ab0571d2cc1555078e36541ac8ad03d0be23f02bf3c101054e5f9a985d30b2bed644e1fe97c2b2231b3420b9847030a13aac87d43f15bd5bb638c96ed2991643635d87191212241c48088c91172446c36e872b0782158a12bc25701ea094ac85c0f901e609529a2d2152689104620884e0b2131c64c1393e529914e5e1d09396b20f1c84593590587461df29fcc77d0ef619b49fc44d78d22135c15e590384525e4a846d08d1f9964062de91eab1ff0e1c57b57b9af72228ac7ec6bb0ef96396c7292e8a96f18dca5b587d8c4a61f2c7dc2c50d7e1d1434b85df06f60e7411492b91212240448688231192233c8a787af23764f9cbdb913106ae0f3c0fc80f1096218d49f9815f26f163e61db88ccb1ef13d4bdb5779aef2228ac7ac14d308d63ce02980510c215b5636285bd0eed236e2dd96d511b5638622b98e0a8071c64a019826ad2324244649690b1e31b4427058ef887a1072c76c2c5244963ae35d9495244d63a61f28530b1cf4efca1858e5a3b65edab1ec4492c79638e19b87110e5563863629322b1bf15d489058dd85964892c6dc791258963662da98d78e42489ac6ad6e50f35634e1998740b1a313d434c85db12061d5ac67c3b7300163362dc92e0b1971c643bb58c98b424d5ac63c14d0b8603941d981a0b18b446cbff58c3a8aa14a425658c186ea22a2930c51324c162fe3758756b17b00b40188182b1770394272526d83e649b2a2dc7e7101a516ac5cc095019d62de13696acb16b040417358b38886012402a810124c562c61c6943aa0df0f1483758af820a0ba2c56c209057962ae0158085026d62a63d287f502ed4d7e11d935eaffb2294bfe58a78a1a16e492358a5825614dac51d28b2b9562864648848b13f0de454f589d8b7244a2c4dc10f28e162668e490950c3960762f3981caee31d24bb8576f8d5a5dbaba7c37b2e9d5c1e1d09706a69316c49a446118e3e18429c7c74d271d5e9e34597a6988f1a6462341eb85ea07aa9cdc6a3273554c60d99530ad07016cb41589788a6167c24148bb8d464e6c0e088baa94f5b8497353078d46189c9cd94a7260d62560ac9470b1275fa408081a0815702ac1ed5891888e1402c47c3e5261d))) (q (ReplayFast.packedGroup 6 0x7fc6f759c983f66732c5ac7e5316a66fe18f99c897e3086439c8bf0ac27179c2f48de708664aac6f487392c2566862f385e90db266846f758b59ac2202cce5831d337e37bc0fc98b5339e0762c5acdd9050e0a5c1478cc51af60854c5a59cf835a6736ab78d40b3971f94ce4d5ab1a0d671e29d85e90bd6150c2a68de931de3792ce2c05103f21ecace1c051009e358418f8d06b37f179c2f48df133431cd4329406f82be0ccc0eb806f28254c0e028930280df01bccd0804503ee014402b811723c6024ccdf99c326073504ad781ad2605670e2f385ed27c2328401d928b336566fe0eb87070666670c194406f83ee179c2f4842324b266fc683806f00d6108c6f792ab085604246f28507095e133466280d528b61f3acd0d5bd3341670e0768191198967063138deeb37f179c2f48423334649646f759a38846668c21599b797de3792cd0cce702b656740fb81d700a235040d6830303b2202c4048801106e668419d833d336e553c3d486391bdd61c62119871255566de07c99b71af566f613682e0b37709ccb0059b9813e547acdbc3c901da03cc6da8cc5194266d604f80c2b367575c12180b4b31707dc0ec569bb3160e3aa7cc15f01f25a6c1694d999b52354c17f8dd0997b03b407c8cbc9b2b3664a7c8d94b363189c3128b4ab33f1b748ed9932b313179c2f499890e79499eccf80590d021a2c1d69267333f1c1cccf59af808a17b42f580a7023200dacd6c19102515cae942972ab3571fdc0d458cd99fe344c3058d08986b1c4cc664bdd99ea32aca398d1096bf2d7c5ee8c34b34b66946fa59a9895e46629f6d3ed086e10d470053eda7da3862cd3c42b08523862aa8c5e70bd65542cd2ce0b0c16359a6b8cd711c59668e21884371bd166866a095e51ac1350e6f285f11a8535c66b8860b1bfd667ecca93b4b33b3b441b8599b842a5c8acccc5f11a99665e7168df10be23552ccac17f0302478acc1c18f06e166062f385e908924c2261cca9f15ce0e0461c5815a7366054a5e5917820a58848ae5875889661c610b9936abaf179c2f69874aac3351c64884751a8153be39b85308cb3179c2f482190cb14c6e64d8db508ea36fa32cc4450cb14c2e985872a9bc308340f74d35a73621a44838c3298730de461c4c839b0a353c1268ca898f707f41008d36985712541fd4c238e0a14da60ecdf90bae37d25f7c5e90bd6157c20e4be99a6a17c46b04bd58e0e17a42f6832b054a504a5c3c30329092df63128b4096ef61c42fa4a7daa4e15a253dc0ff0121284e176837f0619283e5078b4f0bce284c3cc879b002e55bc39a8a7d18562fa45bb8a7b17a929f62f585e71846022450987990cf2005c507879b00fa5e9c1c7876f2b761cd439b956f0d021c143458a7d05c204041d982bd063e06648b0853494fb005c5a78a7d183a2e1c5f781070bb22df2611ca0f14261e6c39a87372ade0d0c3cc8017169e0ba453e8c1d170e0b2c5f780cb0baa17646c284991afd30766c58b5f078a0ecc6ef4bef859634dc64a82510baa35dc3b28d8494fb386453e8d8296fb382c6bf8a7d85962e1a509ca0f0bce17a4509865326121ce4224955294f707046a94a13941e2d3c7168c1d0e762d3c6f08c1d2ade355434485e70cf217a42f586250be229f453d8bef1be20704221852907f62e1c95e9561018212a2507c68b0bce19e42f48b7d0ca631ec507873f0896195c109931b1426308ca9d827f16ee30c66aa8d8f049a32ba611c6790ed230e471185a11845284e5098c139c1e175c7114a138a562f54508cd551b560c0c67c4a0f8bd2179c5be86530e6631ec3928623169e17b43cc8017325a28446158c311426283c5bb8bd50d2e1ae40e0939b1a7234dc6a6886902c60b3410088d9233e10cc36d4a118f3228443b28c7b2b1928465be85e90bce194c3998a1119060c2a508cb7d18f61e6400b85e90bce194c508873316be304a942c5e70bd20224cc14c8398f62df434585e70bd2112432b820d3092513a609cd83174f17546c24a1196fa179c2f486530e661c142988b4f0bce30ac2f48b7d0ca61e6400b8b7714221ccc63d862324ea1c1438384450a66195c106832d022e478c5d388d910d24e6c5ea4ba78bd230c435c85e718561a5c36e987f0586304c5d380e3330131f62f485eb322d31ee2f485e716fa194c10b92590112112c174873f002e1e6262fc6b90e2647725becb4f16fa31f260ec5e918f52df65be879a970f179c2f48b8697d3179c2f48c2b0c4a30c25eecba705862dda5bed99917d21d0439287070dfe17a42c3858125be37846418da91aa637f401f81fd16fa575c6c580531b5217a4aa0815f01f230c49428c1c96fb2bec5a78be90e821c1c2c086ff0bd2161c96f8de119062df4340868917ba141c275954105d2082493b4bdd821255025beccd31bfa1a0434485e909ca382c25a8c5f18262df4a778bdcabaf575c1704de18bce2d02641cb4f0c4a17a45a44c7d8bd21cf47168c7b98f618cc3128c8298f7179c2f48c7b18f930de36c8d8e97d3005ccca80170f2a2d3cccc999717d2666c93a8117008a36aca908c3704da0f0c6f08191030e4b62ccdc7070bd217b41959413054a54825f4c5e70bd238b46aa8dab19f20c0c5f45999969e179c2f695bd03a6005ccca87952a42665e3ca85e70bd230ac6188625303966563cc873cabaf) (q (ReplayFast.packedGroup 6 0xb8414394ef1b360f0c0378dd9054a3582a77c0170e6e666c8cfcde90bb2379a662c70507960f346da8d9b0eca53ba414c1930ad5058e0b18a6f250a550c692801319ce01142f385e9089245c405788290a0e195c6f28d7b09a2084c0298429198a56bc077919eaca7194c6f7554f8c4a37ba9f1d54f27c62cd42f38b2d0d3e1c4c2f48b2f26ae242494c85f50c4a2cc2b09c4992d8d553e2ce86890cf24f8caa780b30956556659a85a51601553e69293e30b562cd44b1801319ce328476885e7165a17a4597868b0e0e2b1457783851b6a4ae4b4d890106e60ec488d923d141d4f8e00b8a930bce2cb42f68ac503a607046a04ded97de14c2692cd251bd6172c6f6526d820e126406580170b5134960098ce70a5637b42e78de88f8f0154cd7433d8f3a37c216bc5e90bd665020e1d2792b9103f6128824f1a82575c6bd401380260b5c6cd820103fa35ecade8d4080271f1c6f382d71b36056c0098d07021e0cf46508d25025e070c07e8bd51af5349616b8d9b0bce17b418183011a8236d4211c27303a50cf60098d07021e1f1c6f382d71b36056c2f380f7038604bc181957d1a81070e087804f1bce0b5c6cd815b007a17a42f587d70fba1f8c3dc8423084e3794b29841c80271f1c6f382d71b36056c01e85e924da4f8c41e87dd01f6070c662804d0f6620046928d41060604bc00981c715920cf4aa799c0a90b17b42f580432db134963e38de701f649b40e18cc505ae56f46bd804d1b36056c01e85e70bda465cab481d31ac237bc121955883871f1c6f380fb27c61f74936805705ae366c0ad803d0bce17b4a428d7b03863504023957b1a4a04440978301232e55a40e98db51ac237bc1218273338a328493c93f483874f8c3ee94851af61f1c6f380fb24da015c16b8d9b02b600f418195f3025e349400380132af61ecc0218801194209340e1548585ae366cade8d412be6061469253e38f8e379c40293e301fa03c4cdc8d7b198a3584a03c209054e2efa9f1c7c71bce49b416b8d9b02b600f43dc805300a201346f28d61198a4f8c047843d087e2efc6f48def0e820a9c3938d7b0db22d2a9f1c03d0f8e379c93682d71b36056c3dc804d198a014c6f285e90bd6106c5f784dd1bd217346f6526d884610cc21399b71bd11f1e3e38d2502220b5c6cd882924da4f8c6bd83cd29094f8e3e38d2502220b5c6cd815b24da04bc3ee88052b7a3504b0993e3198a0264a03561385ae1f1c69281111b3649b44149484a7c717a42f683c31bb20a9415582e11ac2090c9f154078f8e349408882d71b36056c936812f0fae49f40768e7d050e03442579442a7eb025c07a80b4a4db1f1c69282d71b3620a40ad812b007a1c1438386ff0bce17a42f685eb06060c046a08db5008e56f40e89569004e074c8cb82731af6023c6f782431ac2328407a80512b921f0c3db9445334637949fa92dc8ffb094454347c785ae366c0ad812b0f8e03e407980ed1af6328466295bd008662dc02a818d2af656dc6f68d07338e506a3e3c2d71b36056c01e85e90bda1ff41e483c3079a36d46ec8d7b332662dc1528d411942358418181ad00de0a1c17082430f8e49b2414c5e70bd207c41028def0892195a3fec2d71b36056c0d482d71b361fec3fe8829280e350416b8d9b2b7a35ec100815b007a179c2f485ed0bd655a40e9919703a237bc1218d61011e51141698de50522106c2668cc4a85723cc39454078ff620ec981c15b03fa0c0c19d42d782561c1416b8536a5eb09fc1c742d7a60635ec07c815925ea0b5cc5a868b0cf25a946509407285655bc6a0827f060a36d41cc87651be1566604a80b4a6070b5ccc08def25ea179c2f6930319424f84c5b8d411b6a0c14aa5530381e662d493c9303016a0034b0992372b321cdc6f8559982565662b09d8b50fb2053c096530385ae090cccd52f59a4a62d43e8c7d92c1d0b5ec5a8801025600f438287070bda17ac6f396130fa2358402899b9260635ec0fa815925ea376416b8291198a0154cd098a30086027ccd68036b14766843e88d61260635ec0fa80512c2600f46509407314566869818d7b0fa2358401e8051316a2004cdc81f502b2379cb0992f51bb20b5c148818b19890b5e6f399a12c261edc41387cf0d1219e416b82d50796090ca038df11b6a3284b008cc51cfa3494b88835f09461d941ca52f583ea014414783c525ea6686cd08df0a80f179c2f68243049a501c6a05303a6063314cdf8ca1012a62d440087d11ac266e402896131bce49e401e815933663504b3281f30f6e1f3c27780d0b37f4c0c6628215316a20043e88d6133720144b09803d0bce17b49f081051a8207cccdf826d316e0b7c6928287013205643db87cf019d66fe2f685e727c235043e88d61316a20043ec8db5060a213c121951f01423494098c11102614c0ec5a87d900aa55bc6a081592606010c04f91e3021a66d46da9429860a04ba981c7d11ac262d440099b92ade584c0ac87d924f23284a148d4103e6040410a82df050e4c0acdccde70bce17b407e80f101ee35ec6628ca1336a4f84cdc8db51a82090c42747d1ac26379c1058bbf0fa203f40788d7b054e3312b09c4232c251f463e8831f1a0e0544ce1989a98fb1fa4ad547d184162efc14385e70bda66fc3f487d1339235ec1538cc53172035465084af096a4f846f28d4118fa) (ReplayFast.packedGroup 6 0x50c40c48d0a9bd7004c2f491b50aca51cc6854ba780260c2caa88e1701e602cc2f4918114ea37d48cc84dd1bd529d6088965694d7004c297830a907729d4cd88a6a861720ec382801306161104299999d00921c1c2f485ed2a5a49d4ab5998f01e644ec5d382a50412463c0488165065555ae0848ba6a277004c185913b2f2e49d441d8161333a17a4cc7803b2db252144bc956b2b024a2ab6cd99d107644ec93a998f00765e5c0b09981314662d43db87c32ad549d689d830b00ae009493a99412ade5b62ab5d13b107605842f385eb00260c2c22083fb08d6667402485e9331e668405b91b5012655ac0a591e2af2f179c2f69796b34300ec05b9665001e334c65d95ed198d62d689d883b02c2179c2f58013061611041fd846b0e0a14cccce80490bda663c07998b52f2f07c40e88ba4aa5b44ec41d81610bce17ac009830b08820fec23587050a66667402485e901f2565ca96948533025e5cc51998f316b1f1c01d87b70f521f0c05b8093001a025c6bd947719f55e5e89d85e900260c2ca96948533021c1422085330f8e565c07c883b02c2179c2f583fb08d6667402498b5331e5e5c029896912e226043138dfcaf2f00ec2f391ab0f6e090c12687c322ea590468c552d80260c2c220913b2b2e03e441d81610bce17ac1fd846b333a54b44bc998f2b025e5ac5ac741068a4cc24bcc5e70bd201344b4897119a618944bc5581886e560466957978076179c3db91ab0f86090c126966522ea32e2acbc20303f608046a9956f1b5156062f385eb002611041fd846b0bd266048cc84af283d54b607c82bf227620ec0b085e70bd6004c185844107f611accce8d572b2e663c01d952d1ade32ec21b9796aa5b667418585e70bd6004c22083fb107644eccc79597057e355c07c816108d662d401d85e92cca0a443e187bf0f6e49f4cc099a901a544ee41d801306161104cce8d2533466684a96998f00261104692913b174d54b6cd087072a5a0cb40c88328a27744ec2ea8d6aa277004c22085e70bd60fec23598b51a57599414887bf24fa62e241dc30b00261104ac087050a66179c2f583fb08d6667465380f31a561f0c41d913aa4670864919513b8616004c2208d251b0666846b481f52a5a5d8c89d59a18882179c779c5e91de5560638280130616110429985e70bd60fec235999d194e03cc6959279334e00ec70c99a1330235a4ac099c49a5702dcb328097199a1f1c69559a18616667465399a7330238646fb805301e600ec2f385eb002611041fd846b0e0a14cccd68ccd0f8e501c6958d83012e080ca9399a0b35b03cc01d85e90bda59943e187bf24fa66b40f78287317166b60f8820b2ec65112cd3c5e70bd6004c22083fb08d617a48cc9485095e507c66653318d021a2c2f485ed041607bc8bb831b02124cc26b0cd61161135ee02b8d7ab33b004c615830aaa5b1114a96513b8bce17a489d8da3079a0cfc3928652a27717a489d8e1aadb317a400984412ad646d4cc099432a6e30accce801318565b6407685e70bd611041fd846b012a59943e187bf0f6e49f4b598287019d65062f48013088255ac8da99812a6e179c2f583fb08d61c142998c2b009217b4ab796d9328201540818037231e024c0f882153342668e07c80f319296686ca187b324f202dcccecca7331f17546545981b34e37dc21b8dfcb28705840a98d0cb2833334c5ac5d5199d628e02980511ac5626e23b9664aec705840af8da2adb300fc01d8c90ad6707c45df8ba4ab9f03ecae7569b807a00fc66d56538d021a24ac9819709c1576e70c95db1bf956be689842b1a1155c63b2879c8cb31cd432c554f893a58c2aa1c05500921a242f386790bd6110c294816f07f629ec25454ef8432463aa42c4cd2331507634b9762a82b382c25a8dfca7c70544a0d536f82a2626a3e9c8110fa54c362c6854d2829467e21496b29be30e043af4def8e0a179c2f5998f07f530de7168c371c1d37aeaa880490d021a2438287070bd2016c8cc91b525b2139c2978565025137a636094f29857179c2f584411855379e70f8df90a9a343a6f2c3a3141d2dde389869f16ed37669868dd90a82150c6844dd99bee15346864d9b8bce17ac050849d26de59126a0c057023e5212692c5e70bd24962683c7330ca5339e3b285a8994302142834899a83a02d219ec43d17dd058e382805700b615aa07ec27f073101be0b69626802737c403793e30bce17a40098deb0b4217546f480fd0f221ccc59f8b472a9e2d3207ed5430bce17a45a28b3d3362594a009c33d1bce03f42d48499194203cc01d801319ce14ac6f481612a8634940b18def0e822264ab781ff1a81058e0378df11a4a1e146ec8de72a861cd46cd83c302c522666f4801319ce17a46f78741086e670c3dc88990afa14ecb628de50a8e549c683433d867a03f66f8954300de1e4407e4de7a33e379caa1806f0d1219e4a778df10f2203f42519942aa87179c2f487250ca61c94aa48deea9df4f8c0098ce70d1219e42958deb094633126dac7250f3535ee08b91e29ac3179c2f49570998b16842cf8b0a81fb005c3b28db50026339c345870713062bdc54d837901fa2b8ccce8ca080df01bc3cd8df080df37c450787991a4a16ac2f385e900de2bcc5788af50d8248f434b8625122e37bc46487330db617646f4406f802e17a42f68cc51af6))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c00985e9130a52144bc8d26930b331caad8cd092f317a4a42818d1bf520ee41d8013061614a42968def08d626144bc8ca901e629ac6fc89d9199634b2535c013061614a441d8ca90cf214b46f78689095211ac2f49199290a12bca0f8cce93b3004c1858529107625e465480f3088614b46f78d251c4226140ac803d08d610ac4ec8ccf2cca1f0c93c87db288a6714a1882051ad6343c18f8da493b3004c1858529088620ec69289791c4232a44c2804900aa501cabd8d6b2a5e343a4bcc0130616110c33c85290a5a37bc344883b0952349402485e90b9625e402a9485280e56f45d289d9031a55ec7138dfb08562f724ecc0130616110c33c85290a5a37bc344883b095234944bc94072b7a2e942f494850b9626140ac81090a0e13447138d2f195637ec079842b14e925e64c2883b00260c2c294852d1bde11ac535955b13b225e46448cb71a1b03cc665d60f139b4efcb204979802619e418585290a5a37bc344883b0952110c6928979130a0564084846b009203b44e6805702d24b64048810d03e204b4a3887dd0f8a5994656842b194529ae2e589850cf2004c18585290a5a37bc344883b0952042423584430d02334465596650a0e1f0c27587db17de50c468849d9930a004c18584430cf214a42968def0d1220ec2548d2502120124aad8189139a32246698cc7196a10aca39820503f232fcb1b8cba939b2614009830b088619e4294852d1bde1a2441d84a9021211ac4e6941f095e141a4e6d5a71919261633c8013061614a42968def0d1220ec254810908d6110c6798c8b0b9633d428384af09a2507c659483b80260c2c294852d1856113441d98b7002630ac1858529130a27342eb85d1199e34b470f960f2ab61f5c60e927d2c0d27360098c2b130a573c0ac883b316e17b42f393e1061614a42218e051a8e332c69485cb009a3824aad8d25183a382c0ff842b24e926160ac883b316e04140098c2b061614a4221852d00921c143838055013e501c8f1810d025205a45f78091314630740f88217130a51c4213842b1c1526160ac801306160154024809f23c6043409687df107e62cc2f685e727c230ac07d8a6b1a8e0c0c6d0483b820a17b42f393e1002630ac1858443009220ec4c298b324c61a24340805b09ca016402580572b9e0564009830b0a5217a460e8d0d1a8e36fc68583052836276420289cc9a1b004c18585290bae109c6a78d0f1ad607cc9b7498590760564009830b0a5a17b42f393e12d3614a4adb81330fba1f7c41f8a6b130a175c2e88d4f1b4a387c0fe955b1bf2014c21387b8930b20ec0ac85ed0bce4f84009830b0a5a56dc09987df107e30ac6d08d47130a07f419d4cf188561ee2535c013185601a407d81a7067636824c2cda1079236fa41dc013061614b46158529089b33cc2eb8cee8617004c41d84450bd2179c92c8013107611142f385e9261229ac009830b2aa2179c2f5883b088a0fec24e95a508d614bc2f489851c0233c46538da31ad2360c01e820100a2385c22684271bee46642e191b4930b004c18595511076188c2ce898516ee3434779498580260c2caa889851de717646bf4d0d80260c2caa885e70bd620ec22283fb093a569423585e912d2259470b85d91b423294100844d085215cc6fa8ba716412616009830b2aa2179c2f5883b088a0fec24e95a508d656ec2f48989130a385c2ec8da1194a080422684290ae637d45948ba78b864662535c0130bce20ec2228ef2907720ec5358d0d2ade2e9a686ca6b1076004c18595511a1a07fcab793ed8bb2351a70cc5e70bda355c9f08ba49b3755bc69b4d0d80260c2caa8959a974f38640ff8d4c94d729ac009830b2aa24fb42f48e17174e329c6cd91b50aca14bc68694732b21366e41d8ba714d6329c009830b2aa24fb46f58d9a889b004c18595510a5e1134ac8954f8f6649e405b800d28e1366e009830b2aa2385c70080fb0a5e1134ac8947324ea34340c49180974f004c185955114d6380407d883b27da179c2f5852f093a1134ac883fb011210e46f5927528424602535c013061655445d385d91076004c185955127da29ac6f581610bce17acaa7803d0f6601cc93c87d910ea55ac1fd80891b3649d48c0958128423292ac0cdf52dce51cc00a8d0b08160c7ccd2556b80260c2caa885d908d6127489d8ca4aa9f004c18595510a5e5642a96c7b324f2590289dd98d016d37aec51831f2a6d366e0b080132aa237d402985410a8e382468581891a5249d42978cee974f03a4ae795a5013e5912535c30b0026179c2f5843907f6127429795511c2e1764ac88deb194920ee009830b2aa2566c009830b2aa256fc009830b2aa214bc41d8ba714d65d8c9f68d9b009a44ec2ec8ca52a9e332a6cdc30b002614bcaa8952d1c0233c465380fb1b361ecc3e89180aa5b0c2c009852f2aa21764ac88ca5093a366cb1891812b9e49d6088947090771d042f385e9007a33c4393883aa277329caa78ccc974f2e9c101820503fe35ccade8d38974f36a410081fd1b1656f46a94a6baec6004c185955127da17a470b959b14d656445d38da3040a44ec6fb91b50aca51cc686513b840a03cc01d85e70bda014ca2287b30f861f64b7396a7001a3534b3780b4974f004c18595512b3629acac88e1701e600ecbb193ed0bb236841028ba71bd637d402987b30fb2) (q (ReplayFast.packedGroup 6 0xd3a04ec09d2d4a004c1f280551da2308a097c01307ca350c3058be8813b0154021809f23c60c2ca0384230bda179c9f0805f01d21c1c1d2809d01ce0a1c476812f069e051c08680130bd233ec67e8cff1a1263340d683d328fa2b7c41d880a869f17a42f59460825f0c2c04f80e9013a039c14383a500aa010c8f1810d280e108c2f685e727c2019c0348d131ade354c6bd8cf710de04bc3eb88092cc102761d280550086027c8f1810d0616501c21185ed0bce4f8402f806700d601a400980410d02177425784d1099a11344298dfd1a2635bc6988d53190e0f4c6bd8191035a33dc3c78ddf141e1dcc3ba886f025e1f5c3ee886b0fde1e7c4028407013a026c8ad95e50a9216ec46785f302f60d3c3de486f99ee17b42f393e11aa60c14aa688b71ba1214e2f6830b0bce4f841d284af09a21334429940700261a0434587070bd2346c68c8cfb1a4e580c0d681910c1621cc3c783731a462b7c4088a0f074651f2429c5ed0616179c9f08423013e015402191e3021a0e9425784d1099a1134a03886f0322214a437c0130bce17a467e98cd286617c4aae8c6c90a7027c02a804323c613440a3819c9077004c02085e70bd206b42f887a102ea31b2226c7070616501c02f801300821a2c2f385e91ada35446978d111bf6389c0d683d30be2182cb018c6d10da06443d0837302ea3002211c4491a490e96185809f00aa010c8f185ed0bce4f840869433089a501c033806b01d2004c1d280e7095e1344266883b1ada358c1e9854d084604f241dc10d00ce04ec185806b0fd221bc41d85cb1bf520ee09c801307a6101cb01854d1bb2389c2238d24901f0f4c20343a58bda0c2c2f393e1013e015402191e3280e01a4143880f0fd60e944088d1b2cc23462407c10d00ce04ea1d2c30b05560a1c04f80c3280e17b42f393e100d21fac4298811101e0e9469f96611abd203e6ad96611a790e961df834d07491136185940700ce01a40748d4f1ad606b422680e7050e1966407813a889b04e4033806b002612bc26884cd1bce37e409e83d308471fa44378406861703e407d8cbd334635fc04f830b28663612185c0f9197a167407d8d7f00260f9438285310616172c6c4430b888e03a44ec4013802620ec18599a318562612185c44d02b200f441d8013061614a42968def088601243448679192e108c2548bdd0fca19644bc8e21035254f4711816f26621cdc2c58d6b0a766714474842b1a1e2fbc6fc49798cb2004c185852914f6388a32cc013061614b429484231bde11340ac883b08d6179c2f685cb12f232dc0f886591a1a332c4de87c30fb604cca188bf103a229ec5d2954d063e344a665c203040a07fc6cd8d728cb30c2c41d8c95040619624bcc423089a004c18585290a5a37bc23589791a1a32acaad8ca292f3004c185852d0a52108c5ee87e50cf237bc34484a9089a11ac2f489791996043ca1887dd02821f1429d9665236a328a665c0130616110c6658dfb17de3442665d55b1a1206246934cb78b96004c185852d0a52108c5ee8def089a056401e846b00a60ff43d9842b0cb234344de87c30fb650c45f88a7b1a62389c0c495ae97e338a468a81891a6526f6009830b0a5214b46f7846b089a196468685cb1076179c2f696652b86090c4de8a7b325a30c253dc5e70bd2341a4decd3119a6063471346598bce17a46578d071959108e22681591076004c1858529088630ac32c816917de350460e8bf100a62f74b0788390fba29ec2eb85cb1afe3824707855d137a162c6d08725079a0804211834094f7004c185844d185619646a08bf12c1e1f745ee87cd0a52110c5f78c1d00a605a402b8159007a012470284272c0e1ee466781f114f519660098c2b089a056401e883b061614a465b87dd199638146c28d0f0ba2013c70f8e232ab6307421387b90406080471086591b49332e0098c2b196e1f7c41f87dd089a056441d830b0a52175c2e58d7f1a163824707804f2ab630744de8da1079a0804211833a937b11340ac803d0026196470589bd19e1108e2f385ed06020c0c6df84231a8d32de2268cb70bae50c46854cb7889a004c18585292862343a64bc7f917bb004c185844d0fb2583c294852d1bde11ac535943117ba30ac5f88d411a16175c6874bf180260c2c2948d290bae34b25eec013061614a46548c8f191a172c0c48caa94eb32541e68c9694d749e43ec913a937b20ec18580130d021a2c2f485ed03e2355caa1976903dd261641d80fb01f235fa226c01306161134294852d19e6556c2e58cf4889b004c18585290a5a33ac2268013061614b44c28cf700260c2c29685291856322c5f88ce102be20ec66f83cd137a32cc9428cf30886172c67a89d989a2141a4dec83b00260c2c2968cdf01f214a46f7846b2cca49e4ae3498580260c2c2968c2b191614a441d8cdf01f237bc2358443009226f4670816f2662261466e81031a5632ca4dec83b00260c2c2968cdf040630ac645803b0a5203e46798def08d6057ca2287c30b965994b208cf51966063466c49859076004c185852d19be30ac645844300921a2c33c85e902de45dc66e860b130a32cc02a92652a72084466d824d152d2616009830b0a5a110c0b7804922ee33743058c8b0a5220ec66f8def08d61a0434585e9019a599414882b70f8626f4406809128fa08440d68cda92f3) (ReplayFast.packedGroup 6 0x27a44f789eb0d32526c38a89c4907701f404185070086011c024837b107621bc89e84a50b3a21cc452890b26ae65bc476c69914d121ce4ab98a7129d21be50a8a17143e143434c94be90771a942d1845332de240448592150f5a4a5c2c98a4b0a1620ea429c6990eb9213e27b9880907713dc95048198f3a23ba402c7090a6d1ffe1bd986a8fbf277c2ca47c78f8606943db47bd8f2223ba3bac6b504fd17ce22f85068bbb27b4c4589f28a931a7c35389a283cb1c34a5241a3812a03ac44c98b880c316acb10962300c202442f980e503ca068c2d5975514a616b453041e580c202442f985dd01ca00842d581e503da10741e384e308be1422274c5df1196205496a41e581ca0ecc01080470b565d54b7182b3043a1a44118823b057e0f1c90f81e5287e5aa431196890a921dd41d284e9133d1dd62da8a428bbb17cc0728061012216acb109623034717740d145f380c202442f98061012216acbaa8a3b0b5e29822f9c5b10b6e28a22eed2d3030515264f185b113a113a62da89aa874b4e6c1be881880c316acbaa805500b601842748a3d22a20ecc1d244e980b616acbaa806100b20ecc8df8a550b72298a226c05900ae1c2419843a580b2015434886850579018603083a5089a289c2dd8a2a889b16fc2de8a40874b016c02c80570b5615bc38483b30661018602d805900aa16ac36a96ab07660af202fc1030749017621c9868801301740058009000e001402f830500c2532a203c17f05f64ed2200c43b2ca90e9621d84cd0a050d360a9926e86171d343a8839285af148438541c586063cfa0aec6330d761a7c38c9227122e59eca019299296505260a490d7096a43420a4c4bb096e433a04ec01307ca308a034c01307ca1002033d5c10025006603580e9002603cc076830b00ce56946448423280e32b464983a519460f4c3058019191a01a46478113013a102c2748140813b0e94651854d0a8e32ac65384d132fd01a600983a519460f4c3e3818d191632ac2a6957911d100660798067061656942118cad01da3224a038c93074a328c305806900aa55ec00c40698026179c2f4804700d2299200cc06701e60c2c0768c89280e324cad28423195a0e94651860b0d161c1c2f48c8f0032326c1b88adf069a0522034c5f11921006600c80451af6019c079830b01da3224a038c932b4a108c65683a51946182c0099993192217c40c886810d161c1c2f385e9193e0dcc56f819301be1e3c6f28bbc803303cc0338c8f061603b46449407192656942118cad074a328c30580550026179c2f48069332632442f8801914ca051c8f1401980ce03cc18580ed1912501c6498c91035a004cad28423195a322c08883a51946182c1e9805f00d6010404980190f4a21d43fa81932c06102c0bc85b9195501a664794071926108c656868b0e0e326c1b88069013a05260c88c9e813b17a41a68adf0c1603841a78ca280d3501c6498423195a01542f48191193e0d3449c8adf23c6182c0a482d71945019e18580fb00ce004c2f385e90bda010c9f0809d2b9e66d46a38055013e501c6df91e31ace043403485f11c16071422684071af606440ae8cef1bba1f7c18283bf107e57bc0c98da12892385a226c5ed0bce4f846a38ed119de213c12196ac880f03ec04e830b002617b42f393e11a8e01a42f88e0b2b9e501c02a8043013e478c07487050e0e04a4198821700861c142f485eb0556594c0cb964d22d605b42b441c581f602742f6830b0bce4f846a395cf00aa010c04f91e3021a66d403387ff100a1f740ae94771a1505766df8043038901a607d85ed0616179c9f0809d1a8e573ca038d6700aa010c04f91e3021a66d46df806700d21ffc40287dd02ba342c0e2cd7b285233ba0aec06728ed01a60d68069038a090ca8f409d8bda0c2c2f393e101da004c2f48423013a334c65c85f10a92331c203844d199a17cc02c82a502ba0c7c3a08cbf0bba1c9c62c8405029a31a20aecccd198e004c65a815d19663b440cc45f381da02742268549198e004c185842319a617b42f393e1197217c4035806901d232ec30585dd0be6190c46288013336090cb5e45f3842a1a04345872519aa666c1738017057a0ed43ca45dd999a334c2f385e90e8232fc3938c78889b03b404e8549198e004c185842319a617b42f393e1197217c402180e90bd2111c2f985dd1976182c533844c8be7111c00980ed013a152466383d30616108c66985ed0bce4f8465c85f1008601ac074805702d202441048cbb0c1617cc43383ea8be706b403495ea880f004c076809d0a92331c1e9830b0846334c2f685e727c232e42f8804300d603a4257840700ae17cc223816901220fac104885f197621acb0145f3808602742f6830b0bce4f840768cb90a92101c6a084af198e004c2118cd30be21a2c38385e90be60c7c45b8cbb19860dc4b01860b10da2b7c40095e506fa5af22f9c0ed013a3334009830b0846334c2f685e727c232e42f88741197e1c9c59e4407895e03b466380130616108c66985f10e0a179c65a8407088e33342b585471641101e0768cb500260f4c185842319a617c403585f3199a151cb2884068be703b4009830b00d203a42ee8cbb2c06182c439881127d5177602c844c8a930c2c07482d708760d3c264953b00b6004c1f287051bda010c3828569089b498c5ea43a5899a))) (q (ReplayFast.packedGroup 6 0x20c030811512122404464911b247a21cc4a386bb31ae63f44cf839b0462492a4a3c0212de6020403f807d0106018408a8a4b0e421dec503839b073e239c4f74873928e04523d1c00100920114af0808100fe01f40418061022a1e8c439923d128f291cc6b8a7290e7012400080452bc21e8c08a8047122e244c46487ab1866275c360887313a6181431189db29ca271a439c6a70e264ae4ba589a08f471a9c000808100fe01f40418061022a5a24a1f86230f46245c48987ab1866276c4e986bb0e265c2c95c47a38d4234d44ed98d7139d1a8653498d7148500764f487a3128e000402480452bc2255c08a87210d42020403f807d0106018400e89eb0eee245c4648a5d09ee1b6c311862510e527ae08a86bb14b9007608a87210bbe020403f807d010601843a3801d0036007c010850d08a6167c9769323114a1aec36286c112321dec1cd89db146a29cc38b88e711c60bb44f749e9b116000408a807f00fa01140248081010657843d18a4314b2286c229859f26461aec53449e3857e46224efc047009229a430386af13492766027936e93971c4c97549bd8b6a16c451f49ab8d761a64a7949a198661d641c089c493370e7ca5e497993a618cc4ed494f94e218cc53f486f8c666424887858d1f61209622985a326450eee92a91108003020404183bb0bde1974000886f0776209438781150e3201fc03e8045009202040418061287e2874313923d122a22e439491fd0ae24b2450b4873a87e296a437c873022a20941dd807f00fa0204041806110de2972476d12d227e5282473c23b03da5b8a439c115077620942d8897710df1a8435d863309ee5254c134827a4262b7a412c0011442045441d8a5f0b3a16c42298b4b0d7613dc9918a4d0a264a8445688ab23da446cc2585cd8de6489a1ddc3bb000204543b8874700fa010c0238049010617345368a213116181c3c986950d5e2d2c2848873134d173608a8719077600043b8807d0086011c0248083104a622c303879310761a5435785090b3a209c511899b143e1c3497986bb23ba241c48082bf1172446ca8487290b9a609a413c7470086011c024882710de29fc439c6bb09ee3a4c7f290db1c1a1b6c23882472e1921be38c804500921c349bb8907120222e490a872923fa15c429a850b0a26612c51f4827935226949bb86bb09ee5402412c3bb0002045450d8a690d761a6c27b86db11aa446c52b85b1304d0eee02380490c4618145368a690c5650fc53240b98b6e5282000c1150ee221bc3cb811510de011c89e80010c4602e41dd8a710c4e200ea1f8a788777045400080b9008e44f44018825008e44f41dd4825822a188c412869f0c4e47c4a1f8a2e904b045451688ed23e1200e05c8623008e44f41dd85a126b2200c5218a69273e18ac53248038c4618cc3138a4b273e2d0a1ddca5d0c66295a05cc62310de011c89e8a6d15021c4c05c99b114ee4e7c526934914bd02e64378a81008e44f4536869f146e47c452f400192fe011c0408083227a19744bb80471fe201147af80431d4221bc4c381150d761c6423582870e1a1a641dd887310761674c1c91dd120e093407a81fb05a622e441388250e56200c93c8001017121ce386830506064c2a437c07f008a0124041886e907701fc0228049010620ea437c5a7107714e4a558536822b04544c747a380fa010c02480830b4e1ac425285f38be612aa1ebc5df25010456be6883b00fe0114023804901061e8c43783d70a26162c29c859d022a293451b8a5f314e2294485935714da44f42d441158f4621bc3868045009201fc41d808307ae144c2c585390b3a011c4398a25145216b49718a15227a0452439d7b30f4621bc1eb850b0a260114024807f1076020c2c585390b3a1c3402381150c0a181c31186950eae4694c8e8a5c87af20ec03f80450092020c29a97530b150456baa85ab2ea604545168a430aea634453441158e8a177c9ab89071202223445c921510e6289451485750e3a14348fe93ff11a6154447386390c4e0f5c0a98115223d21ce9ab890911921a7cc4489bd14b91e8ec45883b0f46297c5148a572ea628fc2ba871d310a29723d1d88b10761b4c3a7807f008a006c010804901065d4c2c584190a7214d42ce85a70a161c1423488ef2eaa1d842d593290d2608743d1894f0e92115c92386bd11464854c0588ab14da290c61d98508f47007400d801f00422d2c51a8a4b14d229cc2ba87a290df20ec03f80450092020c51c8a812ea6162c52885390aea1c742d9859d14fe011c02484f5310a176c53888af0c0a181c46486230d2a61fa41dc6d3008a0124af083b911de5f34baa87910b5620ec023804913fa28044fb8a07141a14342d08699314e469445187131192280cc3f86230c0920ee4c389ab107628a452e86bd09ea21bc33f82312f6a268452b8713269921be52e85ab13a213d435e8043008e1c54a20934d12121eac4d088c926fe1b8450c82bf0ee920ee4d585ab00920114af0883b10e608ec4bc886e93571a5434f86992f6a29a2437c01d0036007c01089ab0e2a21bc51a89bda936292a437c83b10e61c54a208901121648543d6886f144a13d4a5f850b254121be03e80830a0e010c024850d225221bc252859d0b2616542278171094e1ad4bc549ab9396273c4c2c50d297d25e603f807d0102020c1c2955490e7) (q (ReplayFast.packedGroup 6 0xb9c1458043008e261c359827f0d0e11c416289c90d2e11bc48b8913270244dcafc89d688df24a4238800100fa020417384e904520e84363828b2eae0dd43bc88d50d2e16f2145c92909d211c41d0828b08de23d44cb86972bf2212492888c9123616f6bdb85d131f911be49484e904520d2423882c5130e622c363869d06f257d4a6b881511aa113cb8d97b708de13b42de89a3143516f602180490d62129a274c00100fa02041738987008e13a48e3893889d3248c03e808100fe020c27483832aa913a62388929058a000403e808105ce011c2748fb70b7a07042fc45bd800201f404082e7125211c416284e90742407c14583a90bb913a64c3988b1262259c2388929058a0e84000807d01020b9c4c3804700924accb7c81c1322a20543b2911b1f7a172cc7e4471800201f404082e7130e622c49486c70e8e010c023804914d216f44f791c713b626941c1821f0d464acc0e09971322a395c7dc8fb709d21d943b18471089e12ac50f45bd8b7a24a4022804913b60ddc4da872113d516f64bb895f125216f4b8389873116259a4afc5bd0e32273c48b88c9000201f404082e7130e622c49486c7008e281c50186970c661b7416189992eae471c4e3895f06ea26d24e7c9290d8e5ffcbf983a313ca4b4c4fe92b7140116f60408083130e622c32e892914162d2c53683a1139229dc4e797ff31fa1c84526939f146e16f452f49cf930e622c5368a0b000201f404082e71252011c48b881b139e27c48e389a72df227724e7c9291416244c89b95f913b9272634b83a10d8e48ec8ec9202938b11dc81c49bd860a0c0c73849b585da50324d1c929043e1b1c4e489e725aa0e8c3bc8814930f0a2c4c3497f8eca20ea4afc929051627c44f285dd138a1c643878337318a1caa494c0011251071617f81c492af011c0249782921f1ad434c8043008e012413d9759057e12ac253859d09da5a4cc1c481d800201f4021804701021ad411a86a185ce09fa302c3a3121d0a2e145890122362074c6c80450092255c4af95e10b62609c4bf428b85161a842ce881d008e60e49ab8715139244f44b3428b936a0a2c48489df25d50a2e03e8083103a11ac284804309ee1d4c3b889b50f263a4c02490db08e2011c7f28e0d0d761a842ce89a30d321d1c00088c9119e1b6c37086230be2181453689b90516158a4dac81d0d761a842ce89a331b213dc34c8001008a0124af089b5139e1c54c7289fc934713dc34c8001008e012448b891311921eac36d86e113961d7431182bf06ea1814bab89b90586268a350c6a11075213e2d284f721f91a863508045009214e42b8881d2bc226f44e898d7109e28fa4e8c9190f5a5262350c04500921a8441d95e1142e28649a4871513911a8602280490d4226f4af0883a8d43012402184a509da011c89e881d0d32011441d95e10d42618431189d08d43207446b88d50f56446cc6b86a1319228fa4e8c049008a20ecaf0807d103a010c04184a50a0e117c25586b50cee12bc023913d13a2274c389862513c2186c8b884cd1cba3fa47ee96a31d9d274e03e800101020b8c0238a571372268c2d082c31f79274603e881d00020204171804313a2274c52b89b9134616841618e6a93a7207403e804300921c4c31285f113c23a1c8b8861a93a320743a9877100fa274438986250be2278430d917113a52786523934914b5274e024879921bd274640e86bb1486295c4d1872104a2446240ec9db0e2a00044df86c7103a4bac480911b229e27444f797a114961c844e9481d903a01140238049143e276c4d2913d0d6a29a434f89e913c21c643908b4b13d7578452549e9800226fc1d08a0693c31c5400089bf0d8e493499b89ef06ea08d4aea490f8452243a40ec001008e26fc50f89db140e087c89e838518660b0440e8a6893bf1c3438a89dc93a716d43bb49d187464e624d0d227238260e24cfc67f094d251e7a885d91ead247e0a6832e91ef245c464986091eb26a4c4589a2900744743be47a38d761b7234ac23b074e5cb22fcc07f00fa02040419554877716c4c98984a822b1aeca724039808e01249b1401da70a4a4c8974001800204540228049003a57841dd8a510e42251c48b88c9007217e434a89a9046229fc35d86970f46188c31288028f47010c02386db0dba13dc15f877514451a5612183988bf30eec08a804900020114af08a510e42251c48b88c9008e29c453f86050c0e1aec31186950d5e1b744d482cb141900e61dd81150092000402295e114a21c844a38913226e245c46187a313c2247c040807f00fa020c03087250072011c5c989f305da23d44d482230bf229c41a986050c0e191c1cd86230cfe29e45e188f72eba28e24a3c08100fe01f40418061022a1ddc35d8a7e91eb04540248001008a578452887210086011c11895132eae575453f8a23057e1a5435d8777122e21ce46484f70dc11e8e4f08375172627cc1bb8a0c87770eec0248001008a57843d189df0d3221cc4a38375172623d411895d50d5e2f1450149478eb21d7438a85a113a10eee3d1800100920114af0808100fe01f404180610d3e21cc9ab92b90b3a0dd429c853717261c244a38021010610741ba85ef022a1dc403e8043008e012404088f50462544cbac95d50cae1e642848677317617241dd4947a87e07b439c83b3065121ce040807f00fa) (ReplayFast.packedGroup 6 0x1ad411b80bf04fd0a2e0538182829300fc9e440e382ae04f2041c23d01c602c2040c6630eb901fe359807d84f60a040d881d080930f2c77182911ff1011e000809124c6085c39e40458002042405792630e79010e00080572521008601d80f32c39007e0208475085a4c8200dc6770d0e0a0a000c46f0002008404185f9105a0a2c00d801f0c4601144e18a7f144628344ab804314e2253c4d486250f622a0453c89f32f8615b420c4045803601144168a15143e27d400089af0d32011c2fc4045803e188c000882d0bf2255c0218549008a26944ca8999133a011ea208909119263da022c5f90e2a00044168045137e26c44d686bd09ea4d32022c5f9003e188c4ab8045008e5bac5014047803e188c4ab85f9008a1afc38a882d269a5bac27a8a2c808b010c00f862312ae000403e808105ce17e42378047140e29a4cb883992ce5007e00d85f9008e007c0228a1f140e010c4d292b3227a29a2022c01f003617e423786bf008a28344fa87150d32010c4cc83890586667a022c01f003617e423780470072288c02189a9256644f45384043800201f404082e708de20742ee4039ad22510200fc001003620b42fc846f138626fc4d889af135a1c5435e94c5132a20741c9890e803720b400d89f7105a000400d89b114661afc2378a390d4a17e4a2082c510e6242200dc2e3000226fc35e85f908de270c38a84f1003626549a689ac8037000417189bf09e21af423789c30d4a114403e8083105a11ac281828b0bf2007c0238081003616ac01c81491212221446484bd0db60ff431180432f8607bc4dd860b1f6500e614585f9008a011c024808101063f6c7a3830320e20c2425f807f119a00e432b407f80fe0204a3544bf851601242fc80471fb601147a3830320e2004c3a7882d0042020c86c84bf2f865d6c20c831722e512fe000801f00420124040808303de106c4dd90030c16433a184c0490f0a436a00dc28b2972006a0a4c6a50e2a1d643ab847b1261010e00080470092188c2f886028037000417189bf09e21af423789c30d4a17e438a807d010620b423585030036039c0228043003e00840238049010207bc20d89bb02920c243af84bb1d223d447f0900708f612fa3afc00105c626fc27886bd08de270c35285f90e2a01f4041882d08d6140c00d80e7008a011c7668eab12463b5425fc3050ebe182ca80430988de00044e186a50e2a011402180471d163d2c7ef847b060a1d7c48488c900721b6c2f889b885c712fc277807d0002020449c82e3010620b423585030036039c2fc804306120b0c4af824d12ce38ea184c6a9043e01f4000808112720b8c3648451010620b423585030bf211bc02280471b023c9c7dd8d7d06120c14893974911ae2424370875914fd12fe49c846f134a12fc4d44967808a010c0238e471cb639a418182930522398249cc93912ed257e2378a7f0d4a17e438a87450d9201f4041882d08d6140c145801b0002039c0218047009235147ed8ecd1cb611ec974890912025e54c15829513de0ec47ec493980fa020c416846b0a060a2c00d800101ce011c27884bf127235146a48ecd127e0edc7ec493f8d360a4c14a92253026235249cc93908de000403e804501020b9c50682c51e4d24e62fc846f000201f4040830312720b9c50682c5202524e649c846f000201fc03e808105ce28341a382c50072413453887350be2412a49cc46f000201f4024808105ce28341629038897f13c434d807d010620b423585030bf2011402380490e8a1c5425f87590eae24c423d8fdb060a3d1a498c0450086011c72383051cb5248e02180491dee11ec71d44bf89e21a6c364845100fa020c416846b0a060a2c00d800101ce17e400f80811212240444288c90dc21b6c3118923097e33241fe98132f860a240f78ed4924713c434d8045008e0a4c1468291302635946ed8ced1a8a0c6c1818d9e91eb1a44253483b8e2a60e2416d6e505151de61d583928bbb0e4cbab45998a1a1662274c3ab253911c617695f9105a61ba237c46f0bba271a237c07d010613a4238876b0d62142400080810d660b8c2ee988b008e26b45018a07133227d40e082c308dd1776000807d01020b9c00085dd32e211c42748043008e1a868158e6f04a23f022eec4e90086011c13d892288e313a4145988b0ea6000403f807d0086011c04080830f221974173834704f611c42ee89a711ea26544cb89a5066e0b14319901a8bbb622c145879109d2010c023800100fa0204173827b08e265c42ee8a6d2ce627722eec4e901020a2c3c8808331161974000807d05ce010c023827b08e265c42ee807f068e5d0c4bc45dd8086011c7df8e6d04a240a2238c0810106197400089ad1406271c4cc8a0b140e18cc23844e989d21d9c3bc828b0bba0e3cbf0800100fa010c02380810d0e1a82274c4e9107524a63b486b3071d1de6274897e8bbb13a44bf808100fe13a41a3828b0002007c9d282f307561b2ca5d44e989d20a2c3c8988b0102020c1d888cd0f12195c33b86810e761da42dec51d228113a61458791000201f4021804701020edc3c482e70cee1a1c97a41c5838a418c1828f3288e3000403e80470102090c16181c105c63efa145c28b131d05260a48ef71df212cc77a428b851624fa237c4f71f750a2e4c3988b12ce24a4274822907421b1c000807d0102)))) (q (q (ReplayFast.packedGroup 6 0xddc1a94c93857e200a647c70b0a620f9400943a585da0e92646c6252735322e17d817f06d9322679e83031fa5321e34d84f70dc931b635d822305960e7c1bc95f51462504446a975098d30e1c111940a98bb2334cc3873c98b302349b34c4f8d524732615c6a5296a4bba611c42f07d50f1e1e383b30d22306651581e72dc5303e3cc873a981b0bb41eb4baf83da2eba602c39f239e44e49de4c0181e60d325f8c215042209ea5c3c111170d2fbe07b964097d31c642d8877691db16dc47646758bc2101433a49bb86fe26ea5eec5b132112ef63c891f685331af427a8298975719ac333981897332eac16582c317312eae60282c117552ede3bf85b126752ec63908b228cb316c43bf877b0efa22949d5400f83ea516c3e780cf001a003c32c4baf8d9a188420980e507660af411e8239149a00dc0a3977a8ba71dfc4489257080a174a3bfc5b112321dec2d889190efa1c842d8891931fa1dfc5a186c5175e2c5c9098b24975f16c448c877f31fa2d0c36286c70e422ec25d1c55b0b912e5e5d183750b622464c7e877f10962d0c8f5877b0efa4fe439086c7172e2c5c4738aa2974716742d8891931fa1dfc5a191eb0ef61df439086c7174616c43bf98fd168647ac3bd877d0de61c8433586c70b2617a45d78b97172653c45db4baf8b6264c41bb8bae9747303c60c921317452ebe5d78bb197622edc2e1993e975f2f7c9098bd8972f2e5c5fd921317fd1dfe360877e9463088c35d82cb300a5c6a3d3c39d0f4d25b637699328f4f0decbd146618b561984a5c85ab0cc216bc2d696e512da5d546278baf146230341db94cf2f421a0456f8c5b173e1e9c62e4b9f873a16841bd80f08cc319842d88b4893db081cbc446618cc216c42d78b1c8f4f1d340a697a1324a52bc0ce46618b5616c4c9f85ad165512c68a1963886af01443d389ec8533176cbdf86da83b327ac3e981d881e3198411487450d321afc162875d1212240448688231192233c8a787af2d1e0a64bdb913106ae0f3c07884b103f25dfa540c10913aa0fdc2834a7f826e00c40e64a7985ca0f8a53bc69927a66362539c6630b2529c636092b694db1ab489e81c9135e14c2535ce511d32151c746448180760104228869b09e21202534cbc323ce460a532c00d000603c49bc80d094c703e41e2834c94c303d40fa928b27e9297e39184050d8616e422b850d23ca12f2000c001266129760008d7a94b700049324a598002499a52bc00133292956000965c94a70004cb643f180020fc2528c00130752936000941894970004bd34a4780025cd2521c001245129060009262947f0004b4140af800202ba51ec0012a7128ee0009354947300049a9451b8002146a51bc001226528d600092dc9467000496c43e180020f82517c001257928b6000925a94570004902446180021182172c00105c928a600091e2944f00048bb4a258002455a01bc001006d0246000809091b71b1c46d49c5944a271482384752075271623d89c4944b39ac73484731ccd288e740824d1fad28861af8392943f0aecaff4a1d8da61b2c0f74a1b8002111c9294a1988d6655250bc5ad2935279e35f89e68613057c1844a1581e629aa1a6c1130699284e029919e941b16e4ca24a0b8e8a47d2503c5c33221236e39088da94071d24c8149df8d2e277a2eec4f10bb915262cf854894031d449af49fd889253d2419c37d106527de3538df093eb1a14c9749f38bda656a1adc6c706b5135e36a84d693331b4c4cc49f1822256b2407c425101d020e233808293df0e1c5cf48e7874e239a004c251001127b60f9966093d703b473e45198a3260ca4f4c0eb3171279e34e94e093cb1a14c1b49e18e924e1a4efc6b924752776176986e93b71d1cc2f49d78e925e4a37ac7110de9274e34e94e693a31c64b7f49cf889245ba4e4c0412c29271e02c95d2803f1a6cbbe400588ea5ac43e180b7000a004400f49c38c2e4b7a4dfc3c320c926ee3d5913705da527c332835293730ed4369939093631abc1fc913d037a072418898a5135f00041fc851705ca118405f84aa935b05342c085c52435266617a83b70472079c4cc82bc85af464416b49a9b04e4904a5449a78a26160429949a58cee19f427249a3a63a1ccc98744dfa5de4b4447f427584c209d426cc4df09b21a4a4cec09901da1f5c93e87ef27e616bc0bc4999aeaa064c1984997a4ae237a4cac001233648824c7c4ab0952261e22081030a0d174e36285b70a1a115cbf5854f0ba612f24bfc0012c7925e601d952c92ef2d4458485a31665259e9ee93df150d257e1e9842507d5255e216804101f6057c3d9494f807603ac3d44939ab6650cc29c434386860ca2498c5132535248e0a6856a921f0224043865a91831c7435e84050c5622ee30688c1097921ce1979395065520b60008655015d207607286d5075a4c423d8c44728c51d7e07996408eaf10b421a90d28d471a5c38e85753105180e38e8575299117e635e88c9110a13c499f45dd88a21af425e45038a06110429c456d8b4a2d522a4c4f725de16b490a88ab30a10f0634e821f0586094a12bc37d04460bb40e087170d46242448389012532206c418914f225e094c12b8a1306220d64218820102b649d21d2c71706fa088c1d288bb0782605225fc1ed2dc639d2019c02f0066060a237c3cd20dd0c261e6919285c7) (q (ReplayFast.packedGroup 6 0x171cac94f439e86569c7c150719c0a172c704506f81323b8a514c1291451418e1db81a0985f18cc617505b81fe027c77b504fa12a54a48cb4133a86204ca759c04f1d653cc6798905f0796404a81dc65b0ca6084cbde4eb5809e3ad276ec0f91db940e603c8a4ca0530f341e28f2ca0433c8c1e48f20826713c40994fc9ac7e20ac7e44f1182b23c42803c15324f606a27e4d1990add3c9679283c31e413f161f2801304e609e413286012c361a4a7a5c35d0e1532ee21885f119763d2a7dfc20303f608047b28fca9ef702548c980cf0ff20b0caab401180821edc3e1847b2c3e00449904f75812a00ec3db80d30f860b0c05a4f6d9eca3d8a7b4ccbf03a63d9e2f6870a9ecb07c4a958df09ec707f41028fbe9e77092c54a4f339e421b647994f3187920f348104f1d87ba10624a7c3b5065d034e4a7927d01a53ade83981ff1f893ad602980511ed93ace028804d1d6939de7e481ff2109393eade820f30125922726c05904120242278cf651ec60c147ba447788ee13c42eb8f1c89e30bfc2eb8f3a88ef175c798406389f211dc0318e4d09e23dec0ff8f6289e350c43ee84f11dd2052476344f189e2175c73b4e4d83fa0814ad38f6888ef00f44ec847706063de475b8e4f31360134945447793b200f47268eb31ece11dc026954e9ecb0c041818f64a00708ec1d782bc9977400c3e14c5398a632ea19dc33b0ad5400e43183ec9ff700f4ad04ff9883e0f8a757cd911b1e1c2a317c63f0c6e18bc63c4cdd80aa33724abc20512ad00167fa8ea51d5200147574ff589ea13dca0f4ff38e661e72002c205086200127f8c8410f313fa67f491030856439a7f4c435084e43c27f0cee1283e39ba278c7d70fba49f43e2963909e25992734c0f301f639a271dc0f301f603b471d4fdfa0260f0c8164fdda0360f0c81a4f039e02172c7814f1182be054c7884fdb9fb2414c2e890469fb3175c2e590489fa7015407f80909dbb03b407d8edc9f9b3f34be9904e9f9b17642ea90469d9b11047664e3781e603b471b4fc39e523dcc7378ddb012a3b82372c71331391b8e372865f0dc53ef682a8b718bae41325adcb7105960b145ad4ecd820e3b32222c44507b20174323841a9733025c9e045f38be614225b6d2b90e264fea5acc2cb058a2d625abcb9916ae0b145b64ef39e6a3df473d8ef31dd53ee615f8fb8868308041a04fb987964b5a7d9c6cf2f1d3dde1e690808683056ca4083409ea30f347bb443980b610e40484f4fa1f6172c87f4f4b849a02ea75dc04d1d7532d61268cb491332264b1c4f478e6e1e7279fc1bb05c93cde99784191df30f7c29b4ef7aeaa039a77ac05501ce5e1c1724ba1952a0b2c1618ba09de702546ed4ee381a249f4cd54ed59ebe39ac7ca4ecdac42454a41ec041068220e441e88612d5e1ee2755cf4f0b963d42745c1070a113a1e3ec89569cf3056ca4181329cdb168459b48658b6a16b459b400b82b2583c93a87dd001621941f34e6b8b1614ec733c8e9279a50c2730c43d0abe39760b4858a9cb701049904e578e060caa724c7e32b55391e3c287969bf719e434484a69bef1f5440740b781ee1ea43db927d0f8658e427780b69be337c46fb820303ea3fea6fbcdf11fe607e480d4df183ee08141008ff49bdf0c041828fc2819f06a493f80ce9bdb5ce48ae86ad2c15379e24b8c58867706242b3415182a256acaef833a9bcb4e0c01b4ddfa03241f436c9088987b2d2c27b84f5187911fe059847e9bbb2d8455d8a8706f22af2007c291001d376ec7380b49b7f36fc6ed8e9d08e63a226edc47508ee43726dfd0db1d2611ec87e4da387c629326d0c0b11499367e77084b5208512decb284b709663bf25c8c08710e5288e21680048d431a845c88a22975b31441628bac88231b442e08410913b16bc2ba889d314d366e57692ef15dd360e2d88b1e9b031d2c11486bf2e1a5eda6bfcae90b3e2bba6bec3ef006d35ee353821f0e8a115c3648d7b119e228c48492470dd64bca6bdc6f70dd246921dec4f50d7a1a642d094bf248e0ef49034d6fa3824bca6b6c74b15d62bd45768aef0d7a1a6428684570b42285ca5f98a70dd25ee26b4c4f50d7a115c2d084bd247e60e26b3c8d930fd3596329843f23325c826b1caf51abf2bdc5768aef0a922ba26a4caad154e2aa455584df1561278628689e09a8f143498098a694b318aca834a0194b228026a2c69b119221ec23e98790db5350e23091d49a7f08c469ac5e70d5e1a4a697c5e700262bc41f293570b3a128a695c4570d7a282a692c6cf271d348e3a484f708a61b8446b91ed30ce449a52dc05514b5346ebaa879a9a33083c13382e8836306c40e64d118e1214c2685c6890d021392683c15b0606658a67ec03d2b4533ee08384412c8533d6224850699e70fec2358d0c99e31d149be4cef8daa62ea676c6790ed1337e0cc819d01ca172266ec1010121336ec92818299b3392473c83031cb9335602b8059065d334602c820d0121333629594d89993245cc7e4cc3a29a63f265fc1b303a532f6af0805d126132ee8849100997313dc2778b16996f094465ac5f1152932ce27a8ac0994f4ea45fac4f709ea2fd2651cf9d1f4e1b647d84c538ba2173c87b4c4d98a6313262bd6212c46060a626cc4d18ad19162f884310c891d5633186eb0eaa164a64fcfcd20b60c0c79b4c9785da) (ReplayFast.packedGroup 6 0x83c7b3446982be4672153c0ab054e1e143c0826b0b12161c234810504be271c04882db1e063b448a9446981561e44153878504d611a482580ab04d630d62c48f0288d316243a7838ba5ee1c1c138d15f1d6d09ae15387810f0a02ac2c389c10f22162439b87330e9e15c404e907104e2083c13596cf071650bca1a438b8a6e129428a8469005a0742138cf372f861e043c289c10e9e30d404e810504be09c4b058e4d138e1a4c1c5848d100a3cfc29b5071813a161c4e0826f04ba09b434989c720e250d4b0d916b945a0e4a838c8050a6e129428a96991d6f470c1c942a7815616242c382a71d6e14b48b5852d13821d3c8a196cf094a456c838516b938245ac0828f030d1255cc809516b9e06412e33c868b05053c0e3a792f69d6f0edc75b4c35aeb22f248ad8f1b17b62afc5638ac5158230d45614eb781561e3c39985871e6e5f0c15385890e6e3adc78181051c9a0cba781c6d320953ade3c786870e6e3adc00d905b033e028477a4eb7841e50bc8cb8328854f02ac2c487370e9e0a9ca938bd525ed0a9e15380ab0f061e44755d20b072539de093835f30410a9e055873304de0974153826d04ce090c73b4e8fa11e0e4a73bc78f0da6510ca2a809d229e1e4439b873331260e4c8a091e10a3e061469b8e3b1c82456c7d28f031d1e3aac026809502b202d43e187db0f6e04b41028e770f923ada055c0ab28761e728a9c1372a4e00ac8a8c0e72fa142f633c868b050141b6454879ca02759d40624f338f06067a77ac11f2dba060a63cc67d26e93106b11920b03052e1e33b980e91cb1c44472942a8e630ec40d0462f8c6618ac62040ab8e9e02ac0b68137023a098600b879c81571cc415d87810f0a1d3c04e80ab04da09e413282732c161a4c062846b227a5cfc61782a704c214dc28b983108c218bcbe889991f0518be8a782bb32fe31e478c8fe3032618bc76e89f92026419c8368b8684c302ac13c8731013a1e04130879c854f4cac78e4261b16241fa055c09d0e620aeccbf87810e9e1e74c5886b31e6641fc055932b1d063cdcbe19329054e42f4a16915281571cc43c0809d0f3a62c4359907f1e661d3ca338ef5261e472497382610d2602acbe84ef58e621e0404e879d31621acc83f8f33057665fc3a782a7217a110ca1a858b011650bc77a97d0a17b1acc04e87810e9e129429b85152fa2454477ac6b3185209fc9c7823701cd0a9e398879d31621acc799826722661e0404e907f05761e14be882a701be3bd4c59832e9deb201477a8536a0ff1d3cbe54f33857665fc3c281691cc23ccc2c58fe32f86110c25290d91ac6455c8ad90bd078641fa8adccb909ea2bf28abd45f2a89454e357860704fe50d41f9823714994546130976d0d25453e21e841ea27750d425247318e621e74c5883b7057644ec89f514382da4bda899d3b72d86162a398c3b70e620aec899473182d2162c7f19755205a5b0c398513fa0b6067a89dc0a10306047c899d7552fd13f768368fdca25f0284b064fc584ca5cfc7e24f1d8e9e5d6cbe18f1d2319419e61386d917a30f341e2906697931ad42544731a99e4924952472f8e5e1b9c39846e597a21b945e4512985ea26525cdc3cd078640ca1edd69907b62e6a867c2b3057201643488239047a29e27dbca2b09c907160e28f239f6e403c1818f22a11f0eac9e5508da03e42345d0505f84ee598a825c873065e0824103827a985319f4bc64c2588d22e6e28a85368dcb2f4c5e58bcd0dca2f3a5b7c6990d2e30a25accb5917360b0c5b745f58e2e17d4c1e88b4838b1b640e24c1f984a305c6058a5f183d3f8e0b49585029a162a53cca79006d3e96218842b219d3d4e944923102b23cba5c3cfe31ea641fc8258b871f49405e02b8147064a28cc3854f338e66592a754d08f20ce0efc82f49f993f23c94754815f1e6527e60ac84f50bae405c4fc9230a02f405c36c906ca05b05a4b25858b011e110c8279649076e40a60d98328a027412c81690131ff30f0c6134fd58e66436a7e3c82b00ae1e3cb728329149a1a1438491df1ff10a36122828d03453eeecba8f39a32a583a78dcf1b1f8e3ce41818fce9e4f41fc7f183031ea5056e0ad94709e4b40a47924f1b9f8e0c0417f8f1a838b07147ea4bed9e4e404c1818fba97cb1a64a80911897c33f648234bdb97b62fb45f28a5f17c1447e0ac9274a2331c54c99510b82be48ba7e3cfc71e5e0c1482f4ed380a601440268ed2a21356f410790ff84ce43ee999870a9d23054c4e44e8f9d1e172c74850e584ce0b8286dc44b24594366987844b2075391601e8041007639127b3d649285e3d9a86bc3e500261d3c133820f266650d25dfc3170e161a2c5df4c7998f21d5c872842521b1423e1e183c9211d3aee0298eba970f08045c34bd789ea2f5a836c3c5079a41b2617c44b0cba5a7c0458fea984f30bca9f8c26a1a7513cb914f4f8caa3d3a5c5c633171518be329862ea1a31074c78462f9f7e18bc80d8f6d9f7e3db2734c0f91cd1390601e803f007639027a7c2bb2486162a69bcd371e9d42261e6907ca10b28543fc4d378ba2175c88545f3888e17ca64ac01304f632546bb8d8b196e34da839c6070cee1e3a601c4f509ee300a7f5c43d25512efe15c8bbe8eaf109c3ab4c798c6a18f43168c789cef39dc0fe82051fd53aa60d487fb24625ac40268ea89f07))) (q (q (ReplayFast.packedGroup 6 0x567c29487330b0e1cdc2c4807f04361b940508f3f08d61ad424780c106ce17ac2f4868100265674ae68c351a8210646208f112a6e00640f887b3264227243ec801519d63674ad68dba86cf1d3c1b386870da61e0c3688ef52fd11de6a0a8cd28dcb086c3728783299d1b9600d821b2a0644fa10dc07f0f22162439b85870e66006c03e85290a561d3c3c28781043606240508f110b5211ac35a848f01820d9c38380132ab65674ae6953700324d6c0c1962303e227243dc8ceb18fa34221b3d17b2f95086e3c285ab00fe1e4439b807d0a56147400d959f0b3a4f5479f86b5091e086c2f48d95157a2be45698aed15de2bcc697871505da1c8c4f0421b80fa006c79f80c1091e1e143c0851d0e9e5224385945304c6097c7c185890e6e161c39997d130620244192821a80ff1e443bc807d0036147439b879100fe1e3c3408d4880ff09943a787850f0201fc38386e484f70e4c0dbc189211d01fea448ce6803701f428e874f003617a4365916700fe09ec41581b706ce1e743b097ca836f01f403f82b5036e01f400d932b00fe09ec2c5816902de287c3ce87611ac628dc8a293b6946f1b2c2f48c791e624e3c8bd84f7157e2c2456a97bb154d0ad62d3879c84f71e140db807d00364cac03f858b02de1e742d38a1f1ac63aa42e3915a836f01f4ab8807f80fa147400d932b0a521d3c39985892eb601fc0db8e4d1c9e5d6479586b52a1d06de03f807d0a3a006c8b387332eb606dc29495290d96546c13d407f80fa006c2f4851d1a91006e00d807d0f3a0ad46d18a370a523ccca94807f2eaa44ca00dcf47146e01f42948f33056a14743a78e4f0036533a7a9c38515c93d1e03e85291e6654a415a851d18f209ec79f86b5094e1d3c7b396e5289d3cfe795807c946f28dc799c73328cd28de51b8781056a01f4294851d1e661ad43a788511c9e1c2cbac9513094e514ca8782372d8a0b9c1f190389e6728dc15a807d0f0214a428e874f1c9e5d64795879d271e44ca795c7910b5128de15a807d0a5214743a7827b1faa54a451b8f671b47023ca324a378f221d3c03e851d056a42f4385827b0a523f54a9481b318f2009c51b86b5094e5024b6282371b4528de2d4807c856b01f42948765056a28dc3ce858719ce1de43c79503138212b2738c01319d63384623c15f139128de623807d0d6a1d942948ff31e8e0e4c11a827f209e13a24e3c78f2a06513c25642b580fa1d9415a85870f390ad63c0878500fa1d94294874f056a16a422f86b5094e13f451b825d138e29043ce86930b121c1c7268328946f0ad403e87650b5214a43c287810d6a3fcc7a38393046a47fc13f8707209e0ca215ac78100fa1d9415a944f09fe27042448393146e475215ac7810f0a01f43b285290a3a1d3c62386b5094e1a44344870b056a271c8b542b58a3a1a2438584630d221ad4294827f1faa413c0d99529056a5924013808708c2039c09081270331311e673807c986b17ac34490d0984b1abcb904c1f8e9e17a48a14be1a0420f341e58f2a97b7085c66e438b834a272203ec38b00fa1b44a674941879a39c231ac6350c5a2ce226fc16f2b0a162a1c5c5c700f90a9eaad8d0a84ef0dcc1c941e188be5c0a055caef15f26204574407d83c202ac399807d2a52147c39992e709fe1e4439b857104ee456c798826a84ef179c6a441e1876e0782135caed15d62be455e8ae90b4a16cc38a98d083c302ac399807d25ce54a4a3d90d722b64cbcbe184ff0e6e3aa45798aed15d62bbc26f8ae880fb07843c0878504d602ac3c885890e6e161c3a7827700fa14b45f0407d89fe161c04e807d054e121c8ea8392854f13fc35a850700ea517440285370956145c6148461035e0ca213bc26b01561d3c1c582770a5a250461a86790d12128cac796311da2549cbe84277871607843c285ab04d602ac3c887370b0e15c46128f3304ee02743c0874f054e1e043a7943d17b602fc35a80c123aa514c83f915097b758c41fd97d12f0200ca153c2632e7e0a9a13bc0ab013a1d3c79994350ae21cdc3c8826b03c216ac3c2838b184a1ccc2c38f372f861e042c4805705ea0c9413b821b01220304623915b179b3aa478d8995979a307a13bc09d04ee098c4ca82a6979b2f6c5e58bcd179e1c4c50b4f338ae202ac39b879104d607842d58785071630944028329232e50f4747915b1e0702fc06096749d1f3aa478d8abc984b31e45e4915b1d522ba45758af915e2169438998d0871707843c280ab0f2216243a7838b01560274612851f1a931e448a08392984b02ac0f087850f221cdc40286e59d1e062475b41e1815616242c3874f03c214b43728be189fe517435a84ab0d124bda4a0d0bd22851b96055858903c2549c296826b0e6e1d3c97b86790d12128c372905b2b1e3b44be846e58d1619e4abe827e80fb513c27f945d0d6a01f20f0c3b703c10a9e04e827704c61a4cb05961b18490786055878f04d607845c3905b2d3a027439b981f0d0e1d3c0908f332dba5daa0f0c1e101561e4439b8393232e13a20f0c0ab06ea02743c88393228202ac3c786770d0e09ac13f905b0da61ccc2c38f372f861e442c487370e4a15c438485150a2e147c1b98f1901425c940d080371f8e078404880e9020e03048ad8d4917c23efc16286e51282307c79386351ea509ae05587330e9e09ac290852d054e) (ReplayFast.packedGroup 6 0x1ac4254400f82aa003a15cd41f1dbd09ee33f88f484833bdc0cd40d997a23f7a03fd13d01b2487200acfd52ccd0016120807f000a005415d967f04f50906002807f002a0aec065858f0f0a41b415d915d0196118cb3f9601033205a42c584432ae2128c358879c839f054c008407f800a137c03f9527000a368c3a791431c2a504a06cd09513e902aea1f915680ff001405580150e9e03642d388a90d620aec1c7807f32fe110c254858b00ee28b405140d9800a1e72055c00509be02ac0028a1f002a3d3c06c40ab99ce001415d8a1f002a3d3c3ce8763071e137c04e80ab0e9e0ec44158f332e820d8c0c083db24465fa4816943520e634dc8338fda8157001450f80150f3a3d3c26f80ab0eca03668ad8f311ac502ae00284df0f3a1e146d18a1f002a02acb43915b03aa3a3a055c015071e00143ce809d0e9e1e143c087630156147c8a040ab813a201429b8515015664ac1b9983104820b92055c3652d321a4a002c74f0b0e162405580050a5a14ac06c945d25ee071633c868909450366002852b0a5a02ac2c4874f00c74bdc018c6790d1212aa002c01501b20714b3f80e900ea021cb5680a10b0e517439b8791015600141cc873325ce11ac392874f03aa5d54b8f81830062047c09380631e22004c29495cd2b6e5accac6883d2ba1071600a87330e6e16243c880ab08d64b9c00280d907320ae41a184ed289e296ccbf80e9039e14a4722975505c200ccb1997c30e9e15c40e2801b20c6047c0c38183005a07bc76983690039073ebaa82e1006658ccbe1874f0ae20274093801d030600b40e781ef1c8237c47699063030e0da67398fdd1e4a285431a81590f650d0e00280ab068614a425694ce86875154a6742b9800a00543c883992e3d0a2e4b38a9d07062b3a06cc005002a036413dd601076e067a06cc0ab000a0edc06c41239e62007206cc78f1056453c34086850d0e16243a780d90a3a14a438589c707c612b4cbf8a5b00ea368206cc6810d0a1a1c33b89e50956263c03a83ef1b4250d200ecaf315de2bac52f8aec800b02ac3c887370b0e00543a787850f0200740c4827b000a59fc043807501b2048c25093bb20fd048e897809d0a6e127c83f40d981425464172806314ae52241b4870a80c7027479b8127036d0016399801501561cdc3c887850f02007413d92e7000a03642c3827b000a0624973874f0ae2018c0e28123006658ccbe18e8f092e41fcac695b716de2652091c74f25ce071404e8f37024e41fcbe1828b02463a3ca278872838b074c7b4802d2c19018ea8c81d300c6027479b81271d1e65fc03a8181036f11846be8a7880c716ac28e818d00c64f5c1b540638b3a1c1c1b482b900c6125cbed40639d523c6c5b18bcb17a62f3c6bd8b94800b062478892e709da06dc0c6925d1c76423c6598ddd037239cc0318ff5000a569c75c406389da38ec788852900c611da0dcc4f515d506de27692e70e9e06dc0dc84a50a3a07120dcc51f0389028e04e913a803b1e1405587910e6e1ccc00a8399014600742c3945d25ce1d3c2b881b90a3a3da474741b99e6e5f0c1b79175197e0d0c0ea401d8146005439987370f221e141cc80ab25ce007406cd0d324ba3a3a00ec01d0a5214743a780150e661cdc3c887850732028c055878125ce11ac7b4801b1d1e65fc24b848901d2040cbe893c31bba036438580131ba2339468f8431001503666ee8f690e0e1a4c10e90170566423406c894e803b005439987370f221e141cc80ab0f0216ac97385871e6e00744028537094a470c285851732fe513c0ea8ddd0206433c84680d9159e2b1456083bd157903667918b5d078a35b4569401d8e66161c79b97c3013a1d3c00a87370f220e6405180ab25ce147ca1a83ef0f0a60c41b683e50f0200543a785711ed237741b7997f090e124c08186932fa208740dc8121006e405c06c801d129f2b3c5628ac11a562b1a00ecf2317422d6c5ae869716da16846958ffd003a2de21b7cea916de2f321b6d51919163792051c0ab0f021e143c885890e6e161c399801530620db4b0097d106de547cc8b82e1014662b21b7d6010e9e0e64973846b0b0e253c28e852906de1c1c8e181c486df1284247874f29120484385960b03720c941b78a78929f03ec2c3874f1e6e4f0c0e287090a3e0ca43ab90951e32006c4fc436d8f0a02acc1884ed002a1ccc39b8791073228dc28e852906da2784170878509da60c43c0874f1c9e32ccadb870b129e04840c983252e0a0af4230899e86df5d6c20f436d86de0db251bc74f002a1cdc3c88785073213b40558781013a1294a37851f286a5e2c4f082e1129e064c514c3250579253e17097d12fce253a4f0c73301564b9c39b80150e9e07167b48ddd038a32ca1b7ca2d133e0dba135ccc52ab102ae13589e109fe1e4439b80150ae2456c0558f3107720b82055c0ab15da16b45774a1d858a0b0c545426b93c213fc3c887370ae209aa4f0c791002a0e62135d15b1d5209aa372c7070e0a28a22f9cf23060a0c047da43679cca0f2473142b5809e3aea10dcdf11d6a1eda052c1af143901fe2f984a480fb09bc8d1401b9eda3efc7da81ff2035005603e8015056a0054130801b00fa005415d80c5014a08dc03f8da30a5214743a785a90ec21a4c36986cb22663ccc86c8f6704f901fe03e9571002b01f4295851d0036)) (q (ReplayFast.packedGroup 6 0x582a6b6d4cd154d352657d8ae9188a2bbc2cf8cc28397072ca3d4d41a93a1b82625c6970d3a2a52622c4f715d10d961b28a94803b312c6224005800a0074a264d3788965c843294d2f889647e225bc4b732ce6592695c1c90c0d33ce07c8fba99d727640ad8f7c97af0c0c5eb492992520e4a673c6990d362c2a672c6992d2664ca662c0f91c6d28f651e8f90994710c421590d498bb05640af8f3497a74abc9f34b8daace02425b6c4ff16d92e1e22384a4877b2a543128b8c81630ef43b4401d803a544405845f38be63c8a5bcc1b10d250aee47781ee803b007426f80050162063c4668189003a368c15d4493ab6e2af200ec01d000a124c22394d328b9007600e873916f2124c22380b1000a1d3c2e3818f09fe141ca27878918ba4a141fc913d05c6147487d4a859ee60e46ad38f28803b124c002873d16f2666c058818d088e06243a785710b8e063c47784ff0a0e23343c492c525ce01d4b628681056a049c5c382f5072254c40db8e41030200743508a9515122a74c7d8a8487230d8c1c84b878d0250d4385851d05c52de600280b10926111c5bc87390e9e171c0c784ff0a0e2754a2788cd0f1231749628075250a2e1cb62913d0392049c0db818107252de60028493088e02c40c4873d0b8e063c27f89c1289e1e2497386b50d0e09fc05295310661124e00280b1031e124c39c8189119a610415d4a1f802e049a41ec6990b7b1c5450b4493892602c40c7883d000a02843c486810e9e287c0938bd30b7a060a50fc0a10f121a043a79435024e0494b7b8182907b124c0588005031e2de2249c0b109260284002818f0f121a043a7883d024e5c442d493af030520f60c787890cee1da447792bb0b12287c41e449381620634002818f0f121a0433b85c703121d3c651851d0e1616a43b58363071e090c71d915b1e0a3a4c04a849299470014058818f0f1219dc3b485c716d931f6ba78a89070e2b9263ccea11ebe33cc7d84c418d6a099434948f591ea416261ac3c3203917ce2f98f2105fe3c52617c52d094928d63838705146930ae1818e5297eb1454b344bc98d6a2f2429484a697a75cdc3c44bd1919a0aea5e7c6b5050106e67508f5f1a1a3ec2058c3b7016206e400288cd28ce4b9c2e388ef2266519c6d185712352455c7ee801c979b3e547b986d91f1923d67fb860b20850b8e33b985a83730b8c0dc85890b0e171c1db80050ae22334c188789278a011c04888f50e72084cb4e8bcf003923d6517873c85c7171c0dc800501620edc171447780f206da171c8ef0b12161c962874f119a60c43c4914f008e0244343868108ee084c75b80d705c6039c0cc812105ea06da23bc7890d0e16242c398310122011c47792c50e7a084423b80d705c6039a0dcc5c7016200143a7808700ea2f340dc8739250a23d40ca8121119a1e2462e914f227a029481481cd2cf206da5e7cddd25ad06e605880050e9e1cf447a81950f1219dc3428681284e147428f84a3020e12aa00ec1b9003923d600280b111ea2f36043858914b6065c07f8b79b1861e221abc1ad06ad2dbe826900921023e34782800f81de003a50fc105236601e402341239f724b5c1e4901c8163048c2e38a1f016200145b78b78824702c400294d309fe048c5e68b798eda2db247ac3b70331048e00294d311ea1ce4c7c84ff016215c48ad812291eb001405888f516f22f3647785a927420b825bcc0b1000a1db42c388f528c6534c5b648f5800a02c447a8b6f8b522dbc3b548f5800a02c43b6883da9a613fc5ab42bb91de21ca058c0b111ea368c15d883c932b01ec03b858a91eb26545bc80b1000a287c29485c7179e4c3c47a8197119a2f325e7d8f928cd23d62e389950162287c28e80051b4623d43a7915b1ac60edc0cc942701b12f368ad8ba1a2ae440a5cacca31f762d765ae8f2896f316a44cac0b11b460aec41e899496df19dcbf04b6d84d619324cac005132a02c450f87690d664c746178a2d11de17d47de4b5d9ebe1b647aa4995800a26525abc26b145928f60a98e9d1ef63c2a51bc201246128b687e90550db2443a50ac67913f31da44f0c26b1c45271e1369738933f645482c4995a7460e4a4c7c6d3271d253e162968e91eb17a42f39985186d20f600294688c9b456c87e463584264cca2facb5b0b3e2d5a2c7c101008d127e1ae838e892f47ec1ca44939f1a3d546ed8e92890f0f3479a446d9f860f3477943d597522fd411483d487e7447c79443e38c9a0242058c0b1000a4e8c1c740d7af160e52058c00511de534c2c4858701620154ac9819703261e2433b868701ae02440238a3d04fe084c39e40d7800a534c466914f0f121a14343867711de564c02a80870202035c13f80a507c61ce443943e38e7a0cc417b953105ea29341f98a78816302c424383b707c50f565d48bf517ae30ecc39874b0d2e21242fa980b085a11b41ea932087c716242c38739000a534c27f8571119a60c4023915b01b20072058c487250a1ce40028075010e0edca69874f0f12233462e86870d0a453c9d18393263a1474294870b07c64d8c52682730161121e00283b708ef1cf43a78789033219dc34093a3284e0e4c28e87688147028c28e85291bf61c2a1edc13725ee00ac8ae803080c714b40b68062877b19e48a1436f8b4230aa1b4c45f24390016b72800486cb189454b434388be) (ReplayFast.packedGroup 6 0x16043ce867d8e9a1604296857f228617a481d95832a9249a2191c063185e05f2031c17d047e018caff84ff00ea040c2e1819b022e157c519914306131a0c34684ea85c70384529406382fa14b417180630b021e74516846b02da14ec1848ef7099a296c25785c301ca07840f88c471d7640f4afe9042861316040be80630a5a1e7401895272286331468b8dad1b2205541e68f2a80c71d34031417d82fa39a411f867d0b0215fc289830910de1da433b8a2d0646170c2704a2d8b8a1e1a437c26b0db3421c82a83cd1c81138698e87690a6e586c33b805d09c10c8e11f857f0b0219f40be83090a2615c45b68eb922b64c743b4853707f619fc01783230db203646c48aef15ee2bec4378af08db30e6c0cb8d49259a4122191c23f0afe160433e817d06122db43b486b305a624a41d68ba88613144c23584a5258a525c1f78a2d19e61b6463c8da1073105f633e817d2fca0ec4494417d847e19f42bf851302fa13fc28484af0b8603a4081832304d60c22191c09d0e9a0c8c385417d8b02144c2b8846b258a525c5168a3d095e05f40728b5715de2bdc57d8bdd15e12d5e23782c50736368c557417d82fa394c71d4a3d945a3bdc75c817d1c7611b42ae92cc945b39bc7948d0d1f3919f62c098d50cf9281e2e184e30abe066a33eca070b0208fc8ad867d0ae21e6c2e28a2d01b220ac5778aeb15d22bdc57985af0d36167c3158298945b16041db879a940f08fc33e8513292e160404e8ef528aa1e6c3ce85c52eaa1e3c1d891650ec612a423180e7010e0e3ca178c288cfb15fc33e85c31082142408197729083160450384cd0f36170c42081911111281e2e1819b0abe64343cd467d8b023bdc7794477a4e21d7a184cfad1e16415462e8e5482fb33147d6908720aa3a74b20817d06110b4e0cc855d033d08fe5c8823f031a062c0c297e505a65444b18960104ca09e4139830b0b0615fc2c0913d08ee45e432985f5a2ae3b5223bcef714790b4e11f80a700aa0b4c08c81830a26295a169c23f030a3c445c8818b2fca0634542846f01f206a43fc87d91d1e0b4c75d80e51d6d0b4e54280f903521fe43ec8e8f24f216042bf85830a26090c16980dd308e17d4aff85d108ed17d623594970176194c6138ea085a72a1477b847718061b646d08ed4847f2e442fa823f258a1da413c9710847f160c8af823f0b8617d42c0857f17220b4ca108e8b16ae138c20b890e85a7170c5c885810afe160c289949708be281c32982d309c628b42af8e3685a7144ca4b845f140e194c2e184af020e5cc46be8243099665744448091030e07c48ab90591e1e43347ee82d2847f160c8af857f0bea51745c8823f0cf90b4e14982d2947b3ae423b8cb3139b3d744e6908a8cfb5c4413582731eb6421c7f68bd721f908fe2bf85f528ba19f405081250b02160c5c88a3d00ae061c08f855f036e1e2c0c1823f073209cc06081bb1d72385251eca21034119f62fa80a1024a16042bf8583172206242ad8399072609cc13280c102fe06ec71b8a2c8beb2e4451e874d258a4c743b486770cf219f479185f50b8613aa791c51300ba450c29b45f5972228f43b486790e9a450c2bf8b91147a4c7496285130a6e0fec27f87690d6619dc79180330c9a0d7c8e285f4947b3ccc51e4f3584d638947119142947b2e4451e814d198a170c257853b1e2212c4739846d03521fe43ec85cb1d1d28f62bf8b91147a1714bf2934f06be061c4448033083528f651e8f338b06457a51eca3d17223ae48868f5d1d3e415c966826b32ee11ac8424f2b99623dec66b4a3d8b062e448af8cc503122a142368e3b14790b4e07780d5250e0b4a258ce9d1eb63c2c7c884b111d12ea679185f5175243f2791d15b20993c868268d9f1fc13c56a9283cd034639ea61ac46f186a40da5c8cef5031a062c0c280a717223c362c0879a9def040ccbf4b9190825d544158b9101cd287e3a6838d143d3bd62c08ef3af621e6a273c6890d02139a50fca1f0305006e7b2801a9cef16043cd879d0e9e1e0c3b18e769dbf1d449c44a578ea20d8c52b870a8007000c0a04ebb96be16c45ad4eb99d722c742d88b109d7316bc2db8b369d6f2bec2db8aea9753300c1628ba89d6b172c8804e6381f2398a747cf5d28623e4a739c5cb20ad3996a0f8f0e9cc70f34100910a9cab02649f98ee30f9a0b2c1e69279016a39ea729d525079a507c73d4cf39eaa3e9c7bb8cf2988f422c82b90df21de03e46234e4f9b1e36448a14e419eb63eec7d64e3b95de168457c446d998a0b2c2364e378bae11da5caca2d1dba2e547de85d71eed27361818fee81ef03dc4e64c419882457270ad10128a2415a6f2c7030e0e450a6bec09d2a8e35f429b87011881376e786941f1d3d11de7aa95a71f1906ee89e8cd1273a06ec23b48b3916617da6c4c65d0ca6021c106948b01cd288e0798a229a4b2b54bdd8abe8c5f17a481d862e97372e6c80c83c520d518be7048d890db2389a00ec62f003900563b1874d2c625804246801504ca34948bc95929b7729341944da3956a5bb455c4da18d6a1294a37942d04fd367685183c920f92e3657d8aef0b762bb2085c10b1719360e16e82db01210c8e0cf8323033530ae71f8c2b1ca921966c188651655360e4328d829b2b057c0a98f78894707148a1867b0d1a128a6bec09d093612548ae85370e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f461b84470a5654ec00982f91c5a32bc66584311a2a51cc67c42f9817604f461b8015088e004c02085290d021a2429d855d067a14aca49846b1b1e38b467c8dff01f2332c6518159185d05462f385e922ae607209ec015017614a433c85e90b0234da094c3031f810496800828f05263b5a085d01d1ee6054479440bb802a1604ab8801501761604094810b0a5204f4289844b2a7614ac29d8124827b5084b88808704f209cc303939c824b3b7c29480a108d604940c194af1d5e043408f8ce91a2e384c6f980f90282013c0a9842d0fca1fa443087b907da07c42f7939c8217005405d85810a52042c225813c8217005405d85830a2604a42258edf05f216a43a68767024e5f2c0c186870d9a008c05384ff02160e3a17cc0150b4e0e4a0ddc67b0d1a129a094cc5d025104f681d8653184a0e62094c0bb089600542c0852b0c460dd409e953b0a2614a40a681292c6216a40cc8edd140e01943a6876720760e6c38582eb08de0d743038f190cba021c0f8820d01965cf48b686b7062a2dbc78883d4825314a42c185130896169c250839904e6030489e8b8f0cba01e417c855b037604a417d839285f306740cd962d072506ee22585a7073209cc0608265017e06ec0db82f9072504f600a8583029a160405d96290a52160c225852b17ba307c29d84771cd204f423680f910de04f6788853b027a06a43ea87f70fc62d7423a8f871cd63d225f7c5c5269d11de7b98f9d1cde11dc7944bdd88d604f223bc47720992f3608195fe97230f4c212840a88df084c1399332827b3c4429d846f027a3dcc7378f9d01e62e4209ec0f9179a04f40d483cd1cf62e447cf4bcd81f23c4c7b08f7d1ca259041e68c4088df14ec5ee855b08dd04f63fb87e311d204f461381131c7d2d7672588e91ca111be78887d5179a11bc0cb8f2105960b1478a446f88de3c945ae8f7297bb3c443ea8bcd0ba2045a5e6ce690faa06a43fb87f90fc649e45e68f13184e392a5e6c8e91ec22fbc7284b5d9cde11dc7ce47d59cd23a4c7c6904d17ba3e9a0dcc86b081502ee00a858116ba317405d84ff095e57fc08180e90a52111c295953b0a7606e473087d4837300545ae8c5d017616a43b3874d09fe170c25795ff020603a429484470a5654ec29d8c1f03420d7c5e687d48177005429485830a2631742c08b5d088e14aca9d853b08d64b9c0dc8507289e03a40a680bb1ca23e547b98f871a2e32ec7b38f6a8177111ca9d80ba837311ac223953b273e031c23584470a5654ec0dc81850be902ee05d8c288373455c0dc4bcd89965f2a5aec14d002a14ac2c1857f0b0231745ae8e6b179931762c09571002930be02987b300e6218443a8c2e988f07fc1028df1232e3ed23eacc5d188e39bc821903d0faa3b8262ecea121e243843ea8f0e988f39146518203188e31740ac8e4b1e923ac43eac80f012a1f540684c5d80ca1edc8ac87a90f9e21ac068880f1df5311e0328f4d1d1a3bf40ac8f74988349e43fc9976985f0f4ca25840a9853054c0278f291cde416481e88e901e610c43f4814913b23f040fc91971fed02ee07c815308d654ec6148ea11ebe23a43f28c2724f202ea614c20301f2054c027953b08d612446148e4b1e92309c2189193059646aa614c20301f2054c47489d90fca1f8c21892790fee3a2405dc0bb0596464a613c7f70ff21f8c93c96170279307eaff84ff0206170c0cd4b9197ba044c0a087e524f21d7c23595ff09fe040c2578b9097bb054c08981410fca1f8c93c87f72b960b2c0d4447791d213dc23b4bd7822605025d4d28f09c52e5600983e528ba00c427f464d8c9a456c75a4b91a80a3b825c7cd3719a248025b6ca4d06552d5e10491e894871d24bd44a3f8d3631b251ec11b25f9210e34c987e89cf0e9c42142a7854e139a519c4351f4928b61008f6292f31ce4b27441188ca104245dc1f32d75194632881ca814b081c052451988ca1462420c69b171d1b6635f9380808b111c022467d8b8663d2317c70f30ed128e1d98a4286131b0c45d424181e625e2024c3cd00910576388815c847f1ae4cb4417d8ea228fa08bd2cd20ad00aeb058c40802b00540be811725fa00ac2c0952722c21e6cac485c52dca09020bec015022e02742c085130f3614dc2e29165062a3f8c7e44117af4224a2063c4af273e455c7328ea080c70684b92811f006d00560638063002a08fc08b80c70a5a005425180b11e69045e29685810afe160c28981071d16122ca2e849b0b860c2404f8fd3099a58048b195171c9e09946f2856f022e064452e81bb08de05f49cf8c271c5d0c262e1819b0abe379418484eb0d024e32063c62f002a08fc063867d0db1031e00a862f0b0215fc2c18063018e21045b88e3b10df11bc24381911cd60f347be4841a58a58c2063c23f002a18bc2c0857f0ae2031c5b88b950a2609aca4b86530cba647c10683991c7645b45ab40c78c5e16042bf8513002a018c11f92c5263a1da429b8279018e021c9ce8b948c5f018c28995470a6d05f6b008265098d0056cac80630e9a05f42bf85810f36171400a852d2286307c317903b0b96560a00ac5810f3617142bf85130e9a14dc04e8ef520b6580400a86d11f8919f607c80fb208d0c8e2e590891fb105f6031823f088e51744208e8a80c705f4031832310de3cd40be80630cf902c63a680b090df) (q (ReplayFast.packedGroup 6 0x3be2620cc4120c20f348134d1787860d325b6ccd516d927c601e936513e134560fb82011fed32ee8a082f3197533ce21f95f119a1311e1018c4699d3004c1f28dfa998b0b942994cbb94760dca647c7070e0a323a659c211039932860468ca0937b390c4de8e58994b5c8cccd8ca3842e1d0263cc5d91d250ade84a82b698db3bc40698e8498d3600cb9483cd205d31767d485d51f5531061e583c9203130fe084946c9283655c81583bf206d0d9e1b383cb1281226604a8898987b028449c4c2f8d5e34aa614c311106b20d43ac4c27840a5112612ca9b0aea2a42606cc0d1e0d307e07d834c981b17647804c03a12a06c4b714bdd9d36173c74a4b6f8baa3a5a24fd15b093d21be5b7886e97531a6434e8a9c95032a0427f4ba195962d341bf8ae091ef23dcc7e4b8f820e50825c3cb6b07122f1a533c1ed065d271653385d513890ade0d882b696eb03b47714b6f8b9e172c8604b5d972609625abce490fed299e4e285d7216d271686085d92171141635d85050b3517d616589c48b8317042fa4a218a1a2eda503c2ed06ee5f724e0c74b1819197635d98248c9b193432e499b86ee227e28683ba90df430c2ea90c8900b4ff4c6f47d5b2e6441a3aac6a718d11bf64b38af88cf731f45698a8b07022be232ed0a70bb242822fac5f50b9e174487945c18b961702326c5d50bae427a322c1ff0c89187e11980368beb43e42ec91048b8317542eb90f48b1f03b4837456f88ae227cc2245578baa414228cc7170df913862ea90aa899717442eb90c8837706ec25697ca896302fc0db44a9957e167c56244a19612167c599449f99722c1a23bc477051e0a4c75f44779d860a447cc44739d620a4478f446f8d5a5c4a236c01308f611cc6524411829a0fb61d9832e87ab1c641cf82ed30aa44821cac16f246d0c8e2eb832286bb110c5c3430b802610c42128dfc83c7078c19742f9a4a25a12171c79123f502062d0808085a70ec4bf242ab8eba1d543ad42578e8e1c7c989923c81b7036c9c84081ada60e7c2d886593262244c2c987ab0101072e1ce987281c347bc3ad8901242a446c42d40d7873e266c89c8658816362f40e840a984024a22023c90904ae64d200ac015008e160405880a90f3a0542058c79b2a926072054c0172ea60b8203ecd7114cd011e03e804701ae02a407085c30161038606b80a9002a011c2c185130b0215fc3a6807d0ec61e6c20886d12c7e45948a199291cee2014ba683fb2ea6281c8728bdb239102a606b85c30b02160c00a804701ae1d342bf85130ece14a40548765261e1464295807d32ba0b8c9cf84e30abe17d2058d2c50a2615fc05884e081af035c2e280d70ab616ac023807d002a15c40e5857f0b021e6c98e8769258a5b2c33b80e10c362e820e5c0d70ab615742ab85ab008e1d3403e80150ae21d9c3b291430afe16042c185a70a52271c054930f01c2072c13392371fca42047f48f551d263e340fe9472839715c406b85ab0b02011c2d380150e9a15fc2ab87670a5202a498780e10eca156c03e82e1266a2e82070cc3d072a642461d40d785560b4c00a81cb008e1d3406b914301c2144c8b2880504ce51ec02e814d11110aae06b801505c20aacbc842d381ae00542c1857f17b65ec2155c0d70a26127c8b241cb808e1d3406b914301c2144c8b2880532ba005403e83ef0d620f54c9484a908c6293206bc0470b0201f43cd92c522b6035a070c0470eca51340238529002a1d342bf85810a261d9c054930f0b4e1d9403e82bf01ae300c61e839518761aec38c863329621c3c1e1869729d5035e75c91008153085cb6590ff0c0d028e02a858e808f011c03e80150b86028c5d48ff101ca038417080c3015216a406340a988be2f22051c015008e170c03e80a3020203940c8959516ae4edcb6182e1042e48042c081cb0f3a17d429580c68147011c03e8a21140d011e155855b002a16043ce85830afe17140518055020202a40cb818d17b6337406b820f05b65474137804681470aac2ad855d002a16043ce807d0a760c2c1ae82d3014616a41358e2522860be2185c51307d90aae00a85830afe11b402a82ab03160614c498d8307310aae00a85830afe11b466e820f03e201540808a411c9a2f6c05485810f3a01f418589c705565f940ce80d70abe09bc6c1861f008f011c36b8b7485570404155819105c2039ca3d802f07f609ac2d48e9d21fa43746ca8a22861702a408080550616035c1368bc91b06118c073430b82020aac17099bd0616039a236c07d0b021e7400a977308da193400a977300fa16a4236d8b701450c2e2318bc88147160c185839322be0d8c05143ed86163d2c1c943d58da666f4a2a439589ee13d461f435db16e0b4a17ccf0b21d643f425a84b0818f648c2eb8eb481771a6490b407d802a111c4e0946308be053405d86b100fa58fc78692c480fb1d340848b57018e0b9c170821504ba01f426584c7099e0a862b78709328e066a063c2a1055a1a4a05dc015088e270405d814d0b860be40d040bb802a111ca3189c108be031c3cc85c101760b8490c8394818f005422389c102122d5c900814d28c6170c06382f9899a2222063c0150b0234bc97385c308d6066cc5b80c6827b1a64b498852808f29046d68de31c5e011c3008ff881771d3c8fb878300f9005600a80bb0b0255c205dc0150176) (ReplayFast.packedGroup 6 0x1d0207ec6ff191e019c07e80c90e8227f41069527282509c66639407314503f606480fd00ce05eea938bd481fb03f4ada868b0e0e0dc46ee80c901fa1d0434586792ad209f207ec0c90e821cfc34586792ad21d940bd8423090a03f20bdc0c90e7e1d9403387410d1205ecb958ca31de905ee00c80c90e8255a463d8e170c465d8c39f8e01230216ac3b283750026010434587070bd20e4c1a4837307361e14507827102f61fcc3db805327d225c2138c59d002617a432c8b970b52244c452846b0f56272415593e9168d0326033816b22be1bfc64780c900ce55bc2f3926d04e2412c15287353336325465a83cb0e6a55bc2f385e915e22bcc5458af50c4a092c6a942a580ce05ac0649273000255bc39d842324da09c415286790ed6412c34587071ae509c6936816b0e0e29843b28f7904e2042410a8799076a0b9a530c16b026e009439d928512fd0a9600980411b86347c5df8c9b1a7a35dc6ad842f049a014453040c980ce458437f8c8f0192019cab780130bce554c39a95b9054a56d4825959b196e3532152ce012ade05ac00980410e0e17a42f695270eca09c41cc8f790032650c1528243174a33fc69440c98dfe323caa9873500ce1a2c3838f6506e23df400b80c89efb55bc00985e72b6a566c6a685f12c0935369f68d4c9ecb019caa987651eca385a7b3c01307ca1c1437f85e704223d9a65ac0130bce326c69e8cb51ba136c6aec83cb1b613dee1d885c89ef31a2c33c956f01f934a63d9927900265724ad88d289eef004c1f286790bda0844b604d7386e219ea69cd04b00260f943448679094e179c98d8d3d16062afc0e08a8c977f05846e1431b86362efa63dcd7318f607ec69c4cc780a601346634e01802610b42178e00946b1bfc02c9407063e28d27bac7b310c2257a7b6ce1f0ba238124f0c769038a27827b5c213330929be537915e9ed305849d84485893212127b2c16b0e0e09c43c2912a84ef1a2c383878504ed35ce63d8d7299ff01440278cfe9ec71494b174c31b32e30c454a4f6180260f943448679094e16a27afc07b00f264da681c15302be340a7add17506513d5685f85d9218d3b0e3868ec29deb16a435a8ef4819322a40644f4f8a2645927a5c087011655d27a4c01500093d1e0468a7e9e7f0b9478b4f358d6a13f4ba6852f2fb1106e8be841a9e6706c48e581d4882f105c2b5436d86da060401b4f2d8e32537c3964f2b8e12146c0da92089e470d7c1c74f21807a01047a44f1fb3060daa78bc3f90a693a66650813698f3049481b8ff7052e3b82094cc791d31042e08581291e510e5639b83949e17144c7854f158ad6017429841b5836a5eb229bc5130a6d3c4ea9392609e071c9cb1d4ebba152173c75d4ee98ea25f7a13cc26504f21a4a679c4a508c23c0a414c8290acd328e13688b7194662ba001c04f0fee1fec3f180030f6d1006081840097c333cc30b890e887300f45f040bd87b20174ac7865132be10e405e80369d4705349304def83fa07fc7744cbf8c8e17fa1f1c64b07c511be0819170869f37bc78b82ff1e590cee17f8ea2836732fc0d9846e837700cc20d843b233206ec1a78ce882fb1604289833b030205f2787c4ef2152173c8514d698b5e35a26bdc5af1af53c36289984d0acd3c2ea93852b0ad13c1ea8c98bc9e0310ec2834931abc246644984ef988ea417277ac52f094d2de6a6d82130d5a2de23c6c5c71fe21e32779c38d11513b8e3588a00983360fc2338465002e1d3460c8a4d27dd359e8de86631acd3b7ebe090f69daf16cc27a98509dab13fc8514ec38c5660e48ed88429d7f13d444e4ebb8bb2428a75ad1fd03ca23cc331988c85f30e8c17c98729d43188c4214e9f8e321c344d04c2196b6308274ec79b0ed53a6e1cc902a86c31d441b04e97a5ce538c1b443618bd21b34bc7836083c30fe489e827303c10d868bc836114761c2a327c38f11510fde32783f6825304a480e44438c9e54a4221874091671a5c4594e95a3c205c4ab145058a1a1412747c3df0841032606498ab01953a360168e149c270bcc7094e898d4e46e2729c4051ca5130e3618405110a230c2619817236d3a1634e82c3043e095273fc69d05960454ba28623321d095e2f082569cef4c5cbc24e6bb1425eda734c22907465042732d3b7015d39660d0819f028e5daa4a7c229073a253a72ac62331a52ebe7d98bae9c27445c70993ac86ab64c4c8c83549ca746dc14b938a9ca321240e54e4fa2fa107a472c2ed11c926be35a89ae81b71b3c06d4e4994fe14e2525c3b114960bcc907914125060b92722c71129b9390e16283ce9c2b1ab470a4e418d6a417c25340f1873a03c2338c6710b3538fe22b91b1314d38de28a93689c5f3a7c74d87651cfd38960b891e09c2b0fe4b894e1382724f6a500c45f140137ee1d48cbb85e6292c9418cba9be718cc9cd4df1871a48322fcc69b0bf10c262028308878f2ebc1e34de5837a44f2338c74b0ce124a6494876c98330ecc1188c19307d33c638a8cf09bc712642d44dad863e0aca6d1c38d27a90d561cf83550ef936862d383429b2b229448588529b1f1e44a2648db8742236a644cc8920c136260cf831d033535f635987689a9314ac7a04d3784d64152069c04d01a534be38594350a3a12aa623c2e5228129e65158a78945b28b46238fcb03f6406a695d8ef236a))) (q (ReplayFast.packedGroup 6 0xf9434480a3094e2144ccd40a3804e0324ade80110e6e085439c91b31726028a097c215315d0436ade86790e0e2894051c6790ed6004c1f285e71baa33e46aa9997178a0c145f34027802204bcac6801307ca028c013803108d603242f485eb041a1ccc00d810d2afe549c2c080191a062724c778d27069a3422106c011025e5634051801307ca009c0e28031020e032433c868b0dfe1cf4ab4827d092605b41ed412f819205bc051801307ca009c0e28031020e004433c868b0dfe55bc13e83db021b0274013c0c90a56028c013849900221a2c33c8281019204bc39985ed0bce074c00983e5021a006c00c846b0bd217acadb82772bc22724c77954b1bf904be008810d0d1619e4051802709320a0406485e70bda1cf4c96852b0cf2563434582812b6e1a845b1410d80221a2c33c80a3004e126414080c90e6e1ce41064027814611ac00880c900260f942f385e90bda17ac00c8ce90a565784c77812f055656341538733003609c4adb81d3004e413c25898a3021a625473842a78022032429582ab2b1a0a9c24942ab81921cdc39c8c372ade081a153c5e70bd23dac39e42718e4a004c020954b126611a46d4420780260f942f399971675028e103809d0022179c2f682710192081c00880a30e660a9c00886790ede09aa153c68b0cf209f400983e50bce37246c28e211a9e664479d427183a607447a590bc840f03240088207088e179c2f6827103a654ec85e42718192028c39b80110a5656342494207819214ac06480a30e66004c1f2801900221cdcac685e70bd217b42f5801b2bc263bc13881d1040e628c00983e52556004c020834084e3032405187330e6e0044adb820b957e2b2caa584f71c15028e50a80a30a560322051c0a301921cf410584470cf200443458e8b04e10a96125824f1921082e051873d0cf20044345820b04e30a04106cf770555082e064858101461cf4ab785e90bd60324c7780a30e7a19e4008868b04fa5c4410540a381921ce424240118192004c1f286810d121a2c33c85e90bd61604c7780a300220a940b6820d038a00c4a87844704da3934c8b9601042a65fc17084eb057a06545ea420d8bd217ac064858131de004413899930146004c34489c7041a1cdc39987b106160a9c16c80170f220b846778c4d0b9238246558da71c4e58944ab42d98192028c008820d3326271c39987b104d60a9e00985e71c0a353c7108ca90be211d4581420d81462852097c013084a10b46fa40a98e4637a2008c2a500260f940518011025e03242238b9509fa16040b682a701521bfc106801707b508363cc8005169a168459840118192160409784470bd217acc7782a70e660c2c39b80a900260f942f386790bda57fc7458bcd010e03a4663820d002e5b0463d801115d22bc45798af508f618946564011802606940088a74854f02a4064812f088e028c2f485eb0b0263bc009804107ca179c33c8769054e1cf40b780011ece355c135846b003237fcb0a81a52ac90a9e06485810e720a9c23585e90bd663bcab48c7b1bfe004c02080192c2a057c6d542a7814619e43b4820d84d602a605185e90bd603242c098ef0e4a004c0208df91b0a00640298425054e1cdca9e80a91b4904be051801307ca07141068d7f041a04bc00983e52556006405185e90bd603242c098ef0e4a01042f385ed1bf23614ac18e2100a6080c15387371b4a057c32282d92cde353a153c0a31c4508360978019014617a42f580c90b0263bc10687372a7a5504153846d1996004c1c58c1c854f03241068737014654f400983e5038a1604b18826b054e1e442e48322854b028c04e420d8cf2028c00983e513c104be051801307ca071406486790e6627e2051c0c90a5616741ba80c9025e028c2768581041a108c39e87650f321b94152434184ee48c2106c20d0eca0324051858109da16741ba82a506821b960028b250b5a2cc21a0c3750b3a13b42c0876510ca0a962b885e7054a283c0028b3b169a176c48192b8854b179c8a685e9247a2ce45918b470bb61c843899346841b04bc39e9569025e083213bc1590549028e05180c9025e1cf42c087650e0a09dc1a0800512f6295c1c94277825e1a04051873d0eca0d0413b8eaa868304bc051912b0e790a960af8ce081470324340873306820a940518787031e1e22051c0c908961ccc37285810b12028c15385c906351b96064812f0e66121610683418bce17a47b542a5825e032439982a50bd217ac2c098ef04e2004c7078d5519f234cc6d581fd1d0e57ca18dce0f0ba238a2152c12f01921ccc106d5210e4a1c143838eaf19f236ac5088340825f03242f385e90bd61cdc0b787391ece08341528447000216045d298ef061604bcb5287391ece1cdc155c68b0cf209fc00983e50bce30c2152c20d01921ce47b3873700260f9434485e70cf217a42f685eb0b0263bc1528b39167635c461b9733280e62dcb5c84a71876383a152c013255a3552097c04500ae25cc4b58019319a04bc4ec8cf6841b032439b8739041a160422385e90bd663bc1858deb1ece05bc0008ba5003233e488f8d32841b17a42f580c90b0263bc39c87371ece004c1f285e7041622dc51a8d71332e2ce2105c0c90e721cdc34087050dfe17a42f68c37168625ec6b8831f04165ccc18d80df0dc903f6045915e8193019c07e80c914de) (q (ReplayFast.packedGroup 6 0x3c62d191d1244e1b9c22986f32ffa164a05bc04d016d01fe1b4807e819f1a6c691406f80de5fda031c063033d032607680ce813b001c532406f8cd22eaa034c37b01e1019e21f89c2806308c425f4027840253e200eccd51b7500662dc8d46802f07f46834013873a469a008c03f06ad002639185d28003004400085e70bd200244b589830c4e25ca004c01100ae00640008f5f00b60164004801307ca344c6fe8153002e11ac0188e191391005e00880010dfe002464789950a76005c7af80750046004c0628cad08f6252a00bc0011ebe016c1858057003201640258009002601046878d6b1bf238840a981f907a6182c0dc87a880230004aa480190012004c1f28017038a00c40838011088e11ac00e8001004e05b4037809103e2172c1388e272ab615746fe8e911a25009e004809c802f005c0009548802f00740088009013a009c0338019000201bc0098017195a11ec4a485cb1c4e1ec4aad855d1b160c2c6899597039d005e00b96c680cf0044004801d14f633b41354027803a09c49344017802e09aa00ec01100120004009804107ca006404e816d04e23884218801d08d60714018844700de041c768853b012234b40f880271a1e013c0a992f117ad009e29d80090026157419e8a5d1c3e37e404f95fd0976333a00ec009002202740b6801d088e1ec40338009003a00441388e21004e01a404395fe80d3179c2f681d080cf041c7a58090804f002400983e53322009a00ec011001238141388e210002004c2f385e91eda556c00e84ef08ea32a4b188d0b162a2c643138b12803b002471080011ac100460348009801201dc03a807b0002032400e80670b16169c2e198910021019e0338008803b002400e80c980023d7c02d80570e0a179c2f4995d132a37645278a451492189c3e0406782c600047af805b00ae179c2f4895b130625ac4b986272bb5004602a805b1a1600047af85e70bd2260c4b589730022254a00ec01d000200243838e472505007600080091ebe082a008c6270ef10026008800900ce005c00e800100fb346c170400980ce00743b280170192584c00482710022004c1f286790bda01f4b60808f010e55b2064c0090022385a004c52b001101f634586790502179c64a80c9196a0a9454a80130f82173cccc40678556007600480110a5638a42e78e1a8013002400e8067054e0b6400b95d700fa56dc000812e80fb19e41a6876a803b00242f385ed27c20a9c033800100260f942f4807d2d5a584cc38810d2b6e2b1c5648acd1266189c00e410d8d161c1c1b88001042a46a46ee95b480fb004400b8de300021e7418d4067800261d403340098d16179c33c8271054e01f41408019060a325465a82a506460a946a98cf7195a2d9c0fd800902b2509467e407d80fa0004086826106090436153827100220004345867904fa584caa48e270ba2382a03ec271041500766e88da91aa633dc698801904ee07f44f84011854e09c410680010022007400b95d72c26666caa48dd11aa636643fe8cac803b0074138807d000214ac3ce800102a2043203ec27100021e74ab7820680230074106817b054e0b64106801704e208541c595d700025524b8a82e10022354c6568cd3050e09440d1401d854e09c41068001003a01f400b95d72c26666cadb812faa922a1c6e88d5304a232b203ec0010f3a007410682a704e201f4ade8851025d028e084824a80fb04242f385ed27c2019c2238a410145007610682a704e2000400983e50bce17a403e80172bae0ef467482df2b6e09dc5668ac715922afc31394792ac207f400e42dfabae000410a958905be2e4c1a043bd802e0e2e454973880fb083415382710bce17b403e93e11ec101f600983e5255600042f385e9071656dc4998acd158e2b24313801904ee33dc6a9807d1b510e2e105834d872a019a103c00102a2081a125c4471481083616c82710496005c33c834d0ed6584c00087070bce25bc106956f1eb508362f38c95041a32d41528a8a8497092c16c8271069a14ac33c876b000225bc00085e70bd20834ad4959a869b00043b2958a8683377469c43238002179c2f48a9533622e2c5c4424b85b20a9c00b80010bce17a4329824b060b179c2f681d285b309c410582ab80021e72125c0010d1619e413e95491b1637446a98b6704962a1a153c27104160004ab8427180022812106d5d91b6235e200ec0131c16288c656401199d2000400983e50bce17a498d80111ba20074621420b8002562a086d55f169503266e680130bce389c6558cb71aa1009e34585e70cf209fc6418a948023004c69e85f11ba100060089527004e00045ea4011813a043401380c9000256f400895b70e66082c3c895768417000401395bd00221674adb82bf0bce17a45638ac9159e552c62f8aca821b009c0009988814756dc55e8dd5079236aa03ec1fd1ff5000601380c90e6e05bc39c82152ade028c22381090002011452a801307ca179c2f4999700f9028e05180c90e6e304a051c0c90a56009c05195bd0022032439b810d157904be00985e71baa38b46578cb71aa904366ea8cf9060a3552051c02701921cdc39c816f01460434097801307ca56f400885e704160114ccb896a841719e43b585e70bd234e4103820b07062d9c4b383bc821b032405180270e721cdc008810c8147009c00886790026) (ReplayFast.packedGroup 6 0x40f421887b90fd24fdc8b08f9c94db39bc04b80f32c3e14ac82a4a6581e63fdc04a96090f9e2034a484a618a563ca22c6cf9d20ae16340bc4a5d8a5e40f21eec02f07ba404a52bc4af27e52956093976a94a714b4527d4311e512926b188ee0948b13249974a31a0aa172c82b818914623dca520d03d0a5a3ca251fc0fb01da413452d8ee0946b0c7418f8185206e3fdc77082b3052e08b2518c557145345841c84a258fb250c22abc55720aa063c7394a11831239ca2abcc350aae3ca4508818920ae053450ad44d17192846ad38f728aaf4154a888556941f10cc213842d20a2410c81e84dd0ab64cba502c0ed03263b824fec5d920a127e618c855906ad27c6087943906065a824f0c43301f61ed24e1c46b010e51b227dd0811cf641d427d8eea8dfb1bf41c18967159d1ffe4e187ff15f1271e1bd894293870dec1bf8abc932b05fc57383a3073a2bea4b6c5810e8102de04a803b016d24ae1e282930191249e08e8ccc91434d74c7148978e8a3a222a5c54b0a7a3e3a29fd0e90a7e3e220e5c39d17a6072a086ca3f02191e9e06689b88ddb0dec11487a70dd21bb44eb8e5090a31a74165881b11922142444ced907923b6a443c5db115e22b446491ed14e65eda086c6bb0d3a0de4111810d05964d844e983cf0dc207f421a815f04811e966019095041e5fe23adc59d0cb91bee38687192fdd0d5689b87ab12da072a16cc791275d098645287ad1122558c2ed8c1f245508b65528aad1546096455c839f01022adc130822d04b22ae43bf88a50b624b145538d6d242108b63ad8aab04c22a8c12c8ab9073e1dfc4528081156e16c4495892702e605d40a683550de61bec287877b1542244c9628377226e0b641a98aa9045a170c3d28f930fd205021aac2591572612c1aa475b84c22a8c12c8ab9073e1dfc4528081156e4bbc1aad2c5154d09861aa8aa90eb62ad455982611556217628985810b86451a130c259157216c4551839f04c263f23adc2591b690d5612c8ab91546020455b839f0efe495c2d89341124e1b1422b91eb122a22e43ad8aab05b222a42d3837506aa21740d381a50baa175c25e84c107fa39f43e7856b156a1c647968c270e5115ae2898581134e549c2b5485d9546096455c85b108ae1b141ba835502ea05cc1cf91eb122644dc3bf88a5268224ac49385930de61bec2878353045a1e7c3d087cd15421f5c8f589151062069c0d2960f13d60c3c443833509e61ea216cc75b04b22ae42d88aa3073e47ac48a88b90efe229436292570f5a4d044958927154e35b494a94fb259e44b4b6b81a7034a143c2148e7d0f9e217444b87b708160b642be482b87fa15c4491475b9546096455c839f0b6247ac130c913268214343908a071541096612c8aa3268224b40f28aad04c216acb728aa908ae1714555850d154a106c55b8791156a2acc2a480050d462a9c55788a90b4e0fe4536838e883716841bd92e50b250986be482610b3a07943ad8ab70f222ad45598aad1ada22a47a48e370d6213d42d78457095e0edca67882b0d0a2ac420d88c126da2aaa130c1e50eb62adc3c88ab515662ab427a8aa5268222745558aa1066e0edc0a696d104c222223adcaad15464d043a985a1154a0dec3ad8901242a5b94c678aa9314e26b455541e5956664ec5568aa30e964d0455580050a1a079455a8aa10e760bb43118995156e4b14553869b25de228c45088c92ebe5f84c3f968c932b4d044b597c883cb152455392c5156e1a64a8281e484c30ff41308ab093075b0ca3145338a2622a42d38f4914fa14ca4b5c699142d255e3e989e8929f167c59b47598d4e1d62481c721256e16ec28691d291971af446548b79c4a07ea44cc45703f521464e981bd26e5187e11b861e908b08345144019880a00623fec069009a253a3f9c37b0c091e1e3c38c208f83188ca1f8b2e8f0f2d6c5dd47798d361aa454c473d87365bd2385cc6118220b145d947078e460c22382d7a115ad00060008f4e8dff00047b146e580023cca352c00116f11a4e0008ee884f3000413c468b8002311a16bc00105ad1a260008d2e8d030004720402b800200aa33cc0012e7919a600097ca8c8b000489445ed8002450a2f5c0011a8517a60008dec8bcf0004c104275800209d226cc00109b1174e00094268b1700048b2455d800264a2293c0012c5514160008a5289d700048ff40ad800202b226bc0012919131e0008526897f0004b0544938002131a151c0010545121600092f6824f0004093446d800258ba234c0012719108e000947e87b70004a294121800204821eac00128690ef600092be823b000408e438b8002466a1b6c00122e50da6000869286af0004385434d8d3261821a0c0cd09810cf61e9840a86471ddc91e8bb086371a643528b0686171b9cc1c4305aef2629a17cc39f15b50b7ea8c836c85b31c6c19c86310e550aae9bd8908854f0c7441542619cee1c6c13042a59e164b22145c4d7243d09de000816b25ed09c6000875125ed098635c982884a30a2c37e424b8e32641a106c0012c69082e0009140840f1aec3628b1682ff0e841d18ad282fb05fc0be41fb8b7614120e7c6c71cd1071636382f8837344547274031876600c2013c3cd004d05ee0608f3481b70b7406d416381d622620a8c37b108902061bd8080825f0ddc1ea40138d7e004a086c3791461)))) (q (q (ReplayFast.packedGroup 6 0x17600180fd1f39002e0018f9d00163dcc09883330722155a005c0031f3a0274098833303e206140c38e611dc230d439280ed2215000e02e8003013a021c00584990f91002e05b8ee101da0174001904d08d607c45b885d920aa414424e903d085a14ac0058f28816f0174001809d2c02100482680cb016e564c26e85d120ad032e2478a7a816f039404e81310666023c6c883db08461b3c208841e80bb000c2358131066639bc04b805d02be1d7c3e187bf24f21f9c3f787f9232630d40c881971ee6415c08981410b5a05e202ecee100ca39bc001846b013a04c40f8808702be507c12084af09e63c048264003813a04c4043808f02b6019477080030a023a2c25784c91cde58e482b87cd0b96173c82a90510a560fa2001c0ed02be07c4043808f209a017405b8003095e4fcc3e787b7007a010453d8a5d1e5102de05b8e6e8007032c062802f083214ec0018f730aca157c629400381da057c089814100061fa4a479439205609cc7e0405d885a10cc81e905100ba14a498e8d3682b7027402f904d2c6239bc0f885d120ae064c0ad43e98fa23ca20adcf73141e596a04ec3f31f3a0fa4821805302620ccc0f88087011e057c04e8e6f007603cc0ad858d1dc2267c82684272cb648c47b981911869267e047808703e204c482183e907e63e7404e8e6f02b6163477080f30076014cb4b9057133e41641098fc1140a03cc01d815f0f72173c3ee90512be629824cfc13102be014c19981f10856173c9189051186a14ac0c889d88b1b03cc01d815f133e1634826499f884e02da2c6c0530a0212bc9f987cf0f6e284c4cf415b813a39bc079803b07e604c40af8f9d07d2410c0f88087011e41540ad8ee114f6413428084af283e4fcc3e79445138641620adc09d1cde03cc1f98f9d012e04c40af904302b63dcc9868d1720ae065c81b415b832639ca04ec3e9013a415404380cb1afa09aa04ec13102be0fa482181f1011e54ecb18904d1dc2056c2138d9f0139056e1f4904300a604c40f8808f2a7658c48268edd1e96109c0ad8f2887e728c41f983e92086021ca10858c940b10a44cfc42520a214a481e458d9cde3dcc079899f20ae063c2c6854720a20e462958390933f03cc01d8f73026207c42a6858d03163b8425d96390f9e1f9c50988e914d916360988f73066630d480343f387d2410c0988333010e06140c381891dc230d482b815f09765084737809516e90fa682183e920aa0fcc2c68a111f391636098815f20aa11ac19981f10b1a172c2ea905720a2065461a89c91f7629022c6d055140a39ca1f9c3e920aa410c7398131066611ac82a8f7302aa28c47ce83f31dc2021c0cb9037186a345c60080fb1cde413404f84d103c6039a1f9cf7303e203b41f98bd7280a1f942578b7124f227243af903d19f639ba1f9cf730226014c0f8854720a2272481e8a530a5a1f5c794927d19d60ffc9f943e987d239bc2359043026207c40af80f307e6413424889c920790fce8218053084e0904a3a8f9d24fa0fccb1c85d114e63b821f9d0431b3e12cc53943e988d6410c0988499093a413481e815f01f607c44e441318116021c047901d144e084410c8ff71f8241640d681310b1a299482683f3208629242358fbd093a40f44cf83d307d2219c42f881110d651f4b018287095e564c6cf4a49a09a08642c682111f82021c047808b144e3fdc7de81f1010e50847ce8a4902c20564536ca6120a1292607d803f00a21ea493e960714910fce80e8a65209a03ec10c81310b1a08447e0803f010e023c0458a271fee01440f88a6d0f66200453d8a6f28423e7453e852f07e529f682c8fc1207a5af412180ca94df4074532904d042208640988a7b20b229bc24e991494f7175c82a4a6fa03a0864098858d04223f0401f8087011e022c5138ff700a2299482680fb03e229b43d988012bca48c445d8383258a090c74d4a6d810e01e4047815302c23dcc8288a2f1cc12996098808f28ba407410882190262551c4cf903d0b1a4164043808f0116289c7fb84af0a1211ac532904307a64c94b014a658262023c043953b0f9341548b88e728b1b416421a8431209a551c81e4131a03a08447e0803f010e023c0458a271fee014410c90591cde16343e4813120ae06540c781971ee63e747708a65086a10dc218842b209a414481e90430ab62912532c0f303e2021c04787a92cb6090493e904d08d658e425785008263407410c90590b9e41440988431207a14a43fac5cb20a904c60f8901d010e023c0458a271fee01441088fc1007e39bc07985cf20a216343e4839b0f721ecc91887dd0fea49e42e5905502623e740c3852b13b33dcc4ec8f28826339bc04b95cb0a563ca40888131254605da3e4c153063a3dca2c6ce6f01e608447e0803f010e023c0458a271fee06b410c905903e240dc5328ee114de3dcc0c9818520ae3e7404b85cf20a229f453d81591e5214b481e8a6d0f7e1fbc29590550f92163253ec435086210ac826903d208613341ec855f2c6529ee5328ee101e63fdc02887a90482202423585d103ba413402f88f494df07c4043808f0116289c10c82111f823fdc0d68e6f206e299477080f320b2054c53790512bd21fa453ac13f27ee150c7ce8a73831a415a537c153027239bc079821920b2021c047808b144e3fdc10881f1150a3f0401f80510a5a) (q (ReplayFast.packedGroup 6 0x3e3203ac45f0da21d3c973913d03c21a92030c6bb1a81016e34b987c80b345343bb40578a9614fa026c4f52205012e46a9862805305c45db4025abea235408a4023809a25ec4a180250046252c1d483b3127a08b40d589348047012c4c585a70096262c4bd894300ea008c014807900f61dbcb43943b0d6224948ae82e912960fec28485f480ab1e6c9d0404d92f6013449e8025076608b411483b713261b1c1ba89430736016c02c805500ae0b1442c83cf06660cb4175940d038a1c842d582a112b501361d48025809a0094011818330610136226820a8097012c4bd8753128601841168799009901861f6817100c224f44b1897b0d32012c4c98059103a47c44a94061928625ec34c804b132601dc03a807900f61fcc0a8806112590fb6025899312f61aec34c807700ea016402a805700f201ec4a185fb127a271c1cf87f3125a0ecc1f6806105660ccc64945fb875260c2025c97b12861d4c48e804b0eaa17ec11682c50e6224f45cf89628e6301d403c85fb05ce0ec403a8e8312e6016c02a805700f61e3439885c512a6141c4ad84f5080a40fa2fdc05900aa1b4c80185fa8eab0134477892c809b01d403c8287058a0132302c6c50ea917ee03b807500aa015c03c807b18ae5f422eec6a70c0a08b22e6d2a70eb9163642189970bb915962a390e28aaf1a64c65898511ae0f2c279c6bd30c913762d79246897f039c24ec7910e7d123e3c8873a88f30b845af800288470b0454c441199b606721f9ca1d04590fa645095f8872315c439743018a2262520eac45f03a907be1dc822c83cb13dc2298d8083ab1ad41b441ab8d3613dc0c8ce6b2bf1056e34d98e329d25d920a5c849122e4fe20a4c5b11146245c2e685928283144c3a68356810712fc041413f8a263c5209dc2e1000504c619996de821b228c48b885a82173c4c4d340fda69e47dc78640e78b020012065c6bb073e0434a7240b7a49607b488b86cf298608f420a8a51149a052c9d6409f88a607ea04ed6471965017e224808511fa32846f384cf06d1013617380028017014497f4003800641440058ee1009a02747ce404d80163b84065904d020602dc73780f30076027c93c800320a201347b98153009e044c3af846b00be410c21494370fd21f8c2e787b90fee415c0d4819709a22504c169059029207e47e080fd1fed032e00189fc816f002c7709631000641442ec904d0932175482a409d831a027204fc7e5000641440268f7302a6002c53a8ee0800701347b9815300163b84001904d0ba2415c0c68f9d0226027c3f2813a813f000c5b890550a561f640058ee1000641342e89057031a04c47ce4003809a3dcc0058ee10006296c0b6816f1e524074087809f186a56ac3f587e50fc620fc3ec87f7260656b4cbb8fc1205666ec737409f9e5201347b9800b1dc2062c0cb8f9d20ae172c82a809f00be11ac24c8e6f0ebe042c3e1409f80163b84081804d1ee6000c6c890430a9a23a49f187eb0fca0c04181881124f240ac7e080b7212a07540e681b11fee345401681ab03ba662c47a82870bf6124c073404d80163b84001819320ae01347948165013e296ca23409fa0a2002c7708193013901360058ee10256013407d80f3209a39bc04f8939000605a451f404d809a002c770819320ae06440019975186a173c2e8816720a2296c826404d80163b840c28f391f39002e076800b1f3a0134518852b1e5204fc0a0905701963dcc0c3894132ea1fdc2e8927d209a5a947379639095e1e2c75b4141827e002c7ce804d146214ac79480ed0312063c7b9894116ae65d209fc00b1f3a0134518852b1e5204fc29d81410312399c7b94141827e14ec0058f9d009a28c42958f2901da033482b81411ee6068447487e524f21744791904d04865a94acc8e6e8283053409fc00b1f3a032c7b98187031228d482b8c351429032e0058f9d14620e44026c04d0a76002c7ce80cb20ae06247b980ed200e002c7ce80cb20ae063c0c48f73145230d2026c00b1f3a28c44fe904d2d4a39bc04a80cb20ae06247b9818f20a205840268b752c7230d43e791610fb6293a026c00b1f3a28c44fe904d2d4a39bc04a803b0196415c0c7903703123dcc8288161009a000c25785c911de079446682972d8a3fdc82181ef0a8e06ac5e88b23027e458420187e51e52043c3d0400b8282056c7b98171019a066c005805d82a603b41db93f1095e1722005c171019a056c0cd8f730226026429d8bd70fca1fc40bb814100ba054c07687e30fee06a4c3d800b1b220fa480e83c9203a08a47b9853b280a115c36485ab02a60e6c0768d8d0a263abc175832106a63454424888513ae0fcc296855b0a5640f4821905508f227221f9d05112461764c2143e9862a11a20adc141032a415c00587f51b2214941064141801605c406695270331002e02e809901da3ca4088800b1ee604c43eb87d9133a1fbc3fc905702ee65d40ca99388263583c794400b9e52002c3e887e482171f9c005405d93d61f3c3f3805d00163dca07ed095016f090c13995cb1cdd017602e832700ba27ac93e87f701da0c7c80e8c3502be06a202ec0cd045a0ecc159400b82a64fda001c0b700ba3ca4005905100063e74098833303e230d407e905703123dcc085810f04263c0c82c40fd8016032e2e79050816f002c82880031f3a063c04ec5cf20ad) (ReplayFast.packedGroup 6 0x117c8bf836884cb13d438f85b731d506eebaa8ae104ca06ec57288ef0f222b8a132c2650b8a2b62132c54915b506ee56997b32eaa11acb728ca703760994ba98bfe84cb23bc3c2975303761b4c5fc86bd17fa632c44088d7259e618cbfa80cd057e4e445b441bb8376095eb728ad683772b4c2d98ae10aae2b6a0dcc4ef11fe452c2ed41b58e1a15d42d9932c82ff0b2c09d40d98a1a16ec12b40c384ca51ba058cac5066e2cca009c8a90b4e030c0da846b03720f5400996f501b205fc11686b30e9a1704a278ca1090a08c429c83f907ea125425187c9016209fa0dac46b03720f5400996f501b205fc11680c31d72649cb7a86b30e9a1c943b487330e6e0e2c2088143036a06ec136835d0f9106ee6ef8e631fb506d60a1944f0bf6296c15993911cb20c94342868881b311ac1ea801301863ae4865879b0e4a22a43b284cb10de513c65085fb0e6e40cc731906a818711ac1ea85c9029a25b40dd80130d661d340cc80d9018202fcac98231036a22a4cdd80c32e0a0fec41483570a0a100418b840f2a2a0fb4a45919907ba1d941f78f5500f2298c00141b5829a247c158832a81b3004c23583d5037617240a6819912da06e41b681b5123e0cac0eb95dd0e1218444148b1515e611bc06c41b586da004c23583d5037617240a6819912da1acc3a681b510520d5c4f9846f23320bdc15084a6836b053438483312bba06d4b9980df0fe90db6009846b07aa06ec2e4814d033225b40dc88a923ae5bd4359874d08de15841b6841513e60bdc284878d01be1d94116817f1ea906ee00996f508d60f54359874d006617240c4896d12fe247c5b6832b017e02b438489230c3206ea4bfd1611152649c9628765134d25b600a88a881b313d406c48eba05e200e2ea9030802711ac1ea81b91de60e6c35d87471d7263f445483750026194e1d9822c8027244c89b89170ca62324442882300262b4c56b82c509ea115c371918b3016188c9738adc802723acc398abd158224bc17782c5034a069c00984f508ae1b8caf684bc8db32b7c1cf8af28ca7264c57741b987aa649c359874d0b4e06e42348581134e15ac99382f705ea38dc97e91990c3e0a844b6861306d106e6454838d15ce2b4496285a7163a649c27a8afb0d662cac2d981b91cea4d4455c8b41058a57e434b98a109e506e65958b1d169206e42028723166e172422b8a5f0ca60c242b88e548ca741dc39a92e716fa43b21eac74d0052135c1ea86532e761132329cad10e9a135c55c86bf15f60b14454838d15ce57e41ce82291092208c8dd81d70ca62d2436686d917821a5c5a046538e9a135c55c838d15ce57e442488c913be2d042d381e087df194c8ab8fb087ab00a47798029258a25fc3a684d7045a0b140bf99270d76265c2d888a931fa0dd43b289171226232489b83d50bae1b840f08697158e23ac56e43d58e9a135c116817f0d760b142d8837510060cccc7e877f0f5a1acc0f0898b0c461d042b885db09da368491a80bf07de14241ea4997958a2b6cc3689b511fa1c7c2d58865327e2cba4c9cac515b661b4475498b858a245c48988c9226e1e8c34b8ac728022b724bfc74d09ae08b45698abd15de0bb42d898c1038925ee5668af72bf22b8a4b9c56324062d12226cafb15722b9c5a997bb15a100a655f8ae9161a1fac55383a100522b5447e85b1160100a61c698b1041611342ce850b00522c02233c23708ce0da24b1c2e5307d08ae06697b0844f1a6c27b97b711ae47b416286bf08a6033c94a8597044e08ac287895b8a2262a247bc4af0b5e3b520e1c69b0d764c8c2d884f703852256464887b0d36120c37080b3057e4e4a387c44f307e57da0e1c77f198623dc452887d02c210dc2be81a70b2e625c0e188948997132c85d46c5a30a27b41414639b096144428784530b2e1d24362810d119e21ec442809b22920f3e0d192ce8137026c114822731510b56cb08c730b5a31aa012c6bb004906fe3878719073e0ddc1768337025e5bec4da94ed108e058442b88f1037e0f3cc7180f90c720b524a9c59f08a613dc6a2464587660cbc0cc832b1cae0ac6158864492970534bbd46f98396208437c91268cdb19b464b49438f221db21aac69900d20d5446b893d8bae5eda1aac37b06a90d061a089b88f0f1e1c09d484785da0e7c1bb884713b924e62da91fd27ca48f249ad8c7045924b63118925a87e08b2011c02304592476363990491fb0bb41bb81c491eb060c1ab48a188d613dc23e85a931d1216e2d0870d1d6921661e68a36816f4bbc98291228047008c05b461f8046187a16fc02305bd028e01180a2907f008c7db482d80463cfa3fac0231e550f8e01183e28fe7008c679468b80461a2a3f5c02318311f6e0118e648faf008c53c47d1804633123e6c023306912c601184b08f93008c6c1478d80465c62322c0230c8906de01181b68bd7008c2f54755804648ca1e3c023078d1cc601189ae8bf7008c50d45f5804626c2022c0230089152e011882c8a7f008c4bf451b804653ba282c0230a090fc601183f08a13008c52644a38046128a057c023015d11860118a3a889b008c51c43fb8046146a1f0c02307c10fb60118a2e85cb008c51542a1804611820c1c02305c90546011918e806f008c01b40918046024208ac1152186176485d41158b9e648203dc4cb217101e67c780778bb2))) (q (ReplayFast.packedGroup 6 0x9634e82cb0f46235488d81ad06460f0446c8869004a02acbd08ae315764e6c56e968904ca2b7a1e0d18305850c8e0d6869d05961e8c46a911b004a07cc14d8b0f30462c4214dc6bb175e12341914253874a07cec638704835b1a7416587a311aa446c40f88d7102e1aec3a3822d07425ffc10f939722260a6c90186f12e1e12e412983c11d0a06b40f996390fa60772129c69d05961e8c24a88d5223608b41d097ff2226075c40f86bb043e0a6c9cb87470de25c3c25c80250706094c30cd2030aaf5e8456f449591aa446c11697ff0e420e92129d201158102ae05580250aad02ae39282430c46186412983750df64554055817e84a71c94121877104a61e6c0bf42538c461c9405586190c56188c38c869d05961aec8e481bd092a1e5c8e789171036232412982231cfd125630c8623239218ac12183a727a250fc0b897a10f4a1254597889916291bee392884c8c33186412187710e4a1e540bf862b0c4631f43cb86fb287e2d1a3cbd43f0db1186612186fd04861dc4392879502fe18ac311869d0d7650fc5a3967b0b775e8443245578d3a0b2c3d1871911b222e4c718abb0d3a0b2c38c87a311aa446cc1388d91172638c56297a10b76155a308c623287e65e20f7c5750e3a14ec0f783750c22241c45c86191682180c5a746198aea1c7429d81ef06ea184448388b90e1a47f4311861925ce2c3230cc5750a761c740f7837506de2cda308ce6d278d07be57d81ef070a2b420f7c7530e4a1e5c57d81ef066e2b420f7d0ab0e1a1c94396906511e605bc3d59627278e175c852406980d22c920adc6990b4216bcc1c91a512121bdc501406982b61b2456c8aed00d208b4594895512b20d52034cb290d322cac576837b2eaa01a4548822305965b9430c8b0f163e1bdca5f406996522bb40f780690b422c7a0adc6c91656056c5938791164a23bc098caed045a0b14098813a82b71b245958ad915da2c9400287250e9e20a45488611131e1254b728b0f1cea26640ad8aff0b4e0a84231811d0fa1056e591871b164a056c561446f8e220e7c19b89d088b7116c23746ef8c66070445946c985862c92357cbaf04590b8e59286ef164a13d43648aed02622a4434e821f2fea235446482e316465dc458f413195da0a1c09886108d131b44275413182622b0a308c22d164e2b0c3b886892f765f1c56c4131800a0b6424e813115b101a6594869912aa25643fa996f00d221fc484825911921abc54882cb09e61842357d7550b561b4c3a784d707b62c3c22786bd09ea13cc26082bf0f4d07be59481ef1212232434c895512b22bfc40c80690d5e096459086d32eaa16ac27b987d16465b942fc8b0e90332bfc2d28b288d5f1abc3b88689164e0d24594874f12aa256403482590da65a2469f8b23089e1ae427b839311291fd648081ee8d132cac3448ad90fea1c9440c8b2a8d132ca40f7890711721c3439283ab15860cdcbc2980d16450b8e4848a9105c62ca41c389ef117a4ae45938b2126a2169457f42e395221b2c4198ad905c61a2459342e385c62a42419c2cb000a20a459384bf091e0ccc3238ac310662c82414c4e70fe90b7e64582de8feb08b4bdd8ac28aaf155c377c2c31655155e165869d0d121b2c591862b0aae5d12344c68909ce0962344c21f0d7e482c2d582cb0d3a171c30c8b1f0bbe17840678b2116462bfcbf892e714961454b7893ce8c33171c5878b1f0ac313cc1fd88d489cf1a74baa84950c3253942b088d70de21bbc38d8b2309ce2b6411191270b8e2c3c22b8b1e8c331af4308d6e5161d158624a94e50aaf236445c98e315851256311862b287e2c8a161c3a512261eac48b82c3045a116c2ab42c3874a245c464882310361aec24a8ad907521584b7a8a910d3a0b0cc3184f315da0e84927941f1d0a0e0c5614561874a244c3d58557965207bc576449592aa25642ab84951651155e57683a512361ebc4899137122e232440d86bb0ee2256416280cb30c62a440098afe874b1dc41d2886531f912561aa8aec874b0e9411683a115d90e9635d848d06460e945d78b29161e1a648f88b1e891b1dc4432446f8d761dc448b846f045a0e94432832288df245c576877110ca4e5a1d2c031175e50fc88b8a91161e5bcc31180b907be2c9c105968915862b6457683a51641116e2378b2311921aec3b885570c461894590930f236a2bb422d8aff00262a4424684952fe9155e46488c30d761dc4a6388dd15fe0ff40098a910d3a123436d8495961e13b422f8cee891b1aec27a97f515d911be44286bb0ee22c7c4328baf222e2c3c1fe94f688b7232435d869b09ee5fd454882312f3e232427b869b0d762c8cc3e8b2112a62c7a201c5a51d3e13dc34d86bb115623542ed86e10db610dc0b080f904064ec204dcb250d3613d404d975515da0964a2697b70f22235c59487ab03df5104561409ba972026c2cf8b1e81372c8c59286bd164e18ac27a869b0db623648de97750806235c8f688d50bc22bb4a26800508a225544ac8b1f0b5e4bb42cb83fb08b6144404d81ee88b71e7487c90bb0eca0efc787440fa436549c9b542798e9a09cc13c848d2f790fee3a4845711950fbe22d845d0f3d0f76543833715350e2e2ea85d71dfd0bee28b82fb06ad0db65628aef15265fb459941c388a6070a171c2e30f2205fa1aec95302910ace3cd91548563) (q (ReplayFast.packedGroup 6 0x21ec44288c909064b3c36f828d3015052e2e28d9a804716740be82d108a21af41e08afb1d6e008c56983ad044608a4117814b048a0d2c66443ad8e8e1674c05864a82972bec228869b15a6073c116821d044608bc12289170296460c91e839b15da037c579424588a21a6c43d88c90906531ca5b84f280471d1c2ef84510d7a1a6c325887b1192602c011848309e60e341228a8a8047008c1d68a8a8c97052457743ad88a21af444288c9112a09268c5822c8047008c10f8b5c82fb0b4435986ab04922a2c57885df075a2bec75b80230446087c569822d02fa1d9c5c9417d84921acc54582d10d562bc42ef83ad15f63adc011822315a611ac1e084ff0c961d342e484690b0237ec0be8d1080471d1c22886bd0d36276c893891711ae460cc7e923d327a2bb41cd802315e5192e88087610c5b35fc87c456382e237ea1d6c7910d66158c3de83f30005092635983c108d60eb43b08767049213fc85283cb0006158e3de82e084930eb43b387610d561acc33b82d108a21af41e0869b08d613fc7088e0d214a155c16598dd0006235cb9c912704923a4a2abca9f0b6e155a184c6250611155e35e8a9f03e6245c44288c9097a61841fe86230c360d92246c46b1b7e5ce482643ad8d561acc1e0846b09fe0eb424687631d7212e42cf90a121f20efc1e485c9217241ec0ca8737027d12e65498025166d123623584ff075a031ca9987d4875b1e444a18f490fa90b462468b1b075a2c641688b1d0f222bac25c8287058a000c17082d9158206ac56b44b9875a2c642468b1b05a22c7423fc7bd04b10b4657583c10d361aec0f9891711920b441328b1485a30f0434d86bb091a2c6c57581f3122e232436d86230dc20afcbdb822d10f6009454786b330fa2c4c2ff83e508fe0e3456b839f091a2c6c5758025151e0f040f9891710f61a6c46497b7045a1aec37082bf0db6188c359987d162617fc1f2847f071a2b5c560862d05a20b3c489913712a2253464b8673045e21043e380b488ff1acc3b793930b3a11fa1d6c3c10d36192c58e84b915ae0eb411683a30ac6245c46497b715d50eb63258b1d07821a6c2ab83ad30c1192e32584b9af4212e2325caeb0c9608b456b97bb1581192eba984b9961e1524588448d95d612343258b1d09721afc3b9d75504b112e63b98aeb078212e458c870d269a2a3c34d864b163a1b6c46b87ab224a0dd41bd978115ad1dce57583c109722c6434d862b162a2b04a2089090df72324132464b86462b022abc6230c5650fc58a43ad875a235225cc75308d616a423584ff09721d4c3cc884e8973123423584b90aae1866073840e8aaf1d4c2d444b9891a1d4c1e0846b09fe16942d48b0f21f212562d68b10891b16ac58880f1163a12342e28b0e891b4b8438a8ac0878311ac8ad43ada23607cc5754323a88247040f942f9b18e3ae2132c6db2f6e24b206fc6cf03da445c4a582bd082a037c28441f38d7607cc13280690e420be2132c6bb04ca0eb43be83230b5664fa1d6c3a112690c8e19192030b622cba132c26506460eb49018b1532022cba1d6c39f0ee62b5cb6a8ada864763f414dd23d0db10996012860904ca609c9cb98fd045a0e6c1cf879715122b8c32580db029a0fb453342658ee23ae2129c4f5162107ce35d81f3256e5e841d241f3af42636458f4025804a244c129402583e61c8405580253046460cbff822d05362c42012c0250f5622f435d89171192032e2eb97f4804b02ac161826531b2245c489881b119244dc01283231312032c57243238d3a0b2c39085b500c213dcc6c8917103623244899137064613d41e084ed075a0d0c96243ad8d3a0b2c39085b500c213dcc6c891710362324489913711520c8a1a1c6b10e9a117c34e83750eca0d0c05982551d0a087411686d506d10c8e56a894901950096c6c89171046206c34e82cb0e4216d403084f709ea090c35d8771004a08b40bf83a1043e493c3cc941f04aa0dd41c188a9157d0096055869d05961c842da806109da009431182430646462440e820905d2022436a80e5080e0eb43a887a52e0a0bcca1f92df107d0c8e19198d90d3a0b2c39085b500c213d448b80250c461aec8ad8b1b0d62169c3b4876f06ea50fc9e88b1502e218940fd8b130ce62142191d8d9122644dc48b88c91046206c34e82cb0e4216d403084f709ea0994191822d091a2cd45808ee31621123656d896101950f064a880cb15ad0c8e27b84f50d3a0b2c12186bb0ee20a1c1d0821f249e05fca0f879904aa0dd44548b0085f3608c17c91ce84cb215c88d8253b1b207ce05582c2835b1ab450040ab835a009431181f3122e244c48d881b119244dc3d780ab273e25440658704815702ac0f9891b0f5e244c89b89171192206c4b880cb0aad02ae0f989171192246c3d78913226e230c40d80ab31e6032c1298ea32f422b8a129c1f312361ebc48b88c9122644dc40d88c331e6032c0d685c30e0907ce0d68265045a094c1cf81f284a71aec3be8265045a174435d81ad0a765fd446a95f504a509960d680250c4602ac16582430ee20a1c1d0939705c205fc13287990782172c2e783228783009431181ad07420de430c939f0e090c8e2c0902284cb2c649cf8972835b06b4116869d059616dc27991d9272d06b601286230d3a0b2c35d943f2f4216dc27a84f300c2235438f95f515bd) (ReplayFast.packedGroup 6 0x2bc459085c51c0e5d4c11681e5044d08862cf85af08a21af4235968712a6228c45784dd0b2e176c28581710ae208846af85c50b3e16bc22886bd0ace0ff425e888110f2007c1f282a4844316bc355846b241a088403488f71b3a5d4c1e595892bc60b9c824422588a21af45968aef0d565a1c2ce8d45115e23e476b8b1f0b8a5d4c11698ed11ae21e400f83e50bfe188c15280b10721052e0988023009a0b4422886bd0782052c59e96870b3a351445188af166616bc26e92ef0bb6142c59385710b8a451a0a5caf70d7a1a6c2f7814b11921b6cbdb862322ae50fc12c414b88d6128457b88a30bde177c4c0897d0d36052c46a82252ea608b4599982b0b5e089a112cb2725de2cca0a5caf70d7a1a6c23584f30db65edc62782bf22ae096454d86cb07721accb934131809a008c0988af716a600943cd93a1153504c6026802305660f041688023009a04c40a58eb905a21a8cbb388d5223602e459585130d3611441e0887f0d7a18cc14c882b0979052e22886bd0d362d044b289690e3202e42db88ed122e01842bc857b01f221ec44288c9003e12f4a63895f0c7e4c7a098c59d2ff50136026814b0eca167401182d1078211ac27f8131289a384470685c5166616ac16883c1164e4bbc11788a282632d4c3a38e0d06a22bda026c14b0eca0b441e0846b009a13fc098846b09fe0f047068e110b3a0b4457d8eb7069602e2098c7650b3a0dd47a48edf0aea2bb457785af22020b4c110404d82961d943b3859d00461d3416883c108d613fc7088e0d0262089400a8245275e0d44568844d0a260cdc118908108da184449180df1aca01321a8c1f30b6e0d2e1178916848b16741e0846b09fe383470882d108a21af475c84b9045e228c0a48597153e05c41658dfb019e088c57342259d72172488041318eca16741ba8f49289a3b7c2ba8221275e0b4c09884e7152108862e280688297008c16884510d7a0f04235814b09fe08841128f49048a0d2c35998b10ed20eb41a880690aea16cc4608a190f0216cc2cf846b09522cbc89185f911f10eb623584ff078243cc2ba806906a31714207434b844a3d243a6834b21e630949b5811d25fa0f7483d434b8b3e2a4a122c6bd044a3d243ea85c131ba236445c82cb04863d244b789c51f9a195412283c3246e41ea122c59f048a171458f424588d6448c2544225844a1e6c3b4931d0d662d0454f941d05960f9424642258ee200940f9879b122e43f4b8082448443052c011822116a61e6c01287690d662a6a110c14b08d613fc011874d05a20f041108349044a08a4111825915361b4c4c786b30942426c2f38fa307720d4485c42258e9611ac27f802305a21af41e0869b09422ccc7018e3f0b5e2c9c2e290f884430dd42358ae331622b3454d82cb31ba235c43c881704424b544e98b3d037a5ef41f284a1003d088654d98dd11aa21fc46b887923da2b8c35e869b044a087c11082590da60ebc3c7898112fa114423585ab097a128459996950b26165c1e9895a859f50fc564428d8e321c4419b82ed180a447c18742458ed24c743598a94839f4c9c8cc91d682fb1af431e857930fe236446b88b9224e1bc4394414b80460b441e0846b02fa052c27f862c82970dd40a5846b0b8a357a0bec2d10b5e2bba0a5cafb0b6e2bdc57d871908a21a6ca508061122e073c46498610c4618aca1f8af280470b441e0846b02fa008c3b4879109fe3ae40a58afb0e8e2bbc6bf810d1c0608ba0e7c3f3045a62c40e78ad282970b44011817d0ed21e4475c86bd0782052c0f989171226221446491ed29f663b4a6383fd045a188c2b5845b25de534499a8b2e845f114435e869b10f6221446488cf09064b3c14684f2829705f401187690f2226444c682d108d613fc75c87250d7a0f0434d894f21f217240d381a50a761604879814b0db613cc21b82cf2761052e46a887f29f60ff42b540238046167416884510d7a0f0434d82450ae2052c11785db115e21ec44288c909064b3c62781a28297052c75c424582963ae40a580230b3a0b4422886bd07821a6c1178245004a07cc48b887b110a0f3c24142458b3a114435e869b131a091443b887d242a21fc46f92cf29f61b6c27980ed034a080ca2287cf13d6165c59b4245845a16743a684510d365a5424183e5048a2d0459b82470c4618945a486cf0e8217e445192ef16564b2451e8468848f1d242ef84510d7a1a6cc3f88d911ae235443491ed224e21fc26e92cf0dd6068c12385f6848b1a6c2ce969507ca114424186bd0bde4c3c311987f11aa21fc96794fb13d21f3c431895e845f052c011859d05a211441e0869b31da235c46a887922361204b4a81f307ca08bc5a08245261d08be4c8859d0d36177c117424580460b440a598ed11aa446c0f9846b09fe0f0412285df0bc238345a096e1169109160a5802305a263b446a911b03e6264434d859d08a20f0446b8879090208be6c08227166d052e011817d05a21af41e0869b08d61e443b5837509fe3d24a26848f093a384470685ab0c460cccc3f88d511c21ef443f87af045a4b3c49f8e42804716740be82d108a21af41e0846b09fe008c578814b15f63514325414b8f221dac7a4848f18a6188c3238af332d61714576402388d613fc2ce817d05a2114435e83c10d36008c3c8876b1e92123c62986230b562bbc3a4814b1146))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6e08813118e019c6e7952719c620040e38d3b2d6e00d40168259025a007408881871a39071e2f285df0606071a138c5e50bc2005c6ac81dd101621840038dc1041b178c2ef8c22802f001c6e08c85064a005c1ab852503b317546e34017864e36bc18f8d93064a001c6e08ce303b220e446280171b66019c6e7985d1a760f0c98140678bc2177c3938205086e190a00bc007063e0c940ec886d19c600f46c98dc1190a17942f185e10bbe0f9421783eb10ce217c42a88070fc2005c69d81af209e0d5c964818300ce024c6dc805308161e7c2a081111b96062468e41d999c6364c6e08c850bc6177c3ec880110c2005c69d919706ae07646118db283b3364c6e083f90a4617f46e396871b9e1d043938976801b08242fd400784e2338c64285e50bc2001c294851f0ba608346e38d931b5e07641e18e79060634ec00681dd05663564c2e8dce801b202c3ec960f1a3a06242e58dca800f36cc0068d931b66001c0ec8c850bca17841068daf07860a9c0b482590bc6177c405880910c220dc4af83eb067e36e421887250abe592c6e741d9990a07dc144400782d214746e3800d1b26001c0f882011aea17ec035c5d71b79001e2ac800d0a3a1454384827119c600f40b482590bc6177c03583eb10c221543f0960f2dce347400381850f6603b4660406b8bca10b421884251b7a373c6dc80af1a5659646ba861719823564ca3829103b23472006c27119c617942f185e10bbe0c7418f8daf1ab20b3c0ee880b101a1f6443087cf2c1e5b9c1f58d1d001a01ac0c2960919810b3e0fa8d75072a374a159cc850bca178428f85d31b260814153c1dd05133564192835684e305a464282d684b332140ac816102be054c6718dc11b26149c682424faa4e269a124c7510a2616044d3932705f609c4a9392fd07f20fd404584170cae1d02123c2f910c909164458758847f3c4c65e422f8b66115c286841a844327140c785c083cb0fcc57a41b5923a0d6cc0d40e7a58a169c1fc89a30f35026e35e870d0d32026c0da89673266242444288c90db61b84311862b07e6039c54b934d15e506e61d58461226906d657d934d153d026e01186bd0e1a1a643a9809b03721b6c46b87ab32660dd43ff81e5288206d20f2d78115a506e6311863303722ba49738af0837318ac31184570d7a1c340dc8259059e51041c2890919ca221415f8661068106e635e870d0d320b143768ce506ea0e140dad7811575039e22b97c307fa5ecc25e409b8e4a1a6457d8ad128820e144848be511920994cbc40238d360f0416886bd0046026c00f80e7036a2d4c59b8afb0e1a168cca5823f12121bec5a441b5a3e62bbc1918ac481cf1af434d8b5516a22cd438c96d5122e232436d862b168e099457c405989722bba00fc09b00460b4435e83c101ce06d42b88581003e16dc2d280590dce4cb200fc74508a21af434d856d165616cc0dc801f265a176c14c8b4907fa1ba44578623266a233c44288c9049106d6073809b00460b441e081b503c9007e22886bd0d3612f42c6888110fe188c43c87ab11aa007c24189cb0eba1b841f28b41049e54a454f41e58ada0794484883b15a1079635e869b11921b6c3118c0e836b039c16883c1036a1a6c2df872100c2460c48b88c9069a080c22886bd110a130407784bd07fe014c43d848112261eac2d280591396007c2bb8f74836b039c16881b512b225542db83a52236100a0dac0e70a2606d20a5c909122e052a0dac2d10046026c8f984510d3611ac75c826b12c22574450840310f6446c484814b8616489a073c023013611ac27f82d10782039c0a5879921f9052e011846b04d5039e5aa87990b3a1d1c706835115f1026e0a5802305a21af41e0869b036a2be404d888110fe21e446a86db189e2a740738b3f0c4a09945a340e788d654a41f2826b2d29026e0a580b1036a039c01182d10d7a0f0404d8b4711fe2ca42e28f131261026e3a084510d96186c1fe84bd0b56026c1539260836b1a6c16886232eca052c058802308d607942e281b483cb2ca446b91ed25de2cd20a5c02305a20f040a581e5013711ac27f85a904d6026c87c41e58162052c2358023036b16a430c409b8b66026a0a5c023078211ac27f814b0b5209ac87e414b8f0a0f04168802308d613fc2e285ab0e8a1a6c2d4826b1c0642e411788a31212366c1df875c8163052c0118b51016216ac16883c103ca09642e28b27044222048f681b4844316ac22886bd097a0ff42029117168907960f285c5164d07963a285ab08a21af434d81e5168a19d420284bd110621fc8de88d5236e0a2437041e58b561b2c2fc88a3036b4a5c599414b8162008c0a585ab05a2114435e83c10d361c340da85a526ee4cb476189090af221ec44288c92d2a12f4bb3833d2bf6257a0a5c5c51652152459a40b1b19e008e0a582d10782008c026813108d613fc0f2976711ae21e4351863308a21a6c110859d090602c404d8b1f05c616ac12340b183ca18cc35e976711b222e446f87ad283a0f9405885c505490896ba98258816316742b8872f0bb616bc0588aee8443052c16883c100460134098846b09fe079435e941d07ca1d3411093270a6e160c16b4221809a1dbc33f81310782052c16880230d7a11ac27f81e5283a0f943518005013601a46888f1e83cb08942a4859f0b5e1a6c110896512d2) (q (ReplayFast.packedGroup 6 0x34857400b80ca002c8578dd70ba2172c2e790a5215a42ac2238e5d0a3a174c051906480cb002c8578099001642bc03285d1214901966eb80a100ca03e407980ed205603a47404065815e157c84e80530ab214ec032800b215e375c2e590ad0a5614a47a090991e420d5c407886d10d621843d4895f03e201b42f7942f1fad02be2af909d001642bc21290990a52172c85640a38e4a05a40228e63000502866eb815f13f24192032c065001642bc2d985b7289a2caa032c00b215e019404cc5cf21550196257800b215e157c84e84b30976429477b8eee802f375c07c80f301da40ac7408eef2c62564c245849b054500362e585cf215a14ac855400b8222003485592db0baa42b407b806503120c747d090970326059c0b08eef013224ac8158017015e42648588041024639f43e7800b0141019600690ab02c24b6c088906503123e840ca8193212e019477789bf013206a45ba892b0ff612bc81589d52162601c3a18a092d6900360c981891f4204447778099021e42740648f41007a0564006831d212e24ac81580a3214a109cb0387cf12f20c7c858800b1ffd0036087909d03123e847778169001a03fa087c14d1bae39840969065021e40ac0c48fa102d204440228195214a425c2eb89bf215a3eec6a4412d887a1ce418f8bf50ba5048e14b80a0819305a46eb82d6801b026483289bf02be163c064892b096a0a5c81590a5001a3ffa090c24302fd044607681931ddd043e777815f03123e8404c892b01ff065484b40b39dde419409180950166000c0af80f9035203243fc829124f23ffc05a8243212a1a8207bc42f0852173c84c909d215e124426484fe81eb044c02780fb050903ae0ab8547213242c4215803b009e03d481580f712be2a0c42f885510d62e4440786090c1618c42578fff01d601ca07bc04f216242642a38157085600ec07b886b112615f431d80f30f5103de07a902b085600ec5c8880f0c12182c3138629095e3ffc9d880ebabba03ac77740f5885600ec07a82030f661ea49d8886110d6257c3138b9081d33bbcb1896010d6a122c12f84930546564a071c2a12f31028618f8ffe80e31f6c2a58c3f09ae2752035cdd7024e047409085172cd5017e07b942280874b9c02183f900a21c0429a844b0d061ab4a8b845f0cb657842c4806701225f6407f84e52ede5932028c06b010a0234021800f0b4e1ab41fc951725ce44f4257846b03623854028802d0cb64574af097d900be124c042802d22ba21943cc8dda80d7010c35683f92a2e4b9c89e845f00ce5f64b00976f1c2a4254372802d0daa4574a8f890f2bc25934271822d00d644f484a92e70c6a49da035d4490e6a000c0928473032a569c03c4067889213f40484043801e14ac2d386ad07f2545c973913d08d6010c22484fd09320544048814f02ca385484a80670ea234041cb98bd1bba37146cb8d5d1b6e348464e81f7085e0902033d13d25ce18d4292835680a3117c3a786d10d49010e35683f92a2e44f4bec8a7f003b0214746915c801f1ab41fc845f095648d4083915d005a5c4a003c0071a0a0144671810f001e370402180e30fca001c6828051144a338a007c06b00ce33040078db3130e0072035c01d00ce33040388db9000e34140288ce30bc6178425784d11b96153420688750fda23a2033c5e30bca001c682805119c6043c033804f00d6326404a87a10fca56aa038c00f1b660f6400e96191b9614a42e58dc680d7003c6d995470039014600780511b65010e29d801d001e36cc00380431a09019e0078db3007a338c028c52d1b8214bc0ec40438a86151c6e58a451b71007600e806b1b8d00760338dc1001e14a46d9400f8bc6177c00e800f18463702007c00f19c6001cad38d04801f00742f185df001e373c21883ea801f00742f185df07d601c421684251b7a36e40078cc10206133467a400f82da02bc6ba844b000e3414021851b19a2364c0078d58808717942f081071932010c6ac829112ae076a021c617121e1ccc6e9401d8086338c00e8dc1190a17b2021c85f0fc6001cad58d04803b217c00e8d1d008632640ec80a12866019a021c0430b9e372a021c85f003a347443187c324fa06346609639095e17646de966508d613fa00ec7e3000e341412c93f6802f08540214007800e370400b8d59003a059c02881f903ea373c6ba80af00cf17646de40518222338c01e80671b66007400b8d5900a2001c6e082590bca17840ee881101d208440968d75008627846de404388820424021412d803a03a410885e50bc2005c6ac81dd10121fdc0888ce3007a019c6d9831d1b5e01440038dc104b25b246de84410086041c1e29977193103a62f285e1002e35640ee880b1002019c6d9801d02ce001c6e085df1a7622ec12180e9086610dc6de8dcf015e08646ba8ecd049a3262074c5e50bc2005c6ac81dd101620042ef8d3b117600740888813118e2044671803d00ce36cc0b3805104b21ed407487551b9e190c3208725059a5e946ba411180ce36cc00e8319190a131a033c01d063a36bc0b380171ab2001c6e085e50bc617842ef842f04e207e40fa8dcf1aea0fac433885f102221ac0ef829719822f6c21f8db9081615040c98dca803b005c6ac80071b8217942f08d9303ee07744058861003a08346d9401d9b26005c6ac81f70bca17840ee880b0fb2) (ReplayFast.packedGroup 6 0x4d6408888b10d8205c49e88ad7104e01a2096c123045a1dc456d8b3305e60e9c38c870d25e6241c48088b922365c2459782472479048e3b886c702462b6c59987190e1a4bcc480911b0b761dda091c6c70b62044457181230dce63fc8b441238d8e04449a58113af422c9a088c70d1ade2fa2087ca9315362a249ac97a11521041e89e8b2c81ff169c5a685a7153a009457c40e18d765e8465d994d0585037e2d380df166a2a742ce80e10cb2244c89b94bd00fd03862d380df073e2be206fc0df0b3a038404085b101be0d242d3859d0cf60d24078806901f6240488d891d045a631c57540fba7b2214c54c40f18e4214349a289010eba197c331932281c31dc45498b11070217749ec89012236631c5d78865247a2cba06fc5a70b3a037c549860515dd037e1a4867b01c101fe06f8ac1158a01fc5688acb01f203c456740f99596037c0118abf115203a403f80f380260e3a074c0e901e62b3c2d380fa81e72b14565807f15a2037c56080f18d3247c2074c0df157e008c56540df81be2aec56280f3158601fc56880f10b3a03a411680f9159e169c55f845326461b044738ac881f3037c55d807f15a22b142d880f315861434078859d0e424d14480875326ae16a40d68ac681d3037c55d807f15a22b142d880f315861434078859d0e424d1448086c726466094331845302e22afc2d38acf0eba0dd490640df80fe2b4456280df01d22b3a06fc0df157e169c07840df81e21674562807f15a203cc561845326461b1c36080de81e7170c07940f7a6a2010a079c14d327e2b2407997a1157503ce03f8ad1158a16c491e891710461b04078859d318e08b41d181b502e2066c06693e7157a0b1456540f181f22aec56580fb159e03c437380f281e32b2c03f8ad101f22aec07d8acf158a16c42d0814b119203c455f86990d7603dc4d040fb959601fc5688abd004a62c454340f9959601fc56886bb158a03e45678abd03e600941cf8917150e03ec27b859f12a6070ca438ac681f701fc1ea40f980fe2b445628acb0b621aec34c80f10b422afc0a588c901e603de3898e97158d03ce56285a100fe2b442d8934b13422b0c38f85c3327e2b22075c1f3238265ba074c081157901fe562801fadca03ac03f8acd0f222b3c2d08acb01d22b0c560801f12d6629c38988a3158e232475092e680ff2b2c074800515861d3c2ba80f30b3a5b94560802309ea1a8c55f8ac71c6e44f41fc8ac50a6214e452f8517090a2b2465086cb016601fc0d787f281e703a456196e515823afc56240ed8ffe002a075c0eb2dca2b02075cacb095e008c55f80e9158613d42d983b7119a2b1456484570e461c1c184862325ce2b1a074d93b157a5b942e280eb159e1e740748f130d9624c2075cacb0b8a5b940118533157d03a62e2920b15765d4c116892f12660d5456540df8d5e2b22028c45f25ce44f40f086a50d9a0142064cb0b00462d3205ac2290df24f9a059c6212de21872057c8ef014502b62cf81c281470b8400180a1845a0fcc21181e481332c1c2cf8b30812f27b4362810504f902560aa89f081070ecc06f4073815a020a036c2430df901ae3a882fa80cb1d2c472405f8e963912022c5b91ca500ae01586788083631c1e3403b8b0e1624048401f803e2afa010c34f193d005e3b2936a801b11d402f400b801a3d0400595a71f010036010800d007642ac296852b213242b42eb90a5020e005c21884252162273c84e4017807642ac0b680210a5642b42eb90a5020e111c04881f10a5a4264020800d002e002c7c08153009e1edc03987cf10aa0114235965f07ce42741e89618808b00ec855852b215a175c8528447001a005c0109631171e54d47778a571f4100ee01d90990a5e1754856403b8ae2003400b802107ca00ec8158105008a0194832816b00d614fc96d406ba16207fc0fc8fd7209e3ffa00bc0fb01da429477784d1002d019601081051bae08140fe81f721623f5c7ff8269035e18542f49174807703e4022820100764192022c5710042002c7c08153009e57143f485d525b642b4b528fa12a76044c21d9437213900ee03592fc804300340058f8102a6013c740803b01e60114295852f0a4a42ac84c842f25b601947d08113012e01b404a800310b24194010909d286e1f943f487e324f257143fb80b5058e06a2010c0032d8a008410181f52162185c7ff402180163e046eb802108da250204ac06d008a14ac96d90ab0a5e42642178e8101e600340058f8102a6013c08480950a8e4274264843b13aa10643e6850121620f44832846b040a396a04ac06d1d0201947d0809700163e040898bd70fca1fc40bb834900d101b674080651f42025c0058f81008a14ac855852f213210bc0798153009e14ec5eb87e50fd21fb43f192792b8a226c3fb80b50afa06a43928339058e4194815816b246d0196022852b25b614bc84c90ab1d0200340058f8102a60634777809500ca063c84b892b205604244ea80eb22e24272032c00b1f021324b4084af099258e46fb909c808b42b4270876d001a05b42968521213242b42eb90a51d0211ec0058f81008a3e8408980970ebe1f0c3df87e710c61fbc5eb965f02f214ec84e85a109922e8c0028b4c808b03cc0058f8102a6375c0c68eef2cca1f0c93c88630ff2597c0d4909d1fd6156cb6280452dd2250418a80b2801b))) (q (ReplayFast.packedGroup 6 0x663918018835b0e7447541a98d7a5fd20cdc1bb0459061e34f8b3a82ff1a1c05295dd04fd05e602c816682ef1b4c8e2416fa0220efc1e2900e82db13fca218489054505ae0b787392c9505a62cf84530d760d720b3cb0100462cc20b2c4771f2e0a5c76041619dce3ab41818ece82bf2194b72815d8b6612520adc0470b51055e59d81f315e10556545839f1511054e4ca822c81db0e4c0764151aa1611a42c0844504ee4ac20a5c0130c9d020e041894b222e08e411e82f7148d03be34c84570d7a16bc42184f509e6629c26084bd0bb6080c077842b1ed1043e229859f09ee5eac0a440f59c960c0c72f40bb88ee3e6a03dc07b0b96132a00ac01518aa16b462840158b6616bc632400f9532003c54f8059002a02ec54786bd09ea03d454a810f07ca507454d814b31b62a720a5ca950b421c4c5bb8d690c46644c1b2410f951e0164023810f153a168438998d112d615c49938a90821f003c54f8047258a22a43c88f4915364c9c3518a9081eb02ec5478015001e2a7c02c804707f24b9c89e862301be118c08788a901ea021465091630949043e54e8ba90b42210c14c88d70ae247b499398a7152103d61fc86ad2a2e44f44548f491c91037e97383f90d5a4874255844928b902ee007810e803b47ec0514015801e2a7c02c85af2f9d003e02c85b115320164023800f153a2ea400a801d153603dc8f88a8e803b4b9c31183f90d761c64c13870d122e245446488b90db61ca499c84ed0ae2145c2528539003a04da00aca99001e2a7454a80151536057403f4015952a003c54e871315322ea402c93490b4247c454889a1151e144c2c0871f29fe2a5a007c00f152a02ec023805915324b14454800f002a2a5406f8a9b135264241f293271849037e45486b10e9a2a2c54c8c4b0ee20164023838f01be2a4412489a70ad62a3c0a5811d25fa1d04309845709ea155a06fca9903e6245c464929918962a5402380df152e0d9453494a300b62a3c1f284ed2469037e54c81f3122e232435d836104ca13d45474015952a15c400a990915222a6cc6c87210e6e2454446922b02720e3c1d493ca81771c5c03f400f801e2a5c9a88a9b01761c4403f40bb9532003c54b935115364b9c311940307ba2a2a007d2e70c4644f41fc92c5008e18240078fd5151e4c9c5348a9080eb0e2c606406d8272423a02cc06d166a04b459b80591666011c5498b3101762c7c2ba88a91e9238dc577807f0e221bd4b8b8b2d165e44f403a86cb0167425405940bb91523d24577932707f201fc37a8b2c80db04b459b805916662cc4549806d163e144c05d8909253201fc6f980f5165902ee619807e80db2cc402c8b330e1a2a4c03688f30f5627bc577405996622a4c02c80df166d016602c92c515262bbc05d800b092e028a0a5c24f039d01665498b3102962c4402c86bd0f222bbc59a80bb059613d4672814f8e2a01fa0a5c12d2dca2cda096cb311526037e0128aee81770dd41c388a9166901b68fe86030c464b9c596404780da2a4c05d8b370b4e2cd44b0859d15de22f41c38909103601fc1cc812315b6088c0238b31165a37944e9406d81be169c1cc806d024706e4105406d8b4e0e6403689670f32002a07ac3f9227a06cc2c5406d81be169c05d8b5507322a740368af900fe5b941d882df16365464bb78b4d03a62cfc16584f52ce607048698fce81bf02ec2d3859d01be2d5407a806902462d44b728b1b1d7e2d32091c0bb0b4e037c5aa80f500d22b9454e82230b3a5b9458d98a711462d3422b874917521af4c058a43167e4d445a340f58b4e037c05d8b5501ea5b9458d40f59bba169c06f80bb16aa16bc29d83970b8a05347858f7f1cce3cf206fc0bb0b4e167406f8123025a03d461c8a9f16a62c743538223278e52fc48086f707f62d3a07ac12d0246037c2ce814f0d4e0e040a880690b5a055438693c70e3a216c2ba814b120e240448585cd129a223445c9215086a48ac396956304c2054c19c80f482ab01a44c28b1882a3088c1c086a70a265d4c11681511af62c620a8d753045a171438693c71212241c461995111725f5c35b86cb162a296458b414f825a048c06f8a9b151e1c340a58a91029e2a620a5c70d10b6285c31192e7170904b609689ad0295053e0ad82248297048c06f87490176169c2ce8c39153e2c74353822308ae2d3c35e93d9055652fa096c12301be169c2ce846b00d2143409689091202206c464921509ba234c54786730cc619ac22e8381129a25445478aeb034a642c58b82cb13a65394bfa971b03fe13e4a0b412d8cf603ea091c0df0176169c2ce8a8915ce2b5c0918069314e229448588bd15a5048e22b8a8915760e249c283971212001c44b822481bf037c05d80fe81bf167405d80df021e0e04b728b53278e07bc4848b2b2532144c2e198f5008665ec5a0939b00fd037e05d80df021f5b9454f40df8176037c07fd6e515cd037e2ce80bb01ee037c38989f72dca2644023807e81bf5b945a040bb81fe037c2ce80bb15b62a4cbd08b1f021e29dc598410f870e2bba05dc0bb0ee2169c3cc80a2817702ec07f80df0b3a043c54486a723e22b5c07b8add0e264d2c088d8c700d1043e07f85b10b3a5e845c983a706ea03840788b24817703fc06f859d021e048c116812d0b62044457193d102e202ec5a541118d4e47c42d887190e1a) (q (ReplayFast.packedGroup 6 0x5f94579804500d101b6a698aeb314e2bb42e28bef126101961ba93a11bb901560088af6807f004457b879105b20072008c711002200fc02a8af515a65b945778aeb038616bc22b8dfb02e222a41b1800115da1c742ba950d260a070202ac01100ca5b9402a8337007e1c9405b8b11162e1c1458780050aea057403697c7151e48e41c182cb03fe408a036c01100ca1c74891857511e221c4036922a816f12bc03297a1016e05742d78b1e816f0194bd082f300225f1c25783b1066e1c4405b832b09d204e405c871d224615d44788871245605e205cc1d7164a0b8cb8e822d03da2c8a05bc0652f420044be384af07621c94ac2958909be48e428380b705c608b46fd9755031a05da05bc01100ca0ec4891857511e647b405b84f51662115c2b1950c816f42dc1e2904480cb015419b803f00221c443928ae100ca01a400291230aea23e447d88c90f5a02e456b80230d7a13d42d986a326323b5c56a97f515ba2b7c2ce86b115121b2ca1d8279016e5614ac495e30a0e00c406184a505ce1dd42fe8f1c816f41e484180710f0a31a2032c03f15c2004412b9753045a171439284af03f1015601f801100aa2b84a2681f50b8e17143598adb15ae01a43b4859d1d7d01569d780ae807f00441a496e500aa02dc101803f00d21c44575857526322bca01fc12f04061a7405b80550022090cb72837d04460bb43a587110c121b2c01f89fb13fe301c60a86bd09ea16bc22b86ef02fa305cc4c862330fe235c46a9137224e21fc1ac85e30bca12f40ba8173305e102a01fc203007e0044365812f0d3a1c9402a82432dca1c4460481bf3132188cc8d403f8aea1c7400886cb0c1202dc002812f0d3a015412196e506fa0bb43a587110b5a1434032862f0cde178c2f286670ce205d40b9820527fe154c1fe97c30c42188c84a91fd1a9623e401f88c90f4261fc36d886d09f21022102c88f10e2221447887290c46186cc4c83fd30ae302a032c50d0aea1c74176874b0e22238c44893ff07fa5f0c31180648407015457a41f98a6607e20ffc59d03fe5614ac492390a0e3f320ffd0150bae434c83c41b1880a3152059d13d2ede02ca097c0b700aa0d24545806915ea15d438e82ed06921c4405c8aeb03861a8c2d381c115e206c4479882f0be902e6b728010816f004402a85c515ea14ccb7281c280ab0ddc19b82ed00221c4402a80b70e3a15d489188f311e244dc41788712bf20c3c11697552b4e16ac9158b30816f0d2400880690b8a00041db814d05ee104202ac0112dca0ddc38882ed066e0d2400897bb045a5d4c034912311e620bc18681bd061e04ac47888710aea1c740028725016e057402a850d227a06fa05bc0230e4a13fc8ad8afd21ee41e484f93192b0a1d945828f37222d0156ad385508023004438c80b72f42053402a80b9122e24544898885117244dcc7191210c4615c40978083273e08b40ee8eb911fa264c3638ad723ae115c1fe84bd09ea2b82097c0110e32015405b80b9122a22e489085790ae2638c3118831122e230c489814d2f4204bc36098f30c4e18c40ff8add0a26475c9878ba70ad107fe1bb81a7051904be19b87190e222cbc4b88adf0db20bb41bb8847140e0c3c0d381ff060102e6bd087192ffe08b417c808305364eca02ac0b70022144c57785b10e321c4402a8af30d8248f448b8915118622e405c860d10561ca205cc05515e618ac57a4055802202dcbd0872515a61c64041822d136a0dd402a8ddc816f1c94008871110ca02dc5778aed01722bcc0978aeb31c2649c6bf412f8aea1c645d786cd045a1b1c5f48903122a0ff498a40b98aea2bbc38c8a711272189c48c862315e209849738d7e816f219400886c900221c642ba9123025e23c488d88712ffe02e49d9923d045a0e6c05b8b1115ae2c542868e12816f004438c912311e2446cbff822d175e2cbc36c80b71dc62c1202fd5f90459004657d8725324e2c341018623166e02dc595894f08a65e84573801116921984041822d2bf20fa442586f3114a4bb2008d7a115ce0cdc59b87110bc21c6c02f872b07d2144428788f911e608b446191ed105e0be4c638597256a2c740ba86c30022183a101cafb166e1c94c938b0d016e2cac289874d2f4211a44f98ae705ee080c102820d045a258c0988b4e841b2d2438d8afb066e1c94388847107d206f48e4997a840b2cacbd0943f089a2d3a101cafb166e02dc59597a115ce253c3a48337153e0e0c354838f04465f14003822d0106631c5a48b1d260e1b0c2778b41311e2342100c71d0a1a20120e0d4c90e525304578407182121d3403896871a3247220dfc1bf15b65cec0e041fd8f36002a0e0cb3315de07f459683370e322a4c1b681c083fb2bbc0fe8c6f18ea1e6c63986f5275e2e0a0fecaef2f8e2cb45998a930dea2cc20dfcb2d15de2ccc0fe839d037e5b94598822d16225d4c3518b1e83fb07f457781bf966e0cdc38b8719108e00fc4b081bf0c6611ba0fecaef066e2cc4bdd8633045a5d4c1dc8005163e15d483496fd218907e60da80231a4a2ba20fac38f1bba002a0f7c025162d078617687de83bf009454841dd874208b20edc38300fd07660968b3683a72cc40128a92838f008c0dc41c380462ba20e0c22d260e1f04a5641b9961a2ba40128a8c836b008c58441b3880a2c5a0d8c375287637720d7d11d0ef5) (ReplayFast.packedGroup 6 0x6540b18c2b00ba13c471e40498092288c2168e391c6638c404a8e3480933b9476582ff1dd9006e02f80170b9212bc4328009001a1cdc39985890b0e1acc3b78529025e08b401f874d0a3a0d5c2f6801b010e065c05b8321009217ca05bc24304c6413c1b381630261021e0b783c907860f3480f401b807e1acc004876f0a5200343a685ed0e6e10e4399801b00be005c2e484af10ca16242c3812f045a54a428e83571152136413e8281209e50bca9d80871e623b7433c80c509b6024c3ab8ed302760654792911f016d04ee788821b0f9e0344098c049111104be01f805f002e1acc11887c9188209f42e4904f3091042e6ef83cd1fb503d647e8ad481bb2d3c47e8ae0807b017c009400d80be005c01e85c9095e01fc01f8009275e24a4295859d2742219435982430e9a169c2c485870a5203740d281a7025e04c4136825d0f921ec426c822d021603d40b18f051d623b140068efa8217042c27d4131800630d41e68487032e3e7c77587cb2c1d04be257824304ce09cc13a80032a4a0f340b18e7a81bb00249d789290a3a161c02f8017007a17243a683ed08da174c06e8198807b01fc01f93af125214ac9d0801700be21943a68faf1eba05640d3803d022e25e4888851d0a52583c1ab90df0fb210c4ce283172019045e08b82671399017e0048791258a002403f803f002e0b64034812f16622c1c57092ef114e49443de805e825f002416c8791125201fc01f859d097e513419985ab08fe042eb6f8ad515b624ec49b822681870144599407180a22c22004c00900e201fc00880bdadca042a038c07100a22bda038c07102e201440048017164e2ccc2508b5314420e6c1cf96f515c501c6004801700e237c4034808b00fe00445998b0915c6266c5a9408b807e2af2038c071001201fc00885c7021501c600480171be201a4045837500fe004401f8b3316122b8c28692ef0776229c5a992512bf208b4038810a8117005c0048d630d663a746f8801700d2022c3b9943b0b3a0024b72810b093e059c2ba889d0a1a221c58b408b802e37c40af806880e30ee4072819e80130024028c01100fd00260288b1900122d4c00b874d0b4e62c45a58ae3000a38dc038822d131e118c4cc850911e901c627a807f15ee0e7416281910d2e0edc59e89c500e206b2028c00916a62bdc3a686d10d12135c0ea8ae3045a01fc2d388a900a2030c59e8b4b09da1a5c0c84009802e2c9c59985ad15ee1d340048b1909ae08b49cb8913226e3bcc4bd4009802e092c3b88b33164e143457b98e12306167448a98b1258a01fc57189c1073e2cf400494a71689005e121807f002200fcbd0812f02623ae400b8b5315c62c641bb839f3262503c8f58913226e325c3329927166626044be8b09094218e200bc581002e169c09d813102821c24491801700fe00fc3a6813f0eca127c05e8741088a57842428ea91e62022c04283b305cd02f609797a1026205043848923027e127c00b876502760bdc0a68ea300fe00fc359874d066611b41a292fd1e864b241ec9199017a187c0228281045a077415f96db15cd04fe098874d02a24b2a09dc13109fe169c00bc1310d661d343b4943b0b0204ec6508485002d04ee09881410e12160449182f705ea0534359874d02761e343f980bf07b2141209dc1cf134e04fc97e94d48263170c75197a1025e01fc01f801116a62ccc57185b111fa24d2097d6e50b8a5e8403f803f002205041758d8f2ea608b403f8ae316962c641bb86bd058a08ac0e54121873e004c570410f96622edc5a7410d80262d3a085c1b5169503ce58e8b49080a2caa070c22306f21d2c35e84f505965fd434e88d7226e205cbce936106a65c6c228845508b20bc4177979b0ebd02ee5928b2b03be2bb205cd6e5169d02de0b280ba8107168400c406d8e9a090c1c6807f02ae2b740088913073e44dcafc822d00da135c58180ad165901b63b8813100262c0a02dd11710fe610a025c6b92d16012a00ec05b31b600740368bf70f22020c01f406d8f2201b401f40838486066c0dd82c1027500763c88243003901b6477812080b70d243c8824303e901569228002808b2ebc04185c8807f004457b804515ea00fc2d381c2807f011401f8afb15de2bd42ce86bb0b4e2ba4622816908a61a6c0878af102924c8c1f288c915da578402d85810a26549c20b8af2808b2bbc57a803f15f61d340228d7f0d6222a402a98b11bf60d8c545817108d22bb4c2781fb116a113c22b869315d61b340288af3191a2bc202ac8a9007e03cc57a4045808a00fc57d8aef0b622bd435d8e1d00aa2b4c176806d02162bb4390850d26464d14037866308a6235438b8ae91d2e2bc2036cafb0d762bac0e18457021a004cc2c8a8a80ab00fc57d8aef15ea0ea4070404595de011402a8dfb007e2bec2d88af515a60bb40368a8b16c20e3c0e2876f2d0e08b433b867f15e20eccb978fd080db2bec2d886bb28760dd40e2822d0026070c38785c326462bb202ac045007e2bd46bf8dfb029501165778af5007e2bec3a68171008a35fc454837501e662c41b18a8b08d22bb42e481fb309e3b8c0288673102a079496a8af0808b2bec57a865d15da170c0e186b10ede5e84079403f8e9a00fc02a8791125216744938ad315de0bb4a6987bd15d608b4114806500da228c4538885118649441a9839b119a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc20880311b59018e86583c5000500f63a686b300520e3400698bd009a00cc01e8063324a287a031c26d05ba0b6c1c68027001a458402680090d661d3408f85e70076018c4f285030b81018e3b285a709fe314a014c04d004e08c400680090d661d343b7876b1e0e049c39a91af2ed60a0c5f8841106320ef404e4027801a017c00b802700c617240c7983f08ca0b7c014406380fe003401383b31e0e018c0c2800904621acc01f808705b65bd472c814305061f2422181d080c7009c1d986b30ede017c00b874d03426044626807f007e021c0b68d9d1152127a013c287001a017c00b86b304861d341c6886500fe009c13682670052018c0c582ad0bce04640324063871a009c014826704da01fc02f801710ca0a1c1218063055e0684a93806599b2068c0b04063801a1acc3a68668807b1b54072846700c500a6006805f002e1acc3a685c90daa19a2013c00d0462017c00b86b30e9a009c2e484d9031e614a013c01700fe00fc02f886507662e6a010cb3711fa2b6a006c05f002e01fc01f886500520e6c00680211be201a4390877b122647b489b865300924bbc4c9402180be005c01085c900fe1d3426b822d1be2004c049400d80be005c01085c90172004c02f801700421724006807f005200f405c86b30ede167459b8b2b073600fc6f88b0d15ce009c977845309ee08b445188a7112a4944336403d80be005c2e48b2b032a1d341ba838d007a1d9405c8027045a135cc1f8b0d098a13544a784f71f16159476f403d80be0e34573803d258a2c3201ec05f002e2cac59b803f25de229c92895f90ca5008603f803d275e24a42ce8017001a314c03293a10042017c432803f0486045c7ae8faf034e583c3ee87c52b9238bc24c96311b1100f66f8807f001a0084014839b007a0bb401f8377034e005c034805f10ca090c0368b370a1a01bc2e08c5d0a72551c04a85d5129e2dbc6868f56812b3d645ee8b992c1d01be02f8b4f166e090c2ce87650b4e1f7c79e8ebb161a583c276869b1732461a036c39b007e00f402f801710ca23f4329403d801200fc02f872504862b6c5738ae1015a00f2014c02100fe00340048da30052067c0368031802e01a402f8865007e01bc2e08115128e1d944ca8ebb045a0ddc18382fd00622b6c57380d915bd01be00b806900be219401f8401012a21bc8618f45216616743b285450a7a424c1bb830705fa2b6c0378ae6812b017c4ca822d01ca13fc090810c80db067c6298103033a1cec39f92c30a7d00a66d1802900fd013602f80170fd61722014c05f002e17240148009002e017c432803f0e4a090c4ca8093004e23f456d80ad07a9009e01f805f15ce06ac1ea402180be005c03f8865007e1acc3a695270042009c9ea819d0332337c2e480cd09b208b410e899501260b14b478821104644dc48b95f9272e2b9a013c0210d661dbc02f801700fe219401f874d241a0ecc37f8485045a22a49db809318b2012427b8f308043017c00b86b30e9a00842e480270992133c262846706d208cc08e8485036e3162013c38d00121d3401389271251009e02f8017071a01fca93800d0eca009c66f81531389009e1d9803f0e9a08b404982c51f9a4edc2424021871a003401085c10eca314a010c07f2a4e067402f874d076608b4049801318b2121200dd6c319b9003603f801700be21942b8803f00360dd41c68069001a008402684f70d36009c3908061058a00a63f5822c804f005c02f8865166e253cc434021802e01a402f8094801b006c1c68375001200343998021160e4b9c05b4021802e006c1c6806900be008428680131601008600b801b071a00841398267007e0024006873300be21942b8802700da1944973803b009208b4bbb802909fd009e00b806901ba00fc02f88650e9a00f406889c12fc608b2010c01700360e34034800d06ea00243a6803f0e66017c43285710d6618040108027016e031403680dd01a200f601e8ad481bb017c3908013161901b602f806d16810346176874b0bbe1c5c1eb88e3122a2244c6c854f161a0ff426b933501e50316006800900360dd41c687330d66180401380b7002e01a4286803d160102de00b8069007e017c5a78b31160e2b8459d87210242143428c4027802e006c1c6806906ea00fc02f8027012b2d3c598889f15c1009e0048587001a162401087c90d6608c413f846b1d1658c476e87330c021cdc516828700361d943a685ed007e005c02f88650486013427b810b307e614c5f68f27032a1354b0d80271ea228cc15a936f1e5d008600d838d007e005c02f88650ae208b44ca80930026012401084f70356330c5734093807e005c02f886501b900860108098809303d458640218356167c56d401b801200343a685ed007e161c2c487330e6e005c02f88650d661dbc454851d0a520d5ca948df1025e006c620898301263674644958706ee13dc570401b80be37c400b88650012003439b87330b12161c359876f0a5204bc11689952a521d3428e8357115217b400d80932dde0084190803f034a06540cb8eb32cd60122049c20f285d012602f80170b920b940cb81951152260c257803f0d661d340d3804906d2136c3eb8093258e09a48d98f191e3607c43ab87b70f721f3c3ee80d102663a9419d8ea68093065c0ca824304be096c78d809500920cd46f78ec6812b) (q (ReplayFast.packedGroup 6 0xc60048b43004a2a5a015c3c5208100a60138051001a14ec004879116962ccc54d80050052143434e82cb16125b9458c84f309ea1af422b88d711aa47b443f85930b3612f42ce8171080a38dc6fd8b4515c65bcc1ce822c804f14ec0af40178a76009c00b800d07361e6c00486550056011c17088650e9a01fc242838f1bba00c466f8033006e3aec2518395041e322201bc14700fe002402382e107361d342e4804503261b543d2970505ca33bc8da841d25be00bc1ef8319108a547c75489bd04f60f0c77c8020806700244549244806300243cd8655005637741c7874d090a011c1708033317a049c01b96cd047a029c01885c9008a1b54b718073083a0824b9189a48063002417080411912434c39b8eba80570024170874d05e62e4c105823b27a21d8c3b2802b06520cc439b999b03121702015c2a903ce0f841b44027802e00341cd80090f220b8403e802705e64f4491c9746804f002400b87912dca01445a58b3315362b8c58c869d0e920de411184570d7a13d40d488d7224e0e3c0034017801a0e6c00b87890012009c9629244804f0024170853b004e003400b802b0736039427286912dc600240f3883f080e07d2015c865004e00ac00482e1073613540248413006200f40c493d103e90126023800905c22ebc20e404780125afa01ec02700120b845d791b50e9a078c1978cdf05d262bc14f808906d21074358803300422e4c3b38dbe80630024170821505d2022420e83df0062337c1058032806300240c48319276a07d2015c00905c20e6c1e1981101ca422cccd831f0516138a013c865001217248699101258a127a00bc00905c200341cd853b0da61b3c36a96bf055e1724869841f096e067c0638b11163a2c5c0b8875a801b002400b8aef001a074c59b400d802e00343c880c2801b005c006800926e21e1a00bc00d0a76022c00b80270f2200ac0188051169500c63c88009000a00c461280470596200c45486b100120b8402489c480631e44004805115360b2c81781db21221d94b7290d3138900ae00b80270f2201c42d692ef0b3e48544558029169615d42ed96e5197100a6b7280b0804f022c28685ad001a002401380210ef24bbc229859f1146229443d88c90efe2d3c54f81a509ee0b2cbdb98dd038e321c8c397f508fa08b4072862308621ae41f28b49261e58445a091750c6e17c40698ec88043002401040278a1a16b400680090e9a11ac35880290e421dfc45288910062013c2b885770ae6009c454803d1006175417089c510de638446982872e46434c08484d1089e07c436a802b18d900f60048029009e14343bf846b01161c842d6877b004e00f400780250ae615dc2b88913226e2244018800d0a76028416482c1058e1ea493e85d5009a21bcc70819301aa3bc2027c0290e4216b43bd8913226e14343bf88910116003429d8009245604e4007802511520dd4027804d0141013e01281390ef6244c89b8917104606bc199804d045a1b1cca4929e809b1ac40048cdf02e24ee42b78a01162d00a600b808b0b5a003429d8009169e2a7c1658029169e1ac43cd800911520134819902f0b921ccc0739035168218945a48361071d01364548009008e1ac43a682e1009a01ec2e486d50aba5d32026c00905c222a43588049a1a628041c7402980122a7c0458b4f0596005c3cd800d0ae2011c4018ca51389005e9628013001200840458013001a002497788a50efe2d3c54f84f70596015485f4013801202ba006c08b002600343bf88a525de002401f8029001a004c3bf88a525de009458386b10ede0dd428687210b6a1dec48b881b007a244c89b88910062012400b86630ce6009400493b915c20d4c0b982ef07660fbc05087bf0ebe0952024c00d0ee2004c3bf88a525de009458392c50f361c9401486b10ede0dd439085b50ef6244c89b88912a1a234c0b88dfb15c2088c64b8173076608b44888c670baa07dcb36922a807f003c546403d8012248401289748063014c027855480530034009877f114a4bbc013c7710012011c010c1b9160d004e00680090259003600683b7166d003600683b715f6002454f83b3045a0b0410f8991131a16b43a4853b00262d3c17086bf0d3a033c1d48ae7313e03840108d87204e1d94829859113ce507c05a4021858206540cb80211ee2017476d402180120e3a009c00908f100361db800d0b3e2c34454801315ce005e1af8dfa8027167c58688a906ea002454f8afb0a1a16b49b0822310924684464866b01962d3a006c50d0b5a00242ca88a724a200341db8afb153e4d84573400d875614341d3822d021e0d2428685ad0b2a228c4648823103614ec00482870d7e0284170829d001a0eac57d898d153e089c05197f5037213b41a188a8801b00247bd9053008e0ec40e34009802e017c009838d001a0084454800880431cf4009400d8d922caa004c027001208b4010805f001a2cdc5988b010e420b1427b869b00c100360138009045a008400998b10b3a0d24006817100be1434510810f132226341138b0c804f00340b8805f002e2ba45768aef15f6027c57a4021802e017c4324013802e0034004817100be219403f803f00d208b401089950126009c2cf80130091009e28688db15ce0ddc0f0400987660134013800d00be002400b874d00520e348b0886500fe00fc01e8063024e) (ReplayFast.packedGroup 6 0x16848f687ab317e1372023cf090bb23c1201fc03f00d100a634c8697005100fe003803f15f601240258aef15ea608c05c8912807f001cb728aeb007e001c0258af50d322bbc03e8984807f0124003c03f00a2009c025807d000e00fc023805300fe1c44176874b00b60804034405b808e016c03285c500b7011c02f800c808f003402e83b70096011c034805b007e014401e963f008a16bc27a97530b8a08b485d82c5288640ca02dc39d0449011e01f804b007a5b9404580450b6613d435e805108ae026c0148697010208b404e80470142188c36d805b11a9028601e96e5008a16cc27a805108ae022c04d8029013a011c0408924813b1c8c184409ba5ce191c31180b48103177c34b8d8080f71a640c3403f8102012c04e803f1cda0e7c0f980a1122500fe05b809d009601741bd800b0d3200fc0758853131a264459b89091202242c1aa8885119248543d6807b163a13d404d407b845a090c26b86d501ca335c0d18cb100f60ecc9c840b7813a012c34c837b00da03ac4c68991166e2c341aa802306de044411640a1937601fa04ec09d007e012cb7280a10b3a16844ae896116220d5435e84f5045a5d4c034800502ba02dc44080b98f5659f403f40b78e9e1b4c1ed8463089e0ee411884bd09820ff420280cd165e0af404a80db03d25f0c1f182a1026a1f42050d6e50d3200fc025837b10a62424480882311924854050822d058a1ff4279894c8143232444296e50e9e08c41dc86d32ea60f6c034844f02ba234c58886bd09ea210c26184bd0c464cf4597409d8ee2012c1bd806d10a62424480890b110a232490a87ad2dca0044011816722b625144a4809b813603ba040c04b013a020459896e5135a2c5c034814f045d02065a78081166100fe05c80b70056012c1bd80a12ea6012c1bd802b017201a4b7280bb000a008c0048059007e0b2c81290d30c99028611680a105c25d8205dc0b900960decb728a99162e1a9c4c28b30817301740fa40b783ea01740fa839b0056012c3c283b506f608b405082e1204e02dc9cc807e816f494448685cb01f502d63838046814f187c69a404b8096029c07f404b814e2b9c570804b15ae2b6c0a78699142e004c1128068814f012c5708699016a2b8c0538ad723e22b6a05ac04b0e1a02da053c04b016a2b7c38f8adb014e241456a40b581722b7435d804b26a2191c56a939f016a01a205cc0b915b5029e0258adb0b4216c45708e9f15c602e456e86ad07f232fc56f871f00fe1c5405340b9809616842d88e9f15c61c4c9a4885d00d102de38c80a715b502d64128ada81630fe461787310a61027603f8061004e027400540af9526013c2d1803e80b301640364099803a026400540ad804e07f2055c4530b4636542cc40a78b6216844d0408381062cc202cc5a100b1027603e804b070a2b4a004c00902b502660048250812b0024c064093801203b2045c0090191021e0048e3a80fb00243ff407b8012497a039c0090e1501c60048ce680df00245d0406d801209aa032c009319d018e004980080c300243ce405f80121e4a02ec0090f3101560048bb880a700245a8405180122cd2027c009153901360048b2880970024572404980122be2023c009168d01160048b1a80830024585403d80122d3201bc00916a900ce0048c1a8063002463f402b80120e5a014c009167d009e0048392804300242d4401d80120e6200bc457270a2424480994f112d004e2d098391212232444286990b5e13d48d2918b0dee275a008cafd00462c5a006c00900fe0e4c00587ff1ea62b4a004c00d0026002454c400d8026002407c8011153600740068017002600245de8023151900760098009001d0036009800d00122a4200bc013001a00245488017002600240288a9a802f004c0048a93002e0024009800f007e2a6401181690b8608fa00bc01300122a7a009c00d00fe00440098017003a01a42e280bd0b021e4478980fc803b004c03f8011001a5e8400e8b26802f01fc008800d001222a4962838f0f22044a009c013001a2cac00b97a115cd005e009800d1656144c59b8749011600241a48223071e22a45868b4f08a61aa416581c7009619f45a4401381160024014838f1152009c03f80210ee2004c04c801680535e84013c771001a002405d4021804a022a00bc0ab01ae2b82009c00903b100360458027001a0e6c29d8009002e008400980a3000600a48c485c900c500a601982cb006d004e00980218052005c013800d0a7600240158995045a00cc01b84b905960094573822300622ebc5a486b9007a033c010403d8012193a01bcb4f073e2b82019c00902aa2a7a015c029002e009c006839b0a7600243a6802b045a02841d0820b153e2cdc5a7869d043e1afc0678b0d0d6200c422f80330dc213b401b913506d21d94b9b851f1f9900de230820a806714ec01380170052002401580a1001a08b41d08b4f153e087c01886bf166e033c586820b0736235c40b803308c2117c358874d226a0da426783428067235c40b822d169e1afc0138b370012028454f821f019e2c3429d803108be12bc358800d0736082c3a68461226a0da41ba834309a60ae4b8d403180122a7c34e8b370b922c746c385608057005c34a80290a76005c8c485c9004e0034004820b27a23a3c0b8802b01e6074c1038031304a167c20281ef007d))) (q (q (ReplayFast.packedGroup 6 0x3c58b8b3100b2005c116401b804e006a015c027003202cc342801a804f009c22f913d25ce084c01780430d9a00aa017c019004e00c489e92e7042600d4046865b0d9a00ba01ad13d03924b9c10983f90d5a592c033882d017e5f62013c031003244f4973821307f21ab49a883f701ee072401a858925623c5c29c882d0e0208dc158803f004e02141f640358122019c06097d8806300c401a80f7227a4b9c109817b007602c429280538032082c01f403580624b9c89e8213006a196c366801908be00ac017c4eb007d00ae01e86e50ea21d3c017802b03f900d6018801907f24b9c89e86ad011a112432497d9008604dc8af811b006900c600c92e700ae00c421f8054806b09cc1318371007d00c6973913d042600c432d80570392006402980350c2617ac01f4057803200c489e92e7042618d484a801500ae196c03585c900be38ac4fa83570a4a037a035c6cb0165015e89e92e704263d1a018c019002a0064973935128ae00c402ac03500a701ac01f4035a27a07241fc84b11d32038a019c03d17be2f8c5f58bd90b420c12018c03d006200cc007838901d100ce97393510032188c0198b8117122dec5bf80af060900ce01880e9007a1a9c018913d25ce425431a9351025600640de871500660ccc41a8312806700f438a86a70ea2188c1ab80330a1622fc489805309d200d2029c03d18a252fc6324035807a00d463180a918b500d65e19183190100ce38a94fc80634d4400c92e70c4600f4017803115be2f1c5ff8b6b17f62f0c38a824480634d44095801925ce188c89e81bd007a1d1401886a7044600cc5ef8be317d62f642f086c31786115c8d640338d4e04ac89e81bd0e2a0bb46144031807a2d945c48b7b16fe1c54176831124d62f0a017cb8706fe0e045b240278a3a1cfc02e878303020dca00dc00901bd0066cbe80190e9e1c0c89e92e704260fe4037801b212a00ac0fe95e1028a29fa00dc0190e9e006c2c080ac803744f400c874f0e061a3c346851325ce084c1fc86ad0a6a549c8eb843f003604d404880c12a1e009c5e7401baa4e4bf409b832d17c201742c240198a2644f4973821307f21ab41ab89f305ee4ccc150801900361604af0935125f20a94493952704ee021496091710d02129c34384db0f02295432286d6803744f497382130a260d5c99982f713e60a841fc801b0a6a4be4a93808d23ae196c20a8613014d006e89e92e70426144c1ab933305ee27cc15083f90d5a15fc2c190db01220fc4060950f005e009c04040198a260fe4a4b85ed264d002e00597e50f121b4435b93710036000c17094430062516403c8105164a00cc00c8c068067090c3ea8f550252011c2ce816309ea0efc09e804c8063002cbf280328037002cbf287890da24dc4018801b006700145924031975a301a00dc00b2fca2c9400597e526e21c9400d8055173a26cc4db869900d22ed42d0805310a6220445688d7013a240200dc00b2fca0b1400cc0330d32305402988d71d421cea005c78b0b56002c00d8019016e4dc43c486d12fca02d4018801b0032002c39185e10d0e19dc3c588cd00ee0d240fa8057006a029403994590412009c04b407383ea009c13e405780f2000c162807317961a64678819300ad01de00c801b016a1e2436893710f1601dc0c693a317e60b1400180798202516203bd3710f121b44bf280b50062006c00c803500ee548c05040778da201dc7848293000651641709443020a090c0b1812880ef029436886870cee01dc00182c516b20a4c5f9827f008e1cfc03593a325fa30f203bc1d70da21d3ca21873f04ee0c7c03c8f4d2b4e3e2201ac01b016a1e24368937118f2510c0238f55052e030a00cc01b001602d4bf287890da24dc4018801900ee00d40d890e880ef168401e4019a6e21e2436897e5016a00c400586b7003200d40d990b5162e4a3414b8a0c806b002c3c486d103624dc43c486d12fca02d401890b5016a5f943c486d126e21e2c4668031006a000ca2185d921cd00d605c878680632334af38421083e00d404796c3057631e200cc01b001602d4bf287890da24dc446690c70032315420290e92bce107c784808905265164001401980161e243688019162d006e00597e50f121b442b88005162e020c01e400b8f121b4446697e50036001462d8031185a01a40058c71006226141b7869f18924b9c63b400b919a5f9400d8005185a1e2436886850cee4dc43a7816b186a112c0188c2d00d2002c62d89d5042e46cc1709259179201f4ca98c48803702d43c486d126e2233405d873f0e7608641a2807700062754b61801b1eaa1f5492c8047017a0a5c8028079201502f633b874f014a0c5c1de860680f3151c03c831f017901de05d873b0e7e02d49b887890f16233406380a1051e0a4c03b80c4818f0c7c0c9812480ef1b4406385471d7a3dbc6f08077005a59c2063c6d10cee3c248058f83014a05fc5358fe7078a09345b940c585260a3c9b887890f1623348028efd017237840fa818d3255030e80580bd8bb2402205dc0b52fca1e243689371119a579c210841f28ae00d43a197332d8631e205cc6d10cee0a3c14990051dfa3e0c0bf40b7a68613d43838d67178502d69b8822c81433e1485a409da42a03ba040c61f179d018e1d8806280fb14a428e91090c0d01a6003838501d1016e1de84ac80a7) (ReplayFast.packedGroup 5 0xfc034807f2232240490a8323001e08ec7128007007e000459b8b2b0ea20062007c003045a00e403f4003800e00fc000800b0c4600540098011002e003c11680a3058a08d4001837300fe099c0c0832328f62d04345862503d62d22007c017002600441ba8015000e00fc0008751276a05c4007807f22320c8c4808b2b166e485400cc0ab161a219426b950d08ae2c7200bc00715da00fc0008afb0e42004c0088375002a01fc38a8b8d13550056003803f05e6001c01f8001006e01240f989171192001411a804d0ea20dcc0b880510cba07ec04f866308ae010402284d7127a08b2009c00705e600fa008c007007e002c9ad92fb0145003e0058098800f5e84003400b800e000402e4009a26208b2003c007009600fc577800900fe012438a9753045a012400696e50025002602e8092800b013c0128048800300041d780048003000411640058246007400280010ea208b436983db080e2664150400582460dd4002800d2dca5f540b3808b002201c4011898515fd001600086d304590006004828705c21eec143800905c208d40008061057e0034b7280050b3a005c00540058002002415f828705c208d4b728019001e0bcc78f826f0f021a4c22790e506ea00342e28005031a510c35f822100ea0a5400a801714161684083400b8016012200cc00d00da005c045400f80120a1cb72944307620b84006800f0e12082a007c78f046a1d441b58f4904da003a004c3ab0036540c0068009058a006200dc009001a0b14b7285c500fe2bb40248aef107a2baa00cc07f00922bbc38a801380262baa007c5c100b60082004c0152dca003403f87150d7e002411a8017010e1684129800e802f01fc34c83491076242448088c9242a13cc58887051d2a2c3a004c05927ba002400e9024802b012400080612dca002ebd0800d01160114028804d09ea16bc22b8dfb013605c401497af2a19000600083ab0015000600a823523c20ec4000800d050e4e9c04a8063000a06240c68017008e3d541498003276e48dc8474017850e3284a27834710e5005614380a280030bcc000400f80d23392006c00f001a17144d68064801b003cbd0805d0019003e01f80172dca003c598803d003e2c942de8b16801f005cb72803d002a003c18d4017969e2cc416a803d0b422c94078806915e9005601e807b01d22c9458b87151662285c01e400f8d5a44f497383f90032009c00781c900a6145c0c182a1017e129c2248507020600fc0c09676801f4b9c3118019004e00ac00d8033002a1a1489e8213039a00b401883f9001214e486d803b002e5804a8f82b7001e00f200bc03d094a2a0408182b7001f)) (q (ReplayFast.packedGroup 2 0x401b8005046a011422b88b680130024003803f0002002c01b8005009207cc48b88c900061d4426b822d058a175c3714009801601440248007007e000401b81f3122e232435d8005009a000c3a898e12646011433184d70011002e003803f00fe1c540058aed00022bec57780872695002e0058099000e) (ReplayFast.packedGroup 1 0x34003803f0752001c01f80010006002c01b80490d7607cc48b88c9000a002403891310dba278c1164005800e002c0268051007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43312 : (runProg 6 (evenMask 217) (s43312,get4 s43312 0) p43312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R Z4438 u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨(R Z2608 u122 122),Z6654,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z166 68),Z3682,(R Z7722 u64 64),(R u68 Z166 68)⟩,⟨Z1126,Z4722,Z1126,Z1126⟩,⟨Z1947,(R Z5865 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2742 117),(R Z6847 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R Z7841 u64 64),(R u68 Z366 68)⟩,⟨Z1300,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1300,Z1300⟩,⟨(R Z2078 u112 112),Z6184,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),Z7023,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4039 u14 14) u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1509,(R (R Z5168 u109 109) u120 120),Z1509,Z1509⟩,⟨(R u106 Z2271 106),Z6471,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3245,(R Z7256 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3538,Z7646,(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),Z4502,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1817,(R (R (R Z5628 u96 96) u109 109) u120 120),Z1817,Z1817⟩,⟨(R Z2665 u123 123),Z6694,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3737,Z7755,(R u65 Z206 65)⟩,⟨Z1157,(R (R (R Z4768 u14 14) u78 78) u90 90),Z1157,Z1157⟩,⟨Z1970,Z5998,Z1970,Z1970⟩,⟨(R u53 Z2759 53),(R Z6883 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3977 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R (R Z4870 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2166 106),Z6256,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3011 57),Z7107,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4158 u109 109),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1562,(R Z5241 u96 96),Z1562,Z1562⟩,⟨(R u48 Z2351 48),Z6510,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R Z7361 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3587,Z7670,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4592 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z5693,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z6734,Z2689,Z2689⟩⟩,⟨⟨Z270,Z3787,Z7787,Z270⟩,⟨Z1184,(R (R (R Z4788 u14 14) u78 78) u90 90),Z1184,Z1184⟩,⟨Z2001,Z6061,Z2001,Z2001⟩,⟨(R u53 Z2817 53),Z6920,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z3999 u14 14) u78 78) u96 96),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1420,(R (R Z4893 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2194,Z6370,Z2194,Z2194⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7136 u64 64),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z882,Z4243,Z882,Z882⟩,⟨Z1611,(R Z5309 u120 120),Z1611,Z1611⟩,⟨Z2444,Z6549,Z2444,Z2444⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,Z7694,(R u4 Z145 4)⟩,⟨Z1107,(R Z4646 u109 109),Z1107,Z1107⟩,⟨(R u117 Z1903 117),(R Z5748 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6812,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3832,(R Z7817 u64 64),(R u79 Z322 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4822 u14 14) u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R Z6981 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1478,(R Z5074 u90 90),Z1478,Z1478⟩,⟨Z2226,Z6418,Z2226,Z2226⟩,⟨Z3198,(R Z7187 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z945 91),(R Z4306 u90 90),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1703 65),(R Z5388 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7554,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R Z7622 u64 64),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),(R Z4457 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R Z5600 u96 96) u109 109),Z1788,Z1788⟩,⟨Z2613,Z6662,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z170 68),Z3690,Z7730,(R u68 Z170 68)⟩,⟨Z1130,(R (R Z4754 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1952,Z5954,Z1952,Z1952⟩,⟨(R u117 Z2747 117),(R Z6862 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3877,(R Z7847 u64 64),(R u68 Z379 68)⟩,⟨Z1308,(R (R Z4846 u14 14) u78 78),Z1308,Z1308⟩,⟨(R (R Z2082 u112 112) u120 120),Z6206,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2944 121),(R Z7030 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4043 u14 14) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1518,(R Z5183 u120 120),Z1518,Z1518⟩,⟨(R u106 Z2284 106),Z6482,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3259 u123 123),(R Z7277 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,Z7650,(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z4522 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5641 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z6706 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3756,Z7760,(R u65 Z213 65)⟩,⟨Z1162,(R (R Z4773 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1974,Z6014,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z6893,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z436,(R (R Z3982 u14 14) u78 78),Z436,Z436⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4874 u14 14) u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u106 Z2173 106),Z6270,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3073 u64 64),(R Z7117 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R (R Z779 u14 14) u15 15) 16),Z4182,(R u16 (R (R Z779 u14 14) u15 15) 16),(R u16 (R (R Z779 u14 14) u15 15) 16)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5247,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6526,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3327,Z7389,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z7675,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4604,Z1084,Z1084⟩,⟨(R u68 Z1863 68),(R Z5698 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2695,Z6745,Z2695,Z2695⟩⟩,⟨⟨(R Z279 u78 78),Z3800,Z7791,(R Z279 u78 78)⟩,⟨Z1196,(R (R (R Z4794 u14 14) u78 78) u90 90),Z1196,Z1196⟩,⟨Z2008,Z6077,Z2008,Z2008⟩,⟨(R u53 Z2822 53),Z6950,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4003 u14 14) u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1447,(R (R Z4897 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2200,Z6379,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z897,(R Z4266 u90 90),Z897,Z897⟩,⟨(R u16 Z1618 16),(R (R Z5340 u90 90) u96 96),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6554,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3380,Z7518,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,Z7700,(R u4 Z153 4)⟩,⟨Z1114,(R Z4678 u120 120),Z1114,Z1114⟩,⟨(R Z1919 u109 109),Z5804,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2727 53),Z6823,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z334,Z3839,(R Z7826 u64 64),Z334⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4826 u14 14) u78 78) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨(R u57 Z2916 57),Z6990,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4027 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1490,Z5106,Z1490,Z1490⟩,⟨(R Z2238 u123 123),Z6430,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3205 u122 122),Z7213,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z956,Z4378,Z956,Z956⟩,⟨Z1735,(R Z5407 u90 90),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6610,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z7561,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7634,(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z4466 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1802,(R Z5606 u96 96),Z1802,Z1802⟩,⟨Z2639,(R Z6671 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z174 68),Z3722,Z7736,(R u68 Z174 68)⟩,⟨Z1135,(R (R Z4759 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z6871,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R Z7852 u64 64),(R u1 Z392 1)⟩,⟨Z1313,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z6222,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2950 57),Z7042,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4047 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5188 u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2304,(R Z6492 u64 64),Z2304,Z2304⟩,⟨Z3291,(R Z7289 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7656,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z4535,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z5646 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,Z6713,Z2675,Z2675⟩⟩,⟨⟨Z225,Z3762,(R Z7768 u64 64),Z225⟩,⟨Z1174,(R (R Z4779 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1981,(R Z6028 u64 64),Z1981,Z1981⟩,⟨(R u117 Z2787 117),(R Z6900 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z3986 u14 14) u78 78) u90 90),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6286,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3078 u64 64),Z7124,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4210,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1595 79),(R Z5264 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2404 48),Z6534,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z7397 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3603,(R Z7681 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z4614,Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R Z5721 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,(R Z6763 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R Z303 u15 15),Z3808,Z7800,(R Z303 u15 15)⟩,⟨Z1202,(R (R (R Z4798 u14 14) u78 78) u90 90),Z1202,Z1202⟩,⟨Z2012,Z6090,Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R Z6958 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4007 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1461,(R (R Z4901 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2212,Z6390,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7160,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4282 u90 90) u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1659,(R (R Z5346 u90 90) u96 96),Z1659,Z1659⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6562,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3386,Z7527,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,Z7706,(R u4 Z157 4)⟩,⟨Z1118,Z4686,Z1118,Z1118⟩,⟨Z1931,(R (R Z5828 u109 109) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z6829,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3858,(R Z7832 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z4832 u14 14) u78 78) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z7005,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R (R Z4031 u14 14) u78 78),Z599,Z599⟩,⟨Z1498,(R (R Z5119 u96 96) u109 109),Z1498,Z1498⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩,⟨Z3211,Z7228,Z3211,Z3211⟩⟩,⟨⟨Z970,Z4410,Z970,Z970⟩,⟨Z1744,(R Z5416 u90 90),Z1744,Z1744⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩,⟨Z3443,(R Z7566 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7640,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z4482 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1813,(R (R Z5621 u96 96) u120 120),Z1813,Z1813⟩,⟨Z2658,Z6682,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R Z7747 u64 64),(R u1 Z186 1)⟩,⟨Z1151,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1151,Z1151⟩,⟨Z1965,Z5989,Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R Z6877 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R (R Z4856 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2123 121),Z6238,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),Z7087,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4138 u96 96),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5235 u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2320,Z6498,Z2320,Z2320⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7323,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7661,Z35⟩,⟨(R u117 Z1062 117),Z4546,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z5652 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6720,Z2680,Z2680⟩⟩,⟨⟨Z251,Z3778,Z7783,Z251⟩,⟨Z1179,(R (R Z4783 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1992,Z6046,Z1992,Z1992⟩,⟨(R u53 Z2807 53),Z6907,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R (R Z3994 u14 14) u78 78),Z493,Z493⟩,⟨Z1412,(R (R Z4889 u14 14) u78 78),Z1412,Z1412⟩,⟨(R (R u106 Z2188 106) u122 122),Z6358,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3098,Z7131,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z854 65),Z4230,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1599 79),Z5283,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2412,Z6541,Z2412,Z2412⟩,⟨Z3355,Z7504,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,(R Z7687 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R Z4628 u109 109),Z1102,Z1102⟩,⟨(R u53 Z1887 53),Z5740,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2716,Z6796,Z2716,Z2716⟩⟩,⟨⟨Z310,Z3828,Z7806,Z310⟩,⟨Z1208,(R (R Z4817 u14 14) u78 78),Z1208,Z1208⟩,⟨Z2018,Z6106,Z2018,Z2018⟩,⟨Z2878,Z6971,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4015 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1472,Z5062,Z1472,Z1472⟩,⟨Z2219,Z6409,Z2219,Z2219⟩,⟨(R Z3180 u64 64),Z7167,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4296 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5369 u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6570,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3413,Z7533,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3672,Z7718,(R u68 Z162 68)⟩,⟨Z1122,Z4702,Z1122,Z1122⟩,⟨Z1941,Z5854,Z1941,Z1941⟩,⟨(R u117 Z2738 117),Z6836,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3862,Z7837,(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1279 121),(R (R (R Z4836 u14 14) u78 78) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2047 48),(R Z6166 u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2927 57),Z7013,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4035 u14 14) u78 78) u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1502,Z5143,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z6458,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u64 64),Z7244,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4427 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1755 106),Z5533,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,Z6638,Z2585,Z2585⟩,⟨Z3470,Z7578,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7606,(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R Z4446 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1777,(R Z5587 u96 96),Z1777,Z1777⟩,⟨Z2609,Z6657,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z167 68),Z3683,Z7724,(R u68 Z167 68)⟩,⟨Z1127,Z4727,Z1127,Z1127⟩,⟨Z1948,Z5867,Z1948,Z1948⟩,⟨(R u117 Z2743 117),Z6850,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R Z7842 u64 64),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z4843 u14 14) u78 78),Z1302,Z1302⟩,⟨(R Z2079 u120 120),Z6190,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2941 121),Z7024,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4040 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1511,(R Z5171 u109 109),Z1511,Z1511⟩,⟨(R u106 Z2272 106),Z6474,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3246,Z7259,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3540,Z7647,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z4506,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R (R Z5631 u96 96) u109 109),Z1818,Z1818⟩,⟨Z2666,(R Z6698 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3738,Z7756,(R u65 Z207 65)⟩,⟨Z1158,(R (R Z4770 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1971,Z6002,Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z6887,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3978 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R (R Z4871 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2167 106),Z6258,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4166,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1568,(R (R Z5243 u96 96) u120 120),Z1568,Z1568⟩,⟨Z2356,Z6514,Z2356,Z2356⟩,⟨Z3321,Z7384,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z7672 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z4598,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5694 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6738,Z2690,Z2690⟩⟩,⟨⟨(R Z275 u78 78),Z3789,Z7788,(R Z275 u78 78)⟩,⟨Z1186,(R (R (R Z4790 u14 14) u78 78) u90 90),Z1186,Z1186⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6923,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R (R Z4000 u14 14) u78 78) u96 96),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1429 91),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2196,Z6374,Z2196,Z2196⟩,⟨(R Z3104 u122 122),Z7139,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z885,Z4246,Z885,Z885⟩,⟨(R u16 Z1612 16),(R (R Z5327 u90 90) u96 96),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u79 Z2445 79),Z6550,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3635,Z7695,(R u4 Z146 4)⟩,⟨Z1108,(R Z4648 u109 109),Z1108,Z1108⟩,⟨(R u117 Z1907 117),(R Z5749 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6818,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,Z3833,Z7819,Z323⟩,⟨(R Z1231 u120 120),(R (R Z4823 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2025,Z6129,Z2025,Z2025⟩,⟨(R Z2884 u64 64),Z6982,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R (R Z5075 u90 90) u96 96),Z1479,Z1479⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨Z3199,Z7204,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z948 91),(R Z4310 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1706,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,Z7555,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R Z7626 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R Z4458 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5602 u96 96),Z1789,Z1789⟩,⟨Z2623,Z6666,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z171 68),Z3716,(R Z7731 u64 64),(R u68 Z171 68)⟩,⟨Z1131,(R (R (R Z4755 u14 14) u78 78) u96 96),Z1131,Z1131⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6863,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3878,Z7849,(R Z384 u80 80)⟩,⟨Z1309,(R (R Z4847 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7033 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4044 u14 14) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1526 u14 14),Z5184,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2293 u112 112),Z6486,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3260 u123 123),Z7279,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7651 u64 64),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z4524 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1828 4),(R Z5642 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R Z6708 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3758,(R Z7762 u64 64),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z4775 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6895,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z440,(R (R Z3983 u14 14) u78 78),Z440,Z440⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4875 u14 14) u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u106 Z2175 106),Z6274,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3074 u64 64),Z7118,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z811,Z4186,Z811,Z811⟩,⟨(R u91 Z1592 91),(R Z5254 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,(R Z6530 u64 64),Z2401,Z2401⟩,⟨Z3331,Z7392,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7676,Z88⟩,⟨Z1087,(R Z4606 u120 120),Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z5699,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,(R Z6747 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R Z280 u78 78),Z3801,(R Z7795 u64 64),(R Z280 u78 78)⟩,⟨Z1197,(R (R (R (R Z4795 u14 14) u78 78) u90 90) u120 120),Z1197,Z1197⟩,⟨Z2009,Z6078,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6951,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4004 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1449,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1449,Z1449⟩,⟨Z2204,Z6381,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7152,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z903,(R Z4270 u90 90),Z903,Z903⟩,⟨(R u16 Z1620 16),(R (R Z5341 u90 90) u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u48 (R u16 Z2458 16) 48),Z6557,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3382,Z7520,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7702,(R u4 Z154 4)⟩,⟨Z1115,Z4681,Z1115,Z1115⟩,⟨Z1924,(R Z5813 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z6825,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R Z7829 u64 64),(R u4 Z335 4)⟩,⟨Z1235,(R (R (R Z4827 u14 14) u78 78) u96 96),Z1235,Z1235⟩,⟨Z2029,Z6142,Z2029,Z2029⟩,⟨(R u57 Z2917 57),(R Z6991 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4028 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5111 u120 120),Z1495,Z1495⟩,⟨(R Z2239 u123 123),Z6434,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3206 u122 122),(R Z7214 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u91 Z958 91),Z4386,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1736 u42 42),(R (R Z5408 u90 90) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6614,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,Z7562,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7637,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z4467 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1803,(R Z5607 u96 96),Z1803,Z1803⟩,⟨Z2645,(R Z6672 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z175,Z3725,Z7738,Z175⟩,⟨Z1137,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1137,Z1137⟩,⟨Z1962,Z5978,Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1314,(R (R Z4853 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6226,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2951 57),(R Z7052 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4048 u14 14) u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5189 u120 120),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2316,Z6493,Z2316,Z2316⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7291 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7657,(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z4538 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R (R Z5648 u96 96) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z6714,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3763,Z7779,Z228⟩,⟨Z1176,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1176,Z1176⟩,⟨Z1982,Z6030,Z1982,Z1982⟩,⟨(R u117 Z2788 117),Z6903,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z3987 u14 14) u78 78) u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1394,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1394,Z1394⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6290 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3095,Z7126,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z845 65),Z4217,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5266,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u48 Z2406 48),Z6537,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3611,Z7682,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z4618,Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5724,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2713 u120 120),Z6765,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z304,Z3823,Z7801,Z304⟩,⟨Z1203,(R (R (R Z4813 u14 14) u78 78) u96 96),Z1203,Z1203⟩,⟨Z2013,Z6094,Z2013,Z2013⟩,⟨(R u117 Z2847 117),Z6964,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4008 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1469,(R (R Z4902 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2213,Z6394,Z2213,Z2213⟩,⟨Z3158,Z7161,Z3158,Z3158⟩⟩,⟨⟨(R Z915 u90 90),(R Z4290 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5350 u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2465 48),(R Z6565 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3388,Z7528,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,Z7710,(R u4 Z158 4)⟩,⟨Z1119,(R Z4694 u120 120),Z1119,Z1119⟩,⟨Z1935,(R (R Z5834 u109 109) u120 120),Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z6830,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3859,Z7833,(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4833 u14 14) u78 78) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u48 Z2035 48),Z6154,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2921 57),(R Z7008 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z618,(R (R Z4032 u14 14) u78 78),Z618,Z618⟩,⟨Z1499,(R Z5122 u96 96),Z1499,Z1499⟩,⟨(R u48 Z2247 48),Z6450,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3230,(R Z7237 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u4 Z973 4),Z4414,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1746 106),(R Z5510 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2580,(R Z6628 u64 64),Z2580,Z2580⟩,⟨Z3445,Z7567,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7641,(R u65 Z20 65)⟩,⟨Z1018,Z4490,Z1018,Z1018⟩,⟨Z1814,(R Z5623 u96 96),Z1814,Z1814⟩,⟨(R Z2660 u123 123),(R Z6686 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z192 1),Z3732,Z7750,(R u1 Z192 1)⟩,⟨Z1153,(R (R Z4765 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1966,Z5990,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6878,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2125 121),Z6242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z7089,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4142,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1553,(R Z5236 u96 96),Z1553,Z1553⟩,⟨Z2321,Z6502,Z2321,Z2321⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7334,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7663,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4550,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z5657,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z6725,Z2681,Z2681⟩⟩,⟨⟨(R Z254 u14 14),Z3780,Z7784,(R Z254 u14 14)⟩,⟨Z1180,(R (R (R Z4785 u14 14) u78 78) u90 90),Z1180,Z1180⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6910,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z3995 u14 14) u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1415 u27 27),(R (R (R Z4890 u14 14) u78 78) u120 120),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2189,Z6361,Z2189,Z2189⟩,⟨(R (R Z3099 u122 122) u123 123),Z7133,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z859,Z4234,Z859,Z859⟩,⟨Z1607,(R (R Z5288 u109 109) u120 120),Z1607,Z1607⟩,⟨Z2413,Z6542,Z2413,Z2413⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,Z7688,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z4630 u109 109),Z1103,Z1103⟩,⟨(R u53 Z1888 53),(R Z5743 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2717 u120 120),Z6800,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u79 Z315 79),Z3829,(R Z7807 u64 64),(R u79 Z315 79)⟩,⟨Z1209,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1209,Z1209⟩,⟨Z2020,Z6114,Z2020,Z2020⟩,⟨(R Z2880 u64 64),Z6972,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4016 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5065 u109 109),Z1473,Z1473⟩,⟨Z2220,Z6410,Z2220,Z2220⟩,⟨(R Z3181 u64 64),(R Z7169 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z940,(R (R Z4298 u90 90) u120 120),Z940,Z940⟩,⟨(R u65 Z1692 65),(R Z5371 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6577,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3415,Z7540,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,Z7719,(R u68 Z163 68)⟩,⟨Z1123,Z4706,Z1123,Z1123⟩,⟨Z1942,Z5856,Z1942,Z1942⟩,⟨(R u117 Z2739 117),(R Z6838 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3863,Z7838,(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1280 121),(R (R (R Z4837 u14 14) u78 78) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u57 Z2928 57),(R Z7015 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1504,(R Z5144 u120 120),Z1504,Z1504⟩,⟨(R u48 Z2261 48),Z6462,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3234 u64 64),Z7246,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4433 u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1761,(R Z5538 u120 120),Z1761,Z1761⟩,⟨Z2599,Z6642,Z2599,Z2599⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7617 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R Z4448 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R (R Z5594 u96 96) u120 120),Z1782,Z1782⟩,⟨(R Z2610 u122 122),Z6658,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z168 68),Z3684,Z7728,(R u68 Z168 68)⟩,⟨Z1128,(R (R Z4751 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1950,Z5914,Z1950,Z1950⟩,⟨(R u117 Z2744 117),Z6852,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,Z7843,(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4844 u14 14) u78 78),Z1305,Z1305⟩,⟨(R (R Z2080 u112 112) u120 120),Z6193,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2942 121),(R Z7026 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4041 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1513,(R Z5179 u120 120),Z1513,Z1513⟩,⟨Z2278,Z6478,Z2278,Z2278⟩,⟨Z3247,(R Z7264 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,Z7648,(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),Z4518,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1822 4),(R Z5638 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R Z6700 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R Z7758 u64 64),(R u65 Z208 65)⟩,⟨Z1160,(R (R (R Z4771 u14 14) u78 78) u96 96),Z1160,Z1160⟩,⟨Z1972,Z6006,Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z6890,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3980 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2169 106),Z6262,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3052,Z7109,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4174 u120 120),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z5245 u96 96),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨(R u48 Z2362 48),Z6518,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7386,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7673,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,Z4600,Z1079,Z1079⟩,⟨(R u68 Z1860 68),Z5695,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,Z6740,Z2692,Z2692⟩⟩,⟨⟨(R Z276 u78 78),Z3794,Z7789,(R Z276 u78 78)⟩,⟨Z1191,(R (R (R (R Z4791 u14 14) u78 78) u90 90) u109 109),Z1191,Z1191⟩,⟨Z2005,Z6070,Z2005,Z2005⟩,⟨(R u53 Z2820 53),(R Z6931 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4001 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1430 91),(R (R Z4895 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2197,Z6377,Z2197,Z2197⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7142,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z887,(R Z4258 u90 90),Z887,Z887⟩,⟨(R u16 Z1614 16),(R Z5334 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u79 Z2446 79),Z6552,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3376,Z7514,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3637,(R Z7696 u64 64),(R u4 Z147 4)⟩,⟨Z1110,Z4674,Z1110,Z1110⟩,⟨(R u117 Z1909 117),(R (R Z5792 u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z6819,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3835,Z7821,(R u79 Z327 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4824 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2026,Z6130,Z2026,Z2026⟩,⟨(R Z2885 u64 64),Z6984,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4025 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R (R Z5084 u90 90) u120 120),Z1481,Z1481⟩,⟨Z2233,Z6425,Z2233,Z2233⟩,⟨Z3200,Z7205,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z952 91),(R Z4370 u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,(R (R Z5395 u90 90) u109 109),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6602,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7556 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z7631 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z4462 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,(R Z5603 u96 96),Z1791,Z1791⟩,⟨Z2634,(R Z6669 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z172 68),Z3719,Z7733,(R u68 Z172 68)⟩,⟨Z1132,(R (R Z4756 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z6868 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z3879,(R Z7850 u64 64),Z387⟩,⟨Z1310,(R (R Z4848 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7035 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4045 u14 14) u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1535,Z5185,Z1535,Z1535⟩,⟨Z2299,(R Z6489 u64 64),Z2299,Z2299⟩,⟨Z3261,(R Z7282 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7654,(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),Z4530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R (R Z5643 u96 96) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,(R Z6710 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R Z7765 u64 64),(R u65 Z218 65)⟩,⟨Z1164,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1164,Z1164⟩,⟨Z1976,Z6022,Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z6898,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z3984 u14 14) u78 78),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z4877 u14 14) u78 78) u109 109),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u106 Z2177 106),Z6278,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3075 u64 64),Z7119,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4202 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1593 79),Z5259,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u48 Z2402 48),(R Z6532 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z7394 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R Z7677 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z4610,Z1088,Z1088⟩,⟨Z1865,(R Z5717 u109 109),Z1865,Z1865⟩,⟨Z2701,Z6750,Z2701,Z2701⟩⟩,⟨⟨Z281,Z3803,(R Z7796 u64 64),Z281⟩,⟨Z1198,(R (R (R Z4796 u14 14) u78 78) u90 90),Z1198,Z1198⟩,⟨Z2010,Z6082,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z6953,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4005 u14 14) u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1450,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1450,Z1450⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7157 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4272 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u16 Z1623 16),(R (R Z5343 u90 90) u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u48 Z2459 48),Z6558,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,Z7703,(R u4 Z155 4)⟩,⟨Z1116,Z4682,Z1116,Z1116⟩,⟨Z1925,(R Z5823 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2729 53),Z6827,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3841,Z7830,(R u16 (R u4 Z339 4) 16)⟩,⟨(R u57 Z1242 57),(R (R (R Z4829 u14 14) u78 78) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z6145,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6993,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4029 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R Z5115 u96 96),Z1496,Z1496⟩,⟨(R Z2240 u123 123),Z6438,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3207 u122 122),Z7220,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u91 Z961 91),Z4398,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1738 u42 42),(R Z5410 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6618,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7563 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z7638,(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z4470,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,(R (R Z5617 u96 96) u109 109),Z1805,Z1805⟩,⟨Z2646,Z6674,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z176 1),Z3726,Z7739,(R u1 Z176 1)⟩,⟨Z1143,(R (R Z4762 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1963,Z5982,Z1963,Z1963⟩,⟨Z2753,Z6874,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z401 1),Z3883,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1368 91),(R (R Z4854 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6230 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4122,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5195 u90 90) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7292 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,Z7658,(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z4540 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R Z5649 u96 96) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z6717,Z2678,Z2678⟩⟩,⟨⟨(R Z249 u14 14),Z3775,(R Z7781 u64 64),(R Z249 u14 14)⟩,⟨Z1177,(R (R Z4781 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z6904,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z3988 u14 14) u78 78) u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1405,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1405,Z1405⟩,⟨(R (R u106 Z2186 106) u122 122),Z6350,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3096,(R Z7127 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z849 65),Z4218,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1597 91),(R Z5277 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2407 48),Z6538,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R Z7684 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z4620,Z1100,Z1100⟩,⟨(R u53 Z1883 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2714 u120 120),Z6768,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z306 u15 15),Z3826,(R Z7802 u64 64),(R Z306 u15 15)⟩,⟨Z1205,(R (R Z4814 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2014,(R Z6098 u64 64),Z2014,Z2014⟩,⟨(R u117 Z2848 117),Z6965,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4013 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R (R Z4903 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2215,(R Z6398 u64 64),Z2215,Z2215⟩,⟨Z3175,(R Z7162 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R Z916 u90 90),(R Z4291 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5351 u90 90) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z6566 u64 64),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3390,Z7529,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R Z7711 u64 64),(R u68 Z160 68)⟩,⟨Z1120,Z4697,Z1120,Z1120⟩,⟨Z1937,(R Z5836 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2736 53),Z6833,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3860,Z7834,(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u48 Z2038 48),Z6158,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2922 57),Z7009,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,(R (R (R Z4033 u14 14) u78 78) u120 120),Z619,Z619⟩,⟨Z1500,(R Z5125 u96 96),Z1500,Z1500⟩,⟨(R u48 Z2248 48),Z6453,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3231,Z7238,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z976 4),(R Z4422 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1749 106),Z5521,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2581,Z6630,Z2581,Z2581⟩,⟨Z3446,Z7576,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7642 u64 64),(R u65 Z21 65)⟩,⟨Z1023,Z4494,Z1023,Z1023⟩,⟨Z1815,(R Z5624 u96 96),Z1815,Z1815⟩,⟨(R Z2661 u123 123),Z6689,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z193 1),Z3733,(R Z7753 u64 64),(R u1 Z193 1)⟩,⟨Z1154,(R (R Z4766 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1968,Z5992,Z1968,Z1968⟩,⟨(R u53 Z2757 53),(R Z6880 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3894 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2163 106),Z6253,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3002 57),Z7091,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4146,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1555,(R Z5238 u96 96),Z1555,Z1555⟩,⟨Z2348,Z6506,Z2348,Z2348⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7342 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,(R Z7666 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4552,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z5660,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,Z6731,Z2683,Z2683⟩⟩,⟨⟨Z257,Z3784,Z7785,Z257⟩,⟨Z1181,(R (R (R (R Z4786 u14 14) u78 78) u90 90) u96 96),Z1181,Z1181⟩,⟨Z1998,Z6054,Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R Z6916 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z3996 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1418 u27 27),(R (R Z4891 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2191,Z6362,Z2191,Z2191⟩,⟨(R (R Z3100 u122 122) u123 123),Z7134,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z864,Z4236,Z864,Z864⟩,⟨Z1608,Z5298,Z1608,Z1608⟩,⟨Z2415,Z6545,Z2415,Z2415⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3620,Z7689,(R u4 Z143 4)⟩,⟨Z1104,(R (R Z4634 u109 109) u120 120),Z1104,Z1104⟩,⟨(R u53 Z1891 53),Z5745,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2718 u120 120),Z6803,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,(R Z7814 u64 64),(R u79 Z316 79)⟩,⟨Z1211,(R (R Z4820 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2021,Z6118,Z2021,Z2021⟩,⟨(R Z2881 u64 64),Z6976,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5071,Z1474,Z1474⟩,⟨Z2222,Z6412,Z2222,Z2222⟩,⟨(R Z3182 u64 64),(R Z7171 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4302 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5372 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6578,Z2507,Z2507⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3677,Z7720,(R u68 Z164 68)⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨Z1945,Z5861,Z1945,Z1945⟩,⟨(R u117 Z2740 117),Z6839,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z7839 u64 64),(R u4 Z353 4)⟩,⟨Z1294,(R (R Z4838 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2060,Z6178,Z2060,Z2060⟩,⟨(R u57 Z2929 57),(R Z7021 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4037 u14 14) u78 78),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1505,Z5147,Z1505,Z1505⟩,⟨(R Z2266 u42 42),Z6469,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3235 u64 64),(R Z7247 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4434 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z5551 u109 109),Z1765,Z1765⟩,⟨Z2602,Z6646,Z2602,Z2602⟩,⟨Z3472,Z7593,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7620,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R Z4454 u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R Z5599 u96 96),Z1787,Z1787⟩,⟨(R Z2611 u122 122),Z6661,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z169 68),Z3686,(R Z7729 u64 64),(R u68 Z169 68)⟩,⟨Z1129,(R (R (R Z4752 u14 14) u78 78) u90 90),Z1129,Z1129⟩,⟨Z1951,Z5947,Z1951,Z1951⟩,⟨(R u117 Z2745 117),Z6860,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R Z7845 u64 64),(R u68 Z373 68)⟩,⟨Z1307,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1307,Z1307⟩,⟨(R (R Z2081 u112 112) u120 120),Z6202,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2943 121),Z7027,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4042 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1515,Z5182,Z1515,Z1515⟩,⟨(R u106 Z2282 106),Z6481,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3258 u123 123),(R Z7271 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,Z7649,(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),Z4520,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z5640 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6702,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3741,Z7759,(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4772 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z6891,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3981 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R (R Z4873 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2171 106),Z6266,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3072,Z7112,Z3072,Z3072⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),Z4178,(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u91 Z1590 91),(R Z5246 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u106 Z2391 106),Z6522,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7674,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z4602,Z1082,Z1082⟩,⟨(R u68 Z1862 68),Z5696,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6742,Z2694,Z2694⟩⟩,⟨⟨Z277,Z3799,(R Z7790 u64 64),Z277⟩,⟨Z1193,(R (R (R Z4793 u14 14) u78 78) u90 90),Z1193,Z1193⟩,⟨Z2007,Z6074,Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z6948,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4002 u14 14) u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z4896 u14 14) u78 78),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7146,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z888,(R (R Z4262 u90 90) u96 96),Z888,Z888⟩,⟨Z1617,(R (R Z5336 u90 90) u120 120),Z1617,Z1617⟩,⟨(R u79 Z2447 79),Z6553,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,Z7699,(R u4 Z152 4)⟩,⟨Z1113,Z4676,Z1113,Z1113⟩,⟨(R u117 Z1913 117),(R Z5795 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z6821,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z3837,(R Z7822 u64 64),Z330⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4825 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2027,Z6138,Z2027,Z2027⟩,⟨(R u57 Z2914 57),Z6989,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4026 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,(R Z5102 u96 96),Z1485,Z1485⟩,⟨(R Z2236 u123 123),Z6426,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3204,Z7211,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z954 91),Z4374,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1734 u42 42),(R Z5406 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6606,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R Z7560 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,Z7633,(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z4465 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1793,(R (R Z5604 u96 96) u120 120),Z1793,Z1793⟩,⟨Z2635,(R Z6670 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z173 68),Z3721,Z7735,(R u68 Z173 68)⟩,⟨Z1134,(R (R Z4757 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1959,Z5966,Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z6870,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R Z7851 u64 64),(R u1 Z389 1)⟩,⟨Z1311,(R (R Z4850 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u57 Z2100 57),Z6218,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),(R Z7036 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4046 u14 14) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5186,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2302,(R Z6490 u64 64),Z2302,Z2302⟩,⟨(R Z3263 u123 123),(R Z7286 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,Z7655,(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z4534,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z5644 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R Z6712 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3761,(R Z7767 u64 64),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z4778 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1977,(R Z6026 u64 64),Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z6899,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z3985 u14 14) u78 78) u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z4878 u14 14) u78 78) u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u106 Z2180 106),Z6282,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3077 u64 64),Z7122,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4206,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z5263,Z1594,Z1594⟩,⟨(R u48 Z2403 48),Z6533,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z7396 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3599,Z7678,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z4612,Z1090,Z1090⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨Z2706,Z6753,Z2706,Z2706⟩⟩,⟨⟨(R Z302 u15 15),Z3806,Z7797,(R Z302 u15 15)⟩,⟨Z1200,(R (R (R Z4797 u14 14) u78 78) u90 90),Z1200,Z1200⟩,⟨Z2011,Z6086,Z2011,Z2011⟩,⟨(R u117 Z2845 117),Z6956,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,(R (R Z4006 u14 14) u78 78),Z546,Z546⟩,⟨Z1459,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1459,Z1459⟩,⟨Z2210,Z6386,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7159,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z913,(R Z4278 u90 90),Z913,Z913⟩,⟨(R Z1628 u64 64),(R (R (R Z5344 u90 90) u96 96) u109 109),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6561,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3385,Z7525,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R Z7704 u64 64),(R u4 Z156 4)⟩,⟨Z1117,Z4683,Z1117,Z1117⟩,⟨Z1928,(R Z5827 u109 109),Z1928,Z1928⟩,⟨(R u53 Z2731 53),(R Z6828 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R Z7831 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2032 48),Z6146,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2919 57),(R Z7000 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4030 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R Z5116 u96 96),Z1497,Z1497⟩,⟨(R Z2241 u123 123),Z6442,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3209 u122 122),(R Z7226 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z966,(R Z4406 u120 120),Z966,Z966⟩,⟨(R u106 Z1743 106),(R Z5411 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2560,Z6622,Z2560,Z2560⟩,⟨Z3441,(R Z7565 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z7639,(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),Z4478,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,(R Z5619 u96 96),Z1808,Z1808⟩,⟨Z2649,Z6678,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R Z7740 u64 64),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z4763 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1964,Z5986,Z1964,Z1964⟩,⟨(R u53 Z2754 53),Z6875,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6232 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4126 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5231 u120 120),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2319,Z6496,Z2319,Z2319⟩,⟨(R (R Z3313 u96 96) u112 112),Z7320,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7659 u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z4542,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5651 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z6719,Z2679,Z2679⟩⟩,⟨⟨(R Z250 u14 14),Z3776,Z7782,(R Z250 u14 14)⟩,⟨Z1178,(R (R Z4782 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1986,Z6038,Z1986,Z1986⟩,⟨Z2806,Z6906,Z2806,Z2806⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z3993 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1407,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1407,Z1407⟩,⟨(R (R u106 Z2187 106) u122 122),Z6354,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3097,Z7128,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z851 65),Z4219,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5281 u120 120),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u48 Z2409 48),Z6540,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3353,Z7502,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,(R Z7686 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z4626 u109 109),Z1101,Z1101⟩,⟨(R u53 Z1885 53),(R Z5731 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u120 120),Z6794,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u79 Z309 79),Z3827,Z7805,(R u79 Z309 79)⟩,⟨Z1207,(R (R Z4815 u14 14) u78 78),Z1207,Z1207⟩,⟨Z2016,(R Z6100 u64 64),Z2016,Z2016⟩,⟨(R Z2857 u120 120),(R Z6970 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4014 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,Z5061,Z1471,Z1471⟩,⟨Z2216,Z6402,Z2216,Z2216⟩,⟨(R Z3179 u64 64),Z7164,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z917,(R Z4294 u90 90),Z917,Z917⟩,⟨(R u1 Z1672 1),(R Z5352 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 (R u16 Z2469 16) 48),(R Z6568 u64 64),(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3671,Z7715,(R u68 Z161 68)⟩,⟨Z1121,Z4698,Z1121,Z1121⟩,⟨Z1939,(R Z5853 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z6835,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R Z7836 u64 64),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4835 u14 14) u78 78) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2926 57),Z7010,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4034 u14 14) u78 78) u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1501,(R Z5126 u96 96),Z1501,Z1501⟩,⟨(R u48 Z2249 48),Z6454,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3232 u64 64),Z7242,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4426 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1750,(R Z5528 u120 120),Z1750,Z1750⟩,⟨Z2582,Z6634,Z2582,Z2582⟩,⟨Z3469,(R Z7577 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7643,(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z4498 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,(R (R Z5626 u96 96) u109 109),Z1816,Z1816⟩,⟨(R Z2663 u123 123),Z6690,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3735,Z7754,(R u65 Z202 65)⟩,⟨Z1156,(R (R Z4767 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1969,Z5994,Z1969,Z1969⟩,⟨(R u53 Z2758 53),(R Z6882 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3967,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1375 91),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2164 106),Z6254,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),(R Z7106 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4154,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1557,(R (R Z5239 u96 96) u109 109),Z1557,Z1557⟩,⟨(R u48 Z2350 48),Z6509,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R Z7352 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z7667,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4590 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5662,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,Z6732,Z2684,Z2684⟩⟩,⟨⟨Z264,Z3786,(R Z7786 u64 64),Z264⟩,⟨Z1182,(R (R (R Z4787 u14 14) u78 78) u90 90),Z1182,Z1182⟩,⟨Z2000,Z6058,Z2000,Z2000⟩,⟨(R u53 Z2810 53),Z6919,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z3998 u14 14) u78 78) u96 96),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1419 u27 27),(R (R Z4892 u14 14) u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2193,Z6366,Z2193,Z2193⟩,⟨(R (R Z3101 u122 122) u123 123),Z7135,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z879,(R Z4238 u120 120),Z879,Z879⟩,⟨(R u16 Z1609 16),(R Z5308 u120 120),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2418,Z6546,Z2418,Z2418⟩,⟨Z3372,Z7510,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,Z7691,(R u4 Z144 4)⟩,⟨Z1105,(R Z4638 u109 109),Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5746,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),(R Z6805 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3831,(R Z7816 u64 64),(R u79 Z321 79)⟩,⟨(R Z1229 u96 96),(R (R Z4821 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2023,Z6122,Z2023,Z2023⟩,⟨Z2882,Z6979,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1476,Z5072,Z1476,Z1476⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨Z3183,(R Z7172 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z943 u27 27),(R Z4303 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1700 65),(R (R Z5386 u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6594,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,Z7546,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3680,Z7721,(R u68 Z165 68)⟩,⟨Z1125,(R Z4714 u120 120),Z1125,Z1125⟩,⟨Z1946,(R Z5864 u120 120),Z1946,Z1946⟩,⟨(R u117 Z2741 117),Z6845,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,Z7840,(R u68 Z361 68)⟩,⟨Z1299,(R (R Z4840 u14 14) u78 78),Z1299,Z1299⟩,⟨(R (R Z2077 u112 112) u120 120),Z6182,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4038 u14 14) u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1507,(R Z5161 u120 120),Z1507,Z1507⟩,⟨(R u106 Z2270 106),Z6470,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3237,Z7254,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z986 4),(R Z4435 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,(R Z5555 u120 120),Z1770,Z1770⟩,⟨(R Z2607 u122 122),(R Z6650 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3488,(R Z7596 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43312 ok43312)
