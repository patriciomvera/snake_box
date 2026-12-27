import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s26245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 95663551791109) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 963865986091106350) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 1022431476971077688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312604388730732592) (lf 828750298272432160) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7453250302387237781643) (lf 126452763705446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 102263038115898) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 6493974566855176880140) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 122058542907486) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 113255738097692) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 125352782299236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038159) (lf 999902480899489806) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 122606352326811) (lf 1026907583170691102) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940559313576148996) (lf 15235252378) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257865) (lf 855780696290361366) (lf 15638257865) (lf 15638257865)) (lf 3252619))) (node (node (node (lf 1597587) (lf 112159112429644) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 837768495193604148) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 124807724646468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 8191291205416773091360) (lf 2056403) (lf 2056403))) (node (node (lf 918828891648401540) (lf 86867458637852) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 112158508449868) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960373522580) (lf 104463000600588) (lf 120960373522580) (lf 120960373522580)) (node (lf 3227925) (lf 122060556189790) (lf 3227925) (lf 3227925))) (node (node (lf 118207768879251) (lf 125352647884828) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 138001326899212) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 84672328171540) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 8191210140627843104918) (lf 8486285994806401679404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 138001327063072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 8191291199919214952470) (lf 1958125) (lf 1958125)) (lf 3506559))) (node (node (node (lf 1237127) (lf 117655261069319) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 1026919679543509044) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 124808529117264) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023655) (lf 120958896881702) (lf 2023655) (lf 2023655))) (node (node (lf 7600842263877932630150) (lf 927837185984806940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 1035941171509903438) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068439) (lf 7305586271203111387150) (lf 135804653068439) (lf 135804653068439)) (lf 3178789)) (node (node (lf 3825475609) (lf 7895990176750040891422) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 124807321600014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 120958896734228) (lf 128108474179749) (lf 128108474179749)) (lf 3490139)) (node (node (lf 12013838499) (lf 927836089694666796) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1022425978070679588) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 120957420388390) (lf 8389533805) (lf 8389533805)) (lf 7516422151))) (node (node (node (lf 1384601) (lf 8926511194) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 927843786276061242) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092016033906830) (lf 5903624713299868942348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 208915598884972) (lf 104465416519728) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 11879456911) (lf 98964502642716) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 117656066588758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558312547588464714) (lf 7674566188674247294990) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3457327)) (node (node (lf 102264984453258) (lf 7896125284738862252062) (lf 102264984453258) (lf 102264984453258)) (node (lf 21475295264) (lf 124804905746454) (lf 21475295264) (lf 21475295264)) (node (lf 135805189808295) (lf 120956615049238) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)) (node (node (lf 6641602578041397330052) (lf 94566456623148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996995) (lf 124807187660848) (lf 5167996995) (lf 5167996995)) (node (lf 7584210991) (lf 999913476821074000) (lf 7584210991) (lf 7584210991)) (lf 86870479208478)))) (node (node (node (node (lf 548871) (lf 95665833492487) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 95665028546606) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 15235268796) (lf 121509793849485) (lf 121509793849485)) (node (lf 958515) (lf 936852087324147744) (lf 958515) (lf 958515))) (node (node (lf 42334217805837) (lf 8456634373) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142049619144025096206) (lf 963882476483821644) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1761491) (lf 6494001588452941152268) (lf 1761491) (lf 1761491)) (node (lf 3178765) (lf 108864268337222) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 113258019799068) (lf 14161240211) (lf 14161240211)) (node (lf 3825524759) (lf 8456732784) (lf 3825524759) (lf 3825524759)) (node (lf 122609909481630) (lf 999920073085534222) (lf 122609909481630) (lf 122609909481630)) (lf 3195205)) (node (node (lf 105014166282383) (lf 86869875048478) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369543875) (lf 124807858569286) (lf 15369543875) (lf 15369543875)) (node (lf 1049465172316979368) (lf 8191183113528157863958) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375485))) (node (node (node (lf 172037) (lf 112158642372613) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 927840485325258804) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784587) (lf 127558584090728) (lf 52232238784587) (lf 52232238784587)) (node (lf 1728691) (lf 8560289137286418513952) (lf 1728691) (lf 1728691))) (node (node (lf 81604190059559036492267526) (lf 86869874556956) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 8412679181188222074958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 990899679556829196) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 999920077514719312) (lf 3211543) (lf 3211543))) (node (node (lf 7895918115861830975622) (lf 126452293746716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 172631513325618) (lf 1022431474018287628) (lf 172631513325618) (lf 172631513325618)) (node (lf 1892579) (lf 6789122476433113088020) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 1318945) (lf 7600869300864496861228) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 1022431475360464928) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 8560289131788860375062) (lf 1941675) (lf 1941675)) (lf 94567060045852))) (node (node (node (lf 335889) (lf 117656200593413) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 98964368916532) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 1044959922079203408) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023609) (lf 855785096081768496) (lf 2023609) (lf 2023609))) (node (node (lf 1140973581) (lf 1035923578652311580) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 113258154393678) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 8559964868217642598414) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326245)) (node (node (lf 10805780631) (lf 783713204097630238) (lf 10805780631) (lf 10805780631)) (node (lf 12685099188) (lf 124809334865934) (lf 12685099188) (lf 12685099188)) (node (lf 1044961022799544484) (lf 120959030951956) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151)) (node (node (lf 1351717) (lf 963864886713696300) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 1044959919126413348) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 103366442303544) (lf 7315693645) (lf 7315693645)) (lf 774706006386376734))) (node (node (node (lf 1138699) (lf 125351842578437) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 963872583295090746) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 8191029985643268849676) (lf 62127843434513) (lf 62127843434513)) (node (lf 1720444884832141406) (lf 990900781484392496) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 14026940557) (lf 102260621656092) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530148) (lf 125351842578522) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 6125057700878335901710) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 156132798865420) (lf 918821193858514974) (lf 156132798865420) (lf 156132798865420)) (node (lf 1597507) (lf 1022424877619511318) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 6789122477532624715798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 3154452519) (lf 837765195719196718) (lf 3154452519) (lf 3154452519)) (node (lf 13758980291) (lf 104465416806448) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 1044957169676255326) (lf 8523735119) (lf 8523735119)) (lf 86869874556933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962086723589) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1026916380874407982) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 124808529936464) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 1044938478381236256) (lf 811091) (lf 811091))) (node (node (lf 95117487743115) (lf 8926511228) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842320922066958) (lf 963882478899740748) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 999913479102775376) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 117655261069340) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512781245633052694) (lf 124804905664524) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827025) (lf 7674521155976508391444) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 105014032031895) (lf 1026907584915603486) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 16846127258) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 103364160061462) (lf 892971) (lf 892971)) (lf 3473789))) (node (node (node (lf 1220741) (lf 113255738097669) (lf 1220741) (lf 1220741)) (node (lf 3154468899) (lf 963869282344288308) (lf 3154468899) (lf 3154468899)) (node (lf 52232238784527) (lf 124809335308356) (lf 52232238784527) (lf 52232238784527)) (node (lf 7852564533) (lf 104466222448676) (lf 7852564533) (lf 7852564533))) (node (node (lf 113810124972175) (lf 963864884028997660) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 963883578411368526) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 846758103335731214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326231)) (node (node (lf 1253401) (lf 7527046288075924013086) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1044959917515800588) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328477483045) (lf 720657310145576980) (lf 64328477483045) (lf 64328477483045)) (lf 3211609)) (node (node (lf 2214830097) (lf 837764097012875308) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1022439171941974048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 103364831690784) (lf 1958059) (lf 1958059)) (lf 102263641554972))) (node (node (node (lf 1187975) (lf 125351037190149) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 918836584605384762) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 127558583386200) (lf 122609439662223) (lf 122609439662223)) (node (lf 1024123) (lf 882808892869345328) (lf 1024123) (lf 1024123))) (node (node (lf 2214731789) (lf 837768490630152220) (lf 2214731789) (lf 2214731789)) (node (lf 434227) (lf 117656200626262) (lf 434227) (lf 434227)) (node (lf 189121973370952) (lf 104463940567054) (lf 189121973370952) (lf 189121973370952)) (lf 3309863)) (node (node (lf 12416458905) (lf 810734800385507358) (lf 12416458905) (lf 12416458905)) (node (lf 105015911243935) (lf 1022408384810631188) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798918) (lf 990906277163565076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 88255274414894044227608580) (lf 94566456442924) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 124807321796646) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 12617728088) (lf 7315497005) (lf 7315497005)) (lf 918821194462494750))) (node (node (node (lf 10403029131) (lf 125353252061284) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 102263037837370) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226405969936) (lf 828747003227209740) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3195139) (lf 104466222612536) (lf 3195139) (lf 3195139))) (node (node (lf 7674638256168252850316) (lf 102263037575196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 126452159529050) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364451407) (lf 855780695753490446) (lf 69825364451407) (lf 69825364451407)) (lf 3440955)) (node (node (lf 18144022421519) (lf 927828392173748254) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 124809334931478) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 7674566193072293806102) (lf 57731273498665) (lf 57731273498665)) (lf 3408241)) (node (node (lf 127004935774371) (lf 918829989951537198) (lf 127004935774371) (lf 127004935774371)) (node (lf 1679437) (lf 120958091026480) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 990882088712699936) (lf 16040911023) (lf 16040911023)) (lf 783720902222528556)))) (node (node (node (node (lf 1204363) (lf 102263037575175) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1035923580263383086) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 16846127292) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 999903581619077152) (lf 2023651) (lf 2023651))) (node (node (lf 774698310208405636) (lf 783713199668314140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 1026932873548824652) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832672917) (lf 103363488972812) (lf 14832672917) (lf 14832672917)) (node (lf 3293455) (lf 127558114312296) (lf 3293455) (lf 3293455))) (node (node (lf 810731505810817156) (lf 7516930076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466997) (lf 792710506875322380) (lf 466997) (lf 466997)) (node (lf 14832771233) (lf 828747003764080660) (lf 14832771233) (lf 14832771233)) (lf 3342663)) (node (node (lf 122608365592731) (lf 86869741010974) (lf 122608365592731) (lf 122608365592731)) (node (lf 47834057990211) (lf 1022408385615937568) (lf 47834057990211) (lf 47834057990211)) (node (lf 811083) (lf 999903580947988502) (lf 811083) (lf 811083)) (lf 3383707))) (node (node (node (lf 188423) (lf 113258154016773) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 1035926877187555380) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 124807858028614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1040503) (lf 846777896155938854) (lf 1040503) (lf 1040503))) (node (node (lf 113811198697611) (lf 94566321848348) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703085) (lf 113258154115150) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631447) (lf 6493929531958414721038) (lf 122609976631447) (lf 122609976631447)) (lf 3408159)) (node (node (lf 5972893719) (lf 8486276979910565527582) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1022408384407977998) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598382910851810972958756) (lf 828743701202665492) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359067)) (node (node (lf 88521290481808) (lf 7896134299634698403884) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 1022418281489170468) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 120957017735200) (lf 2056363) (lf 2056363)) (lf 6040027141))) (node (node (node (lf 1187973) (lf 8322236421) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292772) (lf 7896134307331279798330) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8191291231262545068174) (lf 1044959923018727518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056379) (lf 120958896963632) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 98962086723612) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1026938371241181270) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205854838808) (lf 6493974567954688507918) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3522861)) (node (node (lf 837756402512576650) (lf 837756398149779486) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 1022431474555158548) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805324288199) (lf 792718206879268886) (lf 135805324288199) (lf 135805324288199)) (lf 3506533)) (node (node (lf 99517413531813) (lf 1035922479812231212) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 124805710544934) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 122058542628958) (lf 1957999) (lf 1957999)) (lf 86870479028254))) (node (node (node (lf 11476787339) (lf 126451354222597) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1035930177198932026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 84671791300620) (lf 14027448465) (lf 14027448465)) (node (lf 3547567) (lf 120959031246904) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 112157702848540) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8456732762) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641437727) (lf 8191183109130111352846) (lf 52232641437727) (lf 52232641437727)) (lf 3350935)) (node (node (lf 1288081172622204950) (lf 8412679154799943008286) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 1613893) (lf 124805308432416) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 8560009908611962896406) (lf 62129454227497) (lf 62129454227497)) (lf 3539313)) (node (node (lf 8486285992611741450374) (lf 927837189206294574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 124807187726392) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 855780696961450016) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94565516541959))))) (node (node (node (node (node (lf 548869) (lf 1035923578652311557) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 963865986225324078) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 124806918504504) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974965) (lf 990893083829141536) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 126452897923174) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 927853679464792140) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7674566187574735667212) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 127556101046376) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 1026933971449659420) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 126452159610982) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967038111) (lf 120959030902798) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 88521357582479) (lf 1035914782559649822) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940561512800755716) (lf 15235268762) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257833) (lf 990888685111476246) (lf 15638257833) (lf 15638257833)) (lf 3449251))) (node (node (node (lf 1597603) (lf 112157702848519) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 7896125296833490157620) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 124807858864198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 999887084515426336) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 1026907583170199580) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 112158642667596) (lf 131404458745999) (lf 131404458745999)) (node (lf 14765555860) (lf 120959030886412) (lf 14765555860) (lf 14765555860)) (node (lf 3277077) (lf 999920076709412932) (lf 3277077) (lf 3277077))) (node (node (lf 118208171548823) (lf 125352782102556) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 124807321583628) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 120956615032852) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 8191210140627843104910) (lf 783720900679024684) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217821735768226848774) (lf 124807321747488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 120956346105878) (lf 1941731) (lf 1941731)) (lf 3539327))) (node (node (node (lf 1368199) (lf 117656066375685) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 1035926877858742324) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 120960238510160) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023639) (lf 999902482510102566) (lf 2023639) (lf 2023639))) (node (node (lf 7600842271574581174406) (lf 963865983540641820) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524526737) (lf 1035941172449427534) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 675618015336906766) (lf 135804116066455) (lf 135804116066455)) (lf 3195173)) (node (node (lf 5972959257) (lf 783713202621235230) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1022424877082640398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307497435301) (lf 999902481302142996) (lf 130307497435301) (lf 130307497435301)) (lf 3539291)) (node (node (lf 11476983971) (lf 963864884297777196) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 124805576327204) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 103365905432624) (lf 7584194637) (lf 7584194637)) (lf 9060614172))) (node (node (node (lf 1646745) (lf 8456454151) (lf 1646745) (lf 1646745)) (node (lf 103915460059301) (lf 963872580879171642) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756268) (lf 120959031181360) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940559) (lf 918836583665713180) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 117656200806486) (lf 1482805) (lf 1482805)) (node (lf 1558312547387064394) (lf 720654011610693646) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3244337)) (node (node (lf 837756402512576650) (lf 918821191442595870) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475229728) (lf 1022405086409916438) (lf 21475229728) (lf 21475229728)) (node (lf 9076870068535266394310) (lf 999883789738688534) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211625)) (node (node (lf 8412490009117514285188) (lf 94566456721452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 138001327194160) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 14765211736) (lf 8523735143) (lf 8523735143)) (lf 86869740339205)))) (node (node (node (node (lf 155659) (lf 95665967710213) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 95665833852974) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301381) (lf 16845881532) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 103364831150112) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 8456634375) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328842871013457958) (lf 8412679180088710447180) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1728707) (lf 846773496364531724) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 120959568150598) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 113258154016796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422871575) (lf 1022395190134030348) (lf 3422871575) (lf 3422871575)) (node (lf 14967087313) (lf 8560289127390813863950) (lf 14967087313) (lf 14967087313)) (lf 3227973)) (node (node (lf 122606352326799) (lf 8486529181489698734110) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758963909) (lf 124808529657936) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 104466222333974) (lf 909421) (lf 909421)) (lf 3391869))) (node (node (node (lf 303109) (lf 112159112544332) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 927840486801653812) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 1022425980218163268) (lf 44535523139599) (lf 44535523139599)) (node (lf 1126035161941164210) (lf 6789149506826970382372) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81605370651179753903570950) (lf 837764092583575580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 8486466157483194499150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 990906276626694156) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 1044956073788506192) (lf 3227927) (lf 3227927))) (node (node (lf 963853893275631750) (lf 8322416668) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 172631513325610) (lf 124803965714444) (lf 172631513325610) (lf 172631513325610)) (node (lf 1859779) (lf 846764700808249364) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 2214846493) (lf 810742496966901804) (lf 2214846493) (lf 2214846493)) (node (lf 127007486173379) (lf 124805307891744) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958115) (lf 747685509408800800) (lf 1958115) (lf 1958115)) (lf 95666437472284))) (node (node (node (lf 598033) (lf 117656670683222) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 98964503134260) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 14764761176) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577798329) (lf 990893084902883376) (lf 16577798329) (lf 16577798329))) (node (node (lf 2214731791) (lf 95665028186140) (lf 2214731791) (lf 2214731791)) (node (lf 97318457376912) (lf 1026938369496268886) (lf 97318457376912) (lf 97318457376912)) (node (lf 1108003719927611542) (lf 720660612304338958) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162407)) (node (node (lf 12416393367) (lf 783713204902936606) (lf 12416393367) (lf 12416393367)) (node (lf 12685099180) (lf 1022439170734014478) (lf 12685099180) (lf 12685099180)) (node (lf 1062975421309026468) (lf 999903580813770772) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163)) (node (node (lf 55528894341157) (lf 1035922479141044268) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 1022413883576811558) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 120958628347960) (lf 7315693613) (lf 7315693613)) (lf 783713205641134110))) (node (node (node (lf 1006739467) (lf 125353251962980) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1026922976333479994) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 720660612170121228) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884832075870) (lf 990906279042613296) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 11879587985) (lf 1026922976333217820) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 125352647884890) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232909938767) (lf 846767998940528654) (lf 52232909938767) (lf 52232909938767)) (lf 3424567)) (node (node (lf 156132597465100) (lf 7896134291938117009438) (lf 156132597465100) (lf 156132597465100)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 846764700942467094) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 6912548903) (lf 837765196524503086) (lf 6912548903) (lf 6912548903)) (node (lf 13758980235) (lf 1022424879364341808) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 6125057710773940551712) (lf 8523735087) (lf 8523735087)) (lf 86870345105438)))) (node (node (node (node (lf 1204357) (lf 1035926877187244037) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1026916381008625710) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 138002669469776) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 936853186835775520) (lf 811059) (lf 811059))) (node (node (lf 112709673787531) (lf 8456732679) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510351) (lf 112157702963276) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832787653) (lf 990888684440387596) (lf 14832787653) (lf 14832787653)) (node (lf 3211535) (lf 14765490264) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 117656066375708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1396180759429300246) (lf 1022405085738827788) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 14966988961) (lf 675621313871790100) (lf 14966988961) (lf 14966988961)) (lf 3211591)) (node (node (lf 122606218076311) (lf 1035914783230836766) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 124809469182046) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 120958896750614) (lf 909411) (lf 909411)) (lf 3506557))) (node (node (node (lf 1351813) (lf 1035941170838618117) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 963869283820683316) (lf 3959808043) (lf 3959808043)) (node (lf 52232104534031) (lf 1022439174357893188) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 113811198713999) (lf 94564040146972) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719405) (lf 1026933971449757774) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 7674512145478718750734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 1677910037) (lf 7600833264370896437278) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 1022398488803180558) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 990879888884105236) (lf 57731139018789) (lf 57731139018789)) (lf 3227993)) (node (node (lf 10625473221738958618640) (lf 7896125292435443646508) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466154191170060422) (lf 1044959918857977888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 104464343318560) (lf 1859787) (lf 1859787)) (lf 112155286536199))) (node (node (node (lf 1253511) (lf 126450683035653) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 918836586081779770) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 122060555444318) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040507) (lf 891816092124102704) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 918833285130780700) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8486529212276024311894) (lf 3959857203) (lf 3959857203)) (node (lf 1549287205854838808) (lf 120956614983694) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3375405)) (node (node (lf 828750302635278484) (lf 810734801861902366) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015844126878) (lf 1022413882368851988) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 120956211888148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 99517413499043) (lf 1026915280557473836) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012103) (lf 1022424878693253158) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 14765490330) (lf 15906676941) (lf 15906676941)) (lf 927828393717252126))) (node (node (node (lf 11476770955) (lf 125352782102533) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 1026922977138868282) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 103364428922892) (lf 14027448525) (lf 14027448525)) (node (lf 3326211) (lf 103366441762872) (lf 3326211) (lf 3326211))) (node (node (lf 1204243) (lf 927853678659469340) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 126452293746778) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909873183) (lf 7674638246268285353998) (lf 52232909873183) (lf 52232909873183)) (lf 3473723)) (node (node (lf 52229017165847) (lf 927828392979054622) (lf 52229017165847) (lf 52229017165847)) (node (lf 14161600707) (lf 1022439171270885398) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 720658409657204758) (lf 62129454243913) (lf 62129454243913)) (lf 3441009)) (node (node (lf 127005338443943) (lf 7896134300734210031662) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 124809335144496) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 6494001599448057430048) (lf 16040714415) (lf 16040714415)) (lf 918828887084204039)))) (node (node (node (node (lf 1335435) (lf 112156226453509) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 95665834033198) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 124809469460574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 1044939577892864032) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 810734797835190300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458762415) (lf 1026932873683042380) (lf 131404458762415) (lf 131404458762415)) (node (lf 14765670596) (lf 120958896668684) (lf 14765670596) (lf 14765670596)) (node (lf 3326223) (lf 1044957171957956702) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 8322236444) (lf 1237015) (lf 1237015)) (node (lf 466985) (lf 1022413881831981068) (lf 466985) (lf 466985)) (node (lf 1810593) (lf 103364428988436) (lf 1810593) (lf 1810593)) (lf 3375437)) (node (node (lf 105014031999119) (lf 86869875228702) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 1022413883174158368) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 8191237156723686408214) (lf 811051) (lf 811051)) (lf 3408255))) (node (node (node (lf 319495) (lf 113258758389838) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 98963563429940) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929432590) (lf 124809335324742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798679) (lf 8560118003799113007142) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198828687) (lf 94566456066076) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 8486529207877977800782) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 6789077437138304417806) (lf 118211661586583) (lf 118211661586583)) (lf 3522847)) (node (node (lf 2214797333) (lf 774706004842872862) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 1022413881966198798) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076771388835266596) (lf 104466222317588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835)) (node (node (lf 1335331) (lf 927836087278747692) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 124807187562532) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 999887088542007328) (lf 1663147) (lf 1663147)) (lf 9060433948))) (node (node (node (lf 1253521) (lf 8926494810) (lf 1253521) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 927843783860142138) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781587041621250719886) (lf 5903597691702104670220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1711436586065756268) (lf 999902483181191216) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 1026919677798285340) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1035945569556414550) (lf 12148170899) (lf 12148170899)) (node (lf 189121973256216) (lf 6789122473134578204686) (lf 189121973256216) (lf 189121973256216)) (lf 3359023)) (node (node (lf 86871821664394) (lf 837756399626174494) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819218590) (lf 124804502585364) (lf 12819218590) (lf 12819218590)) (node (lf 135805324288167) (lf 103364429004822) (lf 135805324288167) (lf 135805324288167)) (lf 3359079)) (node (node (lf 125905692598437) (lf 1035922480617537580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 124809335062566) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584211047) (lf 120959433654340) (lf 7584211047) (lf 7584211047)) (lf 1026907585519583262))) (node (node (node (lf 13624270987) (lf 126452763590758) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1035930177333149754) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 120956614967308) (lf 14027432137) (lf 14027432137)) (node (lf 3383707) (lf 999920075904106552) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 112158508154908) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1035953267077333092) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 104466222268430) (lf 69825364418591) (lf 69825364418591)) (lf 3375425)) (node (node (lf 88521357615255) (lf 963857189192777758) (lf 88521357615255) (lf 88521357615255)) (node (lf 55530505150531) (lf 124805711085606) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282128667113555558440) (lf 8191093041535610290198) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359091)) (node (node (lf 1035920284480454790) (lf 963865983809404974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12248998395249496195084) (lf 124807321944120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510992432) (lf 7674638256163890004000) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94567060602924))))) (node (node (node (node (node (lf 90119) (lf 95665028186119) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 1026916379263713326) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 124809335210040) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 8191183119025716002848) (lf 958563) (lf 958563))) (node (node (lf 42333143932939) (lf 8322416645) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349391) (lf 927853681746493516) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 990879888347234316) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 891820490975920196) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 1035941170838618140) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 126452293828710) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14966972575) (lf 999903580411117582) (lf 14966972575) (lf 14966972575)) (lf 3547567)) (node (node (lf 105014166282391) (lf 86868935524382) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 16845881498) (lf 13758931139) (lf 13758931139)) (node (lf 15638241481) (lf 8191147084731138834454) (lf 15638241481) (lf 15638241481)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 112158508154885) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 918833288486420532) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 124808529952848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 999920074293493792) (lf 1859795) (lf 1859795))) (node (node (lf 25840603766799) (lf 86868935032860) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 112158642765900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 999903580276899852) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 120959567331398) (lf 3326229) (lf 3326229))) (node (node (lf 118208171532435) (lf 126451354222620) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 1022424876948422668) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 999883789604470804) (lf 843875) (lf 843875)) (lf 3490127)) (node (node (lf 8191210140627843072142) (lf 783720901484331052) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 1022424878290599968) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 999881586957287446) (lf 2056429) (lf 2056429)) (lf 8926511111))) (node (node (node (lf 1630343) (lf 117656670666838) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 1035926878664048692) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 124809335406672) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781975) (lf 120959031099430) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574514024582) (lf 95663551791132) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 797232803100295312) (lf 113258020077646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553951430) (lf 990874390923231246) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227941)) (node (node (lf 5973155865) (lf 8412499010814847860766) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1022431474152505358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070778040516) (lf 936853186030469140) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162463)) (node (node (lf 12013854883) (lf 963864885774172204) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 124809335046180) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 120958091477040) (lf 7584194605) (lf 7584194605)) (lf 9060712476))) (node (node (node (lf 1646761) (lf 9060728922) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 963872582355566650) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 846759202713157644) (lf 62127843434573) (lf 62127843434573)) (node (lf 14093884496544902529118) (lf 999903582692818992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805715085) (lf 927843783054671900) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 117656200904790) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 990879888481452046) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309873)) (node (node (lf 18143888187405) (lf 918821192918990878) (lf 18143888187405) (lf 18143888187405)) (node (lf 175925618933792) (lf 124807187447830) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394278) (lf 1044919786012475414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 810743598760230958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 104465416609840) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 122060555894878) (lf 7449927759) (lf 7449927759)) (lf 86869740339207)))) (node (node (node (node (lf 548875) (lf 95665967710215) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 95665968070702) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 124807724630084) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 120958896832544) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 9060728944) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328842871013457934) (lf 963882477960216652) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728659) (lf 855780695619272716) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 999907981544636486) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 117653784674332) (lf 1220629) (lf 1220629)) (node (lf 1396180759429398566) (lf 1022398488668962828) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1827037) (lf 5903633724897170210836) (lf 1827037) (lf 1827037)) (lf 3260741)) (node (node (lf 122608365609119) (lf 1026907583976079390) (lf 122608365609119) (lf 122608365609119)) (node (lf 125907840344261) (lf 15234973784) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 891816090379272214) (lf 893027) (lf 893027)) (lf 3416479))) (node (node (node (lf 565253) (lf 963883575726948357) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 927840487606960180) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1022431477776384068) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566565) (lf 846773497975144484) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723237347941498886) (lf 918828887084204060) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 963883577471844430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 999920072951316492) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 122060555403352) (lf 3277079) (lf 3277079))) (node (node (lf 963857191877664902) (lf 8456634396) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1414197357163462698) (lf 124809334849548) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1859747) (lf 855771900062990356) (lf 1859747) (lf 1859747)) (lf 3424599)) (node (node (lf 2214846481) (lf 810742499248603180) (lf 2214846481) (lf 2214846481)) (node (lf 127008023109831) (lf 124809335013408) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 792721505682587680) (lf 2056431) (lf 2056431)) (lf 95666571690012))) (node (node (node (lf 598041) (lf 117656200593415) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 98964503232564) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 15235514456) (lf 122609439694991) (lf 122609439694991)) (node (lf 1908921) (lf 8560118009296671146032) (lf 1908921) (lf 1908921))) (node (node (lf 3288473615) (lf 95665833492508) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 117655261102166) (lf 97318323159184) (lf 97318323159184)) (node (lf 1108007568553853078) (lf 792718206342397966) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211559)) (node (node (lf 10805780629) (lf 783713205037154334) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 124804905730068) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892455) (lf 1044939577087557652) (lf 1892455) (lf 1892455)) (lf 3342687)) (node (node (lf 88253503491431971867082756) (lf 94565516918828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 1022418281623388198) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 12752224410) (lf 8389501005) (lf 8389501005)) (lf 810734803405406238))) (node (node (node (lf 5033287691) (lf 125351842578439) (lf 5033287691) (lf 5033287691)) (node (lf 130304812916909) (lf 102262098313274) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 747682209934393356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 120958090936368) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027071633) (lf 102262098051100) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 125352782102618) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451415) (lf 747675609374965774) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 1279039888305586188) (lf 927828390697353246) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 855771900197208086) (lf 62129454243941) (lf 62129454243941)) (lf 3285391)) (node (node (lf 6912598055) (lf 837765196658720814) (lf 6912598055) (lf 6912598055)) (node (lf 13893198019) (lf 1022425978875985968) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 6493992592248802672672) (lf 7449731119) (lf 7449731119)) (lf 86869874556935)))) (node (node (node (node (lf 1138823) (lf 98964973010996) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1035923579323858990) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 15235252312) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 104464342777888) (lf 679987) (lf 679987))) (node (node (lf 112711552835723) (lf 9060728956) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155303) (lf 112158508269644) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832787605) (lf 104466222252044) (lf 14832787605) (lf 14832787605)) (node (lf 3244303) (lf 122058407919704) (lf 3244303) (lf 3244303))) (node (node (lf 12147925139) (lf 117656200593436) (lf 12147925139) (lf 12147925139)) (node (lf 1396180759026647062) (lf 1022407284762116108) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1826977) (lf 747682210471264276) (lf 1826977) (lf 1826977)) (lf 3227975)) (node (node (lf 105014032031887) (lf 1035914784036143134) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 127558583795816) (lf 47834058006599) (lf 47834058006599)) (node (lf 909387) (lf 999902481436360726) (lf 909387) (lf 909387)) (lf 3539325))) (node (node (node (lf 1613957) (lf 113258019799045) (lf 1613957) (lf 1613957)) (node (lf 3154468875) (lf 963869284625989684) (lf 3154468875) (lf 3154468875)) (node (lf 52232104501263) (lf 1044959921273897028) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800679) (lf 846773498109362214) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938911371) (lf 1035922479140667420) (lf 96217938911371) (lf 96217938911371)) (node (lf 62125695688749) (lf 113257214591054) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 693636815516778510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 2214797335) (lf 7895981169550786134046) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 124804905680910) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 846773496901402644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)) (node (node (lf 10805829785) (lf 918828889500385324) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489772093574) (lf 1022408385884373028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 936836693758705696) (lf 1859755) (lf 1859755)) (lf 113258757996572))) (node (node (node (lf 1384583) (lf 7516930053) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 918836586887086138) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491791) (lf 124809469722718) (lf 131406606491791) (lf 131406606491791)) (node (lf 1007707) (lf 936852088397889584) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 927840484519739420) (lf 5435957261) (lf 5435957261)) (node (lf 483379) (lf 1026938370301657174) (lf 483379) (lf 483379)) (node (lf 189121973370904) (lf 999883789201817614) (lf 189121973370904) (lf 189121973370904)) (lf 3391789)) (node (node (lf 102815008776339) (lf 810734802667208734) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819316910) (lf 1022424877485293588) (lf 12819316910) (lf 12819316910)) (node (lf 108203214755541699262988326) (lf 1044956069761974292) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424613)) (node (node (lf 125905692565667) (lf 1026915281362780204) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 1022425978204897318) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 122058408411230) (lf 15906676909) (lf 15906676909)) (lf 963857190736281630))) (node (node (node (lf 13624254603) (lf 125353252077668) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1026922978078392378) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 104463940550668) (lf 114912858316945) (lf 114912858316945)) (node (lf 3416479) (lf 120958897029176) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 963882476215304220) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 8322416730) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451359) (lf 8191147080333092323342) (lf 69825364451359) (lf 69825364451359)) (lf 3506491)) (node (node (lf 52229017165839) (lf 927828393113272350) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243881) (lf 990879889018322966) (lf 62129454243881) (lf 62129454243881)) (lf 3457393)) (node (node (lf 127005338427555) (lf 927837186790375470) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 999895880944042032) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695761) (lf 6789194540624220913696) (lf 62129722695761) (lf 62129722695761)) (lf 1026915279751708679)))) (node (node (node (node (lf 1597579) (lf 1035940071326973957) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 95665968250926) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 127558584074344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 8191237162221244547104) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 918821190502694940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1035940072803582028) (lf 131403519221903) (lf 131403519221903)) (node (lf 14765670548) (lf 999902480765272076) (lf 14765670548) (lf 14765670548)) (node (lf 3178773) (lf 999913479236993104) (lf 3178773) (lf 3178773))) (node (node (lf 5838725143) (lf 8456454172) (lf 5838725143) (lf 5838725143)) (node (lf 466969) (lf 1022418279878557708) (lf 466969) (lf 466969)) (node (lf 1712289) (lf 104463940616212) (lf 1712289) (lf 1712289)) (lf 3391821)) (node (node (lf 122608365592719) (lf 86869875327006) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 1022418281220735008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 990900779739562006) (lf 614443) (lf 614443)) (lf 3441023))) (node (node (node (lf 581639) (lf 117653784674309) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 98964368736308) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 1022439174492110918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974951) (lf 104466222465062) (lf 974951) (lf 974951))) (node (node (lf 6420178585566483398790) (lf 810743593928343580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 1026933973060452430) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 846759202847375374) (lf 135804653068487) (lf 135804653068487)) (lf 3244321)) (node (node (lf 3825410069) (lf 774706005648179230) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 124807187382286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 936852086518841364) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 2617548835) (lf 927836088755142700) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 124807321780260) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 1044923084815794208) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 125353386082332))) (node (node (node (lf 1384593) (lf 9060712538) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786292748) (lf 927843785336537146) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8781650092566125297806) (lf 846754804666581004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1711436586065756268) (lf 1044938479454978096) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956877) (lf 98963563118620) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1035945570361720918) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 846764700405596174) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408175)) (node (node (lf 102265185853586) (lf 837756400431480862) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825606689) (lf 1022439171136667668) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 104463940632598) (lf 128108608413863) (lf 128108608413863)) (lf 3408231)) (node (node (lf 125906229469349) (lf 1035922480751755308) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1044959919260631078) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 120959567872070) (lf 8523751535) (lf 8523751535)) (lf 1035914782559158277))) (node (node (node (lf 11476885643) (lf 126452159528965) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 102262903799866) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 999883789067599884) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 107764891746372) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 112158642372636) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 125352647983204) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364353055) (lf 936852086116188174) (lf 69825364353055) (lf 69825364353055)) (lf 3408193)) (node (node (lf 88521357615247) (lf 963857189998084126) (lf 88521357615247) (lf 88521357615247)) (node (lf 55530505183301) (lf 124806382174256) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282160193960214593576) (lf 8191102048734865047574) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391859)) (node (node (lf 1035923583082487942) (lf 8412679163596036030510) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827885064449117683724) (lf 1022424879901212728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 990888685782564896) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94566321848325))))) (node (node (node (node (node (lf 155655) (lf 95666572230702) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1035923578652672046) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 1022439173552586808) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 104466222415904) (lf 958547) (lf 958547))) (node (node (lf 24740957921293) (lf 8926494832) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 927853681880711244) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 8191075021639542636556) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 120959433932868) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 113257214492700) (lf 12013756563) (lf 12013756563)) (node (lf 3825623079) (lf 126452293927014) (lf 3825623079) (lf 3825623079)) (node (lf 122609976598687) (lf 999877188910776334) (lf 122609976598687) (lf 122609976598687)) (lf 3178821)) (node (node (lf 122606352326807) (lf 86869740830750) (lf 122606352326807) (lf 122606352326807)) (node (lf 125907840311491) (lf 124807724351556) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241449) (lf 846777895082197014) (lf 15638241449) (lf 15638241449)) (lf 3219847))) (node (node (node (lf 106501) (lf 112159112527948) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 7896134304032744914996) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 15235268696) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1044956070567280672) (lf 1859763) (lf 1859763))) (node (node (lf 43432789811215) (lf 86869740339228) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 963883575995449422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 1044939576550686732) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 999920076843630662) (lf 3162391) (lf 3162391))) (node (node (lf 711652314142883974) (lf 126452159528988) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1414197357163462698) (lf 1022425976460066828) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1876195) (lf 1044919785878257684) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 8191210140077751713934) (lf 783720901618548780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127007486189767) (lf 1022425977802244128) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941707) (lf 999920073622405142) (lf 1941707) (lf 1941707)) (lf 86870478536732))) (node (node (node (lf 204817) (lf 117656804884566) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 1035926878798266420) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945487) (lf 1022439175163199568) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023657) (lf 846777896827027504) (lf 2023657) (lf 2023657))) (node (node (lf 1187857) (lf 1026916379263352860) (lf 1187857) (lf 1187857)) (node (lf 97318457409704) (lf 113258154295374) (lf 97318457409704) (lf 97318457409704)) (node (lf 999917328870719638) (lf 8191029986742780477454) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260709)) (node (node (lf 10268893333) (lf 8486285987109820284958) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 124804099932174) (lf 103916399665325) (lf 103916399665325)) (node (lf 1062977070778040484) (lf 104463537471508) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244383)) (node (node (lf 8338730055520019054755) (lf 963864886579478572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1022439172210409508) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 999895884635029552) (lf 8389501029) (lf 8389501029)) (lf 9060728860))) (node (node (node (lf 7379454317793767374980) (lf 1035953265466703877) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 963872583160873018) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434569) (lf 7674521151578461880332) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884832141422) (lf 990899681972748336) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11879456909) (lf 963872580610506780) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 1035953265466703962) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1810637) (lf 8560009904213916385294) (lf 1810637) (lf 1810637)) (lf 3424565)) (node (node (lf 156132798865428) (lf 918821193724297246) (lf 156132798865428) (lf 156132798865428)) (node (lf 175925618933792) (lf 124807321665558) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076843046387410583718) (lf 6493974572352735019030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359083)) (node (node (lf 1368103) (lf 810743598894448686) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 124807321878576) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 127558114033768) (lf 7449927727) (lf 7449927727)) (lf 86870479306782)))) (node (node (node (node (lf 548899) (lf 95666572345390) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 1026916380069101614) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 124807858847814) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 999902482107449376) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 8456732677) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328842871013425166) (lf 963882478765523020) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14430134467) (lf 7305703363693911605260) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 120960239239248) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 1026938369496236060) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759429398550) (lf 1022399588180606988) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 14967087265) (lf 846759203250028564) (lf 14967087265) (lf 14967087265)) (lf 3342661)) (node (node (lf 87421577519247) (lf 1026907584781385758) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369609413) (lf 15235514522) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 936852086653059094) (lf 893003) (lf 893003)) (lf 3441021))) (node (node (node (lf 1155205) (lf 963883579015348302) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 927840487741177908) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 124807723810884) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 990888686051000356) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370723245044590043142) (lf 927836086473162780) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 963883578277150798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 1044956069225103372) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 963857191810515078) (lf 8456732700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559987) (lf 1022439170599796748) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 2214830105) (lf 810742499382820908) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 138003474546720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 828750302701617184) (lf 1958091) (lf 1958091)) (lf 98965106622492))) (node (node (node (lf 79791760605869320014184452) (lf 117656804900950) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 7896125300132025040954) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606491847) (lf 124809468690520) (lf 131406606491847) (lf 131406606491847)) (node (lf 16510681272) (lf 104466222546992) (lf 16510681272) (lf 16510681272))) (node (node (lf 5435957263) (lf 95665967710236) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 117656066408534) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 103364428939278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 12416393365) (lf 7896017198347805163550) (lf 12416393365) (lf 12416393365)) (node (lf 12685050028) (lf 1022405086275698708) (lf 12685050028) (lf 12685050028)) (node (lf 57731273252903) (lf 990899680093700116) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 94566322225196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 124807187578918) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 114361827016784) (lf 8389500973) (lf 8389500973)) (lf 837756401169678366))) (node (node (node (lf 9597722763) (lf 125352647884805) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 102262903619642) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540187664) (lf 792718206208180236) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162371) (lf 999920075367235632) (lf 3162371) (lf 3162371))) (node (node (lf 14027202705) (lf 102262903357468) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 126451354222682) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909938719) (lf 846773496498749454) (lf 52232909938719) (lf 52232909938719)) (lf 3391803)) (node (node (lf 1302559) (lf 8486430102297896402974) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 124804636803094) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 7231844335302459260950) (lf 57731273498697) (lf 57731273498697)) (lf 3375473)) (node (node (lf 88859811084653856798556166) (lf 918829989817319470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1022431476434206768) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 6789140497428692369440) (lf 16040911055) (lf 16040911055)) (lf 86870479323166)))) (node (node (node (node (lf 1204359) (lf 102263037575173) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1035923580129165358) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 15235514556) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 120959031050272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552868493) (lf 774706000279355420) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 112158642487372) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 936852085981970444) (lf 14161584277) (lf 14161584277)) (node (lf 3260687) (lf 122060556173406) (lf 3260687) (lf 3260687))) (node (node (lf 12147957909) (lf 126450683035676) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 1810641) (lf 792718206745051156) (lf 1810641) (lf 1810641)) (lf 3260743)) (node (node (lf 122606218076303) (lf 1035914784170360862) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630687899719) (lf 1022407286104293408) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 120959030968342) (lf 909355) (lf 909355)) (lf 3359103))) (node (node (node (lf 122887) (lf 113258758373454) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 963869284760207412) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465414) (lf 1022431477910601798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800663) (lf 8560081975002093977638) (lf 8523800663) (lf 8523800663))) (node (node (lf 113810124955787) (lf 94565516541980) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703087) (lf 113258019897422) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631495) (lf 6124994650483552600078) (lf 122609976631495) (lf 122609976631495)) (lf 3522845)) (node (node (lf 3825410071) (lf 774706003366477854) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 1022405085873045518) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 990888684977258516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342681)) (node (node (lf 10805829777) (lf 918828890305691692) (lf 10805829777) (lf 10805829777)) (node (lf 8486466157489704943750) (lf 1022413883442593828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 87971265708064) (lf 2056395) (lf 2056395)) (lf 117656804573212))) (node (node (node (lf 1646727) (lf 8926396506) (lf 1646727) (lf 1646727)) (node (lf 11068262641749675245580) (lf 918836587021303866) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 127558584336488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007675) (lf 103365904891952) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 963869282075574300) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1026938371106963542) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 6125039686479826386958) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3457325)) (node (node (lf 102815008776331) (lf 810734802801426462) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819316894) (lf 1022425976996937748) (lf 12819316894) (lf 12819316894)) (node (lf 108203214782563297027211302) (lf 720660612841209878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381)) (node (node (lf 125906229436579) (lf 1026915281496997932) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 1022431475763118118) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 14765506714) (lf 15906480301) (lf 15906480301)) (lf 86867458637829))) (node (node (node (lf 10403045515) (lf 125353386295396) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1035930176393625658) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 936833394284298252) (lf 14027448521) (lf 14027448521)) (node (lf 3514795) (lf 999902483718062136) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 112156226453532) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 8456634458) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364418639) (lf 846777894545326094) (lf 69825364418639) (lf 69825364418639)) (lf 3522875)) (node (node (lf 52228882882575) (lf 963857187716382750) (lf 52228882882575) (lf 52228882882575)) (node (lf 8338874188302428700867) (lf 1044959918186889238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 8191075027137100775446) (lf 62129454227529) (lf 62129454227529)) (lf 3482023)) (node (node (lf 783718705347707014) (lf 927837189072076846) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 1044959919931719728) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 846773497706709024) (lf 62129454063665) (lf 62129454063665)) (lf 1035922479140667397)))) (node (node (node (node (lf 1335443) (lf 112157702848517) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 95665968349230) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 138004280082536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 990906277968871456) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 963857187447488540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904783) (lf 1035940072937799756) (lf 105015105904783) (lf 105015105904783)) (node (lf 14094467220) (lf 936853185493598220) (lf 14094467220) (lf 14094467220)) (node (lf 3195157) (lf 122058542137432) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 125351842578460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 124807187365900) (lf 12416622761) (lf 12416622761)) (node (lf 122060556337312) (lf 936833394821169172) (lf 122060556337312) (lf 122060556337312)) (lf 3457357)) (node (node (lf 8191075032088930599054) (lf 783720899202629676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217785703672605851654) (lf 124807187529760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 8191246163922941165590) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473791))) (node (node (node (lf 1171591) (lf 117656670568534) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 98964502954036) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300615) (lf 1044959921408114758) (lf 114912858300615) (lf 114912858300615)) (node (lf 974935) (lf 103365233803302) (lf 974935) (lf 974935))) (node (node (lf 7600770206283894702214) (lf 918829986595848220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494582086001678942224) (lf 1026933973194670158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 855766402102116366) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 5972893717) (lf 774706005782396958) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 138001326915598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 103364025843732) (lf 130307766132901) (lf 130307766132901)) (lf 3473755)) (node (node (lf 11208532131) (lf 927836089560449068) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1022424878559035428) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 120957286170660) (lf 7584194661) (lf 7584194661)) (lf 126450682527749))) (node (node (node (lf 1646737) (lf 8456454149) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786243596) (lf 927843786141843514) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125265038) (lf 7674485122781442850828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 208915598884980) (lf 936853187909517360) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10805715087) (lf 98964368424988) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1035945570495938646) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547588464722) (lf 855771899660337166) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3440943)) (node (node (lf 102265185853578) (lf 837756400565698590) (lf 102265185853578) (lf 102265185853578)) (node (lf 21475295280) (lf 1044959918052671508) (lf 21475295280) (lf 21475295280)) (node (lf 131407143297191) (lf 936833394955386902) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 125906229502117) (lf 94566322405420) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1022418282294476848) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 120960238960720) (lf 7584211023) (lf 7584211023)) (lf 1035914784774340638))) (node (node (node (lf 13624369291) (lf 126452293746693) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 102263038017594) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 1044919785341386764) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 14765506748) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 963883575726948380) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 125352782200932) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12913288357382309134366) (lf 120958896685070) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3440961)) (node (node (lf 105014166282395) (lf 963857190132301854) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953832472922519257092) (lf 124806919045176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257893) (lf 846773497035620374) (lf 15638257893) (lf 15638257893)) (lf 3424627)) (node (node (lf 1035923583015338118) (lf 963865985285799982) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 1022425979412856888) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488242360368) (lf 8191147090228696973344) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 94566926483500))))))
set_option maxRecDepth 524288 in
private def p26245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128a79dcf3b05153cae31685c70cbb194432e46d78eee1b5a741ceb306c139f61198eba8cbf194432f426184c216f270dc48309da137a333c65d1e56199a6a6cd4d1d051c8e3bb87229a9b14cc73e4ca789da1992639cd4d194e059470d46ed9b620594639465b8cb61bb27f0c7950cf20d7a7efc22f1d753f4e1598fd29fbb0b4418c830c9fb71b8437946db8f321b6a7ecc20317b93f5e149829906893f5676b86fa9fa708b414547578eee1d5a348c0370f0a1a440554fd18bc61542340c7810d02013a7d9c46f1f66013a7dcc04f1f72073229bc62d0b8e148c18081c90a6e19743aac7550f061e3a7e7c72f0d4f1e14353477d8f1a1df430b4fcd885e12ac4174fcb8e621a7e3c3869e9f9303d408f4fc7876611827e2c30f0f3a1bae3c186ea9f8718c43bfc7830efe185a7e0c6950e671e043994fbf8f0a1a427d7cfbf1f5e2b3a7dfc4ed09ee2ada345c7870d153ef607680669f77013c0e78fb98d8619fa7dbc2f706913ece7d986809f6b1ccc7d9c7810e4d1a0e02786830eda3ec639a84da90ef0b8c1914875807e0aba362c7810d891d0643a887700cd19b6759835e82bf18dc276848309be1d043a786f50f420cac2cb866c82bb057c00c815c9f5f13c45574137826e051425944e586561bdc2724fad86e60db424d4fab8b9e19827d4c2df05ba3d8a37bc6f70e0a1d0a396c7830e591c963a787249dc7195c7714fa78e0a1bda3b0c7770ec11e5e159828c8ccf1e5c37683278ca6199c30783269f4b3b5c3c44ebb8cae3aea770c6571d6e0ca42ce8ee09e8b17147a24f378a4a3cda7d1c6350bc619927d0c0e1017d3e7e1cd85509eb7198c7ad4f9d8ada17ea7cdc2b306c53e661f3841a9f2f0f5c0334f219e42013a39cc5dd0e713e5633186648ed71774332459f8ed6167a3c5c6510c6e19a233ac6750f153d2e23285fc8cf719541f185cd1e95196e33d865a9f2709142de4f91817611727c7c38f08351ce632a86630e723d6a7c6c48909913e2e314849c8e731ce4332867b0c06196e3c4865a9f131e6439c4f5b8caa138426f85951eb53e1e32885cf056619841b18f858f161e3437e4f838c7219a2331c6510f2e1e6c33d86750f121cec33144cd820204ba164c48b091a0092163c2c900ba0b1a263c4cd0c36131a7c0c5eb1eff194c31c86669efb0fbc1f680249ef7194c32d8f799e7a3dde32986350bc6199a2abc5250aad3dd629485ef075a19142b44f7387ce3c227b8c21d042e151a7b7c5290a5a07e23b3c67b0ece167a3b4c59f05161da43c686dc9edb167c3c487990ecd19de33b87409ed717347b4c4f10ca63d9c32d87890cf61ce43cb8ece9ecf13c41f285e90ca6180c30386651daa13727b2c78d0e753d8e1f583e900493b5676a873a9ec300840ad437580fe0dd40848024852b0a541654f5f857217ea7aec75f0f393d6e30686649eb314ac29680249eaf18dc27b86649eab1e4438fc7770e3d0ffe2e2846507be02241ff4f538bf63d463c5878d0ee10c4e18e8313026a0d927a7ceb10edd3c262eb8f089e9b0f8c3298f4b8f3619d439d87970cf61e2432d860709b93d262ee8f478ca6199a7a2c2b90bf93d0e05d824506a20aaa7a0c24505553cfe29385d51e113cf679587969e6b194c1168f349e771b7c3afc7830ebd3ce611682b505153af675e859e9e6f0e6c2ab4f35856619b4794828a8ccb194c3324f3389ba0ffc797cf2f0e713cc63cb8f2f8f321c6a796c7391e571e643c446e18eee1b82794c6e10eee1e7a793c1f70be207ea792c04303ee17c47734f23805e3c6c08c4f218eda1a0a78fc36d07613c760198217037e079204cc02f04d6026278dc0ff01fa18aa78cc2d706793c5e018814f00cd12f62ae83d309793c56294855f0b793c4e0df81e29e2301141b883e7075d3c3e10c821704f13c365d383bd17513c2e1e783d108353c2632c823f0b793bee11d8efa9bd708141058dea897b010c25e4f078426083c6f64f058086086c0334f0381f60462780c0fb029e046225ec1fb00460eca25bc4bd096e18aa77fc15103713bf61ab835b06723bee2f882a89df301141e980669def09ac1664ef58cb20d5a779c2711dd10c0e18183229de30bd41914eef81f60be408c4eed9dd2026c2eb82789dd703940dc4ee9805e0262361c7870d853b9e10b8043037e07ea388c7850e2111ee23d80669dcb194437686f50cf619dc3c487410cc7137c27086070b1e198a771c32d1dc318542714edf8ca618e43364edd87b2019a2c6c58d0cc61e2433d86ed0ef60c9c2cd86168b1b16342c88617064e1dfc3c186f09db717cc2304ed98c86131276bc7990dd93b5633a879a9da70c641b04ed183420a640cf45458a4e1512767c6530bd20f94332860d09b91c0e3d183630cf319e43814179823a05e21c3c38700493b360ef8ec78a4e0e3c2a546ef8c5e173c32e466b8ca63b1c33d87891d8a1bbc33a879b0cd219ac301858b0cb93b1619486091d893b2e3cd8ec98f1a1bba763c6530dda1e5c194860f0cd13b1619585910cb93b0e32987390e7619ec33a87890f36196c2c586649d83194c334879b0cea1cec1f185d11d82184426e4ec18ca617ac11686671d7f167c3cd8ebd8f1a1da275dc2d506593ae616e81fa9d6f19541954eb5856617ac1af86671d671bec758c7990f2d2aee2ed85df15753abe02d80610599) (q (ReplayFast.packedGroup 6 0xeb42b150b38b3a0cb2858cedf0cd2165c307832ca15f17ac76f50ad84760aaa855c23b0b7942a60e582e8936b17344da50a7862e0c3a852c3330c55415e23983e70bde415a851c06f004942863208568942b17ac50a509f8c5e197284ec5cf04b1426e0a38126a133077c2a3509783da0a2a4dac5cf136942567ae8fe4a127149431e877ea123198c3344f358bda3cd2847c56b0ac94236317865ea117185c3c450898dee1382843c5bb04f9421616a8328a107086c0fe508180be0e4283fc59d09b941f6159835ea0f7122424e507989563a9a83bc3850935369616b82fe9a0f36940b88d0684e709cc2de50758292049a839c1df20e317542a5506f8be616f2836c33106ad41ae11f833ca0d30b5c3155067848a0d6a832c6770f4219a2831cf3d0cbd418633a865c818b01e4062505f847e3c6282ec24904960b2282dc0731dd141660e982788acf19042b35057875a115a82ac57f20213b0e76184dd0b1e1654829c65d1e7a1992393c7050e4d4146758904f89ba1654332504d80360b82825c56b0726158a2b3c57f0ac6159c2d085f1208b3dc482281f6a0933cf432e50478be2158a822c1bf0a8d410e1b683aea083197481fcfa5065140f610e81f6a077053c191503986fe1c3c027438d8ba60e342a25037848a0aba81ac077017940ce08090318296049a817c2290b1140b61128322a05712c4396873ca053053c08c5027848a0cf2805d00b09c10b4e1698328a04b01dc06250239e360462810c5cf0cb9407e3538672a03b139c1c7901b8912126a7c7c47307ce174c2738f8ea033174c7c7501780ee02fa80ac47307ce115a809c5cd0cb940462e9838f0a8940362e68fc920173cb432e4ffd9f4a3aea7ebc0e301853f46391873e9f93120c7e3c3e309b93eae11385889f3f0f9426e4f838202049a7a6c4c7098a12440934f3981c2030a79ac22d0b3d11662d784589e670db41d94efd83323bf2791c03d201914de328853689cb195c2724ef78caa3cca778c6510b193bbe01f900a9ddb00547e34ee387c63b8a0afc65702bd3b3e0a68f229d8b00bc7764eb58ca23b1270dc6531d691e6631d8f9e8f1b17ac79a47878b823d323c2c4f11d9d1e0e2928ffc8f0319647eb477b80723f223bbc5251fa11dd63298e1a8edb19447d547658bc23ce23adc6531f051d4e0a78eee8e9f0884778474d81ce3bda2aac5250aa914d629185348aa314942a841cf8056073a0e6c02b03990dfe016837e870300b41c0408f804e023a045c02701150236013808c823f00e408f41138052044a054c037015102b601b80ac815700dc05540af806e02ba0f7c03b03dd0e0e016838283a300ac0e84111805204421cfc03d073d0e8601e83a0873b00f41ce43a3807a0e8a334c6530cd1154e29285528dab1e3436a471d8f1a1c723a5c78d0ea5185e3cc86168e531e643ad46e98f321ba2386c76d0e191b1e3b686c68d2f1db434b47178eda1ca238ac76d0e2d1c2e3c0870a8d9f1e0436746ab8f021aaa350c7810d411c163c087148db31c1436c46bb8e0a1aea35bc7050d6d1c863a787208d6b1d3c35a459f8eee167a3a2c7770ee91b9e3c186e68df31be43a6470f8df21c3a39bc6f90e6d1cae37c872a8e331be438c47098e961d92372c74b0dc91b463a586d08ce31e1c33846cb8f0e1c22337c7850cdd1a1e3c287448d0b1e1436546178ef6185a027c687009d19fe342804e8cfb19fc02746738cfa013a008c673002119c63388010865713d419486150ca60cac2ce860f0b2e199439dc79b0f1a1cec26e43298cae0ca2196c65706591986328866089c3195427044dd8caa137226fc65509bd138e32a84e28a73148c29c453b8a4614ea21fc045087d3fe601f8ff89f4300fc7d04f25842e3c92793c0431e4d026607380989ee3149c7b84f1f808a3c7a7a1c5f31e85133602084cc9eaf17a47ab4f198cb23c62789c2171e253c060188f00897b087425e4f0380623c0a0fbc04303ed07e602181f883f7010c0fd41ff808607fa1d9c04507650ede02283b6876301141d843af808a0eba1dac045076907f602181fc83c700cc0f14eb980863ae21a2c6590689027e017809e813700bc04d41c78a5a071a1bbc52b06ed04660188118818300fc06040c5807e03122b4c5290ad104a6020812882570104095412f808204ba096c0410259030e01f80c2817b00fc05e40bf807e02fa04ec02f0139028601780a0824f010409345478a4e151a2a4c5270a91159e29485668acb14a42b245638a52158a0f0c03303c1079601981e4872300d41c8433d8cb20cf219fc659067d0d0632c8340868719641a146ef8ca21bba2a5c5270a953fee01f8ffa9feb19447fa4f6f80863dba807c785046208d4337c66f002140361de8fb2a01702f403c900980f616f2803d007056e0ae44d2500794360acc4ef5005876614ac1b9862aa007123c2488024a00316d42d980811eb13ffe71a8e47061235fa7fec5e30aa53fee07184411ff110fe21f837107613fe603d80be9fef3fdc27b84fd12f93fde4b984fb155d3fd632a865315f13fce02284c69fe318d431b8adc9fdf17ac2f18a169f8f00741f78fc69a93122424f4ca3994635240b28e169fdb0fbc05b80809fd7059463d4fe9892618aa7f3c015002e056a32dc6510cb53f9629285e70c7a07b42a946678ca2199a7f1c031006a) (ReplayFast.packedGroup 6 0x47fe06c80cf19b547f621780aaa3b700a48ed51fb805204fc1e491daa3f3065481a51f781ba3ba28fac02f01ca019a220c441089216f2193c22f064d114e31c83190cda3d1a14ec44b08a616f2149c293053a16f2898c3b900be1c1c89883f1013547ce0c990bc84bf12ac08f408f84a6023a12bc2570b22097a864c02b027200e41e690c8a323464408851f188a20eba8f7c01b017947b6228901680071c54790800307393b760778edca3d700b41e28f20a3d309e413f80e701352d465a8854f16ad479e2558b768e971d2c3ae51e580ee3d628f1c03f00a2478615782caa3bf032c5a251d58bee2ea27ecc379093d2f268ea8c35078631225dacbb51fb22f228eec14302762d6a8edcf210d46044287fc5270a5a43fa8ecc41101352ed610782091769475e016802b177d47561e583c718593ee60de8fb8a3a7034406c8b28a3a300a40168b54a39f038414c82caa39b0054028809a97ef0be48d24b39807600dc59c4bdd80de03025e5cbcb17ee08145ee4bcb842608245e551cb8d5a047a8e4c13502762dbc8c98b5aa38f05248e2c1850371470e19481670d6a1bd27e7c11f1f9e134a8c9c147232547061de867ca34b149c29691a4a37f006404d51bd8a662e928ddc135023d46e601e803916d546de30c86250a5214ac26584c908860ec28dac0b108b946ce294852d03f546c6293852d04460792384c48309bd19fe384867ea35f102c8d6c3d50721467e018919e8e1f013c3878382a3571e6c7648328a353149c294805700aa16228d3cbad180a0d745f951a5844207928d1cb9d172e0b945a751a1987a313c2558b72a33f03ec0388f58a33b149c294806300c216228cdc39b187d1c9e393846ca33316842d482aaa32f135c38a8734a32b17542a2519381f204628c8c6a50e6e134a25dc4bb098618aa8c7c21b03f5463607c81470255462e16e8249067946262b4903d0ac5461e2a582230a894616324862aa3070394210518181be40d28bfc041007e069a853c48309b9232e85388caa2fb0d0c0cc835aa2f714a43229176a2f3127c20a849ca2ef122431547998a4a1e628bacf2d09c545ce32e8f2d1f3d45c68108f510ecd429e85388ce8c2f0b4431f86168d0b083c342516f823a35da8b6c14b025945ae3c887450bf145a67588f76a2cf0eb432284c4994f18dc65351598baa09f2853c639119a17042ee87871ebf19748aa8788918f3e9c3d18f46918b0b5c17e48bf8ada176c3b348bd9e8e165c19647ad857209623b3c5c51ebd1d663b386d28e4314d41fc87210eb11e1e3c388c70c5a23323d5c3d707211e1e3d587ad0f0e22fc2e988cd0c5e22f4273838f0936152c251848d03ae45623c3c8cd0f0e2312464c57f0c9d230e1cd8f5709ee1e7c39184368f0f232c46786031ed6177446087870c12180c27484ed1186190c24484c509920e4c1d6811b11923d1c873879d0ad61bac853864ea2cb0ae41af51638ad60ac42fd516188e63e62766c5d71d99457e30e82fca29f15ac7a382b9229e1e7a250c38f0ba6152c17d84a0a2bb0bec251515b83561c0c7a35159822e3d8c8a951578b8219828aaceb11e8d1e1e3c386648ef31b643bc51538ba6106c211854501d2161c2c28066a2a315b429a514f8e8a17ea8a6c61b0c9d452e7a78664a1af0e3c25050998baa4262090c01f003204848744f1187660ebc78890d6a29304ac8a3c105020618aa8a2c06f01ba3ba404d910b017a450e1f385f3215545062f882a6a143007c0c19074884b03d4089441da142162220cc4250b4e1072204c419081216f289fc2dd04920d0a89ec54f03dd44ee01380d50ce544e629e840d072144de0688027007203d433e869f226544d600f801b02c144ce0b281108e331c64358513186d60dfa22fc05b0135116622c845e9b3f00f401c8d9e8d8319fc37282be8d0b00ec01581bd0ae607bc34286c10ce615dc0e7468f86fe1c3c34750c780c2431a897c61b093944b62d085af084142ae2eb90aa9f7705443a74573805615cc2b68fbaa1fb170487e512b87821a02894ced31f0a104e2e0909e880b101420985bca24b04cc07a8177022244940555127888a0302892c6a10d29448e083862aa24303d4088511f8382079288ec21703ed446e2e98546a2331114071847ea22f15fc1c8511580e2026a889c07d02b5444603580ab011a443e3458692a21b01ac056510b80de037405f43279d623b5c19351098cae441c2cf86f30f3e0c9a883c60b0c2644167a391039d960cb2880c0e9013543fe10f81e4a1fb3d4c32e50fb9efa435a87cc2d106320ba27cbc0351f2d43de1e480d91f6543d61aa80bb06ad43ce164849ea1e31d5429a50ef819a032c6fd50ed81b2033c66c50eb879231225eccc3917b2153c628457d8cfe1c242be50e9a0061322873c6351eee3d743bb4f33879e3cca872c1bd0399438e13481e2871b15141c68f32a1c30a6486fc0e10589419e1a19067067d437611f8340a1b73cf433050d9829204b286bc5ef0b794356038815aa1a701dc0ad50d181ba0282867c6e705d543361689092a1970d1416f812ea193083c79050c780b60b2a862c3e30801430679090c0a187047431f90baa1831cd426b50bf8b9a198285ec101025142ee18c82d1061d42e63d087931dbe19a42c586030cb942de331875aa1631d0c33b8fa70f4242c285ac5ef0c8a))) (q (q (ReplayFast.packedGroup 6 0xa41b580a70d3a38b421282e305ca391c0a8832287070e0c72a85191cb10e0e00c8383191648cc72c43838242397472b8039079a102c69a802905da0354860426582de06e2057ce5d1cae0f3422f40139afe048472e8e57079a102c69a82ed0032004c02f83d1079e3954728922d04ca12a472d838301b202bc6fb43839cae34d401c81211cba0f34205802905da007c790867d0d461b2c212838305c614bc29981e51c59099601c802917c22f8c26990c10e5e035406786a70ab102be5f08be301aa033c6458cef03164512009cd7f0072048472e8e57079a102c69a802905da006400b8013003e02bc252845f1bee3c4472d90e90c8a07ec76286ad1e42031c1324ec5881634d477e877a88bf00a417681651b86322c72c845f218102be6bf80211d8a02bc77e8e5b23e233bc9158df71e23143c72c4efd82de005c009817302ee37dc6e18cef1c9e037c81a82a104cb09940334ec5804200e40908e5d1cae0f342058d3500520bb435686b11e421cdc3868e5b09520f3426c470d875e110c8f88e55019e33ba057c02107660ebc2138d7f0072048472e8e57079a102c69a802905da03cc00f811f0952396c22191f11caa33bc06786731f7e02bc6e1828303ee3bf472746bf9e421afc0d946a582de1a92383c16519163964363c0e923b11a9600c81732456396c677864b888e038c05f455999161dec677816f2289102e2058d34824334d4205812084cb05240a88ffe8243395c13280f31a6a04443528737024200842ac8e5107ae136c26a83bf079212947298e55246a103c88b45599a6a099407981110d46048432582ed23d6031c00c80170026007c04d82c922f1048669a8121081704fc72b41219916099469a80f3002e004c01081110ab2031c02580d101aa03246fb8e5519de0f640338e5702921b1c729844508160482363cd7f0d4a1cdc91f41218032005c0098021088a0ebc05f818b02411566645826501e634d432582ed0032005c009801f00422f845f191db0772395c8fd83bf1caa394c164923d17c22f8c30e855907660ec425d84b7084e11146bf8e5b19de01ac892440b8ab20ec2132cd350032489c6bf82651bee05946e18c8b1cb2395c22f86c707920f1472a8e5108164402363c133007200a4176868288bf031c06c911508223952140c4a52375099669a845f244e35fc1328e2d0502484c72b80ed1caa031c099803900520bb407983c91e421a8c08982e50c9a391a140cd3504ca117c9138d7f0e0e322c72c8133007238b401482ed01e6007c0a88e571c8e0b9408986a30d8e0a040e690e5001e38d4386923b1ca51c361df869c85030bb40438f210792146472a427784ee16a41404707826638b417680f30032005c00f91f501ca3ba40a88ec5049a391c11d82e502261a8c36390e5246d117e9148e57027e0f5c72883d31ca60dac1ec8e550772017c07980190956117c38886a72446097c213842f1e35099613292288c97007c01e803b1ca648ec71a426597c22f8c3258e5104ca0f1472b426597c62f843838e530c96394469a801f1cae43cc38681e1226214fc29783d3026600e401482ed003200845f08be3245e0e0c36587310cfa449c132809b1e22129426b5127991609f406a80c9047639548938ceea45f00641f8809b19160fdc72c85171ca944c6099803900520bb406386828e1b43cc2978d3517c62f843838e530c963944099803900520bb400c801305c60b6c0ef842505fe1a8c3868f210706031c1f88ef9013a054464580d11bed43ce3838e531a6a04cc01c802905da007c0f282e305b610943518f2105fe004c0638ef9003e0c840f247198032005c009801f21e5192e00c80170026007c2a082c903ca0b6c17f864b0c551c1e69a8133007200a417680f30032005c009801f00421c6472b80a71ca20f5c2a09203059207941718113093a45e4351840b19163c8406a8e54814f12ac099803900520bb40798019003e0dac34e842505c6079429783810e0e1b2c38886a7014e19f234ec4ab00720bb407980190d3a1a8c38886a71e42029e1ce825f018e109c0538f1b82de48ba38cc3bf1cad156e38c83a088bf04cc01c82ed00320f641eb8e551ca244ec8988c8a85db0bb472382151cba081c71a8201003e2f845f1845f0ab63c6a22fc2ed1c8e081c71a8201003e07ec1768e47041a38b410a8e5d003e080422f857f03c9117e17682db05fd0bb69208e5d041e38b400f820105da07840f285d5041238d40fb823b04fa404400c845f06450bb6100801f05da490600b8013003e00641648be117c6192c91e523f8956135a2adc55b03f548e60be914485db39741048e3503f619041078e2d17c22f8c91c82eca47b18ac0838dc2a47715740fd52398212370a91bc1f71c6948d61e983b2a467105404d523181ca026a917c0bf19dd48b61f883f70136322a915c171245335fc913c1011b85489606a83f70119488e1de839ca443169c23050bd82f642f290fc06b243b0324055521ba28e04a290cc1010255485e03780dd01351fbe1118ef88fd71fbc3f58066a42b01c4762512b807a44aa909c013002e019a170c1c105c10bb6176862aa423190c32083b2a41f0bb40f2520d82e646ea905c36d1e660ebc904c5ef0ac9481e17b9028a40b04240b04f0185ee3c02039c07300ea16f2901c5410721480621881750155) (ReplayFast.packedGroup 6 0x33746b581771c1d33964cc82b71295336e6728d7502ee389265eccdb1b2a05d465e4cdb82e605c46804cbb997638146b4817719b532ee67c8d8902ea32ea942c23f05ae0d1c1a1505f868e417a7a5c5df1e9532e60ba8cb8882f11cc22e4407880e105c2de52838c861322940d0c724b149fe1f184e2a4fb01cc04d527ba3d201c413f527987ce3e4293bc1ab1b7149d607380a0a4e716842d7841aa4e317842fd526f8afe49b63208564a4d733fc70681711b253d8600e8f60a47b0d4491e5269809e1cac236526780be018c0dc52558ad607242a3524da4aa49344f042ed87960bb2932c21f2489498e7b284e2a4c315b4583525f8e521dba92ec2a7054a17cc80b525b9d5e496607581b8a4af089c166525585720acc50e525387ee23f2928c07f00e21082927c041007e0692926c2b7134d492e5638af709d62b8a924caf315be13ac56152478b8a0972922c0e10599461e28280bb03450e1e2e985450a8e075c1c3454b8a96461c0f0478b89f61e2a7c8c5f31f21490e122835106891cee653848309da1cea920c071013d416611e9058a2c717c415391630ac948f61228f189e77179c15b8f3aa47703e40945237a2da04b40a382fea45f18e47588ed71e8e165c75d522d9e561e2476b8eb10c5a171c8208ebb0c1e165c7a34be38bc22f8a915c24505ae07d4914c1d3038d11ee23e847a9eb713d47ad5227847e09e2911d203227d3cee0f68f3b23ed483e2ee82b908a53ff61198ffd1e55483632e87891dae18e475d85971ebd139627a8edf0cd2165c2ca860d09c9482e1e983ae9f3b0adc7ce52038036007c0ad52018bd60adc3818edea0170f8c8054759856a08b43ac825ca3fb006c11e91e8a3f71b643ca51f78ada3f922b9c5750ae543ee29490fa9d7f194c75f50498b8241228f1c05523c5000e01e8002a1ef050c87b5005808a401277bc3e31ded44de31c84d48e170f34385437f877e0dfa5f1c5c117c51a9627d86a4a20f04d489b509b81f2426a461c5e911850e362e9838c8b27164c88351ed8bba3dfa728c0411ca1023e069808ea3d7033c8fe51db819e48028ecc3cf2415097e09c825ea393050c8e45133827644ca888c0c9222144f6104913c84d3039c1344edd84463b7289cc3d92271150e1ea85428e33045438c51918442483a8a8c3d7240544c610e923aa1cb080c8725127832e47b23ccc5e50f314436064910ca1c7087c87150ef819e43ba876c0db21d926d62e089b48f0718d43c1477b82661dea3bbc6350eed1d4e01887528e9b08943a650f381ba43ca892c06f23ed2f7606e8bdca0870f3c821443f87a210fa792c1bf1e493c7e1e78f1e9e2700cc78951238be602ec1574ebf8a4a3afc7bb4cf982e205cc67c4e55856e3f8420942db85b63952824d0491efd448609f9190a23b06ac1b048c789e2138226ac8c71d7513462c58591220909a610f826905990136268804d09a9445e1e480db0ce51d8e07480a08d971b2c3b15101892e18aa879c06f221617cc05e5069894e465c253842d07393ffe01c81390d01073e0de81ce9f7b019402f85f305953dc628384c69e37038c2238f11832e405a77ec5a708b93ba62f9845a9dbb15040f2470b842a0514340437f894e1362004c02d0e161a04004837e9d8f039c2ac441181d2104488a4ec5844e3b7203ec07f00fa16f272ecf7103f5395616c80248a8710342a183909ca706fc88e43f98b9a0f8c1fc4e5182923ef2723c65920d138d616c82db1ef938b61ef83f899df3d442fe4be3856e17ea386d09f05a2422a27cc3d1076113ce279897f12ea13ac4c444f389f22ac42798ad089f313e42778ab8855b05340dc42a5855a16c4152428d8bc20a32383c79b1d924212352c1790d761e8c76f445f88be106a351c1d5038d1a767ac836d0c560b74012467f8f221d5c29d45638b7e45422b0c0e50ab301c4774445f8bae3ba420c444f82664482009d2290026395a176c67f0af504861d792090765041e084912280270484252801300ca008425584a91ca6396c1d7844f0766041c10d8229242215920c5c06b05d9041e09084ab1ca600840098065094a370c08381090766046c5f08be31ffe158431541218316048428e8df6884b174c76342ed819202320c5ce55031604e472b418b85da062c69a42ed805200e400982ed01e6117c2ac84251e421aa41e5869f1cba088c1148e2d1c8e0b940894559819e33bc06a8c8b024237dc2ac81891c9d15665f08be32289117e35684258ef605bc0908df70026102e030805d0371048601c811b0026017417680f3003204d46e180fb1a6a00a42128e5501b2048479086730d5a1c443bd920d02de48ac72d8e4f19de47e415080bf23da38d47ff84271ca608a420583a2884b370c07d8d35026a03cc00c86a50e0e46ec354869f0221102e2a78e5c870700b41e18f208027004c0c5c0fb1b8504861e48e568027489c00940af87a211141d740138242397472b83cd081634d417680f3004235fc01c801323b602bc25284a90956396c729870d07a2395406c80d5019e37dc6458cef08a2062c88540af879a4642053c6410ac5004e6bf80390242397472b83cd081634d401482ed003e004c72984ab015e37dc0538e510706031c07280df01da44ac3398c8b19de395434a8711085e44341d182830a9e48da053ce57024239741e6840b1a6a)) (q (ReplayFast.packedGroup 6 0x42cc196879b0b2e19927cfc4831f3d4e3e1f392c88f073ddc7ae8782a7030f441d94f378c763cda9b4c3ef016e118294cc4ed0c6e120c26e904f25314bb629192ec9edb0384165465b8a46171c7b68f2a8807196c19643fb8806163c1fd5103a7021e22333c66726d2182488153699e8e180c333520ba65e4da489148bd8f421bd416a8639117915962b4856506e2482a7edce7d03da3f6c145421b9ca607dc10d82fca2ab088c0f14f858bd63e6c7c286fb0c06455267dccfb1c0e05c46c54769845a0acc3b44f378bca3cda761c48309da18dc76148c787ca231a894c1ab2251427e2e6909ea71b1d447588f48a71701c40125065a0ca1382974c6150c1a181c97451b5806600c4180447588ea46d27d2cfdf1f4a3caa9c4c61509b93e168108f851f354e1e1e983b08b97148c2e5538581c20a5c1625383829213229c0ceb11f0141467c490508b97172c79a537f9cb233fc1438e40a6fb057488a823f04f94dee0739114a6f33ddc53b53778c6e4b9a225c5bb08960aba95cc233257135366a68e30a6eb141422c5229862a0e4c914460f9ebe183c82053738bba3b7a9b8c2b505194dbe2b68798a6b34d64809536d89de3f22996c56d26594dae3c48ed71cf94a7e94f873ea61718e4985507da0fa40828fdc615065938168fd8e04a6d30e4c0f38a98a6cf3d3c7a353658f221d145f153638bba13ec31b8664a6c30adc7a5535fa1b61e2a9aec6430c9d4d6e07582cca6b33d446a3515b8bba0ae48ad53578a2a37929aac2b91e954d4e31b876aa6a313ac8064a7b81763e4476d8477076529e615b836294ef29dc53d8a78a69f0adc116924694f7170453c8a7714f64d3686d91eca69719d43305349874a11629a3c3191ca94d1627093439daa1d6a7dcc2031f714d0603580a8a67f09ac763533d825a049c3219146a6770534781533980b6046299bc5df21f941be122906e8aa3176c2a852eb8cee4baa99ac48309d63e7a8aec425071e4572999cfcf0002430295dd2bb1fbd167e1f1859ea62b3b2433a8ebb0b221972977c501262946462938e46953318d4977477f8b822a620e0c1c123211c36317870c8d3b011434e459b8e7a1d0c3bf8fa70b360cb2998c1c303fd4cbe05d8edaa65b176c2fc52d98a024b627a5c5c31e9540fe81f865ea6571d5432e532986da0e42859cec91eca42ca350c6a1089d4c9e2ee85f8a64b170c4db4fcf82723f3a234c469086d4b1e2fc92c707f94c4e24d849d07164c4a859d0b309b94c8e32b85eb0466167a364c7370d914c8632b822f0b8a167a98fd30f09e24b8a98ec987023a2b3a989c11700cd3b2e2f9931289cb0cac76584e4a63713ec567504f9f4e1e8c37a8677090613b482753198992191478f53178b760aa298ac48922cd4c4e05d82a8a62317a4515530f8bd213c4332530d81b619f24fbc5eb13ed4c2e16a92e8a61308ec15449f78bd227da82bc50120ad456611f915884b708b415a825a8207040c0974197832e434a983c5c10cb94c16291908b1e554c0e1d48376a19f433c3c75301845e44da825c3df0bf2412c21b52ffa28e04ba8b1c24322c541260a5812a84ab1774824425184a209542cf52fd8bd64bee3ba8ed5194d4be62ee8ca6a5ef01f40b0523180e248c2882c5eb0466441297ad1ab1e8d4bce15a85faa5730f9495c52f18b6209f2977c5e30aad4bb62df859e8da70c9c369523b8bd24b82178c2f10c55425e11682b3212d48362e7920ca0fb3e1483e5189828e48ea6c0c3ad0c8a17bc8c44cf19bf236040b88cf0a5d71e4c80947698a4a179c0f68768a5d3134490652e78bd63d1a972c5dd0b823d7a971ced51f3d164e2cd8592a0c717ac8318f46a5c3173c7af42c584320b1296bd2d70689385e6818d9702e2385a80fd01f023d4a4603e92908dd31ba437d46d98db21d0a938c2b724e1351e15b85e10bf9328602880248df3328470a81651a8d004637c8010a5bf14942f283e50b3d37261ae8dc8a5bb08b41598e048b1b194416a863f0b194b6e1e690c0a5b311cc28f52d7847e0d3a93cc50524f14b562cd861306594b4e32e92d18f124b3e76b9084a59b0ac413d52cb8ad64b2a8b1c1f522c50d061a2834105ae0d3a965c3170c9d05e60d58178a59317cc22e52c78ad60de42a252c5879611b293cc47324f14b0e2b6863d0aa14b064eb856d13b9461e1a891868d7f050435f52bf807600dc14752bd8c3a193a95dcfa520414ae62f6859ea56f17dc1b152b586320baa770ced71f123b82959c043008a15a2958c06503f14abe1c98556a55b08b4702476583da1d92955c1ab02cd45968108f8522c94aa62e98544a4bf1e6492f85faa54f177c2fd528b8a4a4a2a952c05b237d4a8e2328e2ca5431d0c7d39084a53b172c3ab86d7253a09741bc808308314a7e3b08798a53b172c29a529b89c64a662ce8ebaa51f177c947529780e2058294ac17f03714a4e2f98456a523041c0b0528f88ca17e2946cf8909c538a62f086e10e8a1d947148766a51718ec3bf52298236133a847c6e10e8a0a2c2fd8e2983ce423a6bcc2d92451339e7148ce702ee35e2914c23d2451105e1f38416a513090c0fa81c687eb0fd42fe4163803a058a943c17519e12a662e185bf1531389623983e70841058e01081629c0b02242e8825c9b13350464d81651c1934060e9827e99c735cc0bb8ce299f3) (ReplayFast.packedGroup 6 0xcc45bf4531800e287c2938a130b8e18b496989ec86f74ee492b41138a5214b4049c21d03f501660038c0900022fe40898319000201644f3835112ae23840d58c170a362e7a02cc6270b6a0d0c5fc80590a5246d417e82ff27a63b9c049411382262d941ab81911701044e089800117f216d431385270b4614a42968309179e07ec773821d1e1e0bf45dd8c1d135e29045268a210a624aea089c00106322fe202cc04100860162049d09b00b1001e294852d050607fc049835517a207b458385290a5a0a0c0ff809306aa2f4429381ed15f63ff40034093800214a41bd855503da044c04945558a5214b414181ff06f62dea049c09305060b1a1bdc5290a5a0a0c0ff837b17a20cc45e7437b81260a0c0008529101e07b444093d306b6265c4948bfb03560c245d18b6702924962049c283000214a4049880f03da22041bd93d306b64ea45f39181050e2d021bdcb7d0a5207b400082b313ba044e9428a4706322dfa049c5290a5a0a0c0ff8bd1179e0cc4294852d050607fc5bd405996ca0c245e7400794ee07b44f6400186f641a432686190b5616cc31286270c3e149c294852b0002001c1c883f109ce127402c842708e6024c80284570a2a14142aa8113148d15568758bd90cfe4f448e480d90a4311b47da84da82272c1c5828997225224a2049c50123263e3202cc0070c321894294852b0762016426584c50a06426a02cc64d0a52001c29583b100b214842938ff501262bec5838af315be0b443188f2b090618fc84540938c9a14a4003852b07620164293837b0aaa0de48348bd901262b8c56c8ae50ada16fc209863121e1024e0498c3f0956464c5bb40938a4e044c2b68093158e0e6c5e041139fea2bfc5808aed08260b44317904e81273fd4298856d16122bdc79582d1209d016629385291482291c5258a2f146e15b48cd400780c601941914001a0d219342aa8bb506f618642d585b30c4a149c29582e3063e0c8402c839107720f541e780930a36143424c8457098a1cc45ec93d10cfe050c26d80d902261cd400380011e411cc6293852915f62c1c54f8af315862b7c316935082272f6426d87310d3e044c5a88b5e8127189424e91d7182d01661bd80350c9a16cc31285a30716139c24e91d7022a1d0423e8059012610823a0c5270a52019c3a08883111a15b460e53d1a73e30da33fc67f174d43ae87583cd07963102875d0eb18a146be293852b235d4e7e624854f17ad19fe5cc854f176515565fb86250aaa4f4424e455586f615545fb81c90c4a4e7c33f850d093919fe1e783d50b5616cc22b83790a4e0e2c33f8aff157e119454d539f86f60f548d282f5182115562938bf706f619342d585b30c4a14ac24e851709ce14341c88aa5079e115c5648b0908ca1554624467f8b8e18b433f8f2aa5830f1c1e68c2ea3af053c9cf50698a5214b48c74c59876230aa59ed3d32485203e44181ed101d0dee1bd91a505f2189424f45558a4e14a4930437b86f6189462c85550936145c28d84e7167a4b0415c9068967b16d42d185290a5a093413c827f044a485c07381fb167a0b2c60a8bbb18222e7c5e780cf0506050c34250698a4e2eec6068be10a6649d49e48a9a98b3193460e85558c4a16d42d18555093e053c17b939f069e017411291bf04f51556312849a86f7149c57f888b0a522c148eb864d0c4a0dec2b8856f0936146c9ea892d035e06c4790873509b630bc2998bc286f7193461a8529160a18f42938aff111618945848c5109360f1428b851b0a1a139c7958c4927aa31645518791028603641bd876109b641a439a855503d60e0a9ead1bd17654f4e0aa81571eb146fe81484e7237d4f4631285270a564f0424f502f8a4e14a41ec902ea79f052c9099030a79b2de40b28b4ca79745e41c853c9963e30341fb8c1099432c4c5cd8253172d0166296852b00b232829e3cb7d16fe0d745bc504fa09e1e3a5dbc20d04222eda9e2c40f07214f0e0a481b8a783139c1c853bf9fc23caa8ded1bd172d49869308b00a77b18ec2a953bb816e1172995d32b0a693be62ed85df15852aee28685170ad616ac2d983d308ae2aea5ffc21d1edd1e965dc8c03173a300401581430792136c39a8f21007a00ec3d28bff179a087477c53b98a4e14a402f805d0b114e1e2ed9170a66f081c790525f8a5214ac9c34abb8c4a149c294850d1db24cdc57d8b01157e2aec56c85c124bd4cde9dc8b07158618b499b53b98b7e176c2fd87730ee21d7c33a8f2b15921e6457253b784320b32960c5270a524b029dac6190c9d4ece293852d04ce087c0f151d5976647545cd53b1a2f2485a9d7cbc50a6630c29d6c62509394eae21380c2a3cb04048f253a997f62f9c1ae8ba2a74f17047b453a58ada439a96bc6d50db90cfe96b833e9dfb168477e53a38baa15fc2a353a1a19e19729cfc2f7064548862d09220a73b0f7c46147ef80661fba3cbc22d0f2d4e6e31c8fdca733173c86d92e6a3fb17540ea91fca72f17bc1d95229a45213ec27b8970a45325ec27e8aaca2c3175c8b04a998c6a07b47c0879f0f3a1d8437592291531411693785d50afe41129cac2931ddd4e4e177917aa6070f9c1c29302a09f120c945428f87c61382144c28f0b2e0a227edc5e71fb53afe31b904e8ba3178c11785d11d7d3f461f293351fa210f29c8c165192942ce2768483209e)))) (q (q (ReplayFast.packedGroup 6 0x18643128041008a132a3a6c03f21451c868648fb08e2703e47ac46cd807e203a361c5290a564e02298c143185d0ee6619800f16aa00c42d585b30a5214ac2528b77094e2da4615804123120edc9dd8f5886f7003c5aa803102e605d45b48b4300824792007c00f17fa0dec5f583b90a611aa628d8ba486f7003c1bd8bfc8b9314b4295802f2715155610c82971edd0e5e2e4872086070a648fc400f801e145c618400f970e003c5f5906917a600a401d8303040a0ee45d2813b185a30841cb828716860a0c4468195204a109c87b8c2e872f30b444683970d8209346068b8706620d2a1dcc51b18610736072811182a24a52052c0df1dfd003e0528ba501d6003c0a89295170d003e0528ba501d6003c11290690b5616d48f040a5814a2c948348bd3060600ec1cb8029027620540b28bbf04061a0435e81b3184205bc5b28b6920662e1a052c74d1819003e052800f06060ee40e68ba502761a7c3458b2502ca1554126808b001604422aac0e1044a0b321dcd1a505ea30320e6c225001e1b0c83481cd21c230821a9c15124b107365e98bbf040606f40a88225049a21dc0e64303985a036c06780d514422faa052c8811819003e834810d00522f4c01d8a4116d204cc5b383b90cfa003c61680d506062c92007c00f17a629045b4813316ce00a401d83b90cfa031c07a85550506031c354871307a20f646178c2b186a097c255854f02de02941d193ab1685003e5e98a4116d204cc5b3802900760ee433e80c7021a0d4c5928303001e30b2181c6270a4e14b406d80cf01b22fac5a18ba5044a438c44081510605003e52083b916d22f4c36687130aaa0f441ec8c2f185630d4255913d0a9e003c1d0455597a629045b4813316ce00a401d86a9077219f407a86190c4e187c2948c2f236e4014615825f02de30845b28beb01ae2d421dcc39707721864313861f0a521554617435397a629045b4813316ce00ec01486190c4e187c294896f06a6018c0a88c2f174a034433e83970aab0efc8db855492df1a4c063867d072e038c0768b43174a05c49a0439796fa30b21a9cbd314822da40998b6701ea00ec014835317d6308455d8b4301a619f41dc86a90c32189c30f8529148e047c2528b77200a30cc615819d077a0e5c1ca8c2d088e25ba523c16f148e30cc0b98b509577034c349934102ee291c619435394822da434983531686032459e934086a729045b480f502661aa46108b6506a6047c0ce8b7718650d4e1128299064643841a991f925092906349814b18422aec59d8beb16fe2dec5928a411686066c14c80bd0032049a5bdcb3b17d608940a5810d0c4e149c29690e30e9a0c0a520c69318422aec59d8beb14820ee45e9803b00520324617813f16f529065bf8225029601049e7806702de06140cd802f174a2d0c5928a4126812dfe294852b00be038407780e7168630b4592910d084e10bc62c4b3b9842052c5e9803b005216ac2da85290a560ac41028b3b0552066c096812700322dfc5dc805f0166037c07183b1174a30b4615813b23812ee60a58c210b6a16ac1588b3b0552066c0938019017e04b45bf8bd3040a00ec01486190a0230bc7a6813f088a19f41e48c2c96ff186406380db017e30b422384451e992cee6108b3b018e034c06b80cd164a2e945a1806f030a02f259dcbd30052193461a92c1167604fc6174b7d879230ba55dcc2105062aec1ad488d8bee22325bdc67d16cf08244464a47948e2d9c5a181711749291e5b38ba501ae19f45c38f1b185a449c5234b77895230ba5b3c513185e30b41e4930c96cb2cf45a180e1053247e45c34b519dfe2e9259ec17102ee2e9428a8c32967700ec104867c911b193461a437b911a2f4c1bd830916d2308484d8abb83222e1a523c3bd1855290606580d116862c940cd829900de031c05e437b862e291c5aa8bbf05ca04f48e8803b0c32290455d8fb9049a0dec3274abb8a4e14a41dc92c11f5630d2523c62727660bfc87f4a41818e291c5f58a41174a0c245b48149238a3082523c0d701b6291a54fc349037206241a24a47974a14746164a4181960344510cc0d16862c94440c06f013120569d98c0c8f4b01ac294852b23b648746168427086a13e46154555a00a30aa298c35d1749044e3818f7680b3032c06b8b3a800f1ad40b640018226223402c93b3000e000429385290a621554510881517f62ee45e6829906a2080c5238589277246741ec92590f4a47fc60048158a4e001c02c81130a62155415880010c4e0c6440a887514820d8c37e867511020d1c1bd8a469483291c1bd834711c206ac4ab4a21844e291a446c5290a5a08640fd48759442010c43a4881949a3cac52048758b5616d41a88875144115561588a13143e4efc18c89e7068e0b1a298c113056218942938529148e3eac1eb85311576126a298c52714fe2c2457f82d50b8e18b48204113800216ac2da8531111a1554440835702260aa40ca8189278d044e00086190226193a523c0012769220602c8531111a15541988001110128863138b3c911b00042b593b4902b46d440a488381be0ab2440cb8f0a364f1a407c0310a5a14ac03b80fb00491d0619883488e6317042e38afe8aab16ac2da82a7022630a2298c0070a62269c50f8527142614a450c8f2b0f221d1445f8a1c8a6314c4003805900020d1c4f3831917f6) (q (ReplayFast.packedGroup 6 0x11b47da84d28ae3060400783d7035223041148227234d103e06b80d116350f5601e803b17a90dfe0a08c0283f303648ef418b98a2479c61f4181801e07e40c5818106fe305c2da862701be22040dc818902fa0d1430c864f06920bdc9d6437f8a3607e20c0c18103f2146c5a4418b83f2060400785270a560f5c1c8837f07aa12640c58b41029a06e40bf8b3487ab203c0fc437f801e07e41bf880f01be00fc1eb83b90a4e14ac1c880350b6616d431385a30a5a053436684991f2e1084892822300de09e40128115153d0dfe28e81f98302003c59b81f907ae0ee4326840f001e060459b8a470a4e07e41eb85290b122e745d48b4f027a08741118b99172e468c5d5803b1736036c5a7802907920dfc1ea8fb883f3103c0fc86cd16f107e60fc8b7901c20c0c5d141f997521a2458980d5169e2ecc1e58571172e083c015803f006a18642da85a30a5214b45cd91d5194209ec3fc882d23ca2d8c09986c105062e7c327834f05c60c7c7dc81f9173120b658993cd116d1a86312862702164cfc5cf4689a42e10545d64571a76a469417a8b9e89af08a478b444385f646c21eac5270a5a09348aa8ca08783149c29583d72781062e2d985a301da460a0c0c00f03020f040c5800f0a3a20b20c5c529084e3c7c01a85270a562e9c217843517522ec41ea91af06f60e4458983f103161a3439993ad17560efc2218b63095604e426b44438146010407c90010326426a1e0c181001e0f042b88ba70886149c29583cf072214a47998f1f008a028c2d585b30c4a117425f8b630d1245e48cf8b788d130fc42d985a3162610840c584990d1a1a845a744438a4e14ac5d383cf07220fc42948f1f0c4a46bc1bd844316262ec4888817702de2d8c84d849c8ae31474051800f0b5616cc2948a210b6616ac051845b001e15c4344800f07ae230629385290b111a2605185ab0b6a089c10e8bed17aa0aa414388c08ae3028c2d585b30ae2116c61f85270a5224122b8c5ab0b6614a451043c18302028c00785ab0b66149c294839316760f04344857108b63124482c9051576240a2b8c625235e12740a685710a4e14ac1ea839107e244440b780ed037115c61bd8b110726149c29583d507220dec8d785a31c4a144c2b8468987260f5c34480c9019a2aac1bd83b916352aae293852b07ae0e4405185ab0b66116c594841511021ed48fa8227043a2aac5f7828717ad1a261c980a30d122cf45a8806b16852d460518393167a1a24293852b07ae0e441f880ad0d261a2c0468b438a3a2aae293852b07ae0e442d585b30b6a116c59484150f6a22044608aab23e92cf61eb83b88d130f5c1418bff0a3a2f5c14383b917dd0f0629385290a562ea41ea91af06f60e4458983f1004e01ac064808d22221a34344816f1f7e02b414183c117fe2e641438fab17350f065d98bab078200dc312870b093a2e745fb8b97041e3ffc84d8b6296770e4c0c080a30b5616cc231845b1676149c4818b3d0ad61e944844b3d8a522414293890315762eca59dc5b3072616ac051846308b6060428d851518aa0e4c30c8625189a131425388fe8ae3186431284c50ae21aa447f4abb8ada241a555c21d055125be07282ac8303003c0c0896f15562aec5d64b258b8e18b47bd4abb86f62ea406785270a56126420a8bab06fe2d3c1c8813f176600a402f83cf173e02845d3827104d610bc78391d51e452aae58993cd148f12645d64a41827212ac8604881806a1894293852b00c60184029805b11020e42510cf1f1e66140422e496f830221da446c5e320a522069898625071612740a69213023121de28d8b8e905b14a42138f1f0a2a07a21bdc5270a560f549e241818302203c1bd481598aa30ec2578b70901f189428d849c83d307a4623842f18791e9631685c726551aa68d086a9094e12a45b546a9987212bc5b74571829242f21bdc37b030200dc051800f0c3216ac2d986250a4e14a45d88b4f0052103c22e8ba91e3e033c2188ba71e1a2eac262813f094e2aa45558aaf0b8e18b479587910eae14d42b685711f651726293852b00e2105484092328a63010408085c8881f46bc5d6437b8a2a0dea1dcc5270a523eaa1bfc6250a4e14ac1eb93ca86f714345d64181801e00d430c85270b4614ac07d849906f60dfc1dc8181081e3d64928839107ae2e7c780864e881f2ea45d580a30b5616cc0208045101e2d8c22d8fcd174d060624c85b30a4e168c295814d0302103c1c88eeb0841103e0a6818100be06e21dcc49918a90dfe01b85270a5214ac1ea8391081e0dfc78f8511189e2cbc5d88c3d004e03240a683bf18363c0c78082fb180e2f1c0a2820d0d050dfe293852b07aa11cc1c8437b801e12645d6851d09d216cc24c80a30b5614a422e8f1f03d2189427486190a523c7c26280fb006a149c2d1852d0a56313461d84a7155620bc7ac9251072201941eb8c570a9e07ec5ed41e9886210d461b408ba21e022a007cc310d5230bc00783c903d1003e00781e98a2e30b2007c00f16aa2e1c61786cd168603ec29884630a1a30cc1dc837b03d22da4020919f164a134c7e087a483d3003c5aa86cd168630cc218837b0b56118c2d9845d185e03ec1dc80cb0c321894294852b023613241db882d18560dfc01b85290a5a1cbc39a8fbf0d4e3c8408f8201001607ec05481e917a513661e484d8901f) (ReplayFast.packedGroup 6 0x70c6d481b307a2062c6d080c1104506ce03c85d50bae00dc6638d9f2652366c0d991191b4106ce6cf803b1afa01e42ea81c31b52175c06e8c6901820fdc41140dd83f201e401b8cc7007635f46cf8bdd088a36840d985d704ea17546bd81c31b52030406e886c838708741e9855d0b1106ce01b9125198d062e1e883cf1b420fdc6cd40dd8a66366c03dc3cf265101e601b8cc7007635f40d98037198e01e40718da101ba31a40708d8500ba00ec6be8d9f03ee07f472981c30aba35ec13d8da904a603043fc4079806e331c01d8d7d1b3e2dd45b981f900f20a740e1807b03ed03060c585f71b0901ee6cf803b1afa01ec2ae8da916ea00dc66381f900f20eb45b9829d045611146d082191b0a17dc40288410c7e222c01b803b0bd60a44794866480f7367c01d8d7d03f22dd401b8cc700f22dcc998829c80f3030400e801b00f201ec78a92b1076107e601b8cc7007635f40d9c2a11b3106b60aa82df2485062e01d8d7d006e331c14b82191ed906061e8844508fd026632c834880b3104c025c789008f3ac48f6402f808e14740174047808e012c00183790b66168c20d9217188a033c5a4404b8a3600be0248b790092011c017804b175100be0238049019e036c59b8b9b005e1b34350404b88222eb2017c02f0a5a14ac3a6404780b2035402486190c4a011c26584c90a02062c28a8ba8808f01640248181035a012c0238b630a322dc2025cbab0a323132023c0d301920124023804b0006147459b8b9b174e02642aa836b095619fc8cb83a0835b060402c80c901aa01242d585b317522d140d98c450a1e115c0d641b3831230920d6c0c7202e2e2a0c0c0590192035400183790c4a1b0c5a28b8b0d9a127a02cc0491626146c59640498096034406580590092474c58580990aaa2cc458b8181164e153c0d68b0f1622000c0c08b2706d61b3478d8b0d165e05cc257855b0ef506b602480d1163e0124068805901962c2c2aa8b1723a602645988181164e153c00185270a524ecc58a85331646066c0d6898a8093016406c80490e4207e2024c0cb0092145c5a4404980920606222818a809301640248411007e3c6c298802f00de3d64079809903662dc462a8173030106ce30c86250a62133c02c933f007e00bc0378f590aaa3e840aa800103662f3c62b854f187506ce29680590a4e438c00183790a5229dc0d993af18ad06ce293852915a6057c573418b8a5214ac27c404980b201bc02480c716c22e0c0cd8299017902661ec83b8809301240b781732216111c5c9404980b201bc01f802f1eb2026406380490182109c2238445023603cc0c586a92375062e02586ad0e2a303c08d800306d61aa41ce410b86d60e72024c05900de00fc0178f590c4a189c08d810b0532012407991bb094a1b0c611825f184d012602c8299050601bc04c803f0aaa1abc3688bcf0a5a149c871802f0092031c1848bbd17f606f4112902f029e07bc0338c2907a2153c61141818236011c0258003084e111c22288151876047c1b586ad0e2a0e7202cc0d701b201642078bef00de1b1c5f9400f877a3c82001c00f06f60f04001404f8a4e14b45e590e31769000e001804f04124ed48348bcb20d22ed49d98bce809f000c9da804f234a0bd460e412981c20c0a027d0691769000e007837b0932000c007837b171a013c2e48b2a809f000c0c0800f06f646bc87591dd16b6310406c93b50ae20f54014867d0d3e314461c912b0d7a0594883913303662dbc079816f2061000e9da800f06f646bc87585710302000c1f8804f02520f540a183170a421a0a094c37b001e46bc87593b50ae214ac293800307e21264027818b0722018c02f83d50302050c2e49217013600640348b4d00521a048608b89166a1a5425284ab23d62d840b7812883170f540c08143001e46bc4168b5900524302027c00f235e06040fc921723a5000e007837b235e06041d1837b001e46bc87593b5031615c400183d50302050c18b8711082a1484027872b085a12645ab442da35e12642138b59169a11c4217842d0bee2ccc5ae8b5301c23c4220ac00f235e126420a8b5916ae10bc90b8b328e230dec00791af21d64ed42b883d50302050c01486828a4300a40158027101e2c321ead06907a9000e0c08143001e46bc00187110a4220b6252800f235e30dc25384ab188e2db40a591f317151c4600791af03020e8e06381f923a601bc91940038286134c39787110006036406b81f9186e2fbc1d18555273d000e269873508da000c61b4571801e0dec293852b079e4f020c5c1810286003c1bd91af0a4e14a42958c4901b2062c78f83cf1e66109c1c884a507e211b20c5c1810286003c1bd91af105a2cc42b88c4901b243ac61f803d004e1a0435e81b302de19f434f93b5093243045af84a5031644cc0a580f3025120b661f803d0302003c1bd91af189203640a190eb09322d7c01490c1031614c45ca45718302003c0b2849916bd0dee312849d03020dec01380d1189a2e3c60b81430d9a3c045a48c05006e15c462b83cd042a1a0a1bdc37b1659203e58a8bf716391a26213850886f70604007837b0d12036406b81f917de1c86037809918211a26312849d001e0dec2b8872117ee203c8c98181239243ac344480f8e420bdc60b471380821c4a390c57127691a2662b8c4d178a1c845b8446d8792))) (q (q (ReplayFast.packedGroup 6 0x1f5a3bcc85504b600b41958851071e4044212901d1f1e128c2c2883d10620ed43bc839b10220bec74247ad84420c8a3bcc4130f123ac47bb885e8ea33d1c3cd8ec90cea3ad23a5c4650f59152e01685d3071e152c743471b8b9a1f7235bc751111e096c44287791086140435e83930e3621bc2b686b70e961dda38dc88f110a2164013802d1f1e20942e190c522d21c6a3bcc751111e096c44288590bc6009c0168ca70f3e1d5c38f86b710de3e3c41285c321891ade2df86b68ea320d43a8877910861fdc7ab888e8fef1e6c7b2933510b11de6442825b106a15b4437888f23da1e7c38f83fd203a20921fec027005a0f7c2e1846507f91d4641a825b005600b4442877910de16fc29c87511d6218f4447930f10b11fd60da81b700cd1de63bc88848f7f1fd43cc477984b620d42f28027111e47b4873879f07361c7c3a288430ece1ff442c85d507ca407441285c308ca4b1a3aad3171dd11ade015802d0ada14e212dc25b10f9152e013802d00520e3c2128ca91a9e09c417d854b0036007c99c8ef28d67198479693348a77175411f8347250a077c766927a84b7096c419885307ca1efc013802902d61acc35b8f890f2a138c303865e8657171c79587550655096e12d8878865700ac016862d0a75096e12d881d10da214a12dc25b14ee0cac429425b805a000c32c88750f22096c3bc8803228640843fb477990ea1e7c7c0887e84b70f9c2e0802d000618b431788671026174c76685550fee200c438877904b521d61f3802d00061d1443a862d10ce174c4388555100521d612a887e84b7009c015825a90e317842e0862f10264044766856b25e61fda436c5c10fbb009c01687dc865721e42e0832b1f4e1e54330432b9cfa200c43c85c1004e00b4195881d0fbb0f8c3308f5508010cae43f832b24f21f72389c14b030a4cf20fec1fd03fe019401183b0806300c4389486b806221d2430c03127a5216e0189312870f00c41c3447b806211ea42bc0311ca1212e0188e3485b700c416d469d80621a72422c0311d892106018905c907f00c48a9482d806243ea415c03121d1209e0189002904700c4800437580620dd2410c0311ef920560188f62859300c4164480f80623d62402c0311e090096018802480cf00c403347ff8cb205723fccc931cd60fdc73347f59eba3d5a3bec5230c620b443be47f38c4a186c31092fe8f83141453d47ad8b9a4d623a6c5e10e99003e01e800e8e8713ac7e8465b8ca2196a346c637216519fe32a92b88b5f18b43a145078b7e1a32267c507099d1596232867e8aab196483744758b5e1592225c3e708e911162f9844a8777038c222410b8776042a1f7c2d70aa902061f78080891f123c981475981924d0203cc03900f11d362e287588e1b194438647438ca24c12346c5db1f3911a62ef846888e317143d6408d8086478a006c5c3254500260bd909a800b0fdc004868d011a00140068470801f0364007472182ee04cc07a84af073a472a38ac64322ed1c468819012884700c41c7848d05923d8c04a84228da3122436846f78b42169c22d46d1808a010432184ca8d8f11cc80a845921e644b2260c34b069e0ccc18041278296049c09684c1228d0e7634b8715015600341ce425f81ea097a361c027019219ca222c445017d1af62448ed88c8b02ec2f98351206d133e01885f30c8a0eb42b4932f26d207d47be9003024a133a27ec4f709fa25da35dc649020d1abe014802718c11a8624184eb22e51a7e2ef87450e461194825467f87be177c21b467d80ee3bb2336c0ed055917261438e44856b12340ad42598b8a08b415a82588ae300c43118fa91f25156e00e802102c115561a382fc8a7f175c120809504f514c60c89032823f04e408f4081848e02e404045218dea3e9c33b879509c6163c33042a7848a0a9a27cccf7050e38e223fd0850dee49fa1b8c371246911c601683f7078640e2223c7910cc110b69b284128837120c271441582ca31ba208c2331fb5103e31890a8881b16fc2f58f9d1e9e3dda1eac1ed27350f46168829087830c5c181c2b90cda47b2162c66d1dbd09d62ee85fa806b17743b34031858a0c0c018886a80670ac47a1403184ea00d40188d4900661524212857f107e208443d85e30532215a181c033006a0c0c1e0887120e21ffa1e0c275074717049a6430384ea0c0c1d0d1ed0f360dee33a876c860717142ee8639006600d4438914f0a910bd62ee87671e9e47b2162c2c504ea00c401a8d491fc6139c795885b108a209c1f1873b0bba221a162c2750c7200d40188d490f123ac43348f49107e13b442b429987c61cea13ac27510c10a462918fc284eb00d40188d491096120c7f184e71056224493f81f98cee1e4c85f41b38e861aec0bc418b8b9a4d2a06ec5cd201503060a08d38811701ac064808b268101e601d80371b3e35f4663807903f2037463481b30316174c78981c31af636a413a8d8504a61fe43fa80c10a6636842068d9a84eb0384162418b806e331c6cf818b1b42060607181808317062c6d480c104e9062e0c581b301ba31a40fc8079006e331c01d8d7d043a14f429f8d9b1af60fdc3f9825321be361213ac1b301ba31a43fc882301121f020c5c1b301ba31a401d8d7d1b3e3c4c0e18d7b1b52030443688230a66062c9948d9a836703746348079007635f46cf85d70baa) (ReplayFast.packedGroup 6 0x44925dccdad1b7a17dc6da42c385860b040334bad9cb63a6c2fb8e9096f33a3c72c85f71d3107fe72981ff05b20bf25b4cec71b112d6e5b48b790bee2d6c6a881651955076e0ed8778974f177431c914b0bf92df66dc8de502e63582138c34b069209c41804b7996fa389a58acb1519cd2d765ae8dbc966b17042e188fa9667170467793068c0318045998cb91b092c9e68f8b791b690bc65938b3502ca0bc25d2ccfd02e2363a178cc6702e2317a170c5b10b4209ec17882e097072e0c7094415882a36b25d1c3e71dd12cc62eb827c8e1f2cc43874b9b91f62e662328908972b02843764b8b823203f419f444d889a4e5242cc2a110b12dce5b98db89713160c03345c98b92398a1a0c3410695102682d8408970f148c3864b83993e05946a24b7f9bee2dfc69a4b779cea0d7472c4b15962a2ddc6644b7f82ca322a5becd5502ca32ba5b4cb691bf92dee693816518fd2de60b28c7696d3324c0b28d3694f72da4708424f902a29ec12742ff85b60bfa01ec03900792dde0b98d0a96eb0b64180487b90f635825a9cb5d16a635640b98dc684c309b41304b5b96b6387a5b9cfeb1a45105620a8d1696e331c40b28d1885e316842d885ab05e209ea2e4c5c91a05117e04a809708bd2dbe17d827a96db01c415a41c58432071219fcf03067e0d225b5c07101f605825b4cdf70bee38225b3c5a7210d09ce2d092f084c7098c1394b6580e248125b1c5d708412d8690c81a495f7148c2928afa86ef177477c42859042116a127c02505920dda045c24f050a022a5afc5c10b8a4c9259ec5c122d6104a58bc267058d036e014802d004e318a069c0db01a500f601e8b1681b7035c59e40d3967a036c0698c8296bb35940b98de896a717dc5a94b35966a33825adcdfd0bee389a5a4c03916912d660ba8cb496af11745aac45907da0eca5a9cde102e6357a598c0d716611c3e3878b3096a305cc6ec4b4f865e18aa58fc20b042237ba387c0db163d0f1e0158533078e1c3a5a6c6c31f7e44325a4c03b006e32da0c9c1930995030644380c0968b01ac8ed4b43840e37ca5a0c31f0c9d2cf659e80d101b2324259ecc8101aa37ea59dc8211db5032e0658b3b01aa033c62d4b3b9906032467040cb81a203640658c5e966b35c40bb8e20966705c40b98cf4966343bc8768cf2965b087c11283008c0333646b381771bfd17fe300858b0bfd267e15c82b7133d2cae2ee93270c724d9a1ebc3d706da01ec2bf83b0965316942db8420964f34bc688817119652c4e09d8b129647091c80482a8963f03346704b1d808a0f3c0334b1b84a620d258bc0371981290601c8a40962b05d40b88da8962704fc0998d72962304d40a18d128fe30ae415b87f0907f0644266468f902a20fa1b5c36b0d1d2c3e0cd909a961b064484d4b0b807600dc66b4713830a3bd43894ad395a62c2c10982051c752c2e5698e3304123932569c207042a084471b4abb89761fca25cc4b90fe5064e0c984c495570a5c10c81f68ddb1bb468d4a9f9aba36cc0b88cd08e43332c6ab81771b7510d61df84350e4100161e180048a6b0b5c47782d711e218e429a87891d623d244764535953e0b5c27388f10c7218a430e849d11220bbc1bc838f0c9e23ac2b585c70c5a23b49c68534953f0b5c85f88e294f70e140124a47890640ac99a4a219f123b5c83f8eb6942b1df43cd49d7902a3c224eac48309de137a4e9c23b0a4e17542de45718c4e15c24c5d0951f01241607d90d48e43032439048c1843e099c16648918c52126a443c13f0286051469448858b6616ac22d4881895603d489047b9a0a21e243dc44b38be249ba09bc13706c204d40a184b290ff33346d681711ab121f668e8db302ca31d20e2c1c503f521ee6dc817119a521e61e484da90eb1774988487387ce17bc22d41a7a2fe069c0d080df00cd21c6083862b209a0582437c47908ee019a436c4ed09e223fa41cc8391c0d21a664e8d4302ca383a433c6431f19217e2ee829890b347bc0fb48559ac605c466a48538a660f1c2be4843853e3fec2de483d8b9a4d7a41cd3911a7520d64e989d70c723d243cd867522ae2752419c62b09360de4001459f8e0e47b21fac05b06450c9e2ee822f05720c9c2cf91090ede0fd2418c63909a30b5491784d107f9199e11786669053088c1148300904b02cc1619308903f15ac29b481da0a21e2240dc5e30bba2852351c23d0d45204e17b9192902308941108276900704e41df923e90033a0c3ad468fa44a0fdc34747fd845e4c843798eba8fef149c31547dd97c61f5e965835e8f73198432f858b0c063e523bcc5d50a8d1b4e0d090f5033d1ade30a83288b3f08bc2ee82b90da6491a2a5c3e322ea404a1c4c5c126d61982195c6550b3d05b61c481150049011e35b816d008e152c19588688e37178c653454b8e36207c273854a8e5313ac7ca40478b82011c1fec7890cc1096e0ea84230935011e12d83fd008e0cac43943fd9d621c6c1fe901123da20a21fec7290e3615ac0238829203a3e3c424879910710fee18f8f1682db1adc12d87b90ef2139c40d88550b9a009c01680290cc21e443c487930e3e3ac435a83fd08020fec0b6883107ba118c0d587d710be141431a8f9125ce20023bcc7b9004e00b401487791036173442a86610f221e4c38f86b507fa0fec0b6883108c606a40d5851f0a0a)) (q (ReplayFast.packedGroup 6 0x3ebc7d18acf04731e6c7b288c684130fac0afc24f02de057c1048b071592223c5408b0915f20e6c2f2863b0a4a120c27583e5266a1cfc39e87230ec21cb421e843708d21e6425884b50bea119c2ba8fff0cfe2fe434a8239015108260af824f09a22b1c582839b0bca18ec444888b15ee120c27583e5266a1d0c523873f0e7a19dc39187610e5a1e4c21b87991e6e12d479583cb019e082409c857c89a313445308a7714e20e6c27593350e7e1c8c3b0856526de1e6452b8a750cc715ac80844d18b82198c3598af30b821acc63b84d1147e2bb4383856b0f3233043ae4707a13240444e88a97057232047a546639572120c8ab85210f123e2494d44d18c5a4dbc98a875c851b3a3474484a91b19057e0af84d1158a17a41468af489a3093c0af837709a2297c1468a6e89a30ddc7d786370cca1e7c3cd87230ec23d9494c8af1156e0e6c3df936f0aca15ac57590111529057e31b824f02be29dc2688a6d14ba120c98f44d18bc6329c3cf879b0e461d847b284d109ee0e6c99a87bf0aca4dbc2b58a51202229aa268cca714b613b4331415f849e18dc268815f0bd21d42268c37709a1057e0af8ab489a318dc3a8424f849e13445348ae515c614e69678cb489a30fac7d78aaf0bd2299c31c87070cc90fae1f58acd0f0a2ab223ac57f18e2159a1f5c5c11062298c7b48a58861b0de41f5424f849e0c345648a8115f24a8499a43eb8ad64652186c30d14c229fc2e086b314e10c361f5830d15ee13ac7729084861b170435985df0c8211d454b90bf08ca0e243c8878f141a1d1437585f10bf215ac327926d062e079c31f82d5061911d632084e720aa2bb43168ffd141a1634240849b06f2410c3d2856b208d0fae55c84831819093e268824e87d317c40fa8568849f093c52f8a6f05a717a4146c3e50e75093e7d7824f158a2bd48589334849f3ebc32086370bba19943cf879b0eae3d9476492991fbe2adc42e92d5139e0b4c65c8729051a2a5450584e720aa17c457583e90c42127424d8115022e0de4821838b0586029c2b4856b03ea14e40e4824e87d317c4320852921560fac1f4847505b607d416488329973170c2df8a9520aa2baa146c7450dc208cc15b8d47264610ac146472987be1a7c9918cb885a73ebc31b85dd0cca1e6c7b292991d920b4c51e44d189a21ca42ee8b6f194f329c7ab8a5a8e5329743948a6c998b077c9d144d18c6e1342660c67522ad32f68088aec997317c450544238bae108a65bc517164d32d63c491568e5318dc2f4872899670ae45ff4caf8bce322a3b9c75f0ee649c2656c4a9094e3672655c56d0f49100e32e87891f12138426f859d0c2a100a654c5ef24d91c36317865d0e1a1e242cc928c989712a46254ca187fe1c7c3c891568f1b07b43c64c9f8a4a1c3206ec62f01b932762459076992b178c2294c9189da3b02645d2dd25ae425a641c3cb24d132063b88ec91fbd1a7e2e1869e8caf0724212459b8cae166a63fc48324fd30fe30c8c3e98fb15ac3bb4c7785aa1704317904098eb118c2ff4c71a0864652637c5c718dd232632088c898df18b47af4b7196e236ba634c48308fd319e24185ae98c70adc2294c5f8176317a630d1ab1dbd317e2f982c32159316e33b879322ad0b661a4834b05b2074c1804c5598aa383a5b0cb610345092612482dd038d31163148c4498b33b5494c4b4d806e2d3262bc5ad0b6e117258dcb1b1c9d2dbe2e090da86830cfc5b7834098ab39dc1ae8e5a989b2c445898d30989318947ec8002988b21041a242e59c0634cc1728df0987f189c312883298770db48a8412180ca01840904b1b9a9a38c458d8c948243201409043cd879a0f2475540af877600740574b5196a2357261cc6490296486a61bcdc91b8530d61649077004905c66828d9902e23862619c5810c820e9c8234c31827205146b44c2f8c36126a4e9c5f313a530b6323862a88eb190423a4c2b8ad6439a5e8cbd1083930a67398e3f06123642613c1f5055130962d482a88ccf173c3334c09864230221fdc3fb2051214e1078852984708f40124c21a50a066482f453f8cee1372127c53f049d1d8e892809f0ec601d422e4c1b9b7634940b28c7c982f05840cf4c0f807e011422c45d187c617420c5c18b0f35281e7c08f77140d3036290908498130c7c03347859ece197c3c48f891d621e12602cf8114110a4e7fc829298070ea40124b4f81322d3c1a44c018b823d4c8ab47398b821ce25f3ccdb17ce369c0b88d0897ff1704677915696b31e9441a485590424a4a390c72110aa05cc5ac4411856e10425fec10121a9001606a800497f732f467c41ffa10607fa14ac2190529030609d80c097f3195496f4bf380fe0582193c5c3064d1b0e01b86c289fb13c427e4b1182762c420e7c203039d076e2c381da97df17848474bed82724cca27cc35d09f12fae31793a08d3b196434e4be782e605d46624bdb82ea334a5eccbcb02b92f5e73292871bf12f560d2924f020200925e9ce4b05ca38ba06bc0d701b239aa230c5ad0b6e11825e8c223038d2f3e6ef843119a51576198827083fb15740fe4bcd8b6616ac22e4bcb8cb24292430c659066621843154bc59d5232b41fb8ea2963f2c7c6f6820d1be921b65e2886d120213dc4864bc5922a2474275890a97830de400182a3053e101a5dfcf491e9e09d25ded21722c2) (ReplayFast.packedGroup 6 0x120c44a8a4d0caa2c2431f82d1266a1cfc39e871f0e8a0a4458085d5061a096c552430d8bbe119400685c3061a17e21f6c1cb1f5e0fb451a8a2d09064b8c7ab43ed83963ebc1f6843b84721d6a1f6c1cb1f5e2abc31b8483106e195456292f90f363d947e38a850bae1df455e825b89ce10941c7825a87d704840e5843b07d628bc51b86b30b82292a1f5d08d0f123e241f69335087a42343c786e70f221d1438f87570c5e000457185df0b8215d450181ad06a20c6416890f905d6072408683eb1522139c308842509462b7c56c83790ac50fae0e485c10bbe11941f5800d167a2b7c29993a315b115d62e0908d0f221d14317874b24e22a442b5901115b215b43028ade87db2ac4241908d0f1e1b9c3178655158e18fc16890f921260fb40e493a3158510ee09081cb0f0a10ec513863709da21d47ca443b8242072c84687891d621e143178ec323da2ab20e5c43b039628f457c89cf241e2bd20e5c575157228fc4e88af70dde1e3c37387910e8a18bc2ef935522e22a5c2b5901115da072c87c45758aea164c4d58a310b9e436c7ab45938b2617d63179021082627322baca291376483c55a443b8aea2be455b8faf0bd22bd42fa8a0b06a22b3c51e823f1eae1e74375879f0e4618dc2f484531fba0ac40f39141054a2bc405187bf073617dc21d45f598c628f22f2c3df1eae1e7c3a2872315ea170c23285651186351c993839315e2282c2b585f1014d15d62ba85e50bea28fc568886500022bdc2ef85c108261e443b087450c1628340d683510c222bcc3cc936f0ad632f2308c6410be2458c4eb460b885a15ac8088aed26de2bcc302c6410c9e0c5c72a45f58b2642348ab8a3a8bcb2ae45148aa70c6e18bc9728ab48aeb15d42f28a97147e173484f862f0f221e3c38f87450dce2bdc2ef8465001a17e41bc856b232a2bb429990f88bcb15d42c185938f123ac47ab91ed1599160e8ab90bf152515d655c8a83217e1e2475891ed1569156e65b8b728a4b18dc7af44d5955a1dd45634461959e2a9c4e18a8919422b32222c4830d663b0c2a58a86887b20bc4238785109d0fb624185c10b5e1a8455f43e98db24b721d3c73d09b90dc62f483e509e210f2127c9c125ba2a1a0afc605049d04862ba812102be2a041b8927914aa299c537848309da3f1c33b87a123da29f21b8c57502422a044f581210aea299c97e8a6e8487090c61342678be6190495985f3186607cc3fa4233a25a106479990148243057c2ba812083e3164c50541b58bde0e9c2c080a6834f19042c181f1241104860da851d036a04840d380bb0a0a3e4422c8b5506e23ccc032823304ce186c28d849a84cf0194327851b0946475c6e94233a26a05fc0fd8444836b04840d385f30176141411984771dda06d40208017182d06d609081a709aa49e411984790a0a02ec2f984771dda026c0da826715ca118457c426788c617cc05d826707d106d61f685b30b4e11dc23c9279017614140cf81b5231a187430d849f0dda46b41a5834903be3024180426787da16cc2dd85b70b4e17cc89a837525224bdc30e80fb093e46b472e8ecb0562149460482ff0602099c1a5452585aa1a3456e8c951469135605d8505265e1f04799855b06e6067c8c6849e87d32a5457a8af1064e48bc2e185dd1656273c3b7856b0ada17f457582b10ef23b9c9844233817614146078f91179a11641198f330c36127c8c6819f01f62fca0d3c1210be649e42948c330c824acc0d381f30fea08cc1f484d515ca11866348aa487d317cc95985290176141499783e91676118491081070369135632092b310de0eac28b84d5235a2324190814f069212746c48b651ba5135624d848105aa1a3423f8a8e846717cc05d85051f223bf42db9291036907ce0f9858324d906d62db85f324f202ec282819f231a451c8a488212092016c16c927d0dd9069e57c859f15e9048629284e71f1e11cc282851f024208cc50f8a171402282c62c871a824306d40db85050bde190420b901506aa060c0be83a70756069c2c181210c9d08ce1198b071cfa2c0458486f30e8a141a119c2331fde13522c9caf915d62bd42068af08a4b17d411985930bca39f4379860b0a4a2b942ee8ae08bcb2be47f791368b2717bc32085928a4b149426acff109a9164e11986111cfa1bcc3058ae515c22a3c2f585930bc9182e37a86771d7e182a308caf915ea2b3c31b8f4919720adc5f7879e8c1731fc55245f585aa287c500868d141514965848b07154a14942f2c5c3065515d60af85750bca2b8c53f82d50c7e2bdc2418ef108fe18b45518f8f15fd17962ba853914d2057c213915714e21e443c4879509061d147c486790bea1792161c2c31d9517d65348a710906455c3c48f8924f249fc52b45e59032205c2e089ed17c60adc6a383cb06c60d7c06c81af0636166e93f92688afb118c9ba4575874620c453284b514d913468ab922f0f1112d631b84ed09061ee2258c0bb0a0a317c11d8477224611640f392ae88d315ac8088aa4887b42c49c48c60876b4ba4606424f8c22182c309859b09c5082678583b482bf093c0af820915c62b945348ab115be0ddc56885c107ca14948ab87910f121d5c38f874526423e244e484e30902181c1f58a9109ce126c1bc838f0ac62b621f5c465001a17e41bc856b0ada465456c420982be093c1048aaf15ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e443c787890f2a1d843738f890cf2106c27184e1146e2b7c303860d09fe0c6487c85db0962154c2ab8b330e920d9c1078131001d0ba65798863147e160c2ed862f0f1e1e54168831921fa2ccc373867905d20bac1b380d9021e15ca0e5c12b03960fa41f584b513fe28cc56d862f0c6a418a1f5cc050f3a1bac5048a3b07aa2bba1f4c65114962b8c582862f15ee120c32f878f05a24a2a119c9f108e60a4427381a902d2020c11941cb83960e8c1f541cb8746072a1d3c3cb06360c74104c1b124d1072e0958079008e109c0e591570f2a19e43c48f890f221d1437084830b8218fc1048a19193e279a104c5e1056e351c93892bf06be0d8c06c83cb06360c742cd41cb87d22832095c12b00f204842f785050c824acc13385ef0a52082457189ff146617ac317863925c2072c7b989c4841317bc29483a7096a30143cd82090cea3dcc2fa8a3a874f17bc5258a1d0c5e0b4418c863f20fa27848228af718ce2bfa095c0790bde14140908641256604ac133c1ad06a202ec322826703ea0e9c0d1412b8b8204ac9a683eb946e4d1c501412b824201e42e085ef0a52141432c83ed069e0b1c1f586610f123ac497c924d1cb6004c72c851b1cae12a46bf919302562dfc02d84090ec50fae16385ef0c824acc282899f07d6004c20b9015016e0eac012913f032a462a1f6c5ef07da41141ff440f8c7e0f421ffc4b5090617041ff89e7142618fc5c343ff8c82170433087910f2a1d1433c8be3056e1f5a1f6c5ef0a523dcc1f5c20907d647b450643eba6ee0fa69a38a3e874f055c5ea83ab16750c2e7d683b6860f173c24182b90eda1e443c487930f2a1b5c3a28f890d6a19e420d927f0b3a1654238825d0ece17f41078087079649a40d78167027a0d9a128c5e7212d093e57c8c6315e908e69268a1d15464ab44f0423594062a4496e89c884630d3c81342098f3619d42c141cb8e222a3203cc12103960b5c03c820904622b94564848309d60f9411a89e30472287c0d68351247a490c0ab84dd0e7e1d141278aa509ce225458485df0b8a1d9c61a915d07da4982127cac915ca13ac24183e509ba1cfc38f83ff161108e656483e509d6120c32a8239154a093c39f86d70b962c0421281c904b22c22127d335159108e61f48fc6846b2b24610834709d63a5c28b84e71d222a942328b08846308c411c8faf0eb508c655784831f5e4d0c26f420980f2195409081cb04a20004104823107ca08d44e4876d0f221e243a28f89049e280c91e84e30902391c3208ae315be4d5445f8a9115b2139c250424f8dae08b415992dd0b964274548865715b108d635985cf0b822782118c2d7138220ec558876d09061e443c486d70e8a3e2411881ad247a490c0ab841b24fe137c2ce8a8709ce2b1c238915d186a072455f9289117e4922118c9c10eda1e247c487910dc21b5c24189f9045a0acc127909d0392109455f862d0c7e41f42d78307083616547e942098002417c61083470a764a141a8819104120f94185884d10922b645018f2b0bda1e2432d8f89046a08c42718481090a121c337872f1c8e0d1c16b8659230a190402683ef1dce30a2185c4eb0d663a5c2e685c709ce2a6a104c00115622afc24185c70c5a3cac31f84450f1216bc2eb84e71f123a5c6c9841b095e0c2c1ee8e8b1c823c242af820884a301e409081cb0f0a094425a89b90eda1e247c48eb123da1352186c639273109463c2905f0a760d4425a89f3155217ac18640798396048403c8af905ae0e9c55b8acf1f5e273c128886b035a0d4492181571eae1e7c3a285e910ba179457a8a950b8a0ae413a856b070e2bac45f8af10be219040538e4722c60dcc01242519eae1e7c37089cf0bd2194c50587970566282c3a286d7139e2bd416385c5269e17f412c842b04a22fc42868bf4874f417c610853b250a0d440bf89f7156e3ebc5758a0b1f021e7c3a28acf0bca2bd454a82b70b7e17f4231829080f304840e58079074e27442e7886515720b5c57b85df057219843c8874507d64d542fd8a0d152e15ac0d683512486139c808815715da30d445f8af307db19048b143eb845a0ae455c85df0b9e1b5c3a292dd269e09642fe85fb152e020c0e484630ad6139c20c912d084a410c57680a71e762bca1d3d05f184214ec942835102fe283455c8aed0b8e3cac3c8874515ee0adc6a38f4b08c62a5c148c4e70a3d01e631c80790242072c14883a713864e644fd8461159a48f4273915d04aa18b456543a79eae1e6c33a83a18eda455c4e6429193760e8455a40798396048482f8c21068e14ec942835102fe064414885e900f22b2c186c63918dd01e67ab84f70f3e1e6c03c8e0f0e8a19d40d881af1e56281442885e915d23a542e082b71a8e119c162831b0d050a4655389f5156617ac2e3862d0a49072e09081cb061a0fac1f68ae5149a2b244f1848309d618fc1688b0907ca19542ef82b9074e0a4458084dd0e7e1d147a584690ecd0fb61f68a3505a628b21f6cfaf087626fc9078ac487d70c3409081cb07d60fb44d78a2f146e173c35943ed87d618bc84687910f1e1e243a286e71f120fb499a89c906320b4487c840f03922b642128a9126aa2b8a1f6c9c11562173c241863f0e190fae3c283eb1352289c3b684830c6e13b440e43eb8f0a18bc76189b9241e2ab2186c12107d6072c1f68ae51592) (q (ReplayFast.packedGroup 6 0xb44119c6391f8a3dfa118c581171104ee09d8d2b027e382a10dc03b006e33aa09dc143027634fa0ffcd0f02ca31920f8cd8b061238f20f6c503001d072e69f81651931064e24486430326055c34e41c5a32613220ddc3c9218106d66a48f1f0d7906b674a84ab1b29069e02e83f4830f053481141319f363acc973412b8b42151a051c4a7095e3642043c187010d023604684f109da2ab2046cab509ee2b32043c18308b901e65b983311945018e09080790a0a003c0518063025604c40d3881b0c72011c8038427010e28045058a1b1012285c4d284ed0b8a0b145d3829902260e9c5df4087903618e40d681b507e2021c57089df160613b43c64087884e3d1c3cf87a30dae1b843b087450cf24afc04685c51c364d3c01a8f9b0bfa085404381af1905023604689da836b06d44ef8b0319162a820dac639036a3d1c3cf86d70dc24b743b28a9c835b2bc44e78a071e5209420d3c0630a0a04ac80382c70bde19040d681a71402282c2768e64834f39940d384ed15c206ec4e341ad8c82018c282812b035a07145008a0b1436217c4f741c58bde07140d341ad8bde14140d641c5838a2b844ef8aa10c7e32420e2c5eb036a06ee714879f1f0106d64e38299136d069e2f58acf15ea273c31b8f471c521e7a098c12100f2003c05180630a0a04ac80382c71612287c4f185e1045a04c4583876519163cec36f86dd154a2c043af86d50ba63f9492a8258826301e400780a31612278c44a8893111e141421385ef036a06ec5f48be515f2069c0988473082e112c72f9125181232347248087063a0c6c93483c91cc106ee2f78b090a0a069c0d6c473082e062414841a795f23fd44f18aa50ec6022458c813181120f8c3a64063a0be14ec031835103e204c440d81a725f628020d3c81b0c723d1c3cf87610a764bf45708add23ee2b5a098cb0916022c1c50f92610b7e1dcc8fb40a3801e028c09080790a0a04c40d3812b86a202ec7a1812b0c89069e03c81a7096a06b41d189fe835b06b418689c4835b440c8ab41a7835a28244fd91571e7a069a0d6c5eb037606b431c8f4727321e7c4e586e10ec21d1404641ad837617bc32081ac83772b344e68637273106b61d087910f1238a475893771385069e31b8f49180904c682f853b06a2018c31c881b02623d1c3cd92fb0cea3cac8ab8ad48263417c1a88063103614ec7a3879f0f361b843b087450cea3cac5748a05011a2b9a031d05f06a214a403140a3801e01e4282812101460d4405d8f430c8a417c095ceaf04324d6c5b040a38242028c023812b249a04c450e89e1160a173c128934b0db904c62e081311432269c2ed8a0d0cc21e4438f86d70e8a17ec45f856b14263e3c4f8808904ae43140e483790a9104c62f085c1084e19845ff87910f2a1b5c37087610e8a19e495f85fb06be0d8c1e58141042a06c493483f125ba08d44ee863f011904ae023850520be0d1c29d928503fe1cc40aa8157032206546bc8b49026204ac5718af7160a2bfc24181ed0c5a39042a584e7154504c63988a03141a284c24186610c5a1e4c2a586b5046504ae09585e115f6109c8ab87910f121e543a28f890cf20adc6a38be306be0d8c23183cb028208540d88c0f24d219cc012927f06560da4243900e82572bcc5768f2b1ea2141a051c0010242018c28280a3143a27842e786611f0e1e440d486d7047211cc14840a3a49a17bc21380a30256280c405880d060e269a095c6410b8219843c887950e8a19e43ee40a38b82190450689d11c52111a031c5ef0c824acc282905f250a3dcc0aa8157032a028c2b48d7900c5028e1a3823f0bde190495982d71ca6086c1f791e9034e0c844378efc811b0adc0f682890516155c0518591072615f42fe400f801e01e4090812b02622b8452481ad1e8602341588c95160506b618c86370ca6286c7c08e1b0f3a277c37583d5160617bc8228af515fa120c1e84131824201e4007812b0bba04c451a845305620adc7a18a008263048403c800f0256177428281bb026229148f6879f0ec206b4122835124160f740e241ada3da1e7c3708a450bba279415b81ed03960a2a098c12100f2003c09585dd02623d0c15884528263048403c800f025606b431b85dd25f2120c276879b02623d947e38453056e3e3c4f741bb8bba14a42f78641011a06ec4f291ed056e1e7c71489ad208a3dcc3bf8bef039716740e2c73b147906ee04685ef0c6e14140dd848309da04c4822834f058e401c72d41bb811a06b62ee824f141504c63298131142228548f641318bba318a095cae5149a2c2431f8ff515f2120c0958b070bb604c450f83511e86191493c81c5154a08c477381e7160e120c31f927f0e7e1cf43b083d1277a2c042b5877882630c6415b81ed06be1ba47ee412b863217bc320808d143e0adc1af87010dfe38a41e889e3208a2c02046c5ef0c824acc282826680c70eac012400f825601e409081cb1e860ac400783e900c612d45198c9515b5018e51d8c9515dd003e09081cb048a0d4403c85f31e8602340d686590256191410c8eb9204e21ac1a78261104206ec28283dd03ce0ac405d8047001e1774098915717fe1e242318f8916aa116427180631e6612045c5849e826318e42ee85c124f202ec28285830f221d843a285fd08c62d5403184b108a628e2007c24d24f2109c0b782e922ae) (ReplayFast.packedGroup 6 0x1c848e78b5317710dae0f68c1a8683000416b91851b490bf67de939685c7455c3c48eb126e50b86434937b17590a966d881731ab50a265a88db284ff37646d9817519a1096e44c889b114e10b44524243a2ae23e2101c203194907ce2ee85e9120d07b690b8721025a4a9409741e9944a25a45518aa5225223f20f0c473051107462eb825a829f303c42a40a1820648da037c5f10485013e2f881f2809319ec3b5860307c6183497584dc806316b4170402f877e2902016cb691ba500161df88808003187c61f851b0001000e31d888c8003000430f8517187d00063138005005a4ed48ce93b9235200c462480fb233e203c0348f0305fa1fbc3668885029e000400186250c3e30fc2868ed9005d00b60028c4917ee00b4294852d0c9a463c5da800306f216cc2d1841f00022e7c9e48c1d1776028402487b3078d00b60f0864d0b6a00146248bf7000600b42d185290a5a463c0278279224a1c3c59c8c11183a2f845dd80a10bee214a027c64d0a5214b40028c4900de463c027850d17ee000400183790a4e14ac07384e7022a473490b809b07f62f3403483db076e12940f681e902862ea45d893d503a22cda0f4cbcd0006149c6208bc3189e31445a3853303a310c448140a1888e2e7a037cbf700060de431285b50b4646fc07383ab09ce09e404f4031970200160a780010006187c624803100de4ed48d4800501f61b344078c3f00d214345e6925f0d7a00be4368c47187a0dac5974005989201bc9da8443005e00c405083b907a62e3c00185b3000216ac312850d1db2115c4368c47165e301c5e3820d00090286624806f276a00c45c785b50b46110c13d91a9233a000c1bc85b3083e000430c85ab0c4a189c294852b0a1a0d3c1a0811510462c3c264923508ae1aa443688ff11ea24442328c4680df00c40508c488063312400086190c4a07449da91a9233e078428681e9006201bc8c641e98c4a16cc30c85ab0a5214ac264923508ae21b45c941e18c3e30fa017c02f06fe2eaa0e8c61f05ee30fc0d391be829f000c1e183c51881030e11182fc814316d42d1814f17ee0bdc050406f80de13145e6925e81430d3c816827a8003187c61f85170c3e30fc28d8c490142105c00183790c3218942da85270b4614a42958001098a132412c80c30d9a2f3492f83b10c9e2d0402f8bf71e0214c413f82cd1635030e62484170c4a186400084c90062131405085b51702204c9da925f1fda426a017c14502862e72000c41700023124294852b00c6462401786cd179a0edc354852b0a522f341db81d103d225ac55384f5176100be20b800306f202842d985a3083e312430c85b50a5214ac5c0802f0c9e053c5fb82f717160d3c13d8225239e2f341db8444805f000c0508b8d078a2e0431384171892018c8c4802f00020de42d985a3083e00b42d585290a5619349dc92350886078422b91b90d52111434180c3040246cc152863905c61e045c98faf245213f41bb875114b10b8e5db8bde83d306ac4b541d183d213f45a540a18c3e0284624919f239a139c61f40a190ee2e3c62484170a2e02849da84e7242e2f3492f84448143145c624841700060de4294852b0c9a2fdc2739217179a11141db83b1094a219c12c805f20d200c440982e301422ed4034824d03da111c5d58bb3237a2e5c02686c903a1111e0a18c1483db2ce40018379179200b40f68bab17662ea459b80cf25b507b659c8003005a01240f690c10d2a313c62091db168d111600086250c32131403191890e421aa44be843d92d625dc7b58960882f187c2868c3e881317cc3aa43ff84222d0a1fac15d22263c621f6d09b06010fae7298b7503ed0fa61f1906487bb0b2424e43d584e609dc5b38f3f03c90f4678583b087570064814849e874f35241eb86bc8407352c0b28e1883271c3c5858d2d1c263854101813f037505560aa81931a910e8611f905a86d334f464b81651c110c8e24491788477466411d421b843636da18eca6d09e22972186cb7b1b790c1e03d849a85d3190c162c48909950a961058211040a38aa148c145027a34fa12bcb1104ad080e6f58df3040637b20ffc1ff1b550a2e6078c0308b10a2620c9273177a105a134c419102a117a133cd6104c30c246e0423b8476050413d407580722fb2007c00f0a06096403a907b001d09668c9886684af2c4c62681391a1906960d281a3024a4a5a10dcd2102ca31e20ffcd1502ca31b20f6c7330d02134c01d803719d905068568f25054903060608887028107860a18c30838b07fc6b5407589ce003c0f686430912071462482570a36485c8e6826109ce095c0f6800f0d7a190c24481c51a92145c03d88670246049428d921704b2490404f80a124ea01d46e7801b00ba031c0d3813b03ee0784464821b008e30dc7058b1f07921a0a12cc36d00f647340ed91fd163a02440124075813e028403a81a71f220f5c327416180e2058212bc51b09ce07b400786430a2e219c24486bd0246464c6a48c4900f609640ed8323163a193c36883d70162095c130c349169e21840d14259869e095e8c98c49001e352409284890c8612940e588690dda01340c9818f0e5e21c47df8b211742304c5a28b3e8283380409e81411a61093e118926c8473394c7928f40838f09a414a81c68397072c7054161a26a20ac092816083e307c473842358632))) (q (q (ReplayFast.packedGroup 6 0x92c0da853d10420a742aa835b04fd07b60008659035605bc1b581ed0ab60aec09782df185a4adc18642bb84360f240d586af0dda05bc12b87211b6631ac6ab832f06b6035401c84a9223a1e0415083ff2181071600091570f261ad42498659035605a404181c503d3190c5e58fe9066e20e20e2d1570f123ac48f6816f099a095c0d591570f261ad40b4808302ce00a43ca86790cb2107c1a08369038a072c0f4846b01aa00e434182bb06c5107e000816f03562f64836864718e64adc70944178932001a201c60f0c06182497a41f987c607e427043fda53e4cd21fdc6ed242e333a149c293113e13b445043e990624de21e9cae509de2be21e3c97d09da261a1d8caa709f625b21d5c11702a50dfe77083fc863b13d439c4259933a17741db41ff81f6065a003c001000e07fc18e891911f224ac1bf892d071224442448d490c860964723883111d90e26276867b0eb50dfe4958505120e3dac496431d800207fc00780630a0612243218e47062a2bd45848a7d06e242145628fa722ce1e8c7bb8b02862b0c5457b883114d90c5618a90b710620c745299167217e3de453b4315954629fc16a847f0c0e40fa0ffc1ff1a920c540b58af513322b8455083b90c6e0fa20b5c16b1526261441e8acc862b07fc6a48af713362c245518ae305fb173427782339f923cb433041ff892a07fc48c88f91256229449684f50a1a3dac33d89071f461e2c4929167122107fe0ff850d07f507fe8c4850d015b02b431c81ff02d6266455083b907d107fe4c283ab159905ae85b84ed09ea25ea056caf713362b8c27783c6800f00040568495000e05ac59a81ff0a061af412c864310ce0e4c723811b05fa17741d188fb11de47b416a83270f3e08cc45c8745062e41cc9ae837f0ad6459c5cd9326861f20c447142fd8002125412c86431c8e2cd449788fd11e2455c1c487910f121e5446787610e8a3b5c33c8ebb07a608ac2cb928f0bf6242c15891671d9624a40f3863d0aa507fe17e8915123a120c0ff42c38002391c942864111761da449441af9ed20124479416b815a1254003800f00c6140c433811b058605ac1d1859f092a190c08b83b10d7a0e4c53791ed09e21e7c3d18a5f0ec219e48b38a7707a61dda0b5c49500c6046c1618643001e045c1d8816b15f214e4538416b892a018c321800f022e0ec408d84a502de043418a8aa511262a042e1847f05aa421430691c30de61bc437a8ed7035e1d1437586b50df60c3c0b583d306360d7494785ff09fe11ac343913a862b455c3c48ed7210a455c3ca86790f221d143b085c1092a018c321800f022e0ec435e839314ae0f4c947831514c218f48b38a7687a70004321856b0c9e0c5c7db82ef06be1c542fb8c12862b4a3c53091670aa229da161c6bd0726190c00781170762100c2ee841705c629bc54a863923da0b5419388bd226e1e741199105139e1c9411586eb062e282c2b2831526ba2adc0f383d30585105e2ee87391dbe1e7c3ce879b0e461d843758f651d92105c27084df0b3a47ea20bca550aca3f1c31c8a5f0c2a0c3c8b3831714ee31f49ae44038d7a0e4c32181170762100c57c8a9714e2455c3c887890e461d8476b8fdf0aca3aec4e88ab90b2e41cc8b38aed25862bca201c403154a2a041f190892109100e2e091570f123e2427084df07c6181c2018a56800f02b4286800707f7426c43343c5925e247447891571dc21e22101d0e71329001e101850d23120434003837712fe26244ce89690787455c1f187891f12106a003c3c5000e0e8c1dc400787862be45688a97023a06ac8ab8d711ade1e4c1fb8006878713bc1e18ae4878b0fec20a82e3263a0f1220ac5dd25f61ce454783e326890fee1e183db95ca0f1e08e83c5835635da1e1d1570f261ad495543b180021964723902286ef17741d183b6815b35240568063093e120417e81ff925e23f448e83e30a9607fc27142fd8bba0e8c11242f196de4d4a106c8e911c60a6447340dd91fa247406e88e0815b35240568203841a080c170c293122a13bc48e429389ea13ec48642038406177476f879b0cea455c112c91b11f60a64489420d91422274453889f115213b40244203925e23f448a891d201a3f240ffc62f0c5a19dc47089230f2641cc06dc76d1175034e15d868281973ce400080e1052502b624f82030a1a35241e180ad154a2be457281ab09de38747108dbb07ee2db464340ad8002127c101850d0786122c3108d49015a453461c80cb24060ad45b6837500ee2c5417885f70c02034c0b884f308b20bf422e40d3a0da0d6c170829b08ba13ca065c00116ba1c848a28b27051217dc1bb8225082902b624f8d4901a6480c15a8b6d06ea01a403b80db0fe6032c901815d0c9a03042e082f1076232ec1e48bfb0662455c3c88745015a05c496484f2815b136c3978fbf0ad640f45a486830422081c10686010bf64a9c58b85e1015a33a2069c64d093e352406987f306ae0a22069c49f0c5218846a48c450fe600040608721228a036c10d8b2716e20f2426d873506b60a843c081ff01a600ec99b43c3890226244b4899d07c645d48ab4203893e14342ee8d4907460edc1dc836b16da21a48368202877313d498d43b7930e25f414c896687630ec4671817502e6330a1d8cd071c450eae0d584fb22dd08d611a88de86ff249c9d2892086ef) (ReplayFast.packedGroup 6 0x48a3413b80024512095c00121550496000840482370004777410f80023b3a06ec001096d036e00085bc81ab000431540d386a219147a1905f276d03062e09326815b426c1d3409186f20fe2042c31706c901a64188958806306ac400400789ce001a008c0010cb2417c8a1835a801b17042e688f8800f00340038493002201a428686bd10ce0e4c03d811b010a00c447d88ef1256177419388b9046a331484c8c2b124d00c618785cd00623da4048916710622392048c831072623b453b804b0eda439c20988ab0ad642644684085878a24b2034c011010a0304008800d010a20c447685dd041900c641888e8801b00040348659000e124c24c801106f2024428680310d7a190c43383cf00f6391c8a3811b02461a74125800d01a6459c8c380ad103608d2069c1b5074e23240d388050f5a04ac12740ada2ce461c40d80ad1efd003649788fd123a24b447085cd07c6104c3c8871f001a100448580831fd900c606980c101a600c443691870c72232c05692e6806300c48c388cb0bd63b7c056c79b0cea02b2069cff5122a24bc47e891d125a17341f180d310da461c46582c3268e2382069c5cd046500c606988f712322434480803126a5034e0f980d30b1e170439d891081a73da40d7890681230004003849300d2196424c80110a1a024435e864310ce01ec25d8e47228e40c446482dd257a1a740da88210ad614f41258555053a0d6c13f825a81230244060809f05c6246447c83891221024604f8915125e23f448e88a91f921cf433b86eb0f26430c470928501b501a60038499002201a40aa80850122030649580b18bba0892048c09101620e8c48c40b189da23d448883e323da09543cd860724c5024685b82e3123102164968915125e23f41e1891c80d31434003801100023d8490186590926126404284a50d7a190c433807b232218ac5e58107267a40c4464833b066e056c030864f036a011c03f807703f615ac2a080690a7a3abc2aa88cb04b6064c27c8bd6810b126404f84cd04ae021474e8d4b1d3e36641e484db1f96113a042c001013e124c32c8499066e41b47f49185068218cc3208f33010a19a43cd8c550cea04a422c8091015b42fc121409f85c20a4c4544091925e246c48982d31211021606e892e80d33b743d585d524f50136596924480633cc400640118a1a0714003849909260044026800100c6219c0918125001e124c3218e470d7a01ec1c984a5093201a40ed909903be33147cb856b0c9a0e9c06380b101820c0418282d9084e20841458f9108ba0b3c048835500622e0c37c90e705620f2443c846d14ee1cd419487170de611bc3a285c304e901a6000800f00c6190c723834b027602143768dcf07f6374490b809f034a033c0348878810b000400786431c8e05840c88838809b000403188670246049400786431c8e1af403d80ad009a076c84c81df198a3e5c2b5864d074e02c4180830505b220841458f9108ba02442ec803105620212026c063069604ec02686ed1b9e0fec6e89217013e033c43c81a300d301a4397836b06a90136252818f02c20132056c315161102166008b07143e1044540404d827621a41b481cb10f21cbc34384ff0862317466e8165196100460038493093214340e28379009a05740568011010a1af403d80d306920d5c6e640d38d7a0e4c321909903be33142b5864d074e0c0431182cf1096274c08780d5040502161bc80d30023266c4b487e90fda26744c4895f217e17341f187910f1207e438f8f891dae00342008c7f24fe3b8c27f8085090e121411b8010815b0d2c3768dcf07f6374409d809f019e21e4034872f1f7e02ac054843105060d64740404d8002001c24984990a1a07141bc865903d2013494280ad01a61af43218867072601ec7f4933d228e0b3c16e814b26ba23242b583a71042274c40d810f01aa25546728452821f264c54c894881ab17048ab87910ec21d143bb8275056e251a069c259078e0e8c0b540ad933625a43f487ed133a26244ab85c122ae0b4418c87910f2a2fac38f8679021e43141fc808301aa0594235821b01a60d9a026c001047e19641bc804d015a1af4321886700f62f2c99e814b0baa4d7461d927a809b00044cd8969133a26242e083e303f219843c887890e3e3e2400690c5083613fc041897f0e8e190c3998bcb009a072a0f4c001000e124c32c84990a1a07141bc83b903d20ddc32188671c8e4cf41a7805b17290dde12c83c7136a4d340b541e98002001c1bc81c50a1a0ee42498659093249040f480ad86ee02b21dcc99b12d2267449f898916be455c0448f5521890dae7df82830151096612c8999216e261212cc2e304b107b62818062838b001c0e2850d093207b20e2c001000e07142868659035605bc24c849306d6129435e864310ce01ec25d9147267a0b7434e903100c2092c9ae88c903f60e9c61d853d008e208414e855506b6431c0c9436b82de0aec1b584cd015a0f6c6bb841526390aee1dc83d2838b071420b850d03db05bc0ae816f06ae09fc90b887c838b000432c8007082e14340d5816f038a07b415d816f06d605ac186caf709de2b8a0f6c00109261964056864317963fa419b8e06815b133405641c58002001c24984170a1a19640b791570f2a19e40e281ed0577190c35e88671fd2451c1b6807b05ba40c401288c926ba)) (q (ReplayFast.packedGroup 6 0x54029805100aa015c04d80630fa61f9c3f593a70fb1026e00a81590fc21b44031404382b2014c028805500ae010c3f581ed0029010e00a81ed09d21b440208159008a00fc3f087d50bba18dc02187d30fb2199414c879f0fa21d144398ba31f1e1f7c3e585070fb5010e36886888083010c0ac87e70082014c02a805100ae1fac2ee87d9274e1f4c23987d10532026c3ea404182b200543f081ed02b21f84020851d249d01060208fe70087005404d806280831474021815900a6014402a805700821f3c3f387d9076a1faa020c015007e01040f6819e8087010c01f8041033e05640ef87cd02b21f84029805100aa015c3f3862f04aa1faa0efc03f0082067c0ac87e100a2015494287c9059a0ae428b8dc480870054028805503be003c1a88c210596010c2858dc483bf0564029805100aa015c3f581590fc21774274846326e61e7c3cd87450cea3d143e492850f9a104c3f341598456077c01f804107120562132cb731b120cc470b41df83be08ae029805104c9077e0b7803f00820e720b9c17319bd0566286887a829716fc996409b8a22052a021c7f10ff60acc40340179eca429a00ac7c500a6014400b8015007e010402a87c70f86010c3d3809b03724dcc3cd867508261ebc0ef8a9f02b2417c3d482cd057233c20efc04306ae010c7f387c301361f1c02187a726e61e6c33a84130f5e014402981b9007e010402a92850f520b3415c887e8137010c3d387c709ea1eea021c7c7008a01043dd804309d213b426387b680871f0c3e3804311960adc3dd85dd0b82011401f93730f3e1e6c36887451eca1edc2fe90a708c60f949ba87b48087026c3d887bb0f8617043e380430c8a3da43da409b8f861f1c8f6879b0cea104c3d78ec90f3e1d142ee85c100a20054333922d0f523aec3de822b0baa42640ef8ecd0ad6026c9668274873b3f9c390438982de3f9a1c2c6430fed0dde6c18e6f095239b21b2c3e706c90dae73e8fd514f10da616d80d486cf0eb42b343658bae036a1acc53502a90d0688f8234861b0f9418687891d6a4c1c37a86070a7d020626384892632406a039c073010103e607c903086770bcc06a42a385de06ba14fca3109f628fa0bdc10102f641d20bec0fb02fa434a092c1a1033e2f7414f82a302490c9e6f285111bbd0c8e1fc8f2f1f9106fe43d833124d5024e049918f0c9d029e77381bf1e4e029a18ec5f30be23c7a085c3bd07ee1c9c08543158a1e001a0a5c0411fe502b63218315035e052c056903125790c5602083150a36001a18ad09b02d104be0a5812e861f190c0c7430d9dae1adc51043058c5a4c1a180c5c3251d0a4e5478a9105262a3216cc62f0cbe18e43c787890f2a1bac758867921761d6c0b98ed285a70c64317845306be162c83086fc852747b43cd86750526104c511429385a625848f6879b0cea18e42cf8a4f11ea456c795829313650b4e03188f48587001c28f429d82fe4a12149c53b1515098e2158f34824318bc86786ee816f098c12d899a810f02dc27384730242415c244850125b206a4161829d1196021c892829326ea003c43384c3031e27a44f68a770572044a043c4e70242140496c82d308e60f9c712912d1dfa037c0dc808710cd0b4e0a6907a853b3e3c16188350242268c82b89a10ada140427381e106f20b4c3d2829c85a73e3c16188350242268c82b89a10ada139c96c8473224a0a4c4d393750726439a161c12108e6140460784e725b2123c1f38b63012a232c149800f05b6219c0d785ad010d0a4e4b783228243048416c8a1b1402287c4a585dd119606ac35241219f1e0b640908a05142612d44fe41218c5a171c795829305861e240908f89063a0b4a16cc063119504864a2894d128218b409042c3940a282450689fb0c5a177429242939412287476189fe82d3188424e41218bba18dc2769052816f02dc50d859f143d02de05b8f8f0242284c2688a0e824318b4149832509ce11cc1f38f2b26161e4c4d386b516c6233c041812102d206a496c40b785260c9405b8121058502de05b824d064a139c96c856106aa0d2c6e640b78526141419284e708e62ca471284191dfa0e1405b82c308e61414607800f02420b6c0d742c38f0e233490688ce853b11cc1f38b6313490a4e1498a1f141613944a5429385260a741928f8f09ce11cc1f382c314263e944d3916116c605741bc8dd30f4a377c13585f71b890b4e4ea8a0285870a4c7c7866b09ea48b44a2429d943a252427a866a852728347c78a050c5a171c50485dd0c1d0a361208c228517033c217839c84ff13b44a7425b84b60c32131c25b12f613ec276898484b713d427d8acc84af13cc12b84f309fa13b427a896a83eb25b44bb87991305053e24881f5029d09663218827031d087e0da835a835b017410f937c81470a3405181ac84af13f41d8424f9fae0a8c0f9424ba73a245a121c58d11e1061e0719016800f145c00340018002061a11bc001187108d60008c2c846700048c242258002113210dc00104c508360008aba8407000438941f980022c8a0f9c0011085049e000812683d3000435d41cb8002101a0e2c001247106d60008554835f000438a41a580024cf203ec00100f9068e000914283270004880418f8002391a039c00100e505ae000844082cb000481141078002041a0b0c0010539055600091768297) (ReplayFast.packedGroup 6 0x376c0548db91bc600a407e8c7b01a22e4484d8d61004e023c2288ddd005e08040c9864903de372c1088dc4811f02a46dc8de3005203f40108c7b01a22e4484d8d61004e02fc064805f005e023c6ee410b8152192c6ef8db91bc600a463d80d11722426c6b08379021602fc02d8c2f02c9042e21384511bba12ac08540c9805203f407f8b911f42371411982111b9502a601480f321362df46f28d611bc612a408f86b10a3e1cdc1dd88031bb9023e06e91f0810711240f980e302d501ae7228d97061239e2015c1891bad00a66918c7b021a020c014802b1bad00de06f8183278500ae5b98189037500a66f1810d01062dcc0148dd704063584015810d01062dcc0148dd7040635840a88dd30e9e36fc66980c9027e1dec35690c90c9a379a015c10d01062dcc2549356805304340418b731bae334c6e5808f238e358401586950052378a015c10d0106375c5b98037031a37940078dcb011e471c6b083091b82334c03580c9027e02a490f8283179e0fac01582191b8900de041810d1b962dcc6eb808f238e3584669813f1bc600a434a811a80530c246e080c9006e04fc01486ab0e161dec12f81bc811f020c0868dcb16e603ac0768dc5036e04340418dd31bae023c6ef813d19a600dc09f802902363efc88b8de28237334c03580c9023602a20dec1bd1bcd04fe0e78cd3019204fa0e7c16f021a020c0ddcb7301be102c0dc8eff0292372c6b083091b8221646eb413f9bc604340418cd3006e2dcc0fe816f1bae04fc0e78d60827f04340418b730816499c09f80290292080c42b92591b96377c6e28211037507f6252816f023a43646b041cf810604341078cd2837b377425284bc811f2dcc108820b1b963eec6df402b821a020c5b98de3005605dc047402b8056370403580c9026606f435686a70d2e02a490f8283084e394c6df820b21921b0c6f383bf03fa37720dec10d01062dcc3bd84a9011f144c6f2402b80d6032408680831ba62dcc07a8133005200e410282870612372c0a8828b0eb21a5434c86930d8a1a04372868b0e9e36fc0478253037a073c01590e5057e19c41be863108d60f841cb428b81060434107cb7302ee4d5a0f7d1cf1bad03360d381b880770ef4145402b837a00ac102803b019a083c34286e30d821b1436781cf0ade07ba107c20f019a0a1c34282be844f0be481d4055844e0152093cb2d059903e6321848920f6063c8c940ad8bba177c564408b86d203e418383df0bbe101409380ad02de0b1480d849b122a247443684811f92314c04542c5925e0de41628915123a21b419142c587e2190c83d86bd07ce3c7c1eb807b168223248eb8c19272502b609380f9125e10141f882c5061a190c0568f8c861b0de40958915123a0fe4797936c858b04ac07c892f2036245417e891c824f13a407c830707be177c2028511024e2454162816f123a3f242418c4301171cfc3918745011610e2162c0f9060e049c284424b831e0d5a093c4e9061a247207cc307080a092c32182c506d241ec07c850323da1e7c093909b080d0b16274836901f3092c35e83f1080a0c1c1ef85c301f23dac80d83e707ae01ec84c837a81f303e4278891a81f3190c2ef8edf0f3e1c8c3a28437264e0e4c2b586bd058a4d7418a850301f241ea093c64307be177c2e187230e8a1a7c21b93270b5a0e4c2b586bd058a4d74281812684970c1c202886d0496244c7ab939d0f3e249c3a286410d3e17c4208424b860e3dac20284150c82092c48644159ed624347b58f57273a1e7c48b8745018215ac2ef83df0e4610dc1c9904708234d844654407a0363c7c162437b91660bd448e430792120dec4858407080a0fc417a91ed00b222bc3cf88d50e8a03042b5909909121af41b4830686f7242c2ee837b11fd101e27489010092242a202c46512162e642e1934c86f70a6448042f585ea1e6c8f642f586f60bd448985dd25f6246a200c5d303690ffe32c83c185ae06ba17ac2f50ad60f049ae43f787ee24521fdc3f70a76243c489862d04a90fde489883111cd0c36244907b0c8624b4086892f061a23c432c818f035e238416783190c5e433c20943e78102464c83d43e38a32001a0f2d22303c90f762809166825f04bc84d912e87b7123416f80d487a719040c741ad847e49ec91181ad03c90a7e14d835a836b0f9c0da427f84fe0a7c4a8427f89ea09fa1e7c00f12310d66468835911cd0f164f589ed074627a21dcc5f3104908f611e8d0086571404262408b8b863bdc7a5808b06550ec62c381dd0a8d046e141835a81c716c42d480e3023504ae45288a702561e2475891ed11510da628685170a360b0a095c12b217e2272095c76d1e5604ac44b8ecd114504ae846889a8087010c0954015802a0da2161c01505850c5600a8314851b00541464259802a0962003c015000d0a1600a8284874f00541ee4231802a08c2134c01504d1074600a81d0873b00546224389802a30d21c3c01518110bfe00a82fe86eb005434742db802a21ba0b6c01502d90b2e00a8422859300542b842b3802a133a13ac01509ad08ae00a885a83bf00541c3419f802a11ea0acc01505b5026e00a91f480cf00544224057802a210202ac0151f2d014e00a882c80a300541ba4045802a2082021c0151029010600a82c8804b0054012403f80ce005601f80450082010c22c86d102b2)))) (q (q (ReplayFast.packedGroup 6 0x4a7209ec7030cd104d609f88ac8107020c127411983d2056a087c3571bad00a6942815704b1008e011801b0051040610f835681fb03f448a40ab8c6a04d2036c28306d203fc080824d058e103415c85c50bba47b431c879f177e1d1417a8f4522b615dc11685dd0ca61b849769371019e01b405586950d361c1439592c507e20f841f9839f1cd201ec7334101845a148c2e285dd0ca604046a387710ede3af475886db26e610cc9b84101845a148c2e285dd0ca604043cf9373085210c475e86dd0f2d040611686e10b9610ac9b840ff87460ae42e283030c720c5c5df82f50ad6456c9ae898f00c60bd207ec2f5116103b647e82f511590336642925b1925031e15c85dd0f3e1e8c3a286791e8a00d41b1835f0796036410a86be813f05bc27d84f5013d021e93c80868187197c33086070c121644290832c816f140c941409b85ae0fb204cd09b0202435403c40738be601ca032c501075a360422c84c721420b0a02ec06500ba20a401fc03f04ea030a045cf1b00ee0eec26340818452030a03ec2db033e01be496808b11f901ae84d907a808f0544037403d8102095a00fccd302ee3582000c00f037203b406f80c724ce102c037925900d64cec8c9811901fa03fc010801f0136026400081af0c82484402381fb007a0cfc1ad807d0812095c28d823515a639ec75683cd028a1a0a04dc01f001e419c1ab81f103ee3c9c0fd82ab0c8216e406a406b801e06e407680df24ce102c04d806f24b201ac28d800f1cfe0d6c14185151cea3a5c72c829104223a4c67f8c9b1d1e0f242188b4c80d701ac28d85151bca1d04750407d869e0ee4284406b8a36003c0dc80ed01be499c205809b00de49641a7807d0e8205ec11d920303ee01aa03ecdcb20f602dc12b842700fa377c6e28de3019a0f2410882b7169a31ea066c145027a354a051c5a1184901be00780cc80573a840bb8d028013146c11f8009068618740028659250a043c7c540098012001407291c702fe0d6c9188659038a08fc90a81cd120a369428d802b0a3a49cc18e84c70bae06d412b8e9680570394015806f11923b9a004c00521ba19640e280e5047e48540a0905f00e241ac16f815b001e232c11c851b0b910016004823f22b209dc0e0833d000a0d0c0bf8b310ea6499c1b48f610301001600282c28013001405180090585028e13b918b20be028c8354009830e05fc004418784ee08fc89f92850686028e1ea82232579002611f8369000a2cc45b3827322b2061c9428da5001205f49338f6110ce11741c883af04ae2f140518292830f09dc8ac806f88160792002c51d00de19640cd92bd035e01bc13b9159033645340ce827300de49b40c3823f03364af41a184770cfa001c13b833d032a20fc1ad9309015e056c07d8d89000906560ca83511ca6001c031937f1195061e11f806f03364af419e834304e6456413b818700c621b462a4187a29a061c1ad9309033b3c741e98ee6833709dc8ac823f1662001c0e086590466204411384a3091646b20c0c391094501be13b823f22b2088c1ec85890c8214741398659033618a419e8343020e01bc0ab819506a2394c20e8373004a074c00788cb000e4dfa037c65922b209dc11183d90b12190428e819b0c9a01bc6d2862922f6045c16d825718a901be8ac827704460f6411f85890c822cc40cd8629067a09cc78e83d517a20604037835a8337088c32c818f0681064673b8d8702ee33da0c6c2bb078e26720b5cda502b900166a08e931b260014745409f959e2b4431c8ad1016e027c9728ad10bba25dc2e0840314c618bc316827f159614ec8ad816480a70754029416582ca05ac27a84fb138505ae4e884ef1391059649f893709da24d20afc19700ee480c07d83a682ab0bbc0c9413f917604fc808856b1f1e415445788b50f7e4074458413f917220d43168255116d04d62b68bbe822b06bc179907a81f303e42034097871e10940eb84a30e32045c1ba4095993a175c82c809504820a3408a83a6812b175c82c827904fa076404a8097008208aa092c8df11c2236407188d5274e237208fc50303220202085c3ad1ee1038e1b488df0216038c46888dd11c2177446c862d11b63e3c4698049053213a446b811b81f2219a085c8dd04aa2382071c8dd11c247b43cd8ec90cea3ad446f40e191f6022c49540d78c7248ea03cc0791b1100e622a803880fb0064669407380fa01ca053c217014d03462cc815e8193188410640bf8b72038a05ec65907b502a6278843a811f039c0e3403981c20892017c659034900ae984905b0551006600c8dd6805305640aa402796ee383200cc019172204ec0c48db90336358409a8039033a4494007928502de485c1aa86d31da20a845e081251b8a035c6e08d791bb609a46ef820501e60e0c03186ad050100660148019001e009c6dc8dd305ee372c6eb8b0f1ac20d746e280e106120a546e04027805600660148883004e00a46e9801905ee372c6dc835d1b8a038414b80bd00362aaa013c0291ba6006417b8dcb2136099a00cc0292136358401380192052372c1308029004e00648148dcb003636e4555835d1b89009e63d8db901a200a484d8d61004e023c81481191b96016c05f80bd1bc600bc10382111b820a5c6e2402f8152377c1dd802f1bb902a609a8039079200bc8608ddd095211446f2408f8216) (q (ReplayFast.packedGroup 6 0x25fc0898087026a264482a808712fe142412b84e7132e0c2c1cd8ea6826b18b42e086a11311044e04381350226262462d9334826b044c0438f570f363d9499a89631eae1e6c33a879f0e8a1c8c38f84f70b8211949ce85651e960c041ca8399042638b479583810d9615ea089c43d12fd021e4ba8971074625ca015c02b1b2d01ae08988b08093051404388bb00d6053c043813509ea012417e89c4828b22cc043c14f00d60594043811d1392120c0d984de810f42e417186771eb62732035c06b0912190c0c7816906ae05746e6406b810e190c05e848906d2406c83d806b06f24a0c280840720524d74464856b16b1021e1a6814f010e06ac01d815d028a36c20b4c34b031e0d3a0a7c93f126e12d449a8785126605a449c8f77164a1e6c41a8675203a053a0b4c63906ce24ec41a862d25c9053e85f893080bb003c047402980ba2d02011c0290c86008a0a4d131055d0506031808e803f007c6f2413f9b722f6c6f241178b8216fc4904113916e04d42ee8299116503063318920811f021c497892b0b3e01ba043c06f106201bc29c892c80df23bc03788ed11d223949d388f080df01bc0d488f111de023c1fb88ed018223a427680490286480404340c191e2023c1fb812b09f601bc28a815d06ae3762037c8f111de023c1fb806f058613a428288ed11d204ac9b180490f36050c33a8f8f1e5623aa047c8f100de23bc47685010586190c2528059024a23a4047812b09ea0da4024835902d2050a047c5010c8606dc0a083870c9e15ac089406f91e223bc231847908ee23b403783f70c8601648f681250f3e0e1c3a2864f0ad60302037c8f111da177423988e3053223a2011c65900450106020806e80fb24bc316856b0c9a01bc24086290912123429b8915123a125c08b813f117601f4047413f925e171c3168369057240848b887a50f22165c36b8745027e097492985fe811f24bc316824280fb24bc1b483ef0446074c03e82690a9623f202bc06f008224742448915091a186c3148481125a24bc1b4914d16820c5c190807d0292248c316858d11e2015c8b288bb068e4a1482f854b11fa175c04a92510712023c11e414980de01048a68317125a24bc84c88bb05723f848ab4041923a122448a848d125a24bc1b481250c5e104c3c887950e3e19e4020914d062e40a425183790292248c80888fd07f2403423184e9058606a41b04149925e104c3c78489122a1204328840e808324b449784130f1e122448a84810ca201042078922808324bc2b5842d1196104c3c887450ec218bc24489150c5218842e0857f1252176c3cc93870bf64ef448588bb0562079c2f986a30baa07e4020406f925e24b41b4849d021a01bc092862f08261e3c373812e80df0da424d8379029e0c7c0a4806f0c9d053e497892d0b82053c323818f11e20dfc48e414f86d2127408b807d093624b4497806f0c9e0c5c0aa82f923ae169460f8c130a8e17dc9df892280df0da424d8379093a24bc49686430c8246344948f3300de32ac491406f922a24bc1b4838f00de23f448e82fd025614140c24149925e15ac2c387a5124501960a780648287295c52a83a314a504be16892b4823b24740a4808b001e04740a181ed06d22744161907b022e406c32186bd1f5a04bc5a09099033e46b2097c37915f215ac89c87a515da07441d882db07ad0476031808b93120524003811d00760b0c83d909b16fa022c5f3411d8292001c4c481ab175e2b444c4812f023a35d20b4c5a50b6e05a44b7866d084106160c28da3195a369a0c2c1851d5a12bc7524185995a41e20c1c51506ed052657b814900c6262456890d9023a060c4e8925b05720da46c1418395f226248948a3f21b206a40c18a9703a22bb479587890f2a3b5c33c908506c629c428a82b1068e00220c1cad1131204740d48af9217e1e243ca8ed70cf242141b18a7105620d1c004850f1b2505260c184890076190c433818f030a0574017c149005e2e140d241858912060c321818f14e200ec4338149006e2bdc35e81a9028606dc0c289d106d20dac09c849b141a08ac160831d2159060e01d814482e70a7482f4143923a003c03181430f123b5c7ef83ff14e1050e0318af915ee0c1485f8aed203a2a5a023c2f7008d04e6281901b0d7a2c740ed807a8247116c174850882172db424e40f582ee05ca062c245018903ce1528dd481b30bd445c40cf9912153c647402585be0092005c189030a05fc0b785150a3614746b08cd31bc6377c6f280cf08620f2409c84a91f9e136400586910e5d00be0a48185005e0d5a04cc10b1eea42d409182c3043a0b6a03ac3691bc900ee281803b02ba1ffc03a8503007605743ff8315035e0cdc73f4075866606ba01dc03b0a2a0c546dc403b862a0264288803b094a13a418a8099064e03646f18dd31ac20f247e7807501e603d469192070636372a01dc019094a12fc6ee8ddf077a378c669814309a600ec39a40998132145418a92768133140c0ae8515062a0264281815d0a2a140418a818102ba442c0cb80fb00f106060df8e1682af006443d41458912190c0a241518586001c23180912035053e1ee8f75075a14040a74145a7060002034c98700d22622089c11326ea0e4c1d690e714ed044e0d481830176042c1e28a77056e044a0a0c3a52692060c263405f80be0eca09fc74518ea) (ReplayFast.packedGroup 6 0xae42e28bbf013200742048401127a0ae44ce87e50fc6259c86880cf0112031a00ec045000624f415c899d241e255431c85c5177e15ac2ee8f490f3e1d147a284630dc2027c4ca8251129602641228017003a008422c8987009a2e8c4b3404d933a000c2ee8501053225f2010c2d724ca013405c824902d900762f992a90a8a15244b386f724ca017a00bc99d0c72000c7a4879f008a24f404f82b90b8a2efc2ee87450ad6483c4aa80a9002e007401083a903be0eda02fc09d0551005e4ce863900063d243cf86e1008a24f404f899504a2252c3a2920f12aa0ae42e28bbf0ad602a42f985dd1e8a118c04c82d70cb2005c0c786431e660e342a2805f12ce028c04ed0d106d21fe200bc99d0c72000c7a4879f0dc2011449e809f132a09444a58745241e255415c85c5177e15ac05485f3013209142ee8f4508c60b5c32c861b002e027402f81af23b1017e2a285490b4e49940ee845d059a037402f409d8be60da415481610172114405985d3013a259c3fc886723b102a60438f1f26aa4aa44b3409f8006011449e899d0bba18e47a4879f0e8a3d1415c85c5177e15ac3708653013e12cc654835b12960b1c043879717ca098a04fc54d133a18e40018f490f4619e43ce86eb008a24f415c852f03ce0c4c49e899d0bba18e47a4879f0e8a3d143d18679057217145df87e50fc60bd41818363063606c417640458006267431c8f490f3a1b9c04c853b12aa0b4418c85dd013e175422983690562489c0e482e7021a39d40228dd3034e4df204fc0990a76255432c899d013e0cbc1ad80a90dd64e6c0f384b3035e26544be85e303a204d44b340a98152267204fc0990a7625544ce8639013e3f7437580a98f3a47b4001409f813214ec4aa899d013e0ac422985dd0005027e0f380990a7625544ce809f129617ac22982b70005027e04c899d054e17cc04380a9130d0266001895d0b3e2672046c36d2422193a006c00d1195019604680651419023604f894300cb019427a84ed128101964a684ef1405009616e8024806316fc05540178c520322001c017000600c404c892d0f121e4c0d58f890d6a27540b38ae3021a008e1b4907a802f000c31c803109ea424400b400380ca008c001800d801e0b5c0318659035d000e496800d120e008c28280650062005c0018f4306a249e405d82b111f20b4c85f80e30f22034c38f805b036e05445b04003802e18e446592e70f3619d4795891f00061982032c0c300ca1e6c33a808c80cb030c032800d14ba4bbc53f83e9002d030e018801725a2030a032c1410047041400b802312b61964032897b01ae18bc1e08952820b003404380170b9a171c4b28f8f1319035e4cd800d010e01944bd92ef132618d42f18f5f002d008e4cd8031076a005a006c0d7001a048408289e1125a018c011800e824300c400b87851335035e01880170f0a29fc9688099802e3cac85f8098801b04841b4899b02621e2476b800d1fbe29fa006c00d0cb2005c3218489035e41ec0c782cf021a035c52541318eda005a090c031002e173c7b4410580621e1400b400d80c624b2001c003001a005a06bc31902410266551800315fd023600b8f2b217e29cc0018a52806300c44c2809900c62462018c91915ee026412d801700620c5c046862d15d2000c4648a9315de062c7d1408d95ee026456680170f163cf404640318132096c0188af68133005c244809901ae2614321818f14760b6408e40d795ee026400b80d7020a28247c0879b0cea0234795862f15d214ec51d410581320d4482f83ce81af026424489cd020a035c1878a3a81af2bdc04c80170c5e0b4c06b82b11e862ad2082c9cd15ee18e400b939914110266536801710622bda046c0171e56197457485cd00062a4a032c017133612d44c24045884a075416590d680073e3c80e8003011a492a001c1d12022415480e856b000627344ec89bd07fa2712001c0452022415480e856b000628cc51d8a4307fa28aa001c0170b9e005c3179055203a40442b580650eba1e6c0018ae31f462b6a001c01701322b1c0018ac081331e647ab8b0480cb18bc830404589ce025a00bc369002e01140328a7c808b0264584804515ea04144cc837121622b1414792791541041658484e515e902665848045143642bc3cd8ec9013239f453e409986d2005c032c92b0076046a022caf5008a2b142788b08808b2bd458484f5133205e458480170c860da457a84f5133213a40988a7d00ca0b0c96c809908ee11e45508b03070e17449ae89df0ad6262c873878314360e4c0f384c706564cbc6bc81050089019600b851d00ca42145818fa70f463dda098cb090c72005c57a84f51332008c4ef8165035206dc09880d31435059657a8b0909ea266400b802313be24ac1b484e905864b6404c847915422c0c0698caf1435005e00b8165133105e6007892a82cb018c4954017802e2c22065c0b308f23bf200bcaf515c213ec49581ab02f21a9435c8595002d00e601c80ca829f08841134145809224f209ac299130d044e025899d1fee25f40438f570f363d947cf8986809704d404381130096053c7ab81450f35053e79589788227053c82a8112829f04d4043814f0b823da44bb414f826a044c0438f570f3e1e6c3b08f65029e40442b5933503e9053e09a80871eae1e6c33a81459eca3cac99a8980826b))) (q (q (ReplayFast.packedGroup 6 0xcdc19880170cb200d42398049224a01c45fe815b0212004a024c00f0042005401a8473062a0cdc7b092030cb244b403c841901f6064c1c5819724220a1201ac02f001e008418a8331002e490403c919301f6065c935402d805e0084198800f24b600b2017c021062a0cc40079203002e00d40248129005e01e48c9926a8093008418a833107aa0184781851500f100d618a8034802708d40094035920a042a016c3151d5e00b2017c02f0a3639fa017c0eb022205fc156816b0a2a05fc205935b02fe008419c833701d60ab493391c702524a0414a8035053600ba01ac17f01d6044409491c7002e064401083370ffe0a540d782571c860c246ca402fa40600843ff80170346445401a80db035a00bc0288384806b3bf41f18cff1b2605dc74b402f8ffe068c01080db035a12cc5ab843f07c600d474b402d805a3c0c6e9402782ba0032003c15d000d007e01381708033012445c400d80ea001c1b4800d110641ec00b801905c1003600b800d06d2007a006c02f000f001c32c83571709001e0068017000e04fa006c017001a426c025404f824a0164020400d827600340038b73011d003600682c307c6046a025c36916f90036161805f004204ec1f180af1ff62dcc092804f0096020c2d08065068601748b6834f043609b400682e506ba372a02ec3e300b9019601080af009e012c00b8103065e03ca025d0cb0095017e09d836916e6023c28f805d046e026c24e805f01060e7202fc49d09460dbc2a1405d96fa005a027c5b10b76031412280bf08ad009e07a8cbf02ea35b2002c331047e001413e8b67166245641398277004e017402786411e3a092c1b484b900be029c327807b029e128a02fc5110386048a02ecee7009f028c1ad4027866201dc1b486590232009a026cf990a1100261a3851502e600241a99259029a3692025c2890342005a022c6430d7a193c022901b1f5a0b0c96c82db0b0e46b2022c643035e1af432788911e3e0f5c118847d058500d67498c9b1d16350467f84351b25008602e815d0041004e74c801314f617dc5d240218692373402e8356803b0da46e9401580761422006cbd31a6d002e0058017001a0da41a5808f03da018c35e901b20f612243218fad1816005416390071c9d00360058017001a0da4047834b03da018c35e901b0c8641ec2448fad1832005618e801501aa055400d80b5048e052495e400d8a720b1c00583c5056e0d2c727400b802e002c1aa800d058e0adc025400b802e0d4401a80210016018c037400b86a2140c022800b009a49e4159847708f2050c53b85db07c6170428e838726ba15ac2fc87710ede1c747588f77003a29c2026c00b07c60d4408f834b1ba50116231800b8a06002c16140358042005c01a85dd008a0d444d885c5057218e48f68bbf0f3e1e8c2b587450cf23d14231804d0a060b0c9ae81a9010901360108017006a018c06c404586d2401c163804500970da472c83311b8901161a58e58806b2a0432c82d7035e018c497402180420ae4010822f0b8a14e4192803506aa3f7c37986d704ba01145528089011d011600b9279023a02b456483e501a21ff201ac0210bba4c02010c5390b3e278a00ed01b0586118c04840178006007400b8651006a255c31784130f1e1e2437386eb1f124d1c87c812f05a20c644a681c9021a0da483d849d12fe012c08e84810c7e17cc20790cd0c2e26444cb842524de25a40f38fc918960c4200ec01d0042257c01a80028043000c0958021006a022a010c003002e008432c82d7035e17041b486610f123a4c7c4803512fe120c0508d930952137a01ac3a3002d00860018347006a496c28e8515028a0ae432c8369002e0454025802112fe43640c1402186d2196408a834724b606a40a282b9002e04ac16b8f85008a01942f9804d00421d8c04480cc809b499c04b938f0d8e078407f8883014a207c0464045857239ba01ac12b006a13a401d801722ae1e247c48eb123da0474384897e806b0da41a381450572005c0958659022a012c161847308c6008465991570b2e3812010c01712c60a4c25a8968803b007400b82d5207d00763038609064a005c03485210651005e0018017131e02644ce86390ca63d243cd801d12aa1df431884810042265432c864101aa0b744ce8955241e051411f86391e921e74375939b03ce0c6416886e70bba114c17582b119ca04348a08efb009e4ec419783d48043267431c8f490f3a1bac4aa90bb0f36194c3be80f7273618c418c82d10dce1e7c3a287610fca1f8c018856d029607ac15e8777077a12b480f813305d500764ce86391e921e7c3a28017131e026432c82d7003a09140d7897d022617cc0108641132a22fc0a2836512ce217c4c34021835e044c213897d025626747a487a30cf21e74396879f0e8a17743f287e301aa12044c3818d0532259c0d1893d057200d47a28137027a15e42bb8208803b005c04c899d06b6252c82f806d1279005e0018045127a26742ee86391e921e7c3a28f4508c60ae42e28bbf0ad61d84370809f132a09444a5801703ce3b9c2ab854722360e4c2d085a712ce4d5404386f708ae4e1415083151cc5005e4ce863900063d243cf8045127a1d1415c85c5177e15ac00b808726aa40444b34017802e267431c80031e921e7c3708045127a027c4ca8251129617743a28f4508c6) (ReplayFast.packedGroup 5 0x4c011836906ae006a002c013004600ec266815306d2001400a801b8042328a00ac013004600ec266801706d2006c19a80150216099200ac023002600143ff802f06d240d403b801524ba191c11892030125006e00980230076133428887ff002e0da46c4813b00590016288906d0009004e011801706d2055c1b48023001a14446ef802f1ba62dcc01d8033006a0e84009832f003637142fb8659097208d46f340138026005a01ac02306d2043a019c36916e6008c09d910b0cb243d46eb40238046018a017c02f01d20da428e8511006641ec031403380f2001a017c05b06d200bc28a81b701be0004013800d0ffe3e0c0198e971b4a07a40ad83f506b6006401e4033801a005c1b48031a0da00aa017c031005e0da45b98d8920da328a017c05b06d203940178031002e003401d812d02ad00be072802f006307b4161402f86d2042a016cbfb000a33ea010c0710042058c0ac827105fd006e073826b024e0d3a00cc0cb00e50056008813b0c962d6a008c00300360da4017808f00224a1400c802d012e0bd400a402d811e006c008928501da006c016803100690046016802f002e0b8400d803506d20044019809705e2005600d801500ad00d648a83fb01f900ce016802f002e0b841b4801b011e00cc00483470142005c0c0815f1d2d00ce076803180220f0c1bd402f805a00bc48a808f0022006c1b48057123a005429d8097078603b2017c63906d2177400d808f00221704018923d11963d1c3cf8745005e0024610851f08c6351a017c02d005d00c6016808f00360d1c017c2f500d500b600d83ff011d0046047892f01b2006c29d811705ae0d1c82f823f00120044465892f23da1e7c3a28d4708c645f41614011925e006c1b480d9068e14ec490801101c200b4493803105620252016d2850cb248ac2f88641020e010a008c92f0036036482f835106d2004401780b080370084092802d1196013c01a89130036249c48d892f25f21e7c3b0803301c224249b780c10f7d00ce49792f90f3a1bac2ee90c308a600cc00b401b8042013c49780351226194c00d823f0cb20494320891b25f2120c3ce80bd081e24842ea93a300a611d201ac021009e00b4465801b0cb20da401780e10bae00d42f882c9035d00d632180f8805f140408d402d8bc2049463180408037013c06c892e802b01f44914013868a040c54f4005805e0c540cc80fb161a000c00a890501e22de40ad864d005a006c314815d002600141d58081118a00fc2c281e2805b1ffc11a8647005900be0cc831502163622016c24b066e008200ac31503321ffc09d81ff1b11004e016802f001e00840018015062a)) (q (ReplayFast.packedGroup 4 0x14540be8031000e018c00280fb001614540ad807f2406009c99d800905ae102c15689050a3a1ffc266836907ea0d6c00c803d0026006c1498bc5092e08d400a401b86d2001400380630ffe002c99d851501f6056c9338f61055a0fd41ad8019075e13340c24015800e018c0058515000a4cec1b487ff0a3a03ec0ad82ad07ea0d6c00c84cd007a053492c8bac8027106480c84970326078c119915e8017002c0038063000a03ec00b84cd06d2056c03b81808017001c031815c800f00141b4803b000e426c8c9814702f605bc80d82c30026190c08d86bd0b4a16e43118b6b0016005417d82f726ba019c13d4015805209f40778b1c8027051c1518044800f00ec4334005800a145428e8369000e219c24e8063001a480c15a805100ee004c8368e9704ae3bf40804013800a1454003886700c600341b4849d056a01dc0158016800f00140bd802f238e0da46eb400586d2008c002800700f2008c002800700263d843ff801700e204ec5fe815b004a2fec00f81e90ab900160098023007613343ff801706d200140f4815d02b6065c0388264800b004c011803b099a14443ff802f06d2054c00280150036156488a83a1267e09bc02681cb00aa0a7c95e906a803700540098023007613343ff8017005e0da46c48265118200e413684c0802b) (ReplayFast.packedGroup 2 0x11000600141b480070002002484d8157002d00260028009001e0bcc031800706d22e440d740018012001c00283690a3a14540a68047001a000403181b70c8612249ae84c5016e0cec0b48231006e16942db8c5702723eb41e84009803a001e0038063002e133400283690016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26245 : (runProg 6 (evenMask 217) (s26245,get4 s26245 0) p26245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h13 h27 h30 h31 h32 h46 h64 h78 h91 h96 h106 h109 h112 h124 h128
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s26245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4221 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5283 u126 126),Z970,Z970⟩,⟨(R Z1949 u46 46),Z6510,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7439 u108 108),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z225,(R Z4706 u127 127),Z225,Z225⟩,⟨Z1128,(R (R Z5586 u126 126) u127 127),Z1128,Z1128⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨Z3353,(R (R Z7738 u30 30) u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4851 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),(R (R Z5862 u126 126) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 Z2432 112),(R Z6998 u30 30),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨Z735,(R Z5030 u109 109),Z735,Z735⟩,⟨(R Z1736 u42 42),(R (R Z6254 u13 13) u30 30),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2700 124),(R Z7229 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4498 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5339 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,(R Z6570 u31 31),Z1974,Z1974⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4743 u78 78) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R (R Z5703 u120 120) u126 126),Z1172,Z1172⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z6851 u31 31) u108 108),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3415,(R (R Z7791 u31 31) u46 46),Z3415,Z3415⟩⟩,⟨⟨Z523,(R (R Z4892 u78 78) u126 126),Z523,Z523⟩,⟨(R u124 Z1436 124),(R Z5992 u30 30),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2507,(R (R Z7063 u13 13) u108 108),Z2507,Z2507⟩,Z3677⟩,⟨⟨Z754,Z5068,Z754,Z754⟩,⟨Z1789,(R Z6312 u30 30),Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z7280,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4607 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5407 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,(R Z6654 u108 108),Z2007,Z2007⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7593 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z330,(R Z4773 u78 78),Z330,Z330⟩,⟨Z1209,(R Z5743 u120 120),Z1209,Z1209⟩,⟨Z2234,Z6910,Z2234,Z2234⟩,Z3488⟩,⟨⟨(R u4 Z563 4),Z4928,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R Z6066 u31 31),Z1497,Z1497⟩,⟨Z2602,(R (R Z7133 u30 30) u46 46),Z2602,Z2602⟩,Z3739⟩,⟨⟨(R u65 Z845 65),(R Z5147 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z6374,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R (R Z7328 u13 13) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4646 u109 109) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R Z5541 u127 127),Z1104,Z1104⟩,⟨Z2029,Z6733,Z2029,Z2029⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7655 u31 31) u108 108),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4798 u78 78) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R (R Z5812 u120 120) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2319 u13 13) u46 46),Z6940,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3540⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4993,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6170 u13 13),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2659,(R (R Z7184 u13 13) u46 46),Z2659,Z2659⟩,Z3789⟩,⟨⟨Z911,(R (R Z5189 u120 120) u127 127),Z911,Z911⟩,⟨(R u53 Z1877 53),(R Z6454 u30 30),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2810 53),(R Z7385 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4247 u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5288 u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1959,(R (R Z6534 u30 30) u31 31),Z1959,Z1959⟩,⟨(R u57 Z2918 57),(R Z7447 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z248,(R (R Z4717 u120 120) u127 127),Z248,Z248⟩,⟨(R Z1150 u31 31),(R Z5672 u109 109),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6806,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3372,(R (R Z7749 u30 30) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u78 78) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1349 27),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7031 u46 46),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3633⟩,⟨⟨Z739,(R (R Z5035 u109 109) u127 127),Z739,Z739⟩,⟨(R u106 Z1746 106),(R Z6266 u13 13),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2715 u120 120),Z7245,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4509 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5365 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1979,(R Z6594 u31 31),Z1979,Z1979⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z302,(R (R Z4750 u78 78) u127 127),Z302,Z302⟩,⟨Z1178,Z5719,Z1178,Z1178⟩,⟨Z2196,(R Z6859 u46 46),Z2196,Z2196⟩,⟨Z3424,(R Z7837 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z541,(R (R Z4897 u78 78) u127 127),Z541,Z541⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z6006,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨Z758,Z5077,Z758,Z758⟩,⟨Z1802,Z6326,Z1802,Z1802⟩,⟨(R u117 Z2741 117),Z7290,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4617 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R Z5413 u120 120) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,Z6666,Z2013,Z2013⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7634 u31 31),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4779 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5752 u126 126) u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2238 u108 108),Z6915,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3496⟩,⟨⟨(R u68 Z577 68),(R Z4933 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z6086 u46 46),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R Z2610 u122 122),(R (R Z7141 u31 31) u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩,⟨⟨Z864,(R Z5164 u127 127),Z864,Z864⟩,⟨(R u4 Z1836 4),Z6394,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),(R (R Z7343 u13 13) u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4052⟩⟩,⟨⟨⟨Z175,(R Z4677 u120 120),Z175,Z175⟩,⟨Z1114,(R Z5558 u127 127),Z1114,Z1114⟩,⟨Z2040,Z6761,Z2040,Z2040⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7669 u46 46),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4818 u78 78) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1310 u30 30),(R (R Z5824 u109 109) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2401,Z6946,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z5001 u127 127),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨Z2665,Z7191,Z2665,Z2665⟩,Z3803⟩,⟨⟨(R u27 Z922 27),(R Z5231 u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u117 Z1903 117),(R Z6459 u31 31),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),(R Z7395 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4117 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4281 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5301 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z6546 u30 30),Z1965,Z1965⟩,⟨(R u57 Z2926 57),(R Z7451 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z257,(R (R Z4730 u126 126) u127 127),Z257,Z257⟩,⟨(R Z1155 u31 31),(R Z5679 u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2125 121),Z6823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7756 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4872 u78 78) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u27 Z1365 27),(R Z5966 u13 13),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7047,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3642⟩,⟨⟨Z743,(R Z5046 u127 127),Z743,Z743⟩,⟨Z1761,(R (R Z6280 u13 13) u46 46),Z1761,Z1761⟩,⟨(R u53 Z2725 53),(R (R Z7252 u30 30) u108 108),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4521 u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),(R Z5382 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1986,(R Z6614 u46 46),Z1986,Z1986⟩,⟨(R u57 Z2955 57),(R (R Z7522 u30 30) u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z316,(R Z4759 u78 78),Z316,Z316⟩,⟨Z1182,(R Z5724 u127 127),Z1182,Z1182⟩,⟨Z2210,(R Z6891 u30 30),Z2210,Z2210⟩,Z3430⟩,⟨⟨Z546,Z4909,Z546,Z546⟩,⟨Z1476,Z6022,Z1476,Z1476⟩,⟨Z2575,(R Z7077 u108 108),Z2575,Z2575⟩,Z3726⟩,⟨⟨(R u32 Z772 32),(R Z5113 u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1814,Z6338,Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R (R Z7297 u13 13) u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4625 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R Z5524 u109 109),Z1082,Z1082⟩,⟨Z2021,(R Z6682 u108 108),Z2021,Z2021⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7644 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4785 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5795 u109 109) u127 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R Z6923 u13 13) u31 31),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3505⟩,⟨⟨(R u68 Z589 68),(R Z4944 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1593,Z6118,Z1593,Z1593⟩,⟨Z2634,(R Z7159 u46 46),Z2634,Z2634⟩,Z3775⟩,⟨⟨Z890,(R (R Z5171 u109 109) u127 127),Z890,Z890⟩,⟨(R u68 Z1851 68),(R Z6414 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R (R (R Z7357 u13 13) u30 30) u108 108),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4686 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,(R (R Z5565 u109 109) u127 127),Z1119,Z1119⟩,⟨(R Z2056 u48 48),(R Z6768 u13 13),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3319,(R (R Z7688 u30 30) u31 31),Z3319,Z3319⟩⟩,⟨⟨Z384,(R (R Z4825 u78 78) u127 127),Z384,Z384⟩,⟨Z1319,(R (R Z5830 u109 109) u126 126),Z1319,Z1319⟩,⟨Z2415,(R Z6973 u31 31),Z2415,Z2415⟩,Z3593⟩,⟨⟨Z710,(R Z5008 u120 120),Z710,Z710⟩,⟨(R u65 Z1698 65),(R Z6218 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z7196,Z2670,Z2670⟩,Z3827⟩,⟨⟨Z947,(R Z5257 u127 127),Z947,Z947⟩,⟨Z1924,(R Z6477 u46 46),Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z7407 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4419 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5306 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,(R (R Z6556 u30 30) u46 46),Z1970,Z1970⟩,⟨(R u121 Z2936 121),(R Z7458 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4734 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,(R Z5696 u126 126),Z1163,Z1163⟩,⟨(R u106 Z2180 106),(R (R Z6843 u30 30) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3388,(R (R Z7764 u30 30) u46 46),Z3388,Z3388⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5981,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2495 112),(R Z7057 u13 13),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3651⟩,⟨⟨Z747,(R (R Z5052 u120 120) u126 126),Z747,Z747⟩,⟨Z1776,Z6298,Z1776,Z1776⟩,⟨(R u53 Z2731 53),(R Z7262 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4549 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5392 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2001,(R Z6634 u108 108),Z2001,Z2001⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7578 u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z323,(R (R Z4766 u78 78) u126 126),Z323,Z323⟩,⟨(R u32 Z1197 32),(R (R Z5731 u109 109) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2228,Z6905,Z2228,Z2228⟩,Z3462⟩,⟨⟨(R u4 Z555 4),Z4916,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z6050,Z1487,Z1487⟩,⟨Z2583,(R Z7123 u108 108),Z2583,Z2583⟩,Z3733⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5139,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R (R Z7303 u13 13) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4641 u109 109) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u30 30),Z5533,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2025,Z6702,Z2025,Z2025⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4791 u78 78) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R Z5806 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6934,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3534⟩,⟨⟨(R Z646 u78 78),(R Z4971 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6146,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2647,(R Z7176 u13 13),Z2647,Z2647⟩,Z3782⟩,⟨⟨Z901,(R Z5183 u120 120),Z901,Z901⟩,⟨(R u68 Z1863 68),(R Z6430 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R (R Z7367 u13 13) u31 31),Z2806,Z2806⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4693 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R Z5579 u126 126),Z1124,Z1124⟩,⟨(R u112 Z2065 112),(R (R Z6774 u13 13) u108 108),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3339,(R (R Z7701 u31 31) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4845 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R (R (R Z5837 u109 109) u126 126) u127 127),Z1328,Z1328⟩,⟨Z2419,Z6989,Z2419,Z2419⟩,Z3613⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z5023,(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨Z1712,(R Z6234 u13 13),Z1712,Z1712⟩,⟨Z2679,Z7200,Z2679,Z2679⟩,Z3832⟩,⟨⟨Z966,(R Z5267 u127 127),Z966,Z966⟩,⟨(R Z1945 u46 46),(R Z6494 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2880 u64 64),(R Z7425 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4175 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4233,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z5284 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1950 u46 46),(R Z6514 u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2914 57),(R Z7440 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4708 u127 127),Z228,Z228⟩,⟨Z1129,(R Z5655 u109 109),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6787,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R (R Z7739 u30 30) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4853 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u122 122),(R (R Z5864 u120 120) u126 126),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u112 Z2434 112),(R (R Z7005 u31 31) u46 46),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z736,(R Z5031 u109 109),Z736,Z736⟩,⟨(R Z1738 u42 42),(R (R Z6258 u13 13) u31 31),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2701 124),(R Z7234 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4499 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z5354,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R Z6574 u31 31),Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R Z7480 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z281,(R Z4745 u78 78),Z281,Z281⟩,⟨Z1175,(R (R Z5704 u120 120) u127 127),Z1175,Z1175⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z6852 u31 31) u46 46),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3417,(R Z7812 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z526,(R (R Z4893 u78 78) u127 127),Z526,Z526⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5994 u31 31),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7064 u13 13) u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨Z755,(R Z5069 u120 120),Z755,Z755⟩,⟨Z1790,(R Z6314 u31 31),Z1790,Z1790⟩,⟨(R u117 Z2738 117),(R (R Z7283 u46 46) u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4613 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5408 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,(R Z6657 u46 46),Z2008,Z2008⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7594 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z332,(R Z4775 u78 78),Z332,Z332⟩,⟨Z1211,(R Z5746 u127 127),Z1211,Z1211⟩,⟨Z2235,(R Z6912 u108 108),Z2235,Z2235⟩,Z3489⟩,⟨⟨(R u4 Z564 4),(R Z4929 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,Z6070,Z1498,Z1498⟩,⟨Z2605,(R Z7134 u30 30),Z2605,Z2605⟩,Z3741⟩,⟨⟨(R u65 Z849 65),(R Z5157 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z6382 u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),(R (R Z7333 u13 13) u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4647 u109 109) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1107,(R Z5551 u109 109),Z1107,Z1107⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7656 u31 31) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4814 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z5813 u120 120) u127 127),Z1288,Z1288⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6941 u108 108),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3547⟩,⟨⟨(R Z651 u109 109),(R Z4994 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6174,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2660,(R Z7185 u13 13),Z2660,Z2660⟩,Z3794⟩,⟨⟨Z913,(R (R Z5192 u126 126) u127 127),Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z6456 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R (R (R Z7388 u13 13) u46 46) u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4249 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5290 u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1961,(R (R Z6536 u30 30) u31 31),Z1961,Z1961⟩,⟨(R u57 Z2920 57),(R (R Z7448 u30 30) u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z249,(R (R Z4719 u120 120) u127 127),Z249,Z249⟩,⟨(R Z1151 u31 31),Z5674,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6819 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,(R (R Z7750 u30 30) u46 46),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R Z4858 u78 78) u127 127),Z436,Z436⟩,⟨(R u27 Z1355 27),Z5954,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u112 Z2482 112),Z7034,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨Z740,Z5042,Z740,Z740⟩,⟨(R u106 Z1749 106),(R Z6270 u13 13),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),(R (R Z7248 u30 30) u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4510 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5369 u120 120),Z1023,Z1023⟩,⟨Z1981,Z6602,Z1981,Z1981⟩,⟨(R (R u121 Z2945 121) u122 122),Z7490,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z303,(R Z4754 u78 78),Z303,Z303⟩,⟨Z1179,Z5720,Z1179,Z1179⟩,⟨Z2198,(R Z6870 u46 46),Z2198,Z2198⟩,⟨Z3425,(R Z7838 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R Z6010 u108 108),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7072 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨(R u32 Z761 32),(R Z5080 u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1803,(R Z6330 u108 108),Z1803,Z1803⟩,⟨(R u117 Z2742 117),(R Z7294 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4618 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R (R Z6673 u46 46) u108 108),Z2016,Z2016⟩,⟨(R u124 Z3087 124),(R Z7639 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4780 u78 78) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5790 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2239 u108 108),(R Z6917 u13 13),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3498⟩,⟨⟨(R u68 Z580 68),(R Z4935 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6090,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R Z2611 u122 122),(R Z7142 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩,⟨⟨Z882,(R Z5167 u109 109),Z882,Z882⟩,⟨(R u4 Z1837 4),Z6402,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R (R Z7349 u13 13) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4678 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R Z5560 u109 109),Z1116,Z1116⟩,⟨Z2042,(R Z6764 u13 13),Z2042,Z2042⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7674 u46 46),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4820 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),(R (R Z5826 u109 109) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2412,(R Z6961 u30 30),Z2412,Z2412⟩,Z3575⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),Z5003,(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7192 u30 30),Z2666,Z2666⟩,Z3806⟩,⟨⟨(R u27 Z926 27),(R Z5233 u126 126),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u117 Z1907 117),Z6462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7398,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4293,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5302 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R Z6548 u30 30),Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R Z7455 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z258,(R (R Z4731 u126 126) u127 127),Z258,Z258⟩,⟨Z1158,(R (R Z5683 u109 109) u120 120),Z1158,Z1158⟩,⟨(R u106 Z2167 106),(R Z6825 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3384,(R (R (R Z7759 u30 30) u46 46) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4874 u78 78) u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u27 Z1366 27) u31 31),Z5970,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u112 Z2489 112),(R Z7048 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3644⟩,⟨⟨Z744,(R Z5047 u120 120),Z744,Z744⟩,⟨Z1765,(R Z6282 u13 13),Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R (R Z7253 u30 30) u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4533,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5386 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1992,Z6618,Z1992,Z1992⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩,⟨⟨Z317,(R (R Z4760 u78 78) u109 109),Z317,Z317⟩,⟨(R u32 Z1184 32),(R Z5726 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2212,Z6895,Z2212,Z2212⟩,Z3451⟩,⟨⟨(R u4 Z548 4),Z4910,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,Z6030,Z1479,Z1479⟩,⟨Z2576,(R Z7078 u46 46),Z2576,Z2576⟩,Z3727⟩,⟨⟨(R Z780 u48 48),Z5129,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1815,Z6342,Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R (R Z7298 u13 13) u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4629 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R Z5528 u120 120),Z1088,Z1088⟩,⟨Z2022,(R Z6689 u46 46),Z2022,Z2022⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7645 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4787 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5802,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6928 u13 13) u46 46),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3527⟩,⟨⟨(R Z595 u108 108),(R Z4948 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6122,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,(R (R Z7163 u46 46) u108 108),Z2635,Z2635⟩,Z3776⟩,⟨⟨Z895,(R Z5179 u120 120),Z895,Z895⟩,⟨(R u68 Z1854 68),Z6418,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z7358 u13 13) u30 30) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4689 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1120,(R Z5573 u120 120),Z1120,Z1120⟩,⟨(R u112 Z2058 112),(R (R Z6769 u13 13) u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3327,(R (R Z7692 u30 30) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z387,(R Z4838 u78 78),Z387,Z387⟩,⟨Z1320,(R (R Z5831 u109 109) u127 127),Z1320,Z1320⟩,⟨Z2416,Z6976,Z2416,Z2416⟩,Z3594⟩,⟨⟨Z712,(R Z5010 u126 126),Z712,Z712⟩,⟨(R u65 Z1700 65),Z6222,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,(R Z7197 u108 108),Z2672,Z2672⟩,Z3828⟩,⟨⟨Z950,Z5259,Z950,Z950⟩,⟨Z1925,(R Z6478 u46 46),Z1925,Z1925⟩,⟨(R u117 Z2848 117),Z7411,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4481 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R Z5308 u120 120) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,(R Z6558 u30 30),Z1971,Z1971⟩,⟨(R u121 Z2937 121),(R Z7459 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4735 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1164,(R Z5697 u127 127),Z1164,Z1164⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z6844 u30 30) u46 46),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z3390,(R Z7766 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z493,(R (R (R Z4881 u78 78) u109 109) u126 126),Z493,Z493⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5982,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R Z7058 u13 13) u30 30),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3671⟩,⟨⟨Z748,(R (R Z5053 u120 120) u127 127),Z748,Z748⟩,⟨Z1782,Z6302,Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7269,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4552 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2002,(R Z6638 u46 46),Z2002,Z2002⟩,⟨(R u57 Z3013 57),Z7586,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z327,(R (R Z4767 u78 78) u127 127),Z327,Z327⟩,⟨(R u32 Z1200 32),Z5738,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,Z3467⟩,⟨⟨(R u4 Z557 4),(R Z4917 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1490,Z6054,Z1490,Z1490⟩,⟨Z2585,(R (R Z7128 u30 30) u31 31),Z2585,Z2585⟩,Z3735⟩,⟨⟨Z811,(R Z5140 u109 109),Z811,Z811⟩,⟨(R u4 Z1822 4),(R Z6362 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z7304 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4642 u109 109) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1099,(R Z5534 u109 109),Z1099,Z1099⟩,⟨Z2026,Z6716,Z2026,Z2026⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7649 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4793 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5807 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z6935,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3536⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4975 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6150 u108 108),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2648,(R (R Z7178 u13 13) u30 30),Z2648,Z2648⟩,Z3784⟩,⟨⟨Z903,(R Z5185 u126 126),Z903,Z903⟩,⟨(R Z1865 u108 108),(R Z6434 u46 46),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2807 53),(R (R Z7373 u13 13) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4694 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R Z5580 u127 127),Z1125,Z1125⟩,⟨(R u112 Z2067 112),(R (R Z6775 u13 13) u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3341,(R Z7727 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4847 u78 78) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5856 u127 127),Z1331,Z1331⟩,⟨Z2420,(R (R Z6992 u30 30) u31 31),Z2420,Z2420⟩,Z3614⟩,⟨⟨Z732,(R Z5025 u120 120),Z732,Z732⟩,⟨Z1718,(R Z6242 u13 13),Z1718,Z1718⟩,⟨(R Z2690 u60 60),Z7212,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3833⟩,⟨⟨(R Z967 u91 91),(R Z5277 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1946 u46 46),(R Z6498 u31 31),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2881 u64 64),Z7428,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4239 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z5286 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,(R Z6518 u46 46),Z1954,Z1954⟩,⟨(R u57 Z2916 57),Z7441,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z237,(R (R Z4713 u120 120) u126 126),Z237,Z237⟩,⟨Z1132,(R Z5661 u126 126),Z1132,Z1132⟩,⟨(R u57 Z2100 57),(R Z6789 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,(R Z7741 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4854 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u122 122),(R (R Z5865 u120 120) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u112 Z2436 112),(R Z7006 u31 31),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620⟩,⟨⟨Z737,(R (R Z5032 u109 109) u120 120),Z737,Z737⟩,⟨(R u106 Z1743 106),(R (R Z6260 u13 13) u31 31),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2706 124),Z7235,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4505 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5362 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z6578 u31 31),Z1976,Z1976⟩,⟨(R u121 Z2942 121),(R Z7483 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z289,(R (R Z4747 u78 78) u120 120),Z289,Z289⟩,⟨Z1176,(R (R Z5707 u126 126) u127 127),Z1176,Z1176⟩,⟨Z2189,(R Z6853 u31 31),Z2189,Z2189⟩,⟨Z3420,(R (R Z7823 u46 46) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z532,(R (R Z4894 u78 78) u120 120),Z532,Z532⟩,⟨Z1447,Z5998,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7065 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3686⟩,⟨⟨Z756,(R Z5071 u126 126),Z756,Z756⟩,⟨Z1796,Z6318,Z1796,Z1796⟩,⟨(R u117 Z2739 117),(R Z7284 u108 108),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4614 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5410 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z6658 u46 46),Z2010,Z2010⟩,⟨(R u121 Z3039 121),(R (R Z7601 u31 31) u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z333,(R (R Z4776 u78 78) u109 109),Z333,Z333⟩,⟨(R Z1229 u96 96),(R (R Z5748 u120 120) u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u108 108),(R Z6913 u46 46),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3491⟩,⟨⟨(R u4 Z566 4),Z4931,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z6078,Z1499,Z1499⟩,⟨(R Z2607 u122 122),(R Z7139 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3750⟩,⟨⟨(R u65 Z851 65),(R Z5161 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z6386 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R (R Z7339 u13 13) u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4648 u109 109) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z5555 u120 120),Z1108,Z1108⟩,⟨Z2033,(R Z6754 u30 30),Z2033,Z2033⟩,⟨(R Z3232 u64 64),(R Z7657 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4815 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z5816 u126 126) u127 127),Z1302,Z1302⟩,⟨(R Z2321 u13 13),(R Z6942 u46 46),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3550⟩,⟨⟨Z663,(R Z4998 u120 120),Z663,Z663⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6194 u30 30),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2661,(R Z7186 u13 13),Z2661,Z2661⟩,Z3799⟩,⟨⟨Z914,(R Z5206 u126 126),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z6457 u31 31),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R (R Z7392 u13 13) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4115 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4251 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R Z5291 u109 109) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,(R Z6538 u30 30),Z1962,Z1962⟩,⟨(R u57 Z2921 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z250,(R (R Z4720 u120 120) u127 127),Z250,Z250⟩,⟨(R Z1153 u31 31),(R Z5676 u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6820 u31 31),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,(R Z7751 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z440,(R (R Z4868 u78 78) u109 109),Z440,Z440⟩,⟨(R (R u27 Z1363 27) u31 31),Z5958,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z7038,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3637⟩,⟨⟨Z741,(R Z5043 u120 120),Z741,Z741⟩,⟨Z1750,(R (R Z6274 u13 13) u108 108),Z1750,Z1750⟩,⟨(R u53 Z2722 53),(R Z7250 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4517,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5371 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,Z6606,Z1982,Z1982⟩,⟨(R u57 Z2951 57),(R Z7502 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z304,(R Z4756 u78 78),Z304,Z304⟩,⟨Z1180,(R Z5721 u120 120),Z1180,Z1180⟩,⟨Z2204,(R Z6878 u46 46),Z2204,Z2204⟩,⟨Z3427,(R (R Z7843 u46 46) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6014 u46 46),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7073 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3719⟩,⟨⟨(R u32 Z766 32),(R Z5086 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1808,(R Z6334 u46 46),Z1808,Z1808⟩,⟨(R u117 Z2743 117),(R Z7295 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4619 u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R (R Z5417 u126 126) u127 127),Z1076,Z1076⟩,⟨Z2018,(R (R Z6674 u46 46) u108 108),Z2018,Z2018⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7641,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4782 u78 78) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5792 u109 109) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2240 u108 108),(R Z6920 u13 13),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3500⟩,⟨⟨(R u68 Z583 68),(R Z4936 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6106 u13 13),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2613,(R Z7143 u31 31),Z2613,Z2613⟩,Z3757⟩,⟨⟨Z885,(R (R Z5168 u109 109) u120 120),Z885,Z885⟩,⟨(R u4 Z1838 4),Z6406,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R (R (R Z7353 u13 13) u30 30) u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4679 u120 120),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1117,(R (R Z5562 u109 109) u120 120),Z1117,Z1117⟩,⟨(R Z2052 u48 48),(R Z6766 u13 13),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3237 u31 31),(R (R Z7678 u46 46) u108 108),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4822 u78 78) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5827 u109 109) u127 127),Z1316,Z1316⟩,⟨Z2413,(R Z6966 u108 108),Z2413,Z2413⟩,Z3589⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5004 u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7193 u31 31),Z2667,Z2667⟩,Z3823⟩,⟨⟨(R u27 Z935 27),(R Z5234 u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1909 117),Z6466,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z7399,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4310 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5303 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R (R Z6550 u30 30) u108 108),Z1968,Z1968⟩,⟨(R u57 Z2928 57),(R (R Z7456 u31 31) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z264,(R (R Z4732 u126 126) u127 127),Z264,Z264⟩,⟨Z1160,(R (R Z5685 u109 109) u126 126),Z1160,Z1160⟩,⟨(R u106 Z2169 106),(R (R Z6839 u30 30) u31 31),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3385,(R (R Z7760 u30 30) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4875 u78 78) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u27 Z1367 27) u31 31),Z5974,(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7055 u13 13),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3645⟩,⟨⟨Z745,(R Z5049 u126 126),Z745,Z745⟩,⟨Z1770,(R Z6286 u13 13),Z1770,Z1770⟩,⟨(R u53 Z2728 53),(R Z7254 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4545 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5388 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1995,Z6622,Z1995,Z1995⟩,⟨(R u57 Z3010 57),(R Z7568 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z321,(R Z4763 u78 78),Z321,Z321⟩,⟨Z1186,(R (R Z5728 u109 109) u120 120),Z1186,Z1186⟩,⟨Z2215,(R Z6901 u13 13),Z2215,Z2215⟩,Z3456⟩,⟨⟨(R u4 Z551 4),Z4912,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,(R Z6038 u13 13),Z1481,Z1481⟩,⟨Z2581,(R Z7108 u30 30),Z2581,Z2581⟩,Z3729⟩,⟨⟨(R u112 Z791 112),(R Z5134 u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1816,Z6350,Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R Z7301 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4633 u109 109) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R Z5530 u126 126),Z1095,Z1095⟩,⟨Z2023,(R Z6690 u46 46),Z2023,Z2023⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7646 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4788 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5803 u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),(R Z6929 u13 13),(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,Z3528⟩,⟨⟨Z637,(R Z4950 u126 126),Z637,Z637⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6138,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2637,(R Z7168 u46 46),Z2637,Z2637⟩,Z3778⟩,⟨⟨Z897,(R Z5181 u126 126),Z897,Z897⟩,⟨(R u68 Z1857 68),Z6422,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2786 117),(R (R Z7359 u13 13) u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4690 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,(R Z5576 u127 127),Z1121,Z1121⟩,⟨Z2060,(R (R Z6770 u13 13) u31 31),Z2060,Z2060⟩,⟨Z3331,(R (R Z7693 u30 30) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R Z4840 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1325,Z1325⟩,⟨Z2417,Z6979,Z2417,Z2417⟩,Z3595⟩,⟨⟨Z714,(R Z5011 u127 127),Z714,Z714⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2673,(R Z7198 u46 46),Z2673,Z2673⟩,Z3829⟩,⟨⟨Z956,(R Z5260 u109 109),Z956,Z956⟩,⟨Z1928,Z6481,Z1928,Z1928⟩,⟨Z2871,Z7423,Z2871,Z2871⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4493,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,(R Z6562 u30 30),Z1972,Z1972⟩,⟨(R u121 Z2938 121),Z7465,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z277,(R Z4739 u78 78),Z277,Z277⟩,⟨Z1165,(R Z5700 u126 126),Z1165,Z1165⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6845 u30 30),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3412,(R Z7784 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u27 Z512 27),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5986,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z7059 u13 13) u31 31),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3672⟩,⟨⟨Z751,(R (R Z5056 u126 126) u127 127),Z751,Z751⟩,⟨Z1787,Z6306,Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z7274 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4589 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5395 u109 109) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,Z6642,Z2003,Z2003⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7588 u30 30) u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z328,(R Z4768 u78 78),Z328,Z328⟩,⟨(R u32 Z1202 32),(R Z5741 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2232,(R Z6907 u30 30),Z2232,Z2232⟩,Z3471⟩,⟨⟨(R u4 Z560 4),(R Z4919 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,(R Z6062 u30 30),Z1495,Z1495⟩,⟨Z2598,(R Z7131 u30 30),Z2598,Z2598⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R Z5144 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z6366 u31 31),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z7305 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4644 u109 109) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1100 u30 30),(R Z5538 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2027,(R Z6721 u30 30),Z2027,Z2027⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7650 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4795 u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5809 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),(R Z6936 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3538⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4977 u126 126),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1623 32),Z6158,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,(R (R Z7179 u13 13) u31 31),Z2649,Z2649⟩,Z3786⟩,⟨⟨Z905,(R Z5186 u127 127),Z905,Z905⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R (R Z7379 u13 13) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4101⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4701 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z5582 u120 120) u126 126),Z1126,Z1126⟩,⟨(R u112 Z2071 112),(R Z6776 u13 13),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3351,(R (R Z7733 u30 30) u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4848 u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),(R (R Z5858 u120 120) u126 126),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2421,(R Z6995 u30 30),Z2421,Z2421⟩,Z3615⟩,⟨⟨Z733,(R Z5027 u126 126),Z733,Z733⟩,⟨Z1724,(R Z6246 u13 13),Z1724,Z1724⟩,⟨(R Z2692 u60 60),Z7224,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3835⟩,⟨⟨(R Z968 u91 91),Z5279,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1947,Z6502,Z1947,Z1947⟩,⟨(R Z2883 u64 64),(R Z7430 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4181 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4240 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5287 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,Z6522,Z1957,Z1957⟩,⟨(R u57 Z2917 57),(R (R Z7444 u30 30) u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z242,(R (R Z4714 u120 120) u126 126),Z242,Z242⟩,⟨Z1135,(R Z5662 u127 127),Z1135,Z1135⟩,⟨(R u57 Z2102 57),Z6790,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,(R (R Z7744 u30 30) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4855 u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1343 27),(R (R Z5868 u126 126) u127 127),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2445,(R Z7028 u108 108),Z2445,Z2445⟩,Z3632⟩,⟨⟨Z738,(R (R Z5034 u109 109) u126 126),Z738,Z738⟩,⟨Z1744,(R Z6262 u13 13),Z1744,Z1744⟩,⟨(R u124 Z2707 124),(R Z7238 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4506 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5364,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R (R Z6582 u31 31) u108 108),Z1977,Z1977⟩,⟨(R u121 Z2943 121),(R Z7484 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z290,(R (R Z4749 u78 78) u126 126),Z290,Z290⟩,⟨Z1177,(R Z5717 u109 109),Z1177,Z1177⟩,⟨Z2194,(R Z6854 u31 31),Z2194,Z2194⟩,⟨Z3422,(R Z7827 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4896 u78 78) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6002,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7066 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨Z757,(R Z5072 u127 127),Z757,Z757⟩,⟨Z1797,Z6322,Z1797,Z1797⟩,⟨(R u117 Z2740 117),(R Z7287 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4616 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z5411 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2012,Z6662,Z2012,Z2012⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7633 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z334,(R Z4778 u78 78),Z334,Z334⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5749 u120 120) u127 127),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2237 u108 108),Z6914,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3493⟩,⟨⟨(R u68 Z574 68),Z4932,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1531,(R Z6082 u108 108),Z1531,Z1531⟩,⟨(R Z2608 u122 122),(R (R Z7140 u31 31) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3753⟩,⟨⟨Z859,(R Z5163 u126 126),Z859,Z859⟩,⟨(R u4 Z1834 4),Z6390,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z7340 u13 13),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4673,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,(R Z5557 u126 126),Z1113,Z1113⟩,⟨Z2036,Z6758,Z2036,Z2036⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7663 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4817 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1309 u30 30),(R Z5823 u109 109),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6944,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3566⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z5000 u126 126),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6198 u31 31),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2663,Z7190,Z2663,Z2663⟩,Z3801⟩,⟨⟨Z917,(R Z5207 u127 127),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z6458 u31 31),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),(R (R Z7393 u13 13) u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4252 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z5299 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R Z6542 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2922 57),(R Z7450 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z251,(R (R Z4729 u126 126) u127 127),Z251,Z251⟩,⟨(R Z1154 u31 31),(R Z5678 u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 Z2123 121),Z6822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R (R Z7755 u30 30) u46 46),Z3380,Z3380⟩⟩,⟨⟨Z452,(R Z4870 u78 78),Z452,Z452⟩,⟨(R (R u27 Z1364 27) u31 31),Z5962,(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 Z2484 112),(R Z7043 u30 30),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3641⟩,⟨⟨Z742,(R Z5045 u126 126),Z742,Z742⟩,⟨(R u106 Z1755 106),(R (R Z6278 u13 13) u46 46),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2724 53),(R Z7251 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4520,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5372 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R Z6610 u108 108),Z1984,Z1984⟩,⟨(R u57 Z2953 57),(R Z7508 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z306,(R Z4757 u78 78),Z306,Z306⟩,⟨Z1181,(R Z5723 u126 126),Z1181,Z1181⟩,⟨Z2207,(R Z6879 u46 46),Z2207,Z2207⟩,Z3428⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1474,Z6018,Z1474,Z1474⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,Z3725⟩,⟨⟨(R u32 Z770 32),(R Z5087 u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1813,(R Z6336 u46 46),Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z7296 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4620 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1079,Z5523,Z1079,Z1079⟩,⟨Z2020,(R Z6678 u108 108),Z2020,Z2020⟩,⟨(R u124 (R (R Z3102 u108 108) u122 122) 124),(R (R Z7643 u30 30) u31 31),(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4783 u78 78) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5794 u109 109) u126 126),Z1235,Z1235⟩,⟨Z2241,(R (R Z6922 u13 13) u30 30),Z2241,Z2241⟩,Z3501⟩,⟨⟨(R u68 Z586 68),Z4943,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6110,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2623,(R Z7148 u46 46),Z2623,Z2623⟩,Z3763⟩,⟨⟨Z887,(R (R Z5170 u109 109) u126 126),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z6410 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),(R (R Z7356 u13 13) u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4685 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R (R Z5564 u109 109) u126 126),Z1118,Z1118⟩,⟨(R Z2055 u48 48),(R Z6767 u13 13),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3317,(R Z7682 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4824 u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R (R Z5828 u109 109) u120 120),Z1317,Z1317⟩,⟨Z2414,(R Z6972 u30 30),Z2414,Z2414⟩,Z3591⟩,⟨⟨Z705,Z5007,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z6214 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z7194,Z2669,Z2669⟩,Z3826⟩,⟨⟨Z940,(R Z5256 u126 126),Z940,Z940⟩,⟨(R u117 Z1913 117),Z6470,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z7400,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4417 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5305 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,(R (R Z6554 u30 30) u46 46),Z1969,Z1969⟩,⟨(R u57 Z2929 57),(R (R Z7457 u31 31) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z270,(R Z4733 u78 78),Z270,Z270⟩,⟨Z1161,(R (R Z5686 u109 109) u127 127),Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R Z6842 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3386,(R (R Z7763 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4878 u78 78) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7056 u13 13),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3647⟩,⟨⟨Z746,(R Z5050 u127 127),Z746,Z746⟩,⟨Z1773,Z6294,Z1773,Z1773⟩,⟨(R u53 Z2729 53),(R (R Z7261 u31 31) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4548 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5389 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1998,Z6630,Z1998,Z1998⟩,⟨(R u57 Z3011 57),Z7576,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z322,(R (R Z4764 u78 78) u120 120),Z322,Z322⟩,⟨(R u32 Z1191 32),(R (R Z5730 u109 109) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2226,Z6904,Z2226,Z2226⟩,Z3458⟩,⟨⟨(R u4 Z554 4),(R Z4913 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,Z6042,Z1485,Z1485⟩,⟨Z2582,(R Z7114 u46 46),Z2582,Z2582⟩,Z3732⟩,⟨⟨(R u112 Z793 112),(R Z5136 u126 126),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1817,Z6354,Z1817,Z1817⟩,⟨(R u117 Z2749 117),(R (R Z7302 u13 13) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4634 u109 109) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1097 u30 30),(R Z5531 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2024,(R Z6694 u46 46),Z2024,Z2024⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7647 u30 30) u108 108),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4790 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R Z5805 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6933,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3531⟩,⟨⟨Z639,(R Z4951 u127 127),Z639,Z639⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6142,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2639,(R Z7173 u13 13),Z2639,Z2639⟩,Z3780⟩,⟨⟨Z899,(R Z5182 u127 127),Z899,Z899⟩,⟨(R u68 Z1860 68),Z6426,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R (R (R Z7366 u13 13) u31 31) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4089 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4692 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z5577 u120 120),Z1123,Z1123⟩,⟨(R u112 Z2061 112),(R Z6773 u13 13),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3337,(R Z7694 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4841 u78 78) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1326,(R (R (R Z5834 u109 109) u120 120) u127 127),Z1326,Z1326⟩,⟨Z2418,(R Z6982 u30 30),Z2418,Z2418⟩,Z3596⟩,⟨⟨Z723,(R Z5021 u109 109),Z723,Z723⟩,⟨Z1706,Z6226,Z1706,Z1706⟩,⟨Z2678,Z7199,Z2678,Z2678⟩,Z3830⟩,⟨⟨(R Z964 u91 91),(R Z5266 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,Z6486,Z1937,Z1937⟩,⟨Z2878,(R Z7424 u30 30),Z2878,Z2878⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4497 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z5312 u126 126) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R Z6564 u30 30),Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R Z7475 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4742 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1169,(R Z5701 u127 127),Z1169,Z1169⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6850 u31 31),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3413,(R (R Z7788 u31 31) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z515,(R (R Z4890 u78 78) u120 120),Z515,Z515⟩,⟨(R u124 Z1435 124),(R Z5990 u30 30),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 (R Z2502 u108 108) 112),(R Z7062 u13 13),(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,Z3675⟩,⟨⟨Z753,(R Z5065 u109 109),Z753,Z753⟩,⟨Z1788,(R Z6310 u30 30),Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z7275,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5396 u109 109) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2004,Z6646,Z2004,Z2004⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7592 u30 30) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z329,(R Z4772 u78 78),Z329,Z329⟩,⟨Z1205,(R Z5742 u127 127),Z1205,Z1205⟩,⟨Z2233,(R Z6908 u31 31),Z2233,Z2233⟩,Z3472⟩,⟨⟨(R u4 Z561 4),(R Z4920 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z6064 u30 30),Z1496,Z1496⟩,⟨Z2599,(R (R Z7132 u30 30) u108 108),Z2599,Z2599⟩,Z3738⟩,⟨⟨(R u65 Z840 65),(R Z5146 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6370,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),(R (R Z7316 u13 13) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4645 u109 109) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1102 u30 30),(R Z5540 u126 126),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2028,Z6725,Z2028,Z2028⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7654 u31 31),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4797 u78 78) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5810 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z6937 u31 31),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3539⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4978 u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6162,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2658,(R Z7182 u13 13),Z2658,Z2658⟩,Z3787⟩,⟨⟨Z908,(R (R Z5188 u120 120) u126 126),Z908,Z908⟩,⟨(R u53 Z1874 53),Z6450,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R (R Z7384 u13 13) u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4705 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R (R Z5583 u120 120) u127 127),Z1127,Z1127⟩,⟨(R Z2079 u120 120),(R Z6777 u13 13),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4850 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),(R (R Z5859 u120 120) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2426 u48 48),(R (R Z6997 u30 30) u46 46),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3616⟩,⟨⟨Z734,(R Z5028 u127 127),Z734,Z734⟩,⟨(R Z1734 u42 42),(R Z6250 u13 13),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2694 124),(R Z7228 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3837⟩,⟨⟨(R Z969 u91 91),(R Z5281 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1948 u46 46),Z6506,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2884 u64 64),Z7431,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4182 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26245 ok26245)
