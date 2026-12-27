import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7674692289463813898254) (lf 90117)) (node (lf 99517145063587) (lf 1144027563976278094) (lf 990906278237306916) (lf 99517145063587)) (node (lf 56630687883331) (lf 837764096207568940) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 936830092997951508) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646761) (lf 3473779) (lf 999895884231999508) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 138546786844700) (lf 1044943978355015748) (lf 90673421184014633310388236)) (node (lf 130306960629957) (lf 1008901981559586862) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 1022431475763118118) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 139646432673797) (lf 999907978994302998) (lf 14027071633)) (node (lf 12148170899) (lf 117653784674332) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 1008908577824047162) (lf 6107586579) (lf 6107586579)) (node (lf 1693418338862694456) (lf 6789068428839538032652) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 50031738724379) (lf 1008901980485435397) (lf 990882088712699936) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 102261292744734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272279) (lf 123152819290202) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 990900779068473356) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3178833) (lf 999917874062229518) (lf 1204359)) (node (lf 11745419427) (lf 138547391594586) (lf 7231970450385677025328) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 94564711612460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 1130491477735243802) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3539325) (lf 120956211675156) (lf 13624369291)) (node (lf 130304812884109) (lf 837765192095219740) (lf 122060556402776) (lf 130304812884109)) (node (lf 122609573945547) (lf 918833286070501428) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 1022425979412856888) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 117653515780101) (lf 7674566195271317061658) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1135030259721961500) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 9298086866831360507980) (lf 16443449541) (lf 16443449541)) (node (lf 16980484317) (lf 693631312589963276) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537319477269) (lf 1008905279020367879) (lf 828750296527601696) (lf 33537319477269)) (node (lf 12685107373) (lf 1008919572671741982) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 126451354222692) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178789) (lf 666610814337318926) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3539291) (lf 7305604288900155785236) (lf 1351813)) (node (lf 11879653541) (lf 1144037459715145824) (lf 990906279579484216) (lf 11879653541)) (node (lf 15638077641) (lf 7600869301964008489006) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 138004279803930) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 98959536390149) (lf 6493947550754970746902) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1008905279020367900) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1144013269855060020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056403) (lf 124808529051710) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044749778950) (lf 126452763508766) (lf 990893083426488346) (lf 10256777031044749778950)) (node (lf 12416508055) (lf 94564040146974) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 1144026463994675276) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089185) (lf 1044923083875680268) (lf 2089185) (lf 2089185))) (node (node (lf 34636696838159) (lf 102263641899066) (lf 122056528609312) (lf 34636696838159)) (node (lf 1432213954964602910) (lf 7516930078) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101321433) (lf 1022420478901846028) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 990874390923231246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598041) (lf 3457383) (lf 1044923084412551188) (lf 598041)) (node (lf 12550774955) (lf 1144052852273938437) (lf 1044949475376365628) (lf 12550774955)) (node (lf 42336231399437) (lf 8265060175009817395246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 138004279853088) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 9060433948) (lf 6789140491931134230550) (lf 3288473615)) (node (lf 62125695672337) (lf 927853678659469340) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858317001) (lf 9371864826031473524794) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 15571116252) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 927836090164428844) (lf 1044942876024799258) (lf 10268893333)) (node (lf 1515673) (lf 1144009971319816222) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 1135020364117442638) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 6936804511016068513804) (lf 3178765) (lf 3178765))) (node (node (lf 123156108083344) (lf 1035940073407561804) (lf 6936768495413189017636) (lf 123156108083344)) (node (lf 13356277955) (lf 139646433361950) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3195197) (lf 7969714093854136991758) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 936826793187852302) (lf 155655)) (node (lf 774711505958748292) (lf 1008923973201428566) (lf 127558114115620) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 8265060173910305767468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 124809469132820) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3424633) (lf 7969822183543728963604) (lf 1812045835)) (node (lf 97318390292621) (lf 837764092583575580) (lf 990906280519008326) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1135002771931398190) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 1022425978875985968) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 94566925828126) (lf 990910675344359446) (lf 1543675923)) (node (lf 12550824099) (lf 117655261069340) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 10403070090) (lf 95666437914670) (lf 990883188224344096) (lf 10403070090)) (node (lf 68723570860085) (lf 1144016568389681182) (lf 68723570860085) (lf 68723570860085)) (node (lf 50033349713947) (lf 139646433263706) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 1044949472155140108) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3359063) (lf 5903633724897170210836) (lf 1597579)) (node (lf 8486285992611741450374) (lf 139647037456474) (lf 1044938479454617648) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 1008900881242652716) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 846761398985261082) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3441023) (lf 990900779605344276) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 95663551791132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 9298077846437966217268) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 882808887701962812) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 6040043525) (lf 1044923084815204378) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 138546787418140) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 963882477154910284) (lf 14832672917) (lf 14832672917)) (node (lf 2089087) (lf 990876589812301836) (lf 2089087) (lf 2089087))) (node (node (lf 10478020867438799962124) (lf 1144013270325116980) (lf 999900283083882528) (lf 10478020867438799962124)) (node (lf 12685058221) (lf 1135020364117164062) (lf 12685058221) (lf 12685058221)) (node (lf 139653010940110) (lf 1135033558256975974) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227943) (lf 7969660050658608447502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3473761) (lf 999883789603913748) (lf 319495)) (node (lf 15637881001) (lf 138547391594596) (lf 122060556140600) (lf 15637881001)) (node (lf 6107537483) (lf 9371756733043346669614) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 1130500274231050272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370651179753903570950) (lf 102258473926661) (lf 990876590483390486) (lf 81605370651179753903570950)) (node (lf 792729753094504590) (lf 1135006070465789980) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434569) (lf 1144013269855141940) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 15571116094) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 9060614174) (lf 7674692296060883664922) (lf 963853893275631750)) (node (lf 16577257623) (lf 94565516541982) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748167) (lf 1135019264605814860) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 10551816850382935736334) (lf 102262098051079) (lf 1044942876427452448) (lf 10551816850382935736334)) (node (lf 12685025441) (lf 1035951066443415582) (lf 12685025441) (lf 12685025441)) (node (lf 15101321377) (lf 124809334849548) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 6125012664882062114830) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3539307) (lf 7231862348601457147924) (lf 1253511)) (node (lf 11745452171) (lf 94560953024540) (lf 127558114312252) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 8486430111093989425198) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 124805576114212) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 123154362794012) (lf 990888685111476246) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 112156897542172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573265) (lf 927843785336537146) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800679) (lf 6124958620587021942796) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1008900883591462956) (lf 999913476820959258) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 963869282075574302) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191327264458147414166) (lf 1035945568885227606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 846753699920838668) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 1135019264605519879) (lf 999895885305741348) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 783720899873718316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022401787740766228) (lf 1892579) (lf 1892579)) (node (lf 3162431) (lf 6493992582353198022670) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 127552878788622) (lf 548875)) (node (lf 1368103) (lf 1135024762768031830) (lf 1044936279760240678) (lf 1368103)) (node (lf 127007486189767) (lf 9371864818334892130348) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541313192) (lf 1022405086409916438) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9597722763) (lf 3187075) (lf 7674692292762348781588) (lf 9597722763)) (node (lf 103915728511141) (lf 94564040146972) (lf 999917877820325958) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 7600896326860307644468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 1022435874480783408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 98965106622494) (lf 127558248218646) (lf 10403094675)) (node (lf 33538930286629) (lf 6711623708) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 1035930176393625658) (lf 14564352197) (lf 14564352197)) (node (lf 2072701) (lf 1044916486805815308) (lf 2072701) (lf 2072701))) (node (node (lf 102264984453258) (lf 1135002772535476270) (lf 792721499508572192) (lf 102264984453258)) (node (lf 33538661785629) (lf 1008918473160097822) (lf 33538661785629) (lf 33538661785629)) (node (lf 12765696388194831515674) (lf 139646433362010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 122060555780108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7969669061156398088212) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1035951068523839584) (lf 1044949474571059248) (lf 3825541159)) (node (lf 13490512069) (lf 1035922479141126188) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1022425977399590938) (lf 2056429) (lf 2056429))) (node (node (lf 95117487743115) (lf 8925724700) (lf 1044949472692011028) (lf 95117487743115)) (node (lf 34637904994343) (lf 95665028186140) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 9298086853637220974644) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007267) (lf 972880880249536572) (lf 2007267) (lf 2007267))) (node (node (lf 12147925139) (lf 123151745007621) (lf 747682204699901978) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 1144040757645852700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990910679371776148) (lf 1008918473160212556) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1720444884832075838) (lf 6789122472035066576908) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18144022454287) (lf 927843786880041018) (lf 990895282852429856) (lf 18144022454287)) (node (lf 1135011022429913260) (lf 117654455762974) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556769360) (lf 138001326563388) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375405) (lf 5682272792713718054926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3391845) (lf 6789122476433113088020) (lf 1368199)) (node (lf 3020251171) (lf 1144040758115811430) (lf 972880879511126076) (lf 3020251171)) (node (lf 99739700883462732043010058) (lf 837765194242801710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1022425977802244128) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 112159246352412) (lf 6789122477532624715798) (lf 783705509597364358)) (node (lf 1071953480082833550) (lf 963872580610506780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843418185) (lf 9372080995515052818484) (lf 62127843418185) (lf 62127843418185)) (node (lf 958565) (lf 127558584156230) (lf 958565) (lf 958565))) (node (node (lf 3825410071) (lf 138547525812254) (lf 1044938477978222618) (lf 3825410071)) (node (lf 1107986675349635222) (lf 918829986595848222) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881943) (lf 963883577471844430) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 747674508118507532) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793629) (lf 1144016568860000314) (lf 990906277968871456) (lf 53328528793629)) (node (lf 1515697) (lf 126450683117598) (lf 1515697) (lf 1515697)) (node (lf 15101305041) (lf 127558583681036) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 990876589946519566) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253509) (lf 3441009) (lf 747678906165018644) (lf 1253509)) (node (lf 1417261) (lf 112155286552604) (lf 127557308121150) (lf 1417261)) (node (lf 112713566560397) (lf 8265105211006091182126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 936838890701586468) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 9060515868) (lf 846759197478977558) (lf 9731956877)) (node (lf 11879686313) (lf 1144026463994478620) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 8486466146488078221370) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783959) (lf 7969633027961332547596) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1135001673023848492) (lf 1044953871141240858) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 98963563118622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 9371954913417183887446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 999902480764993548) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1144026463994478599) (lf 1044936279626022948) (lf 1351717)) (node (lf 11953940559313576148996) (lf 810742496966901804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426180) (lf 1022413882368851988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309887) (lf 7305658328797149446158) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1044943974731137038) (lf 1138821)) (node (lf 10847144904496058220550) (lf 8926298202) (lf 990893084902883376) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 963864884968865836) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 138003474464790) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3416479) (lf 1044938477575569428) (lf 10403045515)) (node (lf 130304007577741) (lf 94565516541980) (lf 999917878491414608) (lf 130304007577741)) (node (lf 44535523106831) (lf 9297996781644673400884) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 127558583975984) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 113254932398085) (lf 6936696432321592819738) (lf 12013723795)) (node (lf 64324987297813) (lf 139646433181724) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 1144016568390123578) (lf 14161584277) (lf 14161584277)) (node (lf 1711436586065690684) (lf 5903651734897633214476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15944730714125) (lf 927840488210939956) (lf 990888685782564896) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 1135019264605519902) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16980353229) (lf 1035951067114553440) (lf 16980353229) (lf 16980353229)) (node (lf 3178785) (lf 5682263785514463297550) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3391835) (lf 6493947549655459119124) (lf 303109)) (node (lf 11342766245) (lf 1135030260326170720) (lf 7674692312553558081592) (lf 11342766245)) (node (lf 14027399365) (lf 1035922479812231212) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 138003474497562) (lf 2056431) (lf 2056431))) (node (node (lf 774698310208405636) (lf 94566925828124) (lf 122060555845652) (lf 774698310208405636)) (node (lf 34637770711055) (lf 918833285130780700) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 9371909858729212428340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023651) (lf 122058407960636) (lf 2023651) (lf 2023651))) (node (node (lf 47830836371475) (lf 6711132165) (lf 990888685379911706) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 810742494416699422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854576788) (lf 1144026463994593356) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114718431) (lf 7674566187574735667212) (lf 17114718431) (lf 17114718431))) (node (node (lf 34636831121423) (lf 102263641817146) (lf 891800691847708704) (lf 34636831121423)) (node (lf 69823216607263) (lf 1144031961552699422) (lf 69823216607263) (lf 69823216607263)) (node (lf 123710025212121) (lf 1022407284762116108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 675618013592076302) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3539301) (lf 7674566191972782178324) (lf 335877)) (node (lf 3959775267) (lf 139646433361925) (lf 1044942878306500668) (lf 3959775267)) (node (lf 13893198019) (lf 837765195719196718) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 138003474546720) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190347636870) (lf 117656670355484) (lf 7969714098252183502870) (lf 927837190347636870)) (node (lf 62125695688749) (lf 1035930175722176540) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 8265060181606887161914) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 124809469689944) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 783720902088310828) (lf 122056125956122) (lf 5972893717)) (node (lf 3825639449) (lf 1008901980485435422) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1008919573745631310) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 7969786150348663422988) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884619280) (lf 112159112249420) (lf 122060555943968) (lf 10625756950164884619280)) (node (lf 1597507) (lf 126451354222622) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 1022405085873045518) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440955) (lf 6493974567954688507918) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384593) (lf 3539313) (lf 792714902438805524) (lf 1384593)) (node (lf 33538393350157) (lf 123151745007644) (lf 15571058750) (lf 33538393350157)) (node (lf 114912724033677) (lf 95665028546606) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 138546786828293) (lf 936831191234363414) (lf 10805715085)) (node (lf 3959857203) (lf 113256409186332) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 1035930175722438714) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023639) (lf 5682263784414951669772) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 918829990421299246) (lf 6493992592248802672672) (lf 32437673631771)) (node (lf 1126003273486450858) (lf 927843783054671902) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 5973401625) (lf 1135024762163953750) (lf 5973401625) (lf 5973401625)) (node (lf 3227925) (lf 972854491232059404) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1008919572671741959) (lf 1044938478649311268) (lf 55528894341157)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1022420479438716948) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195205) (lf 999895883829346318) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 990895281644470286) (lf 155653)) (node (lf 99517413499043) (lf 117653784674309) (lf 999913477492047908) (lf 99517413499043)) (node (lf 56630687948871) (lf 9297996777246626889772) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1022431474555158548) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 1044931880505704468) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 139646432690204) (lf 999913479639531588) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 9298167915131978907694) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 127558583894054) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 139646903238684) (lf 990906277297782806) (lf 14027202705)) (node (lf 1532083) (lf 1008923970718318620) (lf 1532083) (lf 1532083)) (node (lf 12470404365078690807826) (lf 8486511182484352008250) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1024123) (lf 6936642381429482881036) (lf 1024123) (lf 1024123))) (node (node (lf 50031738740763) (lf 1008901982968873006) (lf 999889287967440928) (lf 50031738740763)) (node (lf 1548349) (lf 1035930175722176542) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1144037459110920282) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3244369) (lf 122060555796494) (lf 1597575)) (node (lf 127005338427555) (lf 139646433181701) (lf 7969840213335401267248) (lf 127005338427555)) (node (lf 1646665) (lf 94565516918828) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1022413882771505178) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 122055723302932) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 918829986595848220) (lf 127558114541656) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 8265060178308352278580) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 1022435875017654328) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 117656670355486) (lf 7969714100451206758426) (lf 1220629)) (node (lf 103915996995749) (lf 1144037459110920220) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564237461) (lf 9371873843126332932172) (lf 14564237461) (lf 14564237461)) (node (lf 16980484285) (lf 7305604284502109274124) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537319477261) (lf 98964972798004) (lf 7674674284960909033504) (lf 33537319477261)) (node (lf 16980091067) (lf 113256409186334) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 138546787516516) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195173) (lf 7231790287708884205582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3318163) (lf 7674539170375017906196) (lf 1613957)) (node (lf 12416524453) (lf 126452897726564) (lf 999913478834225208) (lf 12416524453)) (node (lf 15638143177) (lf 8264952088618760306734) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 1022407286104293408) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 98964972404764) (lf 6936669408524805292054) (lf 1171471)) (node (lf 131403519221903) (lf 98962757812252) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1008905280094470196) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 124809065988158) (lf 2056371) (lf 2056371))) (node (node (lf 118207768879251) (lf 126452897726494) (lf 999900282681229338) (lf 118207768879251)) (node (lf 16577405095) (lf 1008900880973791262) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419557713788998) (lf 1035940071998275660) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072801) (lf 6789140486433576091660) (lf 2072801) (lf 2072801))) (node (node (lf 10551681742394114621454) (lf 1035930177802911802) (lf 127554086748192) (lf 10551681742394114621454)) (node (lf 12685090993) (lf 138546787336222) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 1022425976460066828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 999881590177972238) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598057) (lf 3359083) (lf 6493992585651732906004) (lf 598057)) (node (lf 11611234443) (lf 1144052852743716988) (lf 990910677894496316) (lf 11611234443)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1022418281489170468) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 123151744991237) (lf 6936714444521079078934) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 963882476215304220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573325) (lf 927843783860142138) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040503) (lf 15571116254) (lf 1040503) (lf 1040503))) (node (node (lf 10805780631) (lf 94566926204972) (lf 990900780007997466) (lf 10805780631)) (node (lf 12416622761) (lf 837768490630152222) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 1144027563506401358) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 7674674273965792755724) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 112159112429644) (lf 792723698531827748) (lf 2617548835)) (node (lf 13624713411) (lf 1144052852273938462) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3244349) (lf 990879888481452046) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 972855590743687182) (lf 548871)) (node (lf 810740302977712260) (lf 117656670470230) (lf 127558248333348) (lf 810740302977712260)) (node (lf 98531217821735768226848774) (lf 918828888695078956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638249672) (lf 127558583746580) (lf 15638249672) (lf 15638249672))) (node (node (lf 2885787659) (lf 3449251) (lf 990893083023835156) (lf 2885787659)) (node (lf 103915460059301) (lf 918828887084204060) (lf 999913479773749318) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 1144009971320356910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 936845486160740400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 94567060045854) (lf 999917874599100438) (lf 1812111379)) (node (lf 12550824083) (lf 1135024762163740700) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1035930175722520634) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 7969660049559096819724) (lf 2072827) (lf 2072827))) (node (node (lf 12483518610) (lf 95666572132398) (lf 999890387479085088) (lf 12483518610)) (node (lf 33539064438813) (lf 927853678659469342) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558312547387064394) (lf 126451354222682) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326231) (lf 990910674673270796) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3424599) (lf 6789077440436839301140) (lf 1335443)) (node (lf 1384489) (lf 123154228609120) (lf 936845484885524528) (lf 1384489)) (node (lf 5436416069) (lf 1008900882047959084) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1022420479841370138) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 1044943975133790228) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1008901980485435420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 9371864822732938641460) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 891816086956720188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182728842672787832836) (lf 8926216222) (lf 6936714446720102334490) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 139646433263644) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482261) (lf 963882477960216652) (lf 16443482261) (lf 16443482261)) (node (lf 1720444884832141422) (lf 999883789067042828) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10478020865789331144716) (lf 918836587491065914) (lf 1044936279357587488) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 1144027563506122782) (lf 16980091061) (lf 16980091061)) (node (lf 139652943757518) (lf 1144040757645934694) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260711) (lf 990873291411587086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3490145) (lf 1044919785877618708) (lf 581639)) (node (lf 8560118009301034123428) (lf 139646903238756) (lf 127558114279480) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 7527109347266800336942) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 102263507337244) (lf 999883789738131478) (lf 81605370723237347941498886)) (node (lf 1071953480082866342) (lf 1144013269854748700) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192783) (lf 1035926877858742324) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056518695862450) (lf 127558584139844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 138546786844677) (lf 7969840201240773361690) (lf 1253401)) (node (lf 101167016493206) (lf 1135001672419213342) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441748119) (lf 1144026463994773580) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 990882087370522636) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 102263641997370) (lf 7674737335355692335136) (lf 1318945)) (node (lf 1548465) (lf 123152819290142) (lf 1548465) (lf 1548465)) (node (lf 123709890961617) (lf 138003474382860) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 6936669404126758780942) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384583) (lf 3285391) (lf 7674584206371291693076) (lf 1384583)) (node (lf 12550758563) (lf 95660598870044) (lf 127558248529980) (lf 12550758563)) (node (lf 114912724082885) (lf 927837188266770478) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 1022425978070679588) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 6711115781) (lf 999895884366217238) (lf 3288604689)) (node (lf 11879702701) (lf 1035940071326973980) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 9298086856935755857978) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 6493893502061884063756) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 94566926286892) (lf 1044949473094664218) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 98962086723614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 117655261102166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 7674692288364302270476) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 1044931881579446308) (lf 11476983971)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022405086275698708) (lf 1859779) (lf 1859779)) (node (lf 3211583) (lf 7674584203072756809742) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 999906878945787918) (lf 286739)) (node (lf 56628003282983) (lf 1144031962022789206) (lf 127558114132006) (lf 56628003282983)) (node (lf 118211393151171) (lf 8265069181109560524844) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541313192) (lf 846759199962005526) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403029131) (lf 3219847) (lf 7969840197942238478356) (lf 10403029131)) (node (lf 97318390243469) (lf 1008900880973791260) (lf 122060556255302) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 837768492777685044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 124809335144496) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 102263507337246) (lf 6051252716781923729434) (lf 12013707411)) (node (lf 33538930286613) (lf 126450683035676) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564352149) (lf 9298194943326812946490) (lf 14564352149) (lf 14564352149)) (node (lf 1711436586065756268) (lf 5903633720499123699724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888236565) (lf 1144009971790233646) (lf 7305703374689027883040) (lf 18143888236565)) (node (lf 68723570810925) (lf 112156897542174) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 1144052852273938522) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359007) (lf 127558113918988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3227993) (lf 990874391325884436) (lf 1089541)) (node (lf 3288670245) (lf 1035951068658057312) (lf 990910677089189936) (lf 3288670245)) (node (lf 14027399367) (lf 94565517000748) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 1022431474957811738) (lf 1941707) (lf 1941707))) (node (node (lf 112709673787531) (lf 2013495303) (lf 990910675210141716) (lf 112709673787531)) (node (lf 26941189316623) (lf 1135002771930857500) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 963869282344288308) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 120958896332860) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 123154228576286) (lf 990883187821690906) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 138546787516444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691476) (lf 112156897656908) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 14093884496544902529086) (lf 6936696424625011425292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121435) (lf 963872583764852794) (lf 999902482107170848) (lf 34636831121435)) (node (lf 34638576082975) (lf 1035945568885194782) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556769312) (lf 1022398488668962828) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391789) (lf 5903633721598635327502) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3424613) (lf 6936696429023057936404) (lf 1630343)) (node (lf 3959791659) (lf 138546787516421) (lf 120958896029756) (lf 3959791659)) (node (lf 13893214411) (lf 8264979110216524578862) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1022431475360464928) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 113258623778844) (lf 6936696430122569564182) (lf 927820697673220230)) (node (lf 1071952929991475342) (lf 102260621656092) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 7600977394952135344186) (lf 62128917192781) (lf 62128917192781)) (node (lf 958517) (lf 124809469624400) (lf 958517) (lf 958517))) (node (node (lf 5972893719) (lf 139646432690181) (lf 936833390257618970) (lf 5972893719)) (node (lf 135252279607446) (lf 927837185984806942) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804250415303) (lf 9298122896727891165262) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 990883186882166796) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793617) (lf 1144016568994218042) (lf 1044949473497317408) (lf 53328528793617)) (node (lf 1515681) (lf 7517011998) (lf 1515681) (lf 1515681)) (node (lf 123709890896033) (lf 1022399588314824718) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309881) (lf 999883789201260558) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384581) (lf 3457393) (lf 990883187419037716) (lf 1384581)) (node (lf 33538124898317) (lf 113254932398108) (lf 120960775290942) (lf 33538124898317)) (node (lf 121509793849485) (lf 963865985285799982) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1022435873675477028) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 126452897726492) (lf 990895282181341206) (lf 10805715087)) (node (lf 11879686289) (lf 963883575726948380) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 963872582355566650) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089207) (lf 990869992742436876) (lf 2089207) (lf 2089207))) (node (node (lf 14564139161) (lf 1144008872278605868) (lf 122060555894810) (lf 14564139161)) (node (lf 103916399648939) (lf 1135006070465789982) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 117655261184086) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1044938477038698508) (lf 3326223) (lf 3326223))) (node (node (lf 29139809902627) (lf 963883578881130574) (lf 7674692301558441803812) (lf 29139809902627)) (node (lf 13758931139) (lf 8264952087519248678956) (lf 13758931139) (lf 13758931139)) (node (lf 13134604257418382426148) (lf 1130500273425743892) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 6789194530728616263694) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 990906276760911886) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9060515930) (lf 999900284157624368) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 963864885774172204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 124809469149206) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3441021) (lf 882786895388983316) (lf 11476787339)) (node (lf 103915460010125) (lf 1135001672419213340) (lf 1044953874765119568) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 9371783757939645825076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 846777891659677752) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 113258623778846) (lf 720660606935629850) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 123152013983772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836805) (lf 9372080998813587701818) (lf 14832836805) (lf 14832836805)) (node (lf 14020088513050675347516) (lf 6493947545257412608012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025429) (lf 963869285229969460) (lf 999895885037305888) (lf 33537051025429)) (node (lf 11658900734477227950124) (lf 1144026463994478622) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 138553499295948) (lf 9371981940512506298464) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211553) (lf 5903624714399380570126) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3440987) (lf 6789095454835348815892) (lf 565253)) (node (lf 11879653543) (lf 1135030259721961479) (lf 990895284463042616) (lf 11879653543)) (node (lf 14564270277) (lf 1135001672419770412) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 124809469181978) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 94560953008135) (lf 127558113984532) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 927840484519739420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 1008905279020679220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 138003608993852) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 8926298142) (lf 999895884634652698) (lf 10256524826167014998022)) (node (lf 9002857885867424645268) (lf 837764092583575582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1008918473428697164) (lf 1761367) (lf 1761367)) (node (lf 1148555360443678942) (lf 7969714092754625363980) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 17044242358287) (lf 1008908580038639674) (lf 936836688792502304) (lf 17044242358287)) (node (lf 1432179320012783646) (lf 123151745499166) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101321437) (lf 1022413881831981068) (lf 15101321437) (lf 15101321437)) (node (lf 3457327) (lf 7305586271203111387150) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3359079) (lf 7969714097152671875092) (lf 335889)) (node (lf 3959775243) (lf 139646903238768) (lf 1044943977818144828) (lf 3959775243)) (node (lf 13893197963) (lf 9297996778346138517550) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 124809469231136) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 117653515763719) (lf 990879889018322966) (lf 1187857)) (node (lf 62125695688745) (lf 102262098051100) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553310987325458780586000) (lf 8486421110491804434490) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072821) (lf 127558584303704) (lf 2072821) (lf 2072821))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 127553684095002) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1035923578652311582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976631447) (lf 9298167932724164952142) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 990888684440387596) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164750401552) (lf 1008918475643289676) (lf 127558114082848) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 1135033558256893982) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1022408384407977998) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 720654009865863182) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646737) (lf 3359091) (lf 7674638249566820237332) (lf 1646737)) (node (lf 59927477755949) (lf 6711132188) (lf 15571075134) (lf 59927477755949)) (node (lf 130306960662733) (lf 1135002771931217966) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 846767996055027750) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 138547391594524) (lf 120956345892886) (lf 11879456909)) (node (lf 1482931) (lf 113257214492700) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 102262098313274) (lf 1728595) (lf 1728595)) (node (lf 206716105818200) (lf 5903624713299868942348) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 50029859676187) (lf 927837189676056622) (lf 6789140497428692369440) (lf 50029859676187)) (node (lf 1126003273486450842) (lf 963872580610506782) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510288969) (lf 1144031961552912470) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 120955674804236) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 1035941173053407310) (lf 936838887815757860) (lf 88253503491431971867082756)) (node (lf 56629748359235) (lf 7527109346167288709164) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219110) (lf 124804502372372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227973) (lf 7674674275065304383502) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 999902480899211278) (lf 548869)) (node (lf 99517413531813) (lf 117656670388310) (lf 1044949473765752868) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 9371783753541599313964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 124809334915092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3375481) (lf 6936804515414115024916) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 783720896249823260) (lf 1044949475913236548) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 9371954891426951331886) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 846773493613166640) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850316) (lf 139646432673799) (lf 999913476552523798) (lf 7674638256168252850316)) (node (lf 1466531) (lf 117654455762972) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 1008908578629353530) (lf 1761491) (lf 1761491)) (node (lf 1040507) (lf 666609714825691148) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 1008901980485435399) (lf 1044925284241145888) (lf 85231410240267290920763402)) (node (lf 33539064504365) (lf 102262098051102) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384921) (lf 7517012058) (lf 14564384921) (lf 14564384921)) (node (lf 3227927) (lf 990906276626694156) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3342673) (lf 127558113935374) (lf 1204363)) (node (lf 15503515811) (lf 139646903238746) (lf 990895283926171696) (lf 15503515811)) (node (lf 4899528773) (lf 1135001672419590188) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 1130500273828397082) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3383707) (lf 127553281441812) (lf 1155085)) (node (lf 8707709976289488486564) (lf 927837185984806940) (lf 15571075292) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 8486421107193269551156) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 127558584041528) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 117653515780103) (lf 990879889286758426) (lf 29139004465171)) (node (lf 103915996995733) (lf 126450683117596) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449493) (lf 963882476483821644) (lf 16443449493) (lf 16443449493)) (node (lf 16980353213) (lf 7674539165976971395084) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537050976269) (lf 98964972896308) (lf 7969822190140798730272) (lf 33537050976269)) (node (lf 139100906021045) (lf 1035941170838618142) (lf 139100906021045) (lf 139100906021045)) (node (lf 123160269340878) (lf 139646433362020) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 7305577264003856629774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3375457) (lf 7969687075554907602964) (lf 122887)) (node (lf 15637749925) (lf 8926396516) (lf 1044949475107930168) (lf 15637749925)) (node (lf 1663051) (lf 810743597149618222) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1022408385615937568) (lf 2056363) (lf 2056363))) (node (node (lf 43433863667727) (lf 98959536390151) (lf 693636810148102166) (lf 43433863667727)) (node (lf 96218744414351) (lf 1035926877187244060) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 9298167918430513791028) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 16846127166) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 8926396446) (lf 1044936278954934298) (lf 14429659287)) (node (lf 16577405079) (lf 94564711235614) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419557713788950) (lf 9298194953222417596492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17047716064) (lf 6936714439023520940044) (lf 17047716064) (lf 17047716064))) (node (node (lf 10551816850933027127318) (lf 102262098051077) (lf 7674728328156437577760) (lf 10551816850933027127318)) (node (lf 12685090977) (lf 139646433181726) (lf 12685090977) (lf 12685090977)) (node (lf 15101321425) (lf 1022431474018287628) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 1044917586451677198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 6789140490831622602772) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1144052852273938439) (lf 1044953873422942268) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 927837186790375470) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 846766896543399972) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 123154228576284) (lf 999890386807996438) (lf 2214731789)) (node (lf 11216124826914795126824) (lf 112156226453532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912858316945) (lf 8265069188806141919290) (lf 114912858316945) (lf 114912858316945)) (node (lf 974951) (lf 5682236762817187397644) (lf 974951) (lf 974951))) (node (node (lf 12416393367) (lf 1008900883457245228) (lf 1044943975536443418) (lf 12416393367)) (node (lf 1531963) (lf 918833285130780702) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 9372081009808703979598) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 990893082486964236) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1135019264605519877) (lf 7674638258362913259556) (lf 11208532131)) (node (lf 13624729795) (lf 6641611587432091074604) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 138003474399246) (lf 811075) (lf 811075)) (node (lf 3277117) (lf 999887087736193038) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 120955809021966) (lf 155659)) (node (lf 810742502000967812) (lf 117656670568534) (lf 1044931881713664038) (lf 810742502000967812)) (node (lf 118210990497987) (lf 918828889500385324) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638249640) (lf 138004279754772) (lf 15638249640) (lf 15638249640))) (node (node (lf 1812062219) (lf 3473785) (lf 1044936278552281108) (lf 1812062219)) (node (lf 95119232770189) (lf 927836086473162780) (lf 1044949476047454278) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9372080992216517935150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 1022431476434206768) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 95666571690014) (lf 122060555862038) (lf 1812127763)) (node (lf 1482805) (lf 1144031961552699420) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 102262098395194) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 990873291277369356) (lf 2089211) (lf 2089211))) (node (node (lf 12483518602) (lf 95666438012974) (lf 1044926383752790048) (lf 12483518602)) (node (lf 68723570860077) (lf 963882476215304222) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558312547387064346) (lf 1144040757645852762) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3244315) (lf 999917873928011788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3490135) (lf 675621312126959636) (lf 1597587)) (node (lf 2751782949) (lf 123152013983751) (lf 122057602351152) (lf 2751782949)) (node (lf 5973286981) (lf 9298167914032467279916) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 137999044558874) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 990906277163565076) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 95664222879772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 8265069185507607035956) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023669) (lf 936852083230507068) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 6040043527) (lf 990882088310046746) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 126451354222620) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 9298122895628379537484) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902529086) (lf 1044919785340747788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478020867438799912972) (lf 918836587625283642) (lf 846764695037116448) (lf 10478020867438799912972)) (node (lf 16980091053) (lf 117653784674334) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9372081023002843512934) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 999880490666328078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3514795) (lf 6051252713483388846100) (lf 1171591)) (node (lf 1400875) (lf 139647037456484) (lf 127558248497208) (lf 1400875)) (node (lf 6107521091) (lf 7600896323561772761134) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 846764697520144416) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590043142) (lf 102258473926663) (lf 1044919786011836438) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 918836583665713180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412305) (lf 1135006070466281524) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 124809335324742) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 138547391594526) (lf 990895282449776666) (lf 1677910037)) (node (lf 135252279705766) (lf 1144008871808172062) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110881991) (lf 9372081008709192351820) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 999889286625263628) (lf 3293443) (lf 3293443))) (node (node (lf 18144022470681) (lf 1135009369605242938) (lf 990900780410650656) (lf 18144022470681)) (node (lf 1548449) (lf 1135030259721961502) (lf 1548449) (lf 1548449)) (node (lf 15101305049) (lf 124809469067276) (lf 15101305049) (lf 15101305049)) (node (lf 3211577) (lf 693632412101591054) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646727) (lf 3375473) (lf 990882087907393556) (lf 1646727)) (node (lf 12550758539) (lf 98959536406556) (lf 120960238354494) (lf 12550758539)) (node (lf 121510062301387) (lf 9298086850338686091310) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 936838889090973732) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 8926298140) (lf 6936804516513626652694) (lf 5436088337)) (node (lf 11879702697) (lf 112157702848540) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 963872580879171642) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 639588117061419020) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 1035922479140667399) (lf 990910675612794906) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 1008905279020367902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1144031961552732246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 7969840193544191967244) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 1144026463994478597) (lf 7674674287159932289060) (lf 12013854883)) (node (lf 55530505150531) (lf 9371729710346070769708) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 1130491477332590612) (lf 1859747) (lf 1859747)) (node (lf 3244351) (lf 999889286759481358) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 1044942875219492878) (lf 548883)) (node (lf 10846892702916925472774) (lf 123154228576346) (lf 6936804530807277813808) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 927836087949836332) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638003880) (lf 1022425977131155478) (lf 15638003880) (lf 15638003880))) (node (node (lf 11476770955) (lf 3375485) (lf 990895282047123476) (lf 11476770955)) (node (lf 130304007577765) (lf 94564711235612) (lf 127558114394182) (lf 130304007577765)) (node (lf 1695823) (lf 8264979113515059462196) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 138003474677808) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161191059) (lf 102263641554974) (lf 6493974574551758274586) (lf 14161191059)) (node (lf 31339638464533) (lf 7516930076) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787653) (lf 9371981919621785370682) (lf 14832787653) (lf 14832787653)) (node (lf 14020088513050675347516) (lf 990874390789013516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236557) (lf 837768495663366196) (lf 7674638256163890004000) (lf 18143888236557)) (node (lf 68723570810909) (lf 1035940071326973982) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305037) (lf 123152819322976) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 127558248136716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3277145) (lf 1044917586854330388) (lf 106501)) (node (lf 3825541157) (lf 123154228707424) (lf 122060556075056) (lf 3825541157)) (node (lf 14564270279) (lf 1135001672419672108) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 1022435873004388378) (lf 1941675) (lf 1941675))) (node (node (lf 112711552835723) (lf 9059942428) (lf 999917874464882708) (lf 112711552835723)) (node (lf 34637904994319) (lf 1144009971319816220) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491791) (lf 8265105214304626065460) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007219) (lf 124809335242812) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 123151745007623) (lf 6936768489915630878746) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 139646433361948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 112157702963276) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783983) (lf 720652910354235404) (lf 17114783983) (lf 17114783983))) (node (node (lf 18144022421519) (lf 963872583899070522) (lf 1044938478380875808) (lf 18144022421519)) (node (lf 69823216705583) (lf 117655261069342) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 1022401787203895308) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440941) (lf 6124994650483552600078) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204807) (lf 3457381) (lf 720657308400746516) (lf 204807)) (node (lf 3020251147) (lf 138547391594608) (lf 122058407657532) (lf 3020251147)) (node (lf 13758980291) (lf 837765194913890350) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 1022435873407041568) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 720658407912374294) (lf 7600842263877932630150)) (node (lf 1450033) (lf 1008908577555300380) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 7896125300132025040954) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 127558584238160) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 139646903238686) (lf 972862187813453850) (lf 2214797333)) (node (lf 135251876954262) (lf 963865983540641822) (lf 135251876954262) (lf 135251876954262)) (node (lf 119311441649815) (lf 1144027563506221134) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 6936768482219049484300) (lf 3178761) (lf 3178761))) (node (node (lf 10625473221738958618640) (lf 927853682350473292) (lf 990910676015448096) (lf 10625473221738958618640)) (node (lf 1450145) (lf 138546787418142) (lf 1450145) (lf 1450145)) (node (lf 15101304993) (lf 1022401787338113038) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 1044919785474965518) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646725) (lf 3482023) (lf 6789194534027151147028) (lf 1646725)) (node (lf 33538393350181) (lf 117653515780124) (lf 122060286918718) (lf 33538393350181)) (node (lf 121510062301381) (lf 9371909855430677545006) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 124809469263908) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 8926396444) (lf 999902481436082198) (lf 11879456911)) (node (lf 797232803100295312) (lf 113255738097692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229322190992) (lf 1008908577555562554) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 999877191997177868) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 810743599364210734) (lf 127558114033690) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 1144013269854748702) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288983) (lf 1144031961552814166) (lf 6510288983) (lf 6510288983)) (node (lf 3178773) (lf 882782497342472204) (lf 3178773) (lf 3178773))) (node (node (lf 55528357437477) (lf 963883579015348302) (lf 990895283120865316) (lf 55528357437477)) (node (lf 13758963909) (lf 810742498443296812) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076771388835266596) (lf 1022418280415428628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 792711603903922190) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 999913476015652878) (lf 1597573)) (node (lf 11745435815) (lf 8926396506) (lf 1044936280431329328) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9371909854331165917228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 127558583762966) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3473789) (lf 936830091722735636) (lf 13624270987)) (node (lf 130304812884133) (lf 1144008871808172060) (lf 122060556337232) (lf 130304812884133)) (node (lf 12322920481182758551566) (lf 7600977391653600460852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 1022420481854636088) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 113254932398087) (lf 7231844337501482516506) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1035951066443415580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482329) (lf 927853680135880780) (lf 16443482329) (lf 16443482329)) (node (lf 16980549853) (lf 6789095450437302304780) (lf 16980549853) (lf 16980549853))) (node (node (lf 33537051025421) (lf 98964972716084) (lf 1044931881311010848) (lf 33537051025421)) (node (lf 11658900734476825231388) (lf 963883575726948382) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123710025162959) (lf 1135030259722092640) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244321) (lf 6124985643284297842702) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3473755) (lf 6936669407425293664276) (lf 1155205)) (node (lf 12416524455) (lf 1135030260460388448) (lf 1044938479991488568) (lf 12416524455)) (node (lf 15638012101) (lf 1144008871808729132) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 138003608715290) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 95666437472284) (lf 127558248202260) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 963869282075574300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 98963563429940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023603) (lf 127555966099516) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 6711132167) (lf 1044931880908357658) (lf 84023517438318590189256710)) (node (lf 12416606375) (lf 927836086473162782) (lf 12416606375) (lf 12416606375)) (node (lf 48934106587207) (lf 9298167931624653324364) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114833121) (lf 990879888347234316) (lf 17114833121) (lf 17114833121))) (node (node (lf 34636696870935) (lf 1008908580172857402) (lf 972865486348337184) (lf 34636696870935)) (node (lf 1432213954964701230) (lf 6711623710) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025212065) (lf 1022418279878557708) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 7674521152677973508110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598033) (lf 3408231) (lf 990879888884105236) (lf 598033)) (node (lf 11745468587) (lf 139646433361927) (lf 990906279847919676) (lf 11745468587)) (node (lf 927853687049044106) (lf 9371783754641110941742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 138003608764448) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 117656804573212) (lf 999887088273063958) (lf 1140973581)) (node (lf 62125695688721) (lf 1135009369000722460) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 918836586081779770) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549813) (lf 15235530972) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 990899680496353306) (lf 5972959257)) (node (lf 1515701) (lf 95665028186142) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 9371954909019137376334) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 999895883695128588) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1008918475777507404) (lf 127558248300576) (lf 15100813465)) (node (lf 5033746499) (lf 1144040757645852702) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 1022413881966198798) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 7305631307199385174030) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384601) (lf 3391859) (lf 7969786154746709934100) (lf 1384601)) (node (lf 33538124849165) (lf 126450682544156) (lf 7674737355146901635140) (lf 33538124849165)) (node (lf 121510062301325) (lf 1144009971320176686) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 124805710331942) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 138546786828295) (lf 122055857520662) (lf 14026940557)) (node (lf 12550840499) (lf 1135020364117164060) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1135009369000984634) (lf 6107619411) (lf 6107619411)) (node (lf 206716105818168) (lf 6051198665889813790732) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 32437539397643) (lf 963865986695086126) (lf 6936714450018637217824) (lf 32437539397643)) (node (lf 1126003273486385306) (lf 102260621656094) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510288921) (lf 9372081014206750490710) (lf 6510288921) (lf 6510288921)) (node (lf 3293461) (lf 122055186432012) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 113258624057422) (lf 972867685371592740) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 8264979109117012951084) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 1022424877485293588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 999900281875922958) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 1044938477172916238) (lf 90119)) (node (lf 6641602578041397330052) (lf 117656804606038) (lf 122060555976740) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 7896125292435443646508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 138003474448404) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3408249) (lf 7674674278363839266836) (lf 1006739467)) (node (lf 97318390292645) (lf 810742494416699420) (lf 1044953873959813188) (lf 97318390292645)) (node (lf 130306960629901) (lf 1035923579323858990) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 124806381420592) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 139647037456412) (lf 1044949472826228758) (lf 1204243)) (node (lf 1466515) (lf 1035945568885194780) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 102264984453258) (lf 1008901983103090734) (lf 6494001599448057430048) (lf 102264984453258)) (node (lf 33539064504349) (lf 1135009369000722462) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008925627905540248) (lf 138546787418202) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277079) (lf 999913475881435148) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3162451) (lf 127558248153102) (lf 1335435)) (node (lf 15503581351) (lf 139646433181703) (lf 999902483180912688) (lf 15503581351)) (node (lf 5436416071) (lf 1144008871808548908) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1130504671874973722) (lf 811051) (lf 811051))) (node (node (lf 42333143932939) (lf 3408255) (lf 1044942875622146068) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 963865983540641820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 918833287546896436) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 103360737296444) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 117656804573214) (lf 999887088541499418) (lf 29139004497941)) (node (lf 99517816152213) (lf 7517011996) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482309) (lf 8265105227498765598796) (lf 16443482309) (lf 16443482309)) (node (lf 9335178535360133824700) (lf 7969687071156861091852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478020867438799962132) (lf 1135006071070359604) (lf 990893083829141536) (lf 10478020867438799962132)) (node (lf 139100906021037) (lf 113257214492702) (lf 139100906021037) (lf 139100906021037)) (node (lf 139653010940118) (lf 1144052852273938532) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211559) (lf 7674512145478718750734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3408225) (lf 990876590349172756) (lf 188423)) (node (lf 15637815465) (lf 9060614244) (lf 990910677626060856) (lf 15637815465)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 98965106622492) (lf 7674539171474529533974) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 98963563118620) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 9371954894725486215220) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 16846143550) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 7516438535) (lf 846761396502233114) (lf 14429642899)) (node (lf 12013854871) (lf 1035922479140667422) (lf 12013854871) (lf 12013854871)) (node (lf 122610110882003) (lf 9371981929517390020684) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 738667308863750156) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850933027127310) (lf 102263507779642) (lf 990899680899006496) (lf 10551816850933027127310)) (node (lf 1548473) (lf 123152013983774) (lf 1548473) (lf 1548473)) (node (lf 123710025113761) (lf 1022435872064864268) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 5903651735997144842254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3457387) (lf 6936714443421567451156) (lf 1187975)) (node (lf 12550791339) (lf 1144052852877934716) (lf 122060556173372) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 8265069182209072152622) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 138554371571884) (lf 1022420480512458788) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3288473613) (lf 123151744991239) (lf 792716001950433302) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 1008918473160097820) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573321) (lf 8486430117691059191866) (lf 123709085573321) (lf 123709085573321)) (node (lf 974935) (lf 5903597691702104670220) (lf 974935) (lf 974935))) (node (node (lf 14563877015) (lf 1008900880973791239) (lf 990906277566218266) (lf 14563877015)) (node (lf 34638710399003) (lf 927840484519739422) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 117654455795798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 999900281741705228) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1135019265209892940) (lf 990888686051000356) (lf 11476967587)) (node (lf 14161600707) (lf 783720899202629676) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 127558583697422) (lf 811043) (lf 811043)) (node (lf 3309885) (lf 1044923084009897998) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 122055320649742) (lf 286731)) (node (lf 810742502202318980) (lf 117656804786262) (lf 7674674288259443916838) (lf 810742502202318980)) (node (lf 118211393167559) (lf 9298077842039919706156) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541313192) (lf 1022401787874983958) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5033385995) (lf 3506553) (lf 846758097967349780) (lf 5033385995)) (node (lf 103915460059277) (lf 963864884028997660) (lf 990910678565584966) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 7527109350565335220276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662171696) (lf 936845487771353136) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 98964972404766) (lf 127558114000918) (lf 10134659219)) (node (lf 33538930286643) (lf 123151745499164) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832836819) (lf 1144016568390025274) (lf 14832836819) (lf 14832836819)) (node (lf 2056379) (lf 999880490532110348) (lf 2056379) (lf 2056379))) (node (node (lf 102264984453258) (lf 95666572230702) (lf 6789194540624220913696) (lf 102264984453258)) (node (lf 68723570860061) (lf 112156226453534) (lf 68723570860061) (lf 68723570860061)) (node (lf 1558312547386998810) (lf 138546787516506) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3490077) (lf 1044953870201716748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3178841) (lf 7674521155976508391444) (lf 1597603)) (node (lf 3288670247) (lf 123154362826848) (lf 990906279042613296) (lf 3288670247)) (node (lf 5973352521) (lf 9371954890327439704108) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1130511268944838682) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 999913476418306068) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1035923578652311580) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 927840486801653812) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056437) (lf 1022431477239513148) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931263069331460) (lf 9060433950) (lf 999889287564787738) (lf 10182836931263069331460)) (node (lf 103915996881045) (lf 1135033558256893980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 9371909871923351961676) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1720444884832141374) (lf 6493974566855176880140) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022454295) (lf 927843786745823290) (lf 7969840204539308245024) (lf 18144022454295)) (node (lf 139100905971885) (lf 1008923970718318622) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287299617) (lf 1144052852273938544) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 1044916486940033038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3375461) (lf 6493974571253223391252) (lf 1237127)) (node (lf 3154485291) (lf 1135033558861054054) (lf 936852081955291196) (lf 3154485291)) (node (lf 6107521035) (lf 7896044228741662457902) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 1022420480244023328) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198697611) (lf 112159112134684) (lf 6493974572352735019030) (lf 113811198697611)) (node (lf 1071953480082866318) (lf 927843783054671900) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843434513) (lf 1144013269855240244) (lf 62127843434513) (lf 62127843434513)) (node (lf 1024117) (lf 124809469542470) (lf 1024117) (lf 1024117))) (node (node (lf 2214797335) (lf 138546786844679) (lf 999902481704517658) (lf 2214797335)) (node (lf 135252279705750) (lf 837765192095219742) (lf 135252279705750) (lf 135252279705750)) (node (lf 135804653084887) (lf 963883576666538062) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 1044925282898968588) (lf 3416479) (lf 3416479))) (node (node (lf 18144022470673) (lf 1135009369739460666) (lf 1044943975939096608) (lf 18144022470673)) (node (lf 12416589985) (lf 1144037459110920222) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 138003608600588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227961) (lf 7969687072256372719630) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187973) (lf 3408241) (lf 1044925283435839508) (lf 1187973)) (node (lf 6862972516324592599178) (lf 102258473943068) (lf 122059749982270) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 9371873826633658515502) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1022431475628900388) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 6711115783) (lf 990893083158052886) (lf 5436219409)) (node (lf 11879702673) (lf 1135019264605519900) (lf 11879702673) (lf 11879702673)) (node (lf 1008921229322191048) (lf 8265105217603160948794) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783975) (lf 7674485122781442850828) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 94566926385196) (lf 999917874867535898) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 1035926877187244062) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 1008923971792142422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 990895281510252556) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 990893084097576996) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 6862999537914772619308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 64328208785445) (lf 1022407285298987028) (lf 64328208785445) (lf 64328208785445)) (node (lf 3277119) (lf 1044925283033186318) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 990900779202691086) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 123154362794074) (lf 828759092620623920) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 927836088755142700) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 124809334931478) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3391869) (lf 999902481301864468) (lf 13624254603)) (node (lf 103915728511117) (lf 1035922479140667420) (lf 990910679236673616) (lf 103915728511117)) (node (lf 44535523139655) (lf 837768494254080052) (lf 44535523139655) (lf 44535523139655)) (node (lf 974965) (lf 124809469362224) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 112159246352414) (lf 6789122479731647971354) (lf 10403111059)) (node (lf 33538661720085) (lf 138546787336220) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787605) (lf 1135009369001164858) (lf 14832787605) (lf 14832787605)) (node (lf 1711436586065756220) (lf 1044917586317459468) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537319477275) (lf 918833288956182580) (lf 7969786161343779700768) (lf 33537319477275)) (node (lf 68723570745373) (lf 112157702848542) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 1144037459110953056) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 5534689832924518449166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 172037) (lf 3359067) (lf 5903651739295679725588) (lf 172037)) (node (lf 3825606697) (lf 123154362925152) (lf 127558248431664) (lf 3825606697)) (node (lf 15638012103) (lf 1144008871808630828) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 124809334964250) (lf 1958115) (lf 1958115))) (node (node (lf 112711552868493) (lf 94560953008133) (lf 1044953870738587668) (lf 112711552868493)) (node (lf 34637770743823) (lf 837768490630152220) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 963869283820683316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 138003474776124) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 123154362794014) (lf 792718200973688858) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1144052852273938460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269451923604) (lf 1135019264605634636) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783967) (lf 7231844329804901122060) (lf 17114783967) (lf 17114783967))) (node (node (lf 34636831121431) (lf 102263507599418) (lf 882793492458749984) (lf 34636831121431)) (node (lf 69823216705567) (lf 1135024762163740702) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401054597152) (lf 1022405085738827788) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 6493929531958414721038) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204805) (lf 3506533) (lf 7231844334202947633172) (lf 204805)) (node (lf 3959808043) (lf 138546787516423) (lf 127555965796412) (lf 3959808043)) (node (lf 13758980235) (lf 8486340039101441851438) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 124809335013408) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837190414786694) (lf 117653515763717) (lf 7674566193072293806102) (lf 927837190414786694)) (node (lf 26941189365777) (lf 102261292744732) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192777) (lf 918836584605384762) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 124809335472216) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 139647037456414) (lf 120956614328346) (lf 3825410069)) (node (lf 1515577) (lf 95663551791134) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1008919572940324942) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 7674638245168773726220) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 963882479369502796) (lf 1044953871543894048) (lf 87046200935750735069642768)) (node (lf 103366442483872) (lf 139646433263646) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101272273) (lf 1130488178395004942) (lf 15101272273) (lf 15101272273)) (node (lf 3391803) (lf 6125039686479826386958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253521) (lf 3506545) (lf 6936768486617095995412) (lf 1253521)) (node (lf 26941055082509) (lf 6040043548) (lf 14899970110) (lf 26941055082509)) (node (lf 130306155323589) (lf 1008901980485795886) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 127558583877668) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 7516422151) (lf 1044938477709787158) (lf 14026940559)) (node (lf 1466419) (lf 1008919572671741980) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 102261293006906) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 1044913188270882828) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 837765197128482862) (lf 127558248251418) (lf 1269787)) (node (lf 103916399583387) (lf 918836583665713182) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 1035945569556414550) (lf 5973401673) (lf 5973401673)) (node (lf 3195157) (lf 936825693676224524) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 1008919575154917454) (lf 999902482375606308) (lf 55528894308389)) (node (lf 918844288368394372) (lf 9297969755648862617644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 846758100450377748) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7674638246268285353998) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 990910674807488526) (lf 1138823)) (node (lf 127005338443943) (lf 9060614234) (lf 846773491130138672) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1008900880974168108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007727) (lf 1022405086678351898) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 3506557) (lf 972858889278570516) (lf 11476885643)) (node (lf 130303739076749) (lf 810743593928343580) (lf 127558114476112) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 7896125296833490157620) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 124806918291512) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 113258757996574) (lf 7305631313796454940698) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 123152819290140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836757) (lf 927853680941187148) (lf 14832836757) (lf 14832836757)) (node (lf 16980549821) (lf 6936669403027247153164) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143888187405) (lf 1008905281503756340) (lf 6936804522011184791584) (lf 18143888187405)) (node (lf 12685107381) (lf 113255738097694) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1144037459111051360) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277089) (lf 6493920524759159963662) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3490139) (lf 693635710636474388) (lf 1220741)) (node (lf 15637749927) (lf 1144037459580928096) (lf 127555697360952) (lf 15637749927)) (node (lf 14564335817) (lf 9372080991117006307372) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 127558583795738) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 95666571690012) (lf 5903651740395191353366) (lf 918828891447050372)) (node (lf 97318524510351) (lf 98962086723612) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1135006070466101300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056419) (lf 127558584074300) (lf 2056419) (lf 2056419))) (node (node (lf 10256777027746147745798) (lf 9060515870) (lf 6936804518712649908250) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 963864884028997662) (lf 12416606359) (lf 12416606359)) (node (lf 48934106587159) (lf 9371954907919625748556) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089213) (lf 999887087601975308) (lf 2089213) (lf 2089213))) (node (node (lf 34636696870927) (lf 102263507681338) (lf 120957016981536) (lf 34636696870927)) (node (lf 1432213954964701214) (lf 126450683035678) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123710025179345) (lf 846753702403866636) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 7969669057857863204878) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335897) (lf 3424615) (lf 999887088138846228) (lf 335897)) (node (lf 11611234467) (lf 139647037456496) (lf 999913479102660668) (lf 11611234467)) (node (lf 1679437) (lf 7600977388355065577518) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 127558583844896) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 8926216220) (lf 1044923084546768918) (lf 2214731791)) (node (lf 62125695672361) (lf 1144016568389681180) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 9298077849736501100602) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 16846143708) (lf 2007221) (lf 2007221))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 999906879751094298) (lf 5973155865)) (node (lf 1515689) (lf 1135002771930857502) (lf 1515689) (lf 1515689)) (node (lf 135804653068487) (lf 113257214672974) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 1044931879968833548) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 112159112331340) (lf 6789194542823244169252) (lf 15100813457)) (node (lf 5570617411) (lf 138546787516446) (lf 5570617411) (lf 5570617411)) (node (lf 8302034753247350751392) (lf 846754801915494414) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 7674566188674247294990) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646745) (lf 3424627) (lf 990888684977258516) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 7516438556) (lf 999907982081310788) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 8486511175887282241582) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1022425978204897318) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 138547525812252) (lf 127553415659542) (lf 11879587985)) (node (lf 12148170915) (lf 1144027563506122780) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1144016568389943354) (lf 6107586627) (lf 6107586627)) (node (lf 1693418338862694456) (lf 6493920523659648335884) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 50029725442059) (lf 95666437832750) (lf 738678303980027936) (lf 50029725442059)) (node (lf 9224218816401005428890) (lf 1008908577555300382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792317210438467608) (lf 123152013983834) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326229) (lf 127552744570892) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 1135020364721520718) (lf 127554355183652) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 837764095402262572) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 1022425976996937748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293509) (lf 7231970431693979353102) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p37216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ef62b08354a77742840d091bea6770c0c99d53b988a612229dbc43d01054ed63cf93b38eb601923e7c8830f9d1f4e42187d2a76313f42a253a18b024e829d7c6030c214eb6336937c8ea71d4c39553ab8cda1caa433c8670c551d3e3a78896a673131c34847538e0e228c45387530e9e225441c93390c321c629a7c7070892196c9a753a98ea6225438a53a78e1e099c1be53a584ce19229d1d36d0c914df6383884b26fa4d9a9d0c5050ad54e7e35a86c90a654e7638782670d0e0de435e873aa6fb20dc39587530d2e4df29cdc8a5106d4d9e383858f0b1a18849b347318e0a1cc29ccc07b00fe07829cbc419254d212e38188a3114e1d4c3a7889510724e5a3a8c7511095350e3878d42a72f163c2c686190d361c4a9cac11703114e4e36d8532a7230e8c962538f8c7a4e2a959c70f25654d2632e9348a71b141c2848030a7171c3c306456f8e1e1cea2b4c56f0d7615a29c4c45b08b200c29c3c7050dd219cc3965385848e18422fec5e30bf94e0e2f4868108321bd4304535388a64d4a9c0c5e90bda08a29bfc75310c618aa41fc751107d4df644a8712a6f70c0c0bb83818e1e0e029bcc65b26ef1c149b9871326eb22543a9883711464b4a9b9c44b0cf21c1434b869b0e5613d42c55371913220e29b7c26125894db622b8455006113d627a8838a6d700b40c45369a67e22a29b3c6a10e554d962f585ed00614d8e387830307014d86375872aa6bf227440ac87510294d7632984c7088e02a4233535b8d1e4d6644b889910dd4d5e957886ca6ab229443653538cca4c329a8c4490e0a4d3e453874f1072228c3a988950e261a6c2c5534d8cda4d2e382872ca6931c649a3c89526871d4c9a1534584ce0b3a9a1c8a30e554d0699a88a2a67f222c42f486590ca18aa99ec62b107a21d4433533b8c7a18e41bc52dba5b61cca99cc7070b161a6c38b472b8e0a1caa99bc837266b229444a47bb90ea1eea999c0d901ae009403b81488eb721ac3ad5331860e1b2c08d834ea65f0f8420e433b808208e40f2820a86630cc435a833a817300f414b80b8a65b1ddc449879a822b045408986ca80b3016c02c808901554cae17e8378a6531be40a4532785f60d3a992c03f05f60c1c09a52a78dee4a9a991c6bd0d92159a990c5470a9e1b2a98fd19d046e46aa98ed1d7085e474a98dc03f02d6020a98cc1e504114c5e36f833487cb014c1f2845308354c562f583f6a627472421591d2a62312b41f2841aa61f07ac137530d8e1e0984324530b8d02114c324530980a208f40415307822204d2982c23706b54bce088816b02690006119800f000209d40fd92f305c515662af85590d954c0e21984a509ed4c06029843701054bfe08f8188a5fb17a438686ef0d954bee14d92f4a5f304441968134a5ef4bd405d866505494bd601e80b8a5e71efc3d1c8930f45200e448880289d713ac041471b8e061f543ee87530ea2225441f858d0b1e1a6c30c871a838f0ecc06281c6a5e30dbc3548590a5df110404152ed8e0a0edc96892b90e6535de6bb862908d14bae34484c0a5d322943ea52e7a59616c2972c8a5108913d63a788a689df13bc03d84f4a5c713142238466a5c313142da52df8e1e09841d0837c990f321c5ec47d78e0a1f5c3ee874f0ea2229c41f872b0c42163a6bbc65f1aed4b7633183ad05514b6e95c836ca557178436c865925554b6628f8334a5af0bf419c52d58df21b2a969c7050cf2112c39586a10b154b4638283b702f20e2c129836ca59f060c1b852cd86061b2a965d2af10894b261028082a58f1b5c32e83930e294b16387830306f14b0e38292c29b431c146d052c38e5e1cc434b86170e294b0638281791b4336843a988950e2e1a5c34e872f06d64ae645392b591321f5a6d0c7050faa228c1b586a30e5d35de054828499970be41b44c87990e1b446d04c87a57236a43858dab256a34449608ccb0772321c6a1c30304ce0de2665d2b51a224b0495c8da90e1636ac37187050e5e35dc66582fd0dba350c31a83789a874b0495c8da90e1636ac3828d430e4d35de6d586e30e0a1cbc4518753108a4ad468892c1257236a46bb85b303a22cb26bbc8a30ea6213c38585730aea35dc36d85051a861c9c297864b0cc60fac6d08c390bc24aae0fc85f49a87350c9558d8aa5834ae41d18da8a56b4ae46d48dab0dc61c141db872f114e1d3c3eb92b525820e0c1b6836b04a60be461c83af19954ad66d586e30e0a0edc39788a70e9e1f5c95c8da90e164ad4961817706da0dac12982f91872332c33186dd1a861c9a961cdab076e4b048a352b5a56a4b060bc8b2ca57b13142d852b59b561b8c38283b70e5e4ae46d48d43257a332c1c38b2c9a87229c3a788390b32350c95a8d8aa57b1b7438587270cc630e41c58b2ca5731b3c6d586e30e0a4aec95e88950ea6228c39783b71a224ae46c552bd8d9e36ac38287130e2e197461c92bd1a220e3c59652bf887a184a95ec2610e1e0e0c1bc82fd165a0e5466552bb8e0a20dc41c87530e9e225445387130c2e1caa95cc70f0e0a1cac18186210cf6163c643817704ce0e0295bc18304ae1634354837090431da44488820a56b11242c752b386060dea432c89910c94ac6383818306d94abe45288a2a55b1b6c39352ab82f62cb2954c0a903514a9e2f48683044e1822306c6f30e75182e30580810c19) (ReplayFast.packedGroup 6 0xdc2978c0f501ad4b3e1278826897318ec25c52c187c2107a2c9c7090b254ade1d992b6a0af094ca1e4ccb809a50ea452c307283522663819348912711249784891a7ea4f82445c03d25ed1bb637693c09113193c9a84883871e4b02440c709259d21ee2f1942e8e671c1439948758342415a439c709199521ae02393f690d3178ca0148678e0a4f4242dc707279d14e601c853890a7013c999485182d64be2426c09325fd0db6384836c8be317842f84129806e04a22fcc5e30bf107f601c81fc83ff00e40ff41fb807207ea1f7c03b07dd0fc601d83f0815f00d405740ab806a02aa056c035015904fe023813e827b011c09e4141808e050209dc047027504b601b812c818f011406340cb808a032a064c0450191033602280cc842f012410b42198092086210ac0490429086e024821a825f00dc097412b806e04aa203c04b080d10260258408880b012c202440b8096102a397c7050e5d1ece44c87b2902722644094843913221423aec8a50eb920a6452885a901322944144793914a1e4a3fec86b0ff91eae43587aa8ecf21ac3b347c390d61f0a3b7c86b0edd201e43588088e97220c3a547fb91061fea3d4c8830f511e1644187848ef3220c3bc47f59106201a3dcc7f50f711e5e3fa87968f231fd43c8482d909a20b240bc84d102d1e3e426878e904f21d4433482590ea21ca407c88b11111f1e44587c68fe7222c42944518fe61142400c7f3100120363f988248ff31fcc40647f190861fc23f3c8430fcd1f1642187c48f5b210c3d6474991261d223f4c8930ff11f8644987e08a072244281474791221d1a3d2c8910fd11d7e44887a48d572204355475d90f61aaa315c8690c55140e413850288a3203c22840658ebe01923abc75d00c91d563ab80648e9b1d5403240178e9a005a3a5c74b002d1d263a48016a5b70ed433d87050302095c96d47df8fbe1fd4457934aa88719ac2fdc5e30bf551061db818306d61aa4382836d0c521a8c311934b1073229c44c88390b210da6384836886e31c241b8436b8e120daa1b7c70906dd1c4e38187128e331c0c38c458f8e0e163a2c5c7070b151636383858c8b231c1c2c845f38bc217ca2fac5e10be950ae026942aa78b01349e25329809e4ca205cc0fb01714ab638592aca65f014c997543f8cf24d82995c70f26554c460299310a63308e498c52f3807e4bca983c03f260d08a60288228883f014c20f441d80a6107220dc0530835108602984208e771c3439d460d8e1a1832104c041041102fe01e80be817700f405d43e98bd60fa209ac03f0269035602680d481b3013406c46098bd218220a4c04f0291035e02680d681a3013406840d3809a034a05ec03d0179030601e80c08c0f17a430346058bd21812103c041040d083e020820e84170104105420d808208321fbc04307ed0de6387837886f71c3c1bd437d8e1e0df21bfc70f06fd4b1e38192c68e4f1c2c393542d809a50b29c0c05127014c560219314a87b0e340c1871b25611d1e3a38016a877034404d9439813a1922789cf132052066485f54378d960484a1854358c8209b413586cb2867142c2868030a863190431f80a326c950be33985faa85b03dc251942b813a034aa14c65903f209faa13c0530ad11cce33b86e90e6550962f6864104160a9aa11c447098a1272a10c5050a69507e7bd90a1033e46faa0ec193033e3ca2a0dd3f50056045c1148354a83342e40cf8f90a353460c82f83152351505e7e38ee703323e6aa0ad12521b606ec7f15413803e00840c447d58e061f52a08d3c727974abc42753a9876a4ea244bd3cb112d4ea633d872d8e061cb299ac6d50caa1c563818714a36f3ccc81e47b790ea1eda88ec1991c3d426e88a904f03323cba38bc7030e2d332e12b8cca8e5b1c5499a872c903f21d440f4f7fa14a3dfc0cf91c29eeb426c8db819f1ee93cce82b8f330332446282bc193033e3c7a79bc03f007a010c82b8f37033244723ead3a90fa9503e10882ca90ab0c6c3e4c85510ea1f223dac85311161ed2a06c4fb0d95502e0fc8e66a81308b4741485f8c7a0a9a40ec85f11162072a03c3030699501643a8854a80719cc2fc475991061d6403253e3a7c601929f3c06527ce07eaa00c8531116226a9ffc16501054ff6417878191221e0243ec89910fa1aaa9f7d3ef0f0920c6418877791261dda419c83311064fee3ce81daa7f31f144218770a7ef042409e53f5809e01441aa487f911621fc35553f3910620ca9f8c7990ed322443b453ef91061e723b1c8930ec54fb6027805106a14fae1c6838912b54fa60808082945f28ac5178082a7cf1e8c3ab475b80ca1d6c41a53e3a7c61d629f2c83327c7220c4114a4d94962934041418d81ee020a0c5c18d004a062a2c9c36d26aa164a9f0c355069a045c0b281488a7308cc0fd45318a621acc29c53df83a216d21f3c3e707c214ba9eec30b06124db29aac7df0fea2102972c5b5106f4b9441b482b911620aa431c62b0d1a4d5443153db8206020a978c70903024bc29ecc7f50fbd4f5e17582ca91470bac167486190ea2182396c8a30faa1c1439686a306d14f569748894a7a71a3c16a82caa7a313f42c653cf89fa162a9e6c7090306163a9e5c899108d4f2644a8819914a20629e3c6e90ce61caa9e2c0f501a54f0e1339362a783100c2fc536790964d9a9dfc2672721)) (q (ReplayFast.packedGroup 6 0x70e2f4860e82730e84a5840178e7216ec63581c50de61c3439f8a5714a6345c6ce8183039232240e185a31af213f4a6785750dce163441d8841273620ac40793d9108a150c9d885b307f204dc09c81b7254e36a42f1840104f6060c383836b110221fc12d825304b21b4c1ce87e7002d070e68b81830b7616946b0844b279a21049cd87910f2e4f64422853b1b3a345c0c58b330b36074422f85b30b6a15f426692b1199a533417c81a703520dbc092824d04b6094c0578c3b0ec20bac3c082cf027e030c0e152b18a0a0d7417d86df264e1b2c09b85611c6212640e141c98306294c52b86f3039235842d18d7909fa15d4373858d10762104415880f27b24ec4657813704f71a7417b86ff06ae0d3a0e4c44b279a21049ec8caf0d4e0ecc12b92b10f2e20f440f87bb0e0e112c0e494db04f64b3a6d1c3b322a9357e372887e9ab30c141144c6b838a16ec6ac8c6b0b46357ca7a869b0d5213f4a6b8b089abf20fc44f86cf0e261c5c32a838f164d31ae6ac8c6b0b4932be1d98257110131ae0c1818b195e53d42c7869b18d532be420883f27b2227c6af8da3195e1c5c38c869d0c360dba6d1c5050de61c3436f86cb25fa182c71f4d5f907e227c42093d905ee0bec657836f0c361c626accd051ab233a42d194fc9ab31b3c22594e90b1e20fc44f8713196f19546864caf871e0e245634c6b8d52112ca6b8afa982f0974154449f84ba0b3a0e4c3b303910af612e86488393095c0c1844b0cfa0314a6881c7093e536c0e482bd01da109c11782e9029e518a3c9c18306dd07160e285bb0e7e36743c98b3302f6533c2c78d790896168c6b047938e7e16ec6ce873906061bcc38688410f2e1e4c1e383cb16660d3c0bd81d1299e04dc6bc81c30b46030c6b09345018a32223c9ca5506064fd41bd83790c820984135826d18764e3436586df1b46083466681f9166606240e88391022e45f41e9834e838b1bcc18186cf2a2a22549cd889b10561f1c39c85bb0e22357c1c183cd073e0e841e383cb069e0d3409b8c17038a1e4c0bd8b1f161213f42ba949e8f27163427e8d6f1612306c65b81d1067635cc0fc9112838b04dc44a939b0f2622743db8177022e06242c6858f013213f431493451ade2c2460d8c73196e07440e281c3056a50a46b94c1786061bcc1a78137069a1c4438686cf11361f1c44a939b1abe0e841cf838327ea168c2828561028e305c9b186410c8e09ac13682670d96149c1f4803100ea01cca408228982f227c3c7889527361e4c44e87b702ee06242c780990c52112c9a28afb182e35646358caf03a2069c0e281c3056a53cc18a918e9abf0c0c379870d06f60de40bb864104c209b42c6858f031213ec35484fd0896045c365834f0dbe0d5c6af85a31612306c6b99517196d357e57d8c171abe32bca8bd4c703f20c6aa8ac7170e260e0c1bc82612a2553b632d94ecaa27195432e8c32994f329c2628caeaa230dd4365550f88924f32a86c4f50b1d542e36b9446aa131c4c9a0872eaa0f0e5c1ca8c23294a32f2a6bc38f03021c6c1b794d70e2d54161c78b34aa07114ca4dc68129355406312858aa9ff163c314844906e23372a7eccf3299e2b6aa7dc091006153e6343873aa9ef197438954f5a9d21632a79c65d072e09faa78c6d729df4aec9b354ed8cba3032a75c3cb059d53a60c1817b15b5539e425872ea9cb18a42c752cf8cfa4b3aa71c26d06f953860c183710c524f32a6fc267293153761ca86d70e2d536e062867d057553663f187790251535e44a86292736163a9dad3b503a953563679446a9a7191c15454d18896031433e849ca99f13f42ba8836a99b533466683871a2d53361ca838f192d532e22985a4a99301e403e81e0a98f531c1ca83911875531e666839717e9531603d83f6a98710c41fb54c18a0a14caa5fc3f30a5d52f603b84f8a97705e41b554b985fa0cd2a5bc29d0c9152d617c836ea9671a243244883876e220aa58c26106f152be17e86caa7c74f8c26e54ad907e22b439754ab8dc61b3c9a354a98caa1b5438954a781360362a52c2612931528e135826d2719528604a92f4a93f1b9c2a2549d84060a92a4dc419096d52661cf932aa68f4aec2c586190c424d1c38954978aea16ca3fac7f510455256957858b0c421caaa49d4050be14aa60bd92a8a92320fc2c6548f8ae61beaa46d3410e29522e0f48206a9130f8420d53d1a7a2227aa43c1af0a89521638a93d506d5520e33f86ef086a110c30254818cfe1bbc3048605047e1852a3fc5050a5d51f644f8712a8f74dc42c5547987de200403254778da217c2a3acccb097551ce4148884a8e321f4453546f86ae0ccaa36c09901a151ae3a78886a8d31b4437e54678492184aa32c80f1075518e3e28756a8c305ac09a545f84ce0de2a2ec3b70fbe5102a2dc2f906d5516604c80d8a8af045409a54558eae1f141735453a66e1c5241bc1d102f620daa28c7490ed5513e3c0874ca89b0264069544b89c6114c25b42ef85de0bb4041544985f20dc2954c1d1255120de2c688370b65511e32d8712a88b4cdc38b543d8d9e50ee32d93cf285f4cdc389541b81ee035aa01c10103c14fde0d885b4a7c315342c353d18ea216c29e7c4fd278311242c553518482083a9a4c44b0b150bce17982f101054cce224858ea5ff1d5c3e282e8a5f315d437d52f784ae) (q (ReplayFast.packedGroup 6 0x203c37d562984c20e84962562787520ccab12c2290699578eaf185f2ac471d0c559562185f61be41a7561fac262a8cb0ec4d30ca2586eb0c868c8f7f039c17180ab0ec61efab0cc86d2c2f4abcaf95615abc61beab09c5992559584637d94730bf1583e37e960d901e21c2b05d37f0f61215e41386aa902f205c42b56099156581e40f849aac0b4d2441f889f0e31580e99b858cac031c343799578abff19b432884d30d1957f61298368abf70b5434755f98da22ab2afbc6f70d9557d6379834cabe719b4af8c6e30e55575633686e32baa4d2aaf7c74115694ee627193b8a8df22ac4549405101e17cc37e81f128dd57b63278718abd7577445555e981fa4bd2421c84310dd5546aa888a8abcf17ccaf186fcabcb14142c355e39086221aa49d4931119311633688890e5521e63dc887897cf2f9c3278c451552577c62855e1855a0aa410182630061577e1c78718988b2f9c327866d26fa1c4c36a8c5503022ab25f3c64f17ce1c4c36a86d718895776412868e97cf193c38c864f0cda0e0caee839705fa0dec09c817726fa2f9aaeec38305fa193c3368aa906f605dc9be55db8c9e1c4aaecc6d707121c52aebc64f0dae1c4aaead3570d1936666438d98aba713bc27c953981ee13020a1c02b004a050ca9c55d181be06c40ea551f883e106c1f2951eab9f046c08c86caab9b024407892f50176557406895cb88a61a24ac955c98ff21dcaae3c2650446571634182caab87059c2aa8148ab83042409644938c5a18ec246448b892618cc24555bf890e11cc32455bd861209ac1bf55bb82520d6c3e9877cab2310941ed812b2b220fbaadcc2c72b2556de3af8215055e0342adac03501d21d32ad9c47707ed18063008553083d56c631a8647091d56be0cf812aab5b042c0c9812a9067018c02f805b106615fa3c5c4430c2512fe3fc878a897312e425f55ab8096011c88055a98cfe1ceaad3c6132b4b01f42c355a3820613e2ad0c0770b0d567e23e84f8ab3b03f427b559b88de13e2accc13b00260852acbc6ad0d7614caacac62d0c76123aac9c66505795646400877eab1f020403c84f6a6b7193c9ad558d8dee1a0c1138606ab1718cc32382a4ab13198c23fc6dd0e4d11be237847f0c910d4e11a8039008e05449d9434b86a61af41a555878a22148436555858bae13e2ac1c11d2b03024c1ba818eaaff175c2c3557d823a1b2aabdc109025555e617d86caaaef07a41055575864e04d2ab9c129001a02aaab8c345067e1b2aab7c3470d9555b60858199025555ae04980baaad3027c0c4556784321d7c3d05565810e032405695638ec61daaab0c3070061557e04380caaabb024407880d2aab74d2caacd2b906d1555e120820aa6b74d6c3895555a712547aaa9c24304114ede02193b6802b4ecc03287870ff204fc00a8404aaa3203c37e45438dce15d42a1554f8dbe4e3429a554d8da21b8c37e888d110a501495785f10c2e4d2aaa5d4010be155263518368aa8f038406f9194aa8b0234064554381da038c7ec55418f0a04eaa9fc037007600e4834553d885e3b52a9dc1e3043148ce8cc92330b5e48baa9cd4330ad554de374938726d221a2a9ac6bd2a671b242b552c188624b02a98c80f115154be0f181faaa5b0a4c104552b9c160c5c73b55298e624b2c2da55278cba1c62a92c70f06064b52a91c26106f9548607c80c0a9fb03cc06b41c98d02089430441ad8eee1e0a00bc017143e28740d681c90b761c94a7e85a6aa3f1a04324551d81260622a8dc0990311546607880c0839306b40e455078cf64d2a7edc1bb1fb50c763e3831c835b1cfc2dd81aca9b70c0c1a741ad802e36046c783030272308c32e81ad1ad61b3c2ba8713113e1d442d981d1162906b600b8d8f060604e4611865d0de6360450f8a1d0e1e2c542cd81d12a0e1c64367889d113e50143c7875127be16cc261857329b6069c0d68177014a0e0431a8647286a149c24654db860604e461194db0dbe361465e81f90be5536e091850506061c3ca6d86cb0a6a0f341cf83c707d632f47258d85062a17d2a7ec70f06061be438e94fcaa2f0e8c95955158d9e1c5aa84c267070111a62248468a9ff1b8c39754fda86a0de2a7ac22706a953a632d8718a81b045c0a452a9914a08a4013818898d71a84310858a90e733a42628cdc8faf1b8ca8447918dbe1b2a00bc01710e650342dd87250e3a169c2d4859929d21e4463583b70f2e53d435086a90fae53fa3cbc841107e4f64456879698d7341466e84490dc6163c41f88ad278e1cbc64383b908324a9c62c4791831653a468c8d9f18d6352c59a81d1107a2104a02879127b24aa46d2865729fa333c1c382f90f2644640d4824d07aa029496e54fd8da20d7417d833303e217ca954cd191b3e352c59a8c3d07164aa2a79c387288150362cb940ca99f0e8c31a92c4a81b0e8c38585a7299e1c7418186f906f60de40bb8641281a1632a6dc3030df24fd41bd837904da50d400d8188a99f169c1d1870b107e22b438e94cea9af1a0437a84190c09533e18186f927ea0de4a2f943514b6096c4c654b188861852a4fc1f90db217ca958c62906e131ae68c950f1a95295e45392b51101294e1dc872e90e7005c0e44797876e1cc439786230d460dc212dc3b904b513361ae840185f64c5a13dc38910e5096e33d8730839316ec3a241c5847e) (ReplayFast.packedGroup 6 0x342b72c30d06265b76b368e0aadb7056c08681af2d575aac0ea569f8cc619041d682a52d8e5b6c10286630c820eb4b4e9613026604c4b5f969eadb70eb42f68663041601e403e96dcadaf0eb43b3931525b25b7cb5c8767262a3a9417896d6ad8b1d9c98a92d9075a5b14b6d96d99c5606546e056c58cc60eb432082ab055209043b393152d725b623b3c3ad0c82198c3b396c50556090415456c58cc60eb43b380790d625b1439347678ece008400f83ad0c821b1c1bc818e8ecf198c35883ad262a4b64b5c86412d3a1b1c2f682712da25b9407d8766adcb198c1d686b10e4e5b1433183ad2d721ac498a92d90c825a7436385ed04e21d9e155820b061a0cd40889365010a1d9cb71cebf2dc3068c6e8569d808200f415554d9a62a4b64b5c86630d620eb432086c70bda09c4388806d00ea0204b4e96d12dc65364155820b061a0cd40889365010a1d9e75f8711073a1f943b38dd101ca02aaa6cc2710526024cb3b9365020e3afcb708ea502aa37bca6c839cadc73afc0d181a11ba25b86b3b8e0aada3190436385ed0d620aa415296772da15a7698a92d9075a5a74b6fd6db1d7d5b7609a80252c2602eab6dc1971c7d5a7604093152d725a74b6ccea52daf0eb498a92d92d7209c438886c70c820dfc2f68ebf1c7e5b5c1058e7706222adc1b38ec8adaf3afc36385ed0d620c34199839d2a5a1f946e8876701ca0224055569d8c820eb4040931525b25ae433185ed04e21c44152820b061a3a940ad8ebf1d320e743f187cf26094c562f4860aa5b317a496c9315270a5b5c98a55578bda555a98ac6630d620eb439393150b9a147c36396b9066a19042f682a52d3a082c03c807d03c2397a96cc6630d620eb439393152d72190436385ed01025b6415292d904155b6622196d787aa397ab6ac0ef01c2378ab69c59907ed5b4619a820aa62b0eb433186b10e4e5ae4b68931507aa5b3298ac6410d8e17b435882a9054a120c2949315066a020410556d1ad72198c35883ad0d7218dc36286410d8e17a42f696cd07aa0aa415280f92c2614d405d8169004a024409a849f040a5892b67c6c70d720d32b66c5e90c16397a733c2eb2c4937be7338df9062237ba733c313062a399ab65c5d12b3d5b2623e80baa7cf078c9f356c7ad8e06840cb8de8ad8f37e40c98e2aad8b1664ab556c1ad821d52b61c0e501da3712ab9c7772ae55b063bb812e9bfb00dc01d8dfcad675acc6e0819f1bf15ace0d096b2ad7f007c03380baad7b0cb4b5456bb9daa16bc76d56b98cc619041d683d1054a5ade1ae96a89bb701240228ddaad6b024406a56b3834636cab58ce99045e3a0ab4ac4352d29231e463879aad5f0acc6f353fd827a4ff42bf566d82c259b2b56c769018d5aae3cc878102755aa62f6967cad4f053c09e56a58096011c70a56a3804a04d2b50c6b90d8a17a42f5856d0ad6129420e569f810602c49b2569d8bda5a6e122820aad330604b4bc4fd0b195a562f485eb0a9a107a463c7630155230e46188c7010522fe45e88bf01055a4e23a843907ed5a460b1834ea7db1ae436393ecacef00fcb3b568f8d721b1c1a7568d9cee382c18a8ea4ad1710fcb44d5a109ed5a1e21c80fd08f213e2b42c8a7256a0daab41c5e900da01ac3074e059cae37240cf81951c0a489c71b559f81fa567ab33c7592ccd518ea3182e2ad030cec165567f88661302b3ec243041559ee7258e43062a37aa70dcecf1db2150470d5679847608a2b3bc11101264d92b3ac44b0b1d59ce3368730a75f10dc9d7475b8eb615fa3fac7f509b559c63ab87d3260959be3168635059d59b60878134acd70e7c95953af847e4ebab34c7fd106904a63cd87770251599e3ce81d8aadf4ca4ab7566583ca081a2a1c4fd0a85598e18186f7069d5986105833b048a181a895c30904d60de262fc4d30996317a833d12b1e8a0664833565f8cca0aaa913c16d260d47de7b891f704ee489ab2ec0f9091d596e079946cacb313f42c85343a6862212b2bc5052a49595629a84830a651e462828790a68f1bac27e9346aca75234395564d89fa533a376c5e30dd915be558856f155158f60b18148ac3f4cdc2c8456faca615baa67c713266e4d222b7d61f156a591c555856f0d761b2427d86b32bf222f445f870f0c9e1c4c44a939b0b1a05dca678aa7286a0e02a67d5f90c9e59422b7d5f9155258f455384fd299e2acc327856f2c99594eb0f95ee8adf587c55a86f30add594637396508adf587c55a8aa9299e2accb1e8aa70dce193cafc856f155659462ba964f8e2658aeb15889a8adf112c55286850b4215bab26c713266e162ab1ecaa92c3e2ad4afc963d0b3e168c5558aa514d6591c9fbc4cb089619bc3278713113a225444f881f27361d4424e93f70b1d592641f864f28f958f6b0f8ab50de257e4b1e9649155e19ac181873b0c7a18dc1bc952507061c7c559864f0e2a227444d8861101e592e2fc86fb07f215cc2b35649ac3e2ad437895a8ac7b1b94b1e56478e7e2acab22c3f9098612dab21c6850c1959064148894ac7f2274412868cac7b56a4557563b8d0a15bab1cc4190dea159a9fdc75927f558de45396358e9e1c4ab19c3110be5587e371866d0e56229c3a78be71566533e1d1873f156a533c33687432c3e2aaab18c5990e4d58be049837ca61717a498552cd8e1e4b32b16c8a92c57)))) (q (q (ReplayFast.packedGroup 6 0x5f8611386f7069a0d5c37e53d38d064f4abefc10f029113b632a86d50be513ae27684eaafbb05ec9b357dbaaa259cabecc2490c2957ae336864d2bd659cabebc24f28515f56341822727a55ef644a86232f79164e0c187310e5e188c31086a10b255f4e963934104b55f46013802b03115f3e3548590ac170b64127960b0505583eb07868eaf9b02a41c88f44ac5f02fc04a962eaf970e4c12782d9258e5f26a1497c78f722282a46d48d26955f16aec93d504f552ee17c8387297557f617c83852bf900260aa8008ab3703f4acd55558bd25552002c047000900562148014a9871414a615669885a59a2be1c2352de15c6e212971aada318bcb6855bb82ae56eaa1ac70f28694ade38492b6addb053cb7655f7a70257dabb6c6e32ed95d360a7974c828701c40a1478b84921e2aad3c4432b4d50963179424af6f1bc4bdb413f82a604fabcec1572f394fa602793e8ac4f0d74b13570f81c65c3ab7fc0e72dfd5c562189714ae03054cb8047e1845a1f82ad7c1552b5d559606e9564af831b94a3457ab8952506aad9c4372f551b7622095b2874b0e9436e572582e25c92bb5c4572ed5553e098954e8643090c19056fb848a5beaa97c22d2a5d5ab632694769cc718bc73146ed8cea1bb2300c4430c01072637b81c8aabf0374aaf552d848254b2aa3c0e32a8d550e0779542a9db193ca7655138c9e544a43dc6e910f521ae0a6886a90d31ba44344851807e21423ded6ad0f792a862b78aa0aeb703c4bad570781225c1ab5ac0f12d6956a637795a8ac271984b09548988625222997c431265d4c660209318af1f0c04bc757bf84220d32bded2e906d15eee0c0858eaf73185c30d955aaf6f19fcad485610c114ef6953822727795ed61238614af6710bc077874caf6303f406045198a3214b4365413f8a82043409f575b8122557434480d0802b012c2a08005802a0014001975aaf5f011c0a98758af5b078c0fe57ab8c061072bd4c0f709525132bd3c68909755e960af8758af4700ec3fd875900160fbabd0c0fb2ee15e7e07a946c9043208426d579d862a04babcdc0fd08fa55aabccd4810c155e5e0d88ef8af2b18b431e82a48047008c1fb479f8f861e7a05ec0fd01794bbe12392eeaf27028404f8648af23040427c578f85fe00c2278c0f709e1530eacb8531298615b29f4c16327d159a6b3483eea95f1c3ca57578d85fe0c049c4578b81ea332abc4c44708c95e1e9ac8690ac4f0becb1355a188661072168c07b2b410b26168863d05910aee33882ba98d31a14343867f18d15e162f1866b26fd1b7699586dd0c6a1c9abc1c25d05d659bc1545781915e1cc2bbfc68704ce0f541675767aece1222bbec6f90ad95dee1c68ad48beb2274a0285f4aef319342f8577781e65132bbac35d264d5dce07c977181264bd2bb7c64f2bb15db63679652aed702d4bb4c26301454a46810929909324a42bb3c66525ea122a0d6c109035955ee0a6957aaecb15840a457638d5a14d205ec47901795d861838120aebf106cb89841eaafb047cabe575d810e0374056428d851a1922badc787027d5d660f18214aeaf00ec21593b2aeab10d4041570f811a5c3aba9c5c703c15d4621984a708355b2607e96c8ae9f12a407b80d2ae9b064c0d781d6ae97173c0f0574988f20fdaba3c4a701a50ab618a96ec85470a8c31a82acaa9f0094010801b0056553aba2c4bf08115d0e37b8610ae8305c4b8155f7805608a418395f6acd359a42bf41298252075ab9fd3ef03b15cf607c973b890602eab9cc0f901755cde07c92f4ae6b11e427857338de2168cb735731884e1012a04c24901051f4e3e98788835b05340d69408ae5f573c0a4572d886a106a0edc79b03b55cae04880f101755ca61229300ae4f144c292957092ab255c4aa8082ae4b10fc2ec8586ae47006c0108082ae43006400f8082aae71d8cab9571fab9e5bdab8ec3e307ed5c6e02583db28f15c6622097178ba213e2190c32104155c561f092c108365c4e3408606ab5b0554ad64097812a025c32457118aa25c22004c03703b61e6c3ce87770eb20024095566584725992b87c49901911d9e01b8766ae1b00dc0ac842f0ecd5c2e56b8ac307122ca2b84c16728195c1e07892f4ae0b14142b85703807a03e404144a3894612ac3245585887e5612402c42507b610141f787e910095b9e342873aab1312e422984b72b2a1a24b7343af875e562215fc2bf05861922b80c54102795bfe13b80aeadfb00bc20a8228adf710f430a56f98b7a0782b7bc1670aa20522b7ac0492de71d5cb78c7d306b520c60ac812b106215fab77c55b02360522a15c4af28555bb611a835aadd712cc20d56e58452009c06856db896651320d6c1ad0255001640393b3000a1012b33c0eb2ccd5b6621884b329114bbe08192eeadaf00ec21693b29df30234063487590ea3be40cb8f02ad8b5b640d181971b695a7e2a08e1c9d3b02649b24e638c825a7a6f7cdef1cc63a7418b8df49bc7037c6f156b988465b2c96c569f8556555c15455d18d8a1ac41f58534a9b30534a04c10902754b66765842b1da91f96a048e7683f7004c0fd47e1862e54ba3b3d3b30ef604aa1cec3ad04e21c44b5c92d9262a53643b396c52dae5a7c752815b1d7e3a6471f823701d65b6c70e96e5073a1f943f087c30f360b8cae882af1bce5ba607896e78122) (ReplayFast.packedGroup 6 0x5982ca3d405301565161c3838b17f15066a0c91d8b10b1bbcc4246279076210443f93d90c4e0dbaca1c66108fd216e9b8885ab28332245ef8d6103a203147f2447f875611fac9fc64d2c1b6474b06993ab27b211c2d8593b8cde132c34659398cd61a321b1c363263561d62ce9874a673194499c584d8cde132cc2658958ad210ccc4a59018dea6402c9bd4010e2564d61f083f6a5634ad49b892b0b2671de4abd59318d4a4f02c97c66d0d19303e3288c0eb25b05cc1eb53fd82a64ff2099c6df0a5e14cc1fa8132b257068481952b1a5621642c94c1e52d3561b632d986cb24f18ec24859258e1219ec12b88268b131a942c4870904a6194c413592382f22f02c90c1d109a616d2c8fc3eb0ae614bac8ec6d10df5347626584d31a3932762698c9c857b1c2c15e57e58da25f92c8dc43b0a6d04ce0998082afe30974bf8591987d614dac8bc6d10cae17cac8ad3710b1d2fd6c8a8bf5070e2a62c8ac38507162b1ac89c25d05496446344849ea88315d42d84593a8824ae42c9590f997e0ea4612590da7b222bc3ee883f09fa4d2c3108590b21715ac37a932eb2134cbc29a59078a0a1604b1c59058d4a1642c81c181302d18960c08624b20310642b858ff8cf24d2a14ac6f50d06181a143c287052a1922c7ec66d0cf22e9ac7dcb7929ae2e0ac7cc39131ef093c16c982ab1eb5ee4a4642bd8d120af2c79c181177563c61c5982ab1df4d04a5458ed8faa0da2c00d8010c11228e34388a2b1d701dc17a441388260fa218ec31d11356326c649672aa03226c44a887f27365402111c2650445609e3ef8370ac2b5854b5653618e12094c433c447304d13d643384f526c163a63369360b13b1c1c39588a9313a229ac16c38b04a6194cc1658e7a57259cac72c551069d638e32682d9293e50a63da9428b0e71bdcc39573981265ce2c70c2f9063d637e1da96728f9307e4a4f87c9063d63761db95fcb1b71b8caadc3b50cf6095caad568582f20edcb42934ab1b313d42c658d78ca6194460458d590fe20ec2c558d38c8e0b3a42bc7050bc619cc42b57fb85b219c4bfd868eb1a30dbcc67d2e9109d633617d835d06991f660c18709195e610431287d8b197610cc2f58c9914e4ad4afe537f8cfa111c9bf586b889661aa9f7d3ef0281631e31e82a8844308841a658c585d60a9ac61c6790e55630695a836eb17f19cc2fe53a9871a094c32e93a8b17b0ed4a8358bb914a045c1af834eb1731bccc5bc39f2eea5264c5ad2b33167045cab4587180fa0d7cc385671846e59c2c58c25d05d65fd2c57c64d104d487e1d9921eb15b0eccbe258ab81e6034ac54c23b05e95586a8987129ab71ac498c83329a7b34f46ad84c71b3932b66568ca299870c14ab04cad9986131c65658a78de21b2a191c3230d956296020803f06715f7e0b097de9feb464487381b51fe9628e1369362b1430e0435e873ab13f060c3cb858cb13b21fc9b89500b13752b44335899847208a2c4bc66d0c9e5232c4ac56b0ad2142c20e53a58e1a1a1c9d2589386ee1922c48d00d21f606d48df588f88a61232c46c21130c16076265866f3039622ebc9982eb113069478c588781361302c42c67f0c090af6331839d0579620e4128848b1031bc42b3587f81e6332a094c19302513de67bc91bd033e427a286c1470a1a0482c3ec6f70699357e2f18d5eb0f71be4a1a5879ae0e12eac3bc097017d61d627185deb05b60b41b758738d0218129e9c18302f22c62111c22327a561c60a4834eb0df066479e586d888e209ac35c67d104d61a602880530c11619e32382a68f5708543d58786b0cb19ac347586382ee4f0ac30c66b0dca17ea0ebd3f103ad04a608581550251617e37286fc98af313462794d718ad4e3e181938eb0bb131cbc4585b8dca17e2c2cc66f3091615e0ca8874b0ab5e143d858538126063ac28c22706990d4637b822706a12166ac697e7254d1ee603f807d0c2909fe32985f310b21fcc3dc887104fe188c347584f8ca607e4af385f30d462152c26c64d0d19612e3f88788b093131c3465847ad5a210e421868c8c4b1644312887eb08b06045e2584384220d5c1a658418e1220ec420887f27b2189c1b8583f8b425b9ac1ec6330c8e0aaac10c453304160ee020803d054560e6ad4860ab06f1a1c306583582f2060c58b583389c660c6229848eb05f55f40c8582d8d4e209ac15c0a90cbe0a0ac14d0951ede067c8d858278cbe209ac12c1a523610f8e1f1845cb047112c2c853398cde4ce2c10c4e309794e2e342938aa71f4e3c1c0581f88e21214324581d904a1a42c0dd141234e06547b255e78c9a579ac0cc1a103463c42c0bc4490b21605604b80bab0271da4bd9536f874e4dbac08c0fb0181603e316863b091160366a18c7cb0170facb5658098ce21a3ac03d003236206d4879536b80524daac02c065101a136ac01d19920fe064c89c580180a6105c01857ff847a08a299ed33d0b215ff607e9770aff7210ca4f57f9905221b2a3ac63d0c82191ca3a57f782ce0522bfac2272b8953d637b94f4afe70aa4b9582c8afe30aa4b95849eafdf0b2c9e282d2afdb0c24be88380afd74b1431e860ca8e71b9433585fb28e61bf2315c4490c56209c9ec883d112551ee9b084fd28f6229abf4c093017d5f9e12484370c29527612f949cafcb501441285f304ea1a3abf1c1650291)) (q (ReplayFast.packedGroup 6 0x7e40758c3d02720e7468c8b351b5e0be432a8715063a227444d8127280a203c97f85f1085a1c0274ed50514be296c35c86c71cbe0d3c7648be1037206cc6f38e3f022e3a72a82c3cd2a09680e07982ceaa0b072cd008641258a34642f486b90d8e182c75f9505073a30f41c2834d1ab6333aa82d5051b5d68066d285e90c8218bc1ae860b2d52333c73b8e5f03f20f141e799ff854a30f2b57d6af1d0567f6189831523e967ee21f84f6b1c7093cc7159f981ca05540cf81d4b17f15b41fc98be831b10fc0c659f78c9e4ddac5fd3c726d262facfac8fb0722269acf0c50527250c7618e8714a5ab330c96a49d389fa52aa4e7c65b0d9e272eb1f9446936367844de874333ea013402989cb33c226f44e789d313621734949d29d2046126494949d389c612e24e7c9cf33c226f44e58053009a67e44e999f7135a4de44dc59f9b3c21d044de57bf8d9e5efacfbc9b10bae12e2cfad9e10bae26f2cf0c5ad00da01a42c389cb0df26782cf9c68508a61302cf8c4c53279678628299e0b27b64f4cf7d3710e9e4f0434d94469397272c2e0993f80da01a42c349cb93962704c9f89b10ae6168ccc789d2b3db0f1c1a559eb8dca1beacf4c6792be164fe4e085c1137a15cccf489d333ce2b64c9f89cab3d327042b9998f1395679e33f86ef30d1679621a843f096d678e1ca99c0ae530104b944013825a004c0ff59e1809e014c2b85451a8a20322cefc86915b1677633293b8b3b71be418286cab3b30afc665444d889a1642baac0532ea9675e229847907c212eaceac45307e6104ace9c6630e4d4ef61818227278653d49de834d30d70594a0656058e0e5814352986ab3a30e7c26692b3258a0444ab459cf823a0622ce6c45309c612eace5c67b0e5966fecdf883f32b567269cd86a52691671e0bb84f4b38b19741cb87149b430e3c6d059c3a6e259d2c86c19f1ed1538e068946d29c54ac60d8900e86e313f4c8692b106e2229c311934ab04713f4c11487ba6d221eac76c2f90dae63b2cdec2d505911f6e1c787db113a66f4cd254b5870e0604a5a58af8bc262bacc4c5a3306d1f563ea836eaab3095ccc4472d8e5a670c34e9558b3874d2c34b872cb383193c38a59bf871a197412987dd113e060438a869d06dd66f634e8714a7af09749eb59bb848a0822cdcc30904d60e02cdbc3030dbe0d741cf8332b36b59b41a756578db6595acd9c3a32c2566c63369652a7af1a1c9eb58f5812600c2a56d4ad0b1d5ef616582ef028a0d841a548afa7b222bc39547df8d521a841da87df25ed5ee6bdc98f52f7a1c52cd7c6df008200fc19b4607a6321824cc18606b35b1b7c30686372c01559e7f081c121b154be0f195672a5d66ae02493e68f2b1c243ca593f8dca64fac1ec1830f261aa42c657cfb07a1232657c4fd030616423cac183089661043ed883d2f9e32ba0e3c1830896071c3ca9371256a164435492f6ac231b9c20186752c214be637392f8b35303bcc0259a780f20342cd2c17906dd592e372964ab34742dc0cf8f8eb3430e7c1bf599f8c8e122244bc89727bd6676a358718b33719c416c935a912f225ca54549783a2525acccc1630ad5345668a868eb32f0fe44345995876a2d7acc9c3b52bd5664611a84ecade35bc43c45495a7365252cc7c6e32be654c4c8e598da4ee06e4811598b83024d9acc4c3b306d9661e1da873083931064c80949b0392051c9c455498e621cbc3119548b083095cc35548db0821642351c38f02f252343519484b30b1aa41b85843a7364ba495b45fb9136203c44e88610dca1b3435a86ad0bf6610c37e5983886e091430a598184ce5fd2c28c6b50d5a6142cbec04b009262facbbc8610bf165cea4c863d0e755efe372864f2c9d554632798612c821c4aa2acb5f05b22d2aa17c6e32aa257ca68ac0ef2ce1344ebdf98609a2357cc26992e69a071a1425b4cf9886a107a56ccad919f1339e9cc979099b7515411b86fc95b3339c68a86e332fa340c56c8cdb0892344433699769a17196c3508697285e4f02678c847108a4dc495793c10d421cba5c1c6d727ed2b66cbe8d0317062b640c581d102f6339c68a86e319e2344c36794ee99e31664b0983cd2249339e5c18ad902f6339c41f889f1a1665ca673c58f0b1a112c27e8ce72e6633c2a3ec84b26ce539c398883f0d2e185ca3e597f81320642cbecad90e86344c68887411a2a57cc453937117065f7467c540988825022cbdc4cb0c9e16c444b8712b2f3112c33c947ab2ef1944269872b1156229c456881526e21d44233858f0b6a065456c5975898e45a2685d4a91a1565ce39f8d12b2e3146c249596f8706584acb6c69b0e254f9e11693e6ab331e143d49598b2d7021c0635969852e5e82ba6c2912cc93be60da80df2e9a4fc477c5493a9265f021d3c3a73291659e0b49306b2cb20f440a8468b2c702fcbf4826d06fd658601280770269657e44e9446a967099ca59595d89fa4d22a00c4ed280252a2cadc181266565660c09674b2af0fac0918536a65b4cb409759558a62141c1fb595382121d9aca8c449104d164e1db85929ab71b1c6ad5825833e6092bf6c26b2fd9050e0348142b20f1674c8358bf8dd262faa4fc659293d0c860f48320a8df1b44a3756f580725bd2ca7c2eb3225653603c8614b297112423348558cb2527c0fc8854b293198c956566183d2) (q (ReplayFast.packedGroup 6 0x38d46da8e311c1e10a401a80dd02a615043ad85ad03c1281e0228ecd1b923b5c70b803501ba10a40dd8153289e5c024dac62f0c7e17ac1fb848f02023b3c2f48143265e010c9f4973b01065a8471b8ecd1dae385c2a09563140e06044da4ecf80861b142f5807f00fa01a403b8171344a0fda0a1c0c30c6e18fc2f58143097610e408083f71d9e05c4d1b4ecf818618fc31b814309760404ba984c0828718fc02186b90c5e17a42f5805308624b04a1883f7091e138c27284a503c205c40a145c39d9e3b2c07c85c30b7a120cd0945c381f266842e19a32b46f010c362807d00d26896099973ab34303e436286b10a6605a4ba4c5c903c15cee36286b107ea14cc0b497230269558e32086c733413b3e76595631dba146c88e8ee29aa717ac21c97489a9f6894b9d8edd01863b2c31b863f0bd25a4c25e932f1a9e3b4c24c8ece9a9f3b2c28d85e9265e1b1435c8567346a386c765851b0d8a1ae42f4932f0ace353c2f58ee3087a5b4c6a985f18daa19542f85a3582c65032b9dda251cb553162f5809309065314b9d58f5809e045cc7a5a2bad26395ad12da251d961b143589a2b2d2614cc72b85bf020268ce0b881e0b45768acd18c18b0c821b1c1e68378b45f03e40f05a2b9d9668ac28d8e56b45768947659a2b345b397c88ec6c50bd61ac421e911cb4573b2c72a9a251bd636dc0d28e4f1cae68ac729842f1bd605640718e5f1bd600dc2f493850c1e519c11f82451c8a390cb3d8e1f335568ae1fa9a298b76689e392859ab44b3b2c2948e5702d24c1cce8818aaac714a476e40abaac602aad11c6b90d8a013c029856cb443043409e54fb809a53ead0fc16d087e161a765c5e90c163b2ad0ec10f26c9686e244972b0975686608796f6b42f11f4bd85a158d8a1ac42975a1381820e742cd45f583e217d2d01c0f303c15a4631b86412702680c35c86c72d220782c7ac5ed0bd600f4c7a5a1184760b049c05a0f82ce15442c35a0d84fa2a1ad05c8870df50ab60ab82acb4131ae436383548e031b1c3588701066a555ad03c7cb06b502e604880b8b4033a9473b83111d7d67fe31b8641059e4bfabe0c0df01d6377261cc66d0ce630e26e9d7c1035e06c46e9599d83264ed2ca2c04d00a20b4ac67c68f26b267026adc6370c821b1c3588d5b06660f0c1655845b35e26a2be0ce11037637629e9d3d3308a2a0a64dcd1b19a2326c1c78aca9a375f041ca83871a355f0659b838915bd56eeadd8a9cadbb1674b68d66d274154f6a9e8edaad2717acb4945f58caa1b542fa94a8863b369418e8cceab7756ec68d839715bd56ee1c6838b166d51aea4f98cf2bf9299e533940b833e06546f441c3848e070a1e1c5ed07854b262f48249257d4476b2a83f69ccf51acbe04e1f9b6e391c13b8e429bab667437e4cc99c1e37540da8e1e989308fc1144c05a93e1fcc44d92c694cf44746f5420584764e02058c0410d8e1ac419a810f26ca18bc2f595e101624b22093ca67262a049c18686b90d8e0d3c1a6833b2cda5a32093d31514ce4fb435c86c7040a30141d58acb024e0f2472f834f28165b72093c5ed180a0e7410283ab041a39dc5fc81270c6e190474c82d904ee31246e89707059d30161028cc9024e18dc3208cd1075230fc1e58e9905b2323416582cf26325c1c73b82771ba108165338cc90d721b1c2f485ed0d6230146688333328a08147338cc90c824b1468d8ebf14ce4fb4b6895bab28b299cc9bc6c70d7264da602cebf0c824b1453386b90d8e0e7460299379ab60d32602c39d193665145654a67999217a41ae96a90c1639dc5338cd1073a2fe41e38ebf04ea0f4474c4a67878e17a4305835d2d5239dc6648641258a3afca958a6707a24bcc7648e991c7e09d41b38c0494cf3afc320862f073a0aac5338d1b2cee56ee76483671c7d524e18a95baa81717b42f58193033e38fc6e88093022e00f40184cc999921c442f4860b0e8a3b6c2e68ee099931c4409385e90ae6502c1f58cc906ae182c3a294930bd664dc03d83f70b2a3b82c9bd9ff326e382acffc6c50d62048ccff85950a65524e32785e916622cac3679492b3ff680471f956b1ba206940cf99feb403066c0c999ff9d7e0f1472f4cc9b3fe502c1f585730e22049c36285e90bda17ac358860b0e8a64dc2998cc90b2a680410559378a523b82664c64f2d1a332436a85f1b26e17c2d02c3a9041167fea0585730e221b1436385ed0bd61ac43a299ff066e0cd429983a90b2a0824d00c08107ed67fea0596798a5254162f4860b1dc1502e38887450bd2182c2b986c50d6214bc2dd8ee2a5ff08fc9c04e9d80f601e430747c38cd61b549ad47018bda0a441e1c24104110c760fc8c3c85db1b1435881f7887614ca093cda50c8218bc2f69505024e4b1468c931503ee0bb41af835d063a082ccff42ed9d7e0bb46678385071230f41ce8dae85db0c3472f8ea51d32056c11b80eb260a1f443e182e907162cd20fbc1f70c82049c9628d191b4a1b1c2f686b105da0bac1048c3d063a0ccc6678385281507de3208127258a34646d285e90d721b1c2f681f7187a0c74b3c834c863b0d5c1ae8ccf0da20e1417c885483ef4c543208127258a346435c839d05e236bc9c098cd199e0e2475f41278bd2182c1c18da514b229742f48dab0d8e3a741ab835d34020f0cb548ccf0dca1b4473b81f71d32) (ReplayFast.packedGroup 6 0x1ea67528237046a3a643d48e768013382405880e51d965414b49953d1c1e14a40048e0a9c1f02c4765819f0a52382a704c0b11d965414b4996ba9bf759e47654df9846608dc73b96bd1d49378e12493b69b8b12542d54dbd9c6e065c75a4dbb809e68723e4c6d90f91356e21784db27ca15fa3cfc79f05c5354e07580e51b75281e2a0875a8efb012c0248e7e8c1f057419ac15b1d4508f611593810fc907de0768de282873b6cb4f8ed081633b2c11e8143066a03cc05885db1c1102c61e68ecf01e6013435c86370c7e1b14363862f0bd217ac35881e10bba17241ea83d303ee12dc21892c107ee15ac299848f2dba5c1c058833283ef18fc320862f2aba035c069848f0552356c012813503ed0cd611e8143262a3b2c1e685d507a60f5429486c70d620cd43be8def0c1e382a3bec5ed2992082a307cebf1d32190431782a51cee5c1c13a8dd1034a2a1a0a1d3150286379a176c10d27f908f67658e5f087a070c9649a2b1d96050c6ec82ed1cbe10f42f4860f1c96394c6f581570bd610f41fb804d008618fc31785ed047e09147228e432cf608f472a851b091e02440188107025a5f0c3be423d8092391c0778deb006e15cc217911d047a4f9a3dfda1134111ea629487008b87092498d423d8bda09c4cdd8e1e83eb09dc3df41439d96050c0fa85c304791d8632698468b8717a47658495265e170c30585f59daa126476845c39d9610e42ee8101092a13da11ec5e9092a4cbc2f58e510932394c72d84392d26354c1fb8db708be5d743b28779047a148c72a87a91b6e037401a80450186397c0e199ff1c8e3914159822f042a37a40f18e4b2d7a390a11ec6c50d6237ac299957b0b7e683c70841f582863b2c0fa823d1ca2170c2f5843107ee17a4960932f018618dc31f84bd0ac238442fa84831cad17d622f863f0c5e36dc247975d0a521d94c998dea8b8739442f4932f094a396a11ececb1c1e030c76580430d7218dc31f86c50d8e1afc2f486b10bea1d84029932f258208f425e96950ac244742e147618c7e18dc06184bb1d9617d421e85e90c1e030c31b8641048e08fc7448e7f059a0acc55245f5818617d411e8ed08beb030c76880430d7218dc31f86c50d8e1afc2f485eb0d62014c9978431258212f41fb96950ac259542e1da31286d08f631b863f0bd24cbc25e92c10bd610c41fb859d0c5e14a4b2e8e0883eb050c76581f5140e170c76a86c50bd61ac421c969307ee117c6de975d2aca1d943b087790ed2557c11e85f50a6637e46e28e871bf63a7c380979d1cd137e608085d90772049c27b97332e4917d66de85eb08720fdc22f975d0ec21da4aaf956502025a4c35c86370bea0ee4093873b0b8e38222fac23d0bea3a7c6e2c3cf1d0d17d62918dbd0bd610e41fb845f2eba1d9406e803507f2010c6e293e90be93716022822b1bd23b0a11ecdbd0bd610e41fb845f2eba1d843b4955f055e1d943bc80dd006a011406185e90bda5abc114823d047208ac7528e771bd25e7476d85231c1517d621c96a10bd60fdc6a981012d2618bc70498330b8e17d26decd531ba1353e0a699528ee31eb43b845c387f210f46a780dd01c2170c6a981c31b75353e2f5843d07ee117c1fc8d4f0eca5d7470785c38bd610f41fb80c30c6e18fc25d8dc509063b3c46a9703048e08fc2e18e8d05663a026a7c3f90186353c6fc8dbd010e170c707d693020217747044dbd81860fe46fc8d4f0bd610f41fb845f008a032c3b58763015a170c6a98779087a17a43079467045609146de8db900725e746f48db30a46371a704cecf03c1170e2f5843d07ee18dc31f86410976371424188d51d9e2a942e197029bf310f40e14d4f887a070c6a782af25fe39e415a8e7c9a9f0acc15c8d4e9bd310a4bd24d4f887a17a49c28e86940f17a42f58e530872354c1fb8db708be021c06e80ad0ec21da406582af1cbe4bfc72282b3270a391a0fac3f90286030c31b863f098612ec0fa8ecb1cae17ac57c8e5f087a353a0fac63f07f218dc06184c30976050c76581f5140e3b7476780f92e9137062cf81e0940f120c57085d515ee134c57d41f5828668c40fa45f59c362bca0fac63f07f218dc06184c309763b2c46a80430c5e50c450381f5091e07da0facecb07f218fc31b80c3098612ec46a80432862281c35c86c50d621b1c35f94370bea2a3408380e3008a146c0fa8dc71db2058c2f696f90b7a532407f82091d2209dc73941f59d96058c57c85eb03ea5be403d8d4fada617c457e41f5951a2be42f68e092e1a08ac0fa82091ce9281e1fc86b90d8a148c087856d15e614a476b85411c2d26d61c687148beb18fc31b84bb15f20e7457e86d50caa17d41c1954b0e2917d61ce8afd15f2190431785f5055507de36285eb0d6207dc1fb45c3847e0b320a1cecb1a9e050c2e18e570a3614a4d1645c39b6e299c176c5291cad050e6a78ecb0b86050c29482ed079a26d40cd81991b8126d66d9819d1bf10bb66da8ecb028614a46f481a5079a38aa0a1c0c3008617a40a1932f136a01b4211843d08760bb4a188107021e281c2d685c91c3638ec76b8e1703764ff2503c08107a60f54b4896b1140e38da4dac1430c7e18bc2f583f7091e04044da85d909ed26d6317863f0bd60fdc24781011d9e17a40a1932f0d8a011406180430d6214cc4da806b045650c4083810f140e))))) (q (q (q (ReplayFast.packedGroup 6 0x542435a86c9079614d416785873312034a760c01b0032062275ac8e504ce006c00c818906f93abe1d08e3691cb394c3a086cf11ca01c403781e10e2200f400d8019008201cc03a89bb030e05e41c78ea31d5e267c1d882f904ba228cc6280d30c966624a428615029243340db91289d5f01c4037874103c2239400c801b030e26ec0bc8e53071e3a8c75786c9078e66ba757c6df0e8201c401f801b008601d429a85870de253e4b7b97749d4700fc01e91b69ca7394c3a0873f1471394e038806f007e00f400d80750b5a078439f88fb03a23a8c2c38149142215d482d8f3b237a43640cc81c12246394c7f04ea391f60744038806f0b5a078400d801900ea66244ff8a210312295427b84cb02f6448274fc5870a693a5e0d981b120113a4e4d589b3098a66244d74e91a79a18a4c1e4e8d83764372744d17b062e467a743c6c90a6d3a063648534912f225c4df4e7fa2363f6c86a4913830205ec4894e7da0ba61bc8924e798302240a73acf0320a6065481e4e7382b64222737c27d12b539a632a865d12d5396e36796509ca7006ca8d40ab810e0374055996a9ca31854ac64e45a93e0e14a144e438152240a71dd48f0a6938de175983a9c67176c8b64e2b807e010c2c0853092834e5c4a0894d0df200fc02185810a0a14d42b386df07f2243c49d88690712590499a4e1f85f60d74cd74e17875a385a70dc6df05f6629270bc25d0cc65a72708c051009a191c31d82d29c1f03d4c544dfb81ee37ea704c04921ca56ac9d791108f3f1e7c0ec4e03886264d26fdc433094e13ca6eec07900fa5a8c97a4dd981c65d5a6e4c1af029e5aaa6a9c5130a4a1b2a1e7c3cf1bba354c56f86e31bb22b446e48acf0e564f1c33d8ad9272e2a826eec8a70e9e52a456b4dd9879e354c56f86cd268e2b4a6e6c289294137266a98adf0cf21b8c39588a70db61d3c56b94a915b936ee18a90989aa72b6c1b18ad50d9a1b6c56b8add0caa5944a548ad1113a2094c9d9733159d0f3e36d8adc86c70d8c1e2c74115bd0d8e36f8ab70d9a1b6c56b8add15b60ca633686550dc64eac455976d285e5014b1941dba506126493f41c3ad1e076c19481c306c60e741e285d308fa166a1e2c363065200241f586c50c8218bc35883c5079e0a94b5e853686c70ca40b781db0386036c00483eb0d8a1ac497a97b1003e009423e85370a5e04d421f836283b7076c6a987e58fca00226a9c1db0652036c00483eb0d8a1ac429a81712e95076e19481c31aa618bc31f800907d6036c0ed8025017612240b4859503c10f2639d874483b705a436385ed0d62076c09a8dbb2a5a0f241994d538652070c6a981db079e36eeb6a8ddd01c63a326a9d6bd0652070c06d8641004a0f141e7888a865302c435c86c70652354c05881c3004a5b2472b4d538162070c0ed8dd901c237223f2c3eb0d621f922dfc4a50f550ca672980e301de37647239a1106a9076e01e85ed0bd653ea0e1c3290b7e076c0e180e70162391c06d87e10f41070eb478d53038602c41e78e5e90671ae436288330ad9354e19480e701d202c472981f71d19076e19481db01d202c472980e707aa3a320edc5bf01b610fc27b8d530652039c06e81db1bb9354e0fb843f0b7e0ca406e80b101b637646a984a909ed354e0588e5a8b7f0ca40588d531b7617642df8e5a9b7703a405885db1ca5354e1948d5301ce02c46dd8dc99c8e070c72f4dbb80120fac36286b10ba614ba6a9c32901d202c47298d530b7a3b4a6a9c00907d66852419c4332d411f860b481e08f4357440044329816236dc6e687a1065216f46e447bf8a8259a23d0c16f2d1d0ca60588db701b607820fbc3cf2d1d02c6072832901625b0c0e18dd081735d1443540b1865203b432086c70bda1ac401e952d016207dc05c8e6f009a0244d088eaf1d021e843f08e3306fe1efc6dd83391c063b0418b836703662d8a3f0c5ed2a5a39bcb3b8e030fc209c4bd047bf81620ca43df81f68f4303b405885ed065254b473781f734223a040f180910f42016c06d95b686b71e8c3e6835a8163037c05883290386379a3f2c6c50a6d02c6048832901624f123d5c5e90bd65682058c3290162070e22081c28f530f6c202460f8f5604ea194c0eb01da5f046a98e8d01225b2474941db89523a5a0e2d3b30f0e5362004d3151d96002428d8ee0816312a477140099d96002421e85e928ce5b3c7658009087a0712004cedb1bf6183c02f805b0456002476595052d2602c42f696bb1c161ea4b548209061a0ca41388ebf03421f946e8957303b51f966fd8e0b01625414004860f1d965a4cb5d87a92d520ca475f81a10bda17ac241952d07ee5ac421888330682050a3d4c05b01623b2c3f2823d1cee0abc11983411d923a6470e81b7342253646f387871df21dbc71f996b298a3742307c60f1db51d560c98e088c1f02c40ae8ecb2a0a5a4c2f485eb1daa5aec076860f265e10c4960849507ee14ec22f8d5a8c1f02c40ae8ecb2a0a5a4cb5d860f1ba23b54076953d1da2012c01a87550eee0024294875b1c1614ec0a195af02ca041c0a4460f9da2012c0588ecb2a0a5a4c76a80ed2d760574a9e85291c1600dc70740099d965414b49953d016217ac30787a900123b6c76a8dd12d7603b429484831c160fdc01b84311da2012c707c75b0eaa050c3bb98f52b5a38fa704c10b0ecd) (ReplayFast.packedGroup 6 0xce01e804107da2784489827110ae1b7c0198eb5149207e44f989cd070a0d8c1d88f4486c702a447d403390ae1b7c489827113c20fb4019803d008227cc1d885fb06c626fc47289948bf7215c36f891307da01c4037807300ea17ec4ce99bf118517ee2fd803313e6244c13888570dbe27841d883ed0cbe1b34504889525d200f402095fd076e24ac4a088d31432239446f48d3a6f266fc46949418bf616744a0492b936e24aa504d2c70e2a0e344ca49b790ae1b342fd83ed288e2274a0289d30dbe244c4cd949f1415215e4f089b71c3e269c36989e1136e387c4d3803314420fb422489130cbe215c4e689f3803600640c493c290af28844b18a1109fa17ec371807300ea094c17c88571ca2293a4dbc91307da27cc50492c72a2a26741c694df136d28262fd8895255e57cc50e49f38bf61b3c371803f0086511c44d880f0df615cc29a84fb2955258e01f80430a0a160429a491393c2244c4b18e370752286436885fb14422874194899c9227244c2fd896f1d5e38dc4e383830b262512489c5fb07da278422495f3114e4d3c9b8897111f6163c757891293c31d0c01949d58cda1dae224947a87db00cc1f6875d9cf2277a1f6c033007e00f40218e3b0da217842fd86e3011615cc2c083ed110a64721f6c9d70bf61c14957880913b213f49d893c70eba04dc4f082f729e9022e368803f008614c42cb89d913ce274c32a871313ae4ddc44e850513aa218429a99070b3a1ab44f08059b32e159a019c07300ea1854749803313b628ac36885fb0dc600fc021958d13c24f1c45498ef101e279c37d92f90db615cca1089d68067016401985fb1456390c50e4059942a00ce51585fb006601642b9998f1469016636885fb00b227dc045944713a6225450492af272e4f1c518408b8bf600fc02184490dc628e436d853509f61b242828a0928f6525433988852fc228c202cc03f0086112433c937928f628e47698a088067112451586570bc217ec38282af0066311470b8ecb0ae615d42bd857d13e619e426299e91156229c4568815103e209c9b8875125c65e2424d849d01164f042c792e1032a03941f6804b2f2e14043b6876b0e961d643b1825100b127ce01f804313fe27cc769c6db28413b2e70b85fb1456390c76589fc9d9f1c9478f4ecba57a4b2ccf44e179c2e311451586d10bf61b8c01f804300e601d476586111d9e1bec37e857306ae3b4cc2885349da717ec37186c92fc13b3e2fd86e3145601c401f804300ea22344429405292a527c27d8eb50a6a4e5c2c34ecb9c2e17ec5158e43188a3b2c9e0883f115a4f1cac685fb0e523662765c5fb0dc628ac39484fb2b1a3b2c766d3c71b313b2e45588a9280a203c368803f0086527c37d85730a6a3ad636f86db134d22469e18303272e089c37b88909c2f17ec5158e43188a385c4b74e438cae19b475a4e179c2e2952622c5fb14561b44371872900e601d49bc943b269e31149e389fd0c2a390a761d39715b128ae5158e930bf6277c5228ec18cda587275ac4d32c353a4e2fd872912761d12721ca0d29ae36626ead635110d225e3678317062a37522fdc8970bf6390c4f74e79807e00f40218e3a9c8724ec01f803d00861d1471dc5950a6229462eb848a940b01c401f804300ea281249dc071007e00f402180750db61664298853709161414abf45fb912e292c03980750c2a00f4020893b0bf625cc0fc8e431e9d17ee70b85fa927701cc03a861514a2225c52586d11c76221c9b88897144a112449d4a51912e1b94ac68a509c7726a436f803f00861bec37e857306ae14d436498448bf7225c52d8a630d9e01cc03a8a250892511c44d8895101e4e6c71d86152b1a294433585fa9c771b3c01f80430b1613ec3508e3a940b14c4af285369277225c2c78177278639e44e848e583f25f3246cc27923d1225e44b874111ca141449189330e7e253446c8e5a91cb00fc0218a050e82225c47289330a6a1b3436d893b129a1954389889b101e66244918e538aea1b9cc8e4a0591ca1d0403880753312161a472c7410e7e239444b891b126624ec32a94a9113a2094c9d894493871694c1b48e5912e253246cc6550c9e291244bc01b003206244728e53112e00fc02180710b5a01d42c3853100de0784388803d0b36117c46c81d1138628142ba8e69a0b63cec0cc91229387006c0388149007a00fc0e88f131e6e16b400e807502f6446c891912703821694a0b84952dd6447c2a0880491b323b446c86cf0caa594244bc07100de23942d681e11ca600fc021807300ea1414b9988970a6a1ad436695090c2a270c46f88d327ee23d24e1c1d1225205e448989b6912f1a1c378873b0a9a006cb7b857300de0064b9980d30a0a14ec47285ad1ca61c44386803f007a0104021807509ee3ad47608e37112e122c73494810a3a3b0c246862f0c6a59bc99097ef07a20bdc108833113864fac74987190c5222549cd92e91d22669446f4ec38ae61a1c378873b2e661c3400c84450c8e18fcbf7932104220bec74989c3932a271c4e186d72aa13a4e9f58719112a227c9cd8751279a16cc0e888de912f38dc038806f11ca16b40f08e530e2200fc021859b0a6e1b7c44b93eb300d225e4658e93112d3b0634383cb078e127c99383b09d6b099ca75837c91cb1a1c038806f007e006402180750e8223941338eb51d82)) (q (ReplayFast.packedGroup 6 0x27bc4b189730726093c96397c914990aee045801b14b6243c15d96290116296c4768a630c9e1c0c01989930ce2243c037803d008601cc17a89730726093c9638e8524423d54230889c857723b40458a630066264c1d089731282240a00dc2bb2e66006c038814900321bcc181834f078e06249594543807a010447243638c9e62b215dc5b705760b544768033007a006c00c804106c626444e6894d05b20ecc4b882a311f6061c0bc88ed11f625343a083cd1472074488d43638b6e0aec16a890f006601c4037801b003201cc03a864f0e825ccc2a18191078e0f4cc1d83630bf622c446598ad117d16de2db890f00e200fc02080750de660fcb998a350b0e150c5068575213e47f41e3831724a116de4768a550066263415d8685121e01bc00c82b52e6603444a283b3138e18343a09629002e150c4b783c70726400a15dd7330576243c03880750de660fc2a183c707a2161cc1d88090b6e24cc49187bb12112026c1d807100ea161c019898312fa25643ddc5750726488a2dbd83b121e1eec2db8363243d1eee00d92c52ad24aca37fc1b90382433a2dbd83b00e201d42c3890f137626cc1b185752445150e379801b00e205241a786b50d9201c401f804300ea3a7a15dc8ed006601c400d801900ea26444a682bb06ae5ccc50881490de60d3c3a083031472161c5108191139a15d40c18da2857723b452a890f11da253400c803300de03444c886710d0a590c2d085a31472288450884fd0da615d437386ff111a221c442888f0f7620949b888090ea24f042a1854513ce0fe422984bb09861a442db861b036a06dc15d497f862a45e2487c9a511da269c04589a90e821b3c4cf890f12fe26649fb899c92ff022c4d48741133e23b44d386cf134a193cb999651133525d6379940692d72254974836f030228921b1c8ed06c667d44b8436387260d8a4afc19f03263c6a49dc30306a923b639f874311da1c9438f8a0491db022c52586d114b6193401989930ce201cc03a8615007e386c4d488ed12e624ec16a83d10d1e257643887f30be6256e4d5923d062e4232476c03300de0104039827105b207e417a91ea83b7076c80948bd8dbe5802315c7070c55022e045895d074622f4331895e917b256c045895d074601cc03a86150dc6387c45e867b006601bc02082f512ea25fc4b589a3131247841c888ec9313257404588bd0cf6387c371807300ea18541d1895b00de00cc17a897512fe268c4b59229007e00f413e83171dfd25fe01e80410da219348f5960f1ebe48a41888e6e92eb01bc019807305ea387c45e8041148a26944b781f923c60ee44a2495b811625741d1807300ea185470f88bd007a010416a893b12b629144d2896f03f225141dc925704f23d1a4adc08b05aa24ec4ae83a300e601d430a8e1f117a0b644b5895b12ea0ee448449758da21b8c02097db24ae0c448ff495d80e601d404586150dc6387c45e803f008225fc4ba82d505b224ec4b5895d12b61b441da89772fb60c44189906e92ff1b8c45e89c7134a25dc1c388f492eb022c3718e1f117a25d41d6897f137e268c4bb838711d925fe03980750c2a1b8c45e867b007e1b4432695eb0d1e583c1da8871132a1fcc4d585f292eb22f4019806f00e60bd44ba896b332625724bac07300ea185445e8975137e268c1da98c892eb0104af591eb076a07e44ca408b8116295445e803300de01cc4ba82d505ea292404595eb076a58a44e649798cca12324bac08b14aa22f44bc82d912e260ec1d0897492f3022c45e86e312f221b49578a53129925e64bc808b14aa22f433d868e92f3022c52a86510ca6279c4b8983b12c625d64ba89cc92ef0be4aad49758dc60e0c45e808b2ab60be41d489a6917b22f4019808b13220eac70d88bd806626340198975011626444c4870500e201bc03980750cda193445e81f912b2198c45f89d7075a00cc037807500e601c445f866312fe26242f096132d3a25e412682610c5625da4ebc03307060e1cb4e826112ed22f6371808b00662644037803f007a01040218075117a0e0cb09897913ae3bf4834846320d65c5c83649d78066262436c83132bcd22f60458033132201bc020807300ea22f417a83ad0c2a47e245ec033011626443368705117a256449dc3ad307522f6019803d008224ecb0989792f9a22f249dc03312fe262432685e100e201bc0398075074625dc45f82530c5624ec4bc49ab862236ea4cbd8670919258e01e804104c20e84b2f4941a58e5f1cc7c4913876a2502472c3a10545022e388808b11bf1ca43a248cf8d9e1d764db95da811700fc01e8043011614c4528803f0086022c298857312262394cc789de8117022c4b1891311ca193c3368595119e27644eb937d0dd61d4c0c083951356237c4cb408b92261d742ca851d0116277a3aec91311ca00fc02185310ae6663c3ae49b7ac2e2252489d4d5112a4abcaf988e59c3e23944d2896f148a1954489495f84c25a724a0c25733951cb61c6872c91cb1b3c019898d11ca225437192af14a62512495c9ab2c52257a489c033131a58a44e38257076a0e24c7648e58066263402093a9258e271ccdb89a491bf00fc02086df073e4b5a469d3ab11874d04aed446188c2209a45cd2e9255e0edcaa448578cda1a3a2fdc03f007a3a8c7999053007e00f4c2b43ed808e353a1b1c3951171) (q (ReplayFast.packedGroup 6 0x1cca468c8b5255a0e0c46883a31229234637192db12662432109c21311a225ec47048d1842600144958907009a014c4b588f512e220fc44f897312f623fca6a88d092f701a4033804d009e07440f09413282925c64958907000a23d4026805312d625c49b3858f089227ac4b9c3a3255925c6026806900ce013c0bb897103c250524b8c04d009e06bc4b7c1b11f8123d60298505009e23d4224896913625df24b4c18312af1e5c9e648f5935a22260c1989f0f2e539447a4213800a24ac483893713ba28dc026805304263844bd347338dea61a2109ca1700a2261c10993831465084e1dc86510cda112438285e30e6622ac4449925104e28f44de824f074e25a2002c92b08a6014c02684bb0d0218dc334896b09120facbd38907092a001449f894912865044b5640058a760014109898b0c2357cc9e596ac842701b4035861104b622aca0282132d5a290a109c25b114e4ad49b888ab104a2184a02804d0dd2255c50d92b70425255e32694430d1e0acc8124213ad5a2704b2b8744800b01b4035861100a60144026804f131e366452383b9252a409494f9213221e553421380e304260544002490792ae29040348067009a013c0f09413120e0744a0a496b8c5a18cc25d49658372070486b4963829a56424b0c6ad0d6615b24acc541252124ae2d4892a929b440424c9104928b01340278941837206dc7e1492b92560134027891f204644340e0927692670144026804f06960f44164492b80a60134949492389c6512c25c975b2b29246e145829d121f12d42578648866f1b7c19b4909806e03ac0d9999c92070594b77957091f7006499893a291eb0edc35086a914ae1cba403c2fb100d23b600c9408900f1be43c84405a732161a064c76f100e0324008840491cb0f6c21283f09197118cb7f48bf806a03a43ab48b1806a03743a648a18276612c1dd48678df216a42b3481d8dce19bc20185f9103a126a404c34b1ab20d3a3eec42b25011eee01b80351df517ee32686e70aea5832230c66f104a612218cd86130be1bec347992f057708bc217815f01de1d6a15bc4d3279e4e6c422944083b7054c0a89246827b054c09e408b84d2033c051407589a6131c67240738fba4f6441f88a10b22186438c4071822e0d52037c2670595010e331804185460aa40f3820a807f006402793fe807b038c24c80cc806700ec231842b28f1006670f801880373f6415c9186803301bc03a801b01161d0427b8043007a006401f89e30926122c4768a55006626344878a450caa18344a298ad002e271a01fc03f11da19343278a48807f00fc04587410032243c476804113ce276cc9d886f0e9e4b1cbb7892a8083243c369803f01161d0447680330082264451c84cb327621b440c894d29a22882020c66f006601c4037807300ea1c0c389935b113a2094c9d898305b225945178a1512c61784c2089ba807f006c48788ed006627fc4bd89fd0dae19c4327935b05b22584b14891b315a26ba00cc08b0036243c4768033003227fc4bd89fd0dae196c338874113ee007626989ca803300cc00c898d098e19bc47689910cb6243cb1f950a80330adc0458019098e13143a08a34803301bc0198073003a0bd403a801b08be13cc00c80d5007a00fc16c85fb04ee076c777403f8cbe093c037803300e6007417a867d088e01d400d845f09e6243c476803f00823a3c83d91e51d160c6418b886510ce21bc44e86910e2a295215bc01d11da25bc15d897083b700f47ab82b51eed0076045890f11da118452a86d7056e131451a87bb003a167c506943b1439007603780750036117c279808b003200cc06a803d003a010cad4841d03b6118c77a47bb818a251215bc461121e01bc03a801b08be13cc00c803301aa00fc2fd82b71f4e0c5c18a9001078e3fea15bc4610bf623b452a865b121e1b5c381806f00ea006c22f84f30f760ad415b880926fe2254a234809921e00fc7008e8b062e0f2c75647bb91da295432d806f00ea006c22f84f3121e5f144e388f5072a0e8492745fb91da295448786d70e0619f403780750036117c2798019006603540208e6d1fd6511c44e986d056e47ea230c06f00ea006c22f84f3003200cc06a8041098e0aec2308e6d1ce23fac8fd8651056a0adc99c937f10d9118600c806f0066006c06a890f007e00f402084611f4e17ec151909107a20c4484345fb8796427415a907a88c3243c18b831508c248e401e8f6311da0f3447d819f2345118601e8041078e0f4415142bb8ca2243c36b8713098e194433e963e8117006c48788ed011600cc038806f00e601d44c98a6314b6280433887030dae193c15d8a3f09ee132c2fd89ef088e511c44e88250d2211844e88257315e29322fdc8ed0116298c3278033132619c401e80410086576c44e88250d220b5416c89730cca265a2a1c64709190aee0458a5b0036280448782bb113a226c40f880f0a8516de16c97d68a8723b40458a630dae00cc4c9807100de01cc03a85430b2a27bc51284c729a225522a1c08b007e010c7158531142615cc37386fa8577022c52d88ed14c6243c36b99e31205006e04580330036264c15d89d104ae23b4531890f07120be452d864f120625acaec42bb8116006c52d82bb08c3022c019899305aa0b642a18972857723b4045801b14c600cc4c9890f00e201bc03980750576) (ReplayFast.packedGroup 6 0x30843cb8b448a7b643484743a5982230dc1d28c352722545c320826702ee2fa433d853d2cae306229ecc11186e13d461043a5982230dc29e83a498630edc0c1947c9853112432884d31bb2163a17fc2ff041130560f78648982330443a08c2898231cfc61a86cf1866304460c9733182a2d149fb8c2098231cfc61a86cf2ac2302e44d880f25f128a698c833686db095c1da836c8e5f662c41f889f0e5d1e5e1db817b1b421e5c2c98c350706584ccad8c0a8a7b229c9b88c210a7a2d1233bc6cb0a5e181e1f58008874b0e945a2453dafba2a521d2c25b278e2fa471d8c30863b1b9c99f880f1abe17e429e86fa850311fc1d7862d0c0d09ae1d1873f024e0c74a6f82fd272258a4cdb951706ba0934323826b04da0e940f8817713461d0cb0996570a3e04c428b852932c6267c37086f718220a045148d831b222c6463e8c271ada00c426982d9015215d41f48f831eb23e3c21b95a28503112472282811916321415b8c74850311241408c3d1af636ac32f84fd0bc619dc745428188921c1c3288e7105b239e405484d3050261546cd4e71985e0adc60e431d8e7e0c74660812707461d0cb099657198e32ac65c82b7199d304617e8d4b1822194c6a08d4b18c63044736887114b5391659a856f1c8a39e454e4e518892134c7284e6d8da21fcc40785f30dfa07c41ab83329ca305ec0e892e50b1d39165918b3509a62bc26cbd05503463c125f6c65109a61a5218ed6290e7e0e8c5f6831d1b122c641c88e6d1b210c76186873f024e0e8c72287432c26595c6cb8d411aea394415b831c902f205c2334e459ce216641d18d4317da1cfc7228bed03f23946186939104d608341d18d4317da1cfcb1797cd1ca12fb6738873f186e178461383a32722545c6a1824d02ee2fb474785991822195c2248e8b0ce230f2747c12709fa595c60e4e8b8e0e4cf273cc6530e0e093c33882d90d2221bc9b8990510c939c61d18e6fa72218d49564e6db1c66032728ca9d16562cd42b786592ff539165788d411a96318c1c898e29c771a0c133822727862244bf7809905a538de03f94bc9c57194426999389c3f10b41f84e1b918663a270bc2f91975383ec8d85328f7b1be437b92c0800309d40708233056a0b8c00087bc9c13042ca49413f808e04fc214944e9c0303ccb6d4de9900e59b26ecc5b5032a652a1b4c38906d1311633784cb18891876310861d31a931aeb99814893fb52446e447318d2e1a844fe472f8e321c5c30b86970ea5183e6e4872f0e6220fc635400f85f60cca006c22f2b321db4063800d001e183a0ebc0dd03ae26926e4c8ad29fd36ee1d58ac69b47057cb794d778892587ca234d59875a584a6a7c3cd2c25330e16c89ca944b1b6c29a44c18dee1a04c34938329ae089411f81c9144a116ca4d84410c290726a6b9383047e089420c86f70d0261a40e485673202051c0b38a1700321302622c5b131061a32531c65f0f6e20540548d7694b70b64c044a578e0e654222ac45507d1295650983e894a300d401c803b006e41b477e848320d1292e36b8a4a89e710e42794a4f8616285a526c6ed26d250fa399c38f0e65292e01c803707126382524c6a906dd1f4e0de815113d61f4c98249ab856a26aa0c6c15302b240ca00cc0190319291e00c9754948b006496a4a4380325ef20e4c019039104ce00c813294830064c004a3f8032330a51ec01930f513ae00c84ea947300649f44a3780325e3251ac0192f1d28ce00c92ee94630064af04a2f8032528a515c0192aa9289600c943285df00641774a21803250d250ec0192849286e00c943685e700641794a1980324f7250bc0192711285600c936c942700649c64a1180324d92506c0192611282e00c93008063006401840838032020a504c70f0315281e0a98a06940b08bc11b920e88bb09e413a8f488143028422e4a018d8a646400449ff8e1a629a4fed4450b1927de168958493e71a1c33f822893df006421f93da93d7054409d49e78cb25f924c9c671132510160b8840493c704346e449e1809637a21b8c6eb06e1071e1d981c693bf1b3cccd49dd807266aa4edc64d30b12766368961093af1c1cc2047c98cb21f224c5c6451315274638794b2939b01146ec49cb84a639124dac65d1369271e0b181e09383058cb7c49bf8bda676a4dec6d733c51f7e33d87de937708b4a9749b38d9e55424d8c0f72e8d1ea621287a88117116c04549af8582383a4d6c22d2eb126ae06f9796889b13fc22649a98de65dd2209c50b0825269e28599d4934b0374cb5450d860e14324d1c6df2971267e36f94ae933b1b7cb1343338dbe0cca19cc6df0671266e0238e0893331b7ca3747d987661f624cbc7093059265612e97f29327194cb05499184665bd24c7c7072a0126363759486931718d4a3a49898da6613a13fc6d104fd215636c8854930f1b44b0a49838da2579a4bec6e32fb500560a9801492f700ecb8d48a38ca261723b2c25d114502b6197974c806708dcb33401188c65e8c3b280ad000e004401949718dbe0cea495c39707262b2a483d2cd305d0da63a792b505f2576430d836891eb1a1c24f48e186aa0d3408d97e291a319849854005809a014c49584b9000a169a399c1792ab1084e9928d52800b241c0268053125625ac0028213125e245c371873312a223444974733a69e4f1c39589430cd2)))) (q (q (ReplayFast.packedGroup 6 0x2dcc5b1838d2369427e3b39033036e4282797cbd52f7e2f4273fcf2f1cfd3a1e35a8e869ff710fc07e91f109ed3fae31a999e9f7b182c87191aa9f4f1bcc4044f83862207ea508c1211421016e02d80ed01be3e0c7fd8feb1f7a3e9c18b909ea42321cc78d858687db2f1c30583eca3f747ec7ea5203837a4462876d2030f361ddcabd95ad21990356078809101a904beabd812e9f6b011c7da50bf83da00c21f6d313263e0fb225ec685097a12e422c841e9f8f00ec07690ec9f6703ac07692309f2f03ac7cb4f8381da3e0a7d8cfb91f6139fe73f8fb31f8e070485f50e181de48e25e3d2111f2d261e5d786e7130e2f1a7dcc1af036e4562097d0e1025d3ec67d98fb903723ec2815c1552055473e8e791d2a4933824894517b846608dc8bd521181de48428f8d7330b0d47ae119823723d647c2923d1eb22f9473e1f68427239d490e2f686caa3d70cec862517d846a47aa876c42b27f522c645887692abd3ed602480451f69438e11a9184a1c3438c870831721d93a267448313062a45f2846d08d046a41ba871c313062a438a91fc0372d8139ce7a48e72a47303b48ce50d182ae05540a690d0a44710ac1f84ea3809a3a8a008c15b00213cbe7d98fb9037206dc7d840238a6e383c01180828d2b1a5407280ed1ead1a5679780e92329037634a8fd901ba3cba8d1d2231dce48e25c5c4d309962e2a7efd1a31fbd3b9e07480e31dcd48e679c80dd1fbd488e07280ed01be3bba8d1c965237540b60da8ff8a057056c0a7902a9fef013407880829f2f551caa18ff69dd740b48d18f96817b10e405e469581ca037c77546938886161a30bc6950c2e1a4a90fc64f0d9e487c34a52218c9e1b3cc67521fa6b21c5205ec0fd0179486664182d91859484e99a86d52a95436682c902f036a3e9a6ecc15521b1318613494390599317e62f8dd918c148460708fdea41f184ccf38082a41b014c2188082a36f06dc9da5107a1623e248839271036e46da901c15503a947de94f85af254542ae02891f6a14f03ac81a906f214e42ac0a7823312f53eee0228fbaa3fb03840738ee681ab53e406a4a07808e281a8fdc1b5222147de51a803103ca0ce286cc159029a4362818c14f02ba40c2816c1b5037240b28f9c1b71f89479e0da81b921fd02f6b9080bca3cb17b43638209066d46de0aa932d33f1468e0db8fa09f3b0ac415a8f9ca34303f427c519fab3e5a1c21f85348fa704343e947fd8de60bec1a643eda0c20fb486f4755878e0d3a005c1552b5a1d543bd800b0ffa0fba8c6c4350aaa059c2c351878d861adc1a7517f8b5a1d12897c5ad0e1a1c2c3a2511d8e1a169a88dc2fb1aa5443e317863f0919441624c970f2b921ea279dcf3b033a448a880c049008a3f5a872d0e5243208cc8f750e5846a08dc8f350c5a18a43941179210a1cb4874862c231046e4832852d18d046246aa063c1d527e2031a3e5c167148d12fe2a09701097e102a0fdc2352dda1f2c3e687810f4607ec09d509f829a5bc4a6c5089a72228f61818a3c90eb39d40d18874a0d31bd42b64f33aa1a57c2527c0a908d12746a2f89d12256293a77dc19b033a3bea73acf331ce93ee6862911b036a3f327d9cfb9037e06cc0de8fb29f7339fc0d881af1f710036159800c9d1b40f474681af1f8540f68938e8d1fc902ae23380ab0939404e1f98030a01319741278703089619f48048827107a22749a4869b29ed40263528699299d40069a094f69fb7132c337844b09364f24aed4f8f8c9e396a7c1c0df200125a622489689ecf1b7c2f486f72af123b60b7810111d91cb6129872c9ec722747aed405293d0c8e36f83229e9f14142c1853490cb1c1c26984490d2221bc9b8993110c9006602680189e9b1ad4364852e9e9305640ae815f20a13d1e31c864309753d1631f863709753cde01280d09e43026404f82ce8027055c18a80129e3f014c21b85c29bd337a4bef4c6b81fa10e4b9a42d3888213da038d3c30606099c3798687069a0d5416582d300e2059407a8c6b28993a360d88e8c9e3701f4c754f13a07e446c0cf8f209e0746fc850819322ad3be609b9415035e06d47e84ef583022e1276cd3d317113b5e1db8b709da7480c18a92429d97450c8248315225d3ad603f81351c1d304e2698c129d5f06640ca90549d4703d40414e9f9d2629e4c798b7e9d273a4c56a817b19e93a4e0bc8183161d3a3e9039249062a42e2745cf0f1ece0c547a64e799f2245cc0cc90b89ce3114c34084ba9c8b013c028834a932f21142d9468b907a210440a87b727b2119cc15868b132d365e028823f010500ce0ad8032986b19cc5964c29902a4dc43a88c2888bb117461a44e9834a068c82f44e789d2139c04148d9a3ee236413a827d1eb9236646c8f4c8a7b14f479a91ad034a415229ec53d0342365a6eccc81098e319a262c4d3098a2bea6d0cb1f15ce131c57b4c13898e304a6b6cf71212e067c8d94c3789962aea439c07b01020bd203ac07510e6341203ac07519b2132c6694c35a3e609dc7b5462b871618aa619c6350c5a6512610c18109e930668d0917f062a41524fec18113f93046b909723031d2ffe86581b51fa518ae129865f0c552fa68528315247d2d162c584490b1a2b340bd8b7694934ad49b881812f7616343148a48952b186434d858a8f2f0e1c4bb43a5874a2ffc54a8c11186e) (q (ReplayFast.packedGroup 6 0x398cb8f91609dd71cdc0f480110a1e14742e6870d25ca0a8c3658dff05f642326ffc0812b4936d62e6859a83d30f2c0f44db3801237fc6fa815b12f525e60c981951e2107a61d481e890bf143c45e41c5a0c24c4c81590df008e07120f4c0110a3a173428781e912f2161c040885e92f3004428e850f03d201f442fc6f30e1a1cec846885e83d30044392851b0a1e14742e6870d0e6e07a4040843f07520f2c84690e712f2166a0f4c3cb03d200442e687250b36114c28d8665091a12a439c849f078e161c03e81671f4d07a600885cd2d1207a2533ca671b6636da0f4c7370022146c3868eb50cca12341e5850f0a3a18fc36586470cca1734153832303d256941054db3a81636cc0c98db49d6b00442e69a26946f28dc93f4ea39aa60c9493f40118e820042123c2471d45395e0d18f289a073cf40ce912494033c540cf90328023004492843f795822c841c48ad4853f1a14ae98d0280234a443428011053e1ac4317863f00125a5450083eb343e686a14fd2ef0d0a1c34ae6829f08a61994324828f05120f5c0b98eeb1ff612ea14fc2d113ee02ec22d809709760a8414c992d1dd5004694887370e1a004422986652462124421f9137343e12a4290858729021f943b2971f00fa05cc40440118e7e4a4439b92ef0e1a0044292816d0b0e02041fb9249078e0a7a1fbc16d1dd61a4c4fb82d107960bac4c583f701a2009409a979f194b15cc48d911a955f436c8df81bd2249246e48d93011cbe3b240d98e3e92375b1472b43f7a61225ac97182aa853f0f5c1d48a1d24fd004639f92ef0ae600440b983c707a21a4c77592bd054662148d54011a5220fdc3f289f70e7e1cdc97785731236059c8c692d702925bbc349858730e622f435a852100560204211931b04160d3411482eb0d2a487c8278d57194a0a7c0d99145227a08dc008491ba5221a141fb92df0fca1cfc977870d0ae6246c95e83d726020b541758e7f095e12cc143833121c662147de86710cd62aba1fbd36b0316098409c949906161ad43648e871d6a0fda48dc7e513ee1cfc94892ef0e1a15cc1d483cb0742062c98284b312364784c42931b243e421c8838ca5053e43360d981b721994c6e90f9300a60b0e840c592ef0ae61cfc73f930123c2487a980d30526014c26b4a8f44a60b29c42698a78a60329dc53c8a71327a2a0297fc7590f820b8c7ebc2b1056a3f5a977c5db08093e060cf8f80a4930a8c97292e2a3f7190415251ab83e23e3c90486e70dca2c1a7c7cb1b16523e3c5824fbda4d23ef4326868f10e21fcc40786d10be6256c56092f915793ef6561970b23f5355e8308fbd230a49248d54d3b85120a643244d1d9a3a355c68e84c71a754b96317864105514b8e0b681152aea354a970d32525f94b6e24592bd1b424a7a96bc70d02921bccae752d5aece02ea4ecca7d14f629d44ec8a72a4d3476c93481a121754b2631994d2a58318b4c6352bda5824af482e487d8da621f4d0552c1b052068c0d08f0ca57b609479e52a3a36a41840d28f40a48f47449239166a1a3476c8ba8193217540ae81590d09b43368426284cb15c1487e90f9295a0c23d040cc9128a5234944946c5c10b494a0e14594b6a503561c2454f3983323ce293fc16d28ad49463a095a92b4e4a92927c6f32b5253e44045247832642b2922c25d294d490eac38488a473144445e52318cca123a90fd41d21753bce0cf8ef2a43b0bec19b485f8c5a217a47dc30511f5485612582cb03cf079c10652098c9a4822630c5e900f208fc06980d70d063182904c6d12bc66472902c2c9059e0144323826504d229528f0d0e330712fa65f49884996b478490a831520ed32a634286f32ec218341a78fa7060a50ac0678a54994b329465484d31989329665a97bf194932d62698cbb287a32d28ffce87069d2fa62a695a8853f2fa48ff428d853e0a328b0cfa7069608ec11c82a2a1cf18ccc33505396760e245a54001a0c246748c291c3236a3f9c18b800094ab2954018504fa40a42c4922923121ce45aa826c1670b0e020419d820b03d257d2744ce89209a41441889052802344a48b08f2d002245123b3c1570ecd25fe827897f231d47ee4ad91f8981f193c3298c0ea3e3193cb1f8ff18dae6702148c04b009201147f84241aaae0904148948b0d953c1e01b803b006a3c1a846c20b2aee490a4b1c5d713ed0cf619e86cb0c82258a34ac695211947ae3ee928d084a4a127ddc04b1f7544de2a682d12605439e11b8e08a0cb08dc1199064a1a34344814815120a1430686081b3035e439a860d137036e4302888cb8b1721327665684cb1939441e8589107248a0c5490250e388861854bcc807d1dd5438630590a7a3d648748f592468d2b03ac34a508d8d2a03bc0738f389dfb00dc01c80351df9421e305931f233a473c07390e11e713ece3058fb321da412c4f19034a0d745dc0d79110a05f3a348fd44bd897210d425e4fa39fce3e8c86f4fc5a14e420a775c43527c125764ae8eea9f4707048e14963859e4e023c5c1730f161a4c2a686088fbb109c3ee495da3ce3f1480c89632029185e797864d0f9e257430b47cf96722dcc3e78b62930f492c11a92088f9f0e3490f412faa7e07543cd879d0eee1f3c097908d1f46261c8179087212241ac18896ec930f135c21589869f4707543ce93b52f4601147d150a19672) (ReplayFast.packedGroup 6 0xcda83fc7410b0e10eca41806d05a237fc523869300024bbc39f8685001615cc654907f0b36114c25d970710ea12343258fb3223729e453a8e5b150141fe88d80c110ea4c047d9d0cd20fd32a639b87410e7e1a141e391ff0a1e166c2298ca90975071686286951e0e07144bc8fb2a237114cc3c848aa22b43449805111aa12262c1c051078002144c292816d0d0a0444983818b28265f449b5818905fa285c04c92fd19f212ea51bd309097628dc6a944bd8cd62b6214fd8370d0a1c3425e8ccb01a218cc01499e519f20a7a87fd4a12b354386a6d818aa15b4744856819f1f09435e86d81c11fc54336866915b035e43fa84ed1bb21ae06f4890507fa1be470c83dc1bd225140e68c881bd22293dde7bb819f21393f165718e5b15dd3ec65608b21180a2a4a750c1510019150e31a85429c2b0b3cb37854293b3115c051402382220622000c00102da149428992e10002008c28f860b2549008e000816d0a3e148c00580231d421c342e0873705a20304244821292c7401c24c925a8e6b0bf4cb140018e820002144c70d0c5a18ec39a924280034a34ad4800b00464a3416892f5018200a4b9689631c2a121c7d89211004a5fdc977851b004e117cbb88dff2e0e15ccad38209051200044ec4fb18e1a1a1ca7c86b9012d000673f80011f8a064c0d091509c2b008c00582d1251a4bd4014972d12c60094bb88dff2e0e15cca58988525de5fdc8ee92691f6227624b1c00b05a203046ff90390a3a143c2cc8487078e258c00582d125ea025406084572ee20ec470a8637314140e66ff94b125493a862eb968a90bf148c42f4e579cae3dbc0ca914c9caf065c72b4963a3ca22f242fcc370915008e0118ea10046258c16899fb2072122c887885ea073258c1f58009247140be85d819f1f25008e4b1835d0046258c28999ad0046258c39b9a19264d008e3a080229df73bec8cc402392c613340118963078e37fc379873b319a0bec11e83368047258c266873712c6002cd1483c71bfe0b4436f932702ce008c3648eff94526332775c3cd0999258e3a0896302da1a4c28f85a5254930de2eb9a1e92c7002c4b1874105a267ec81790331dfe3bac61b81670b0e60dc43983d69dd71d040b985871dd6183261bd04d207230dc827c18b10e941366ff94b0986f40e40c582d133f637fc2b9820f2b5227648358c36a0734e7490883d6a0671d042d24c37a3a63a2461b4f57a09e4a8a77fc74105a267ec39f896300160ec477f81670b0e10ec245910f0926147428792cd0e6e183277fc3c70e8237fc92783c700161cfc7ab83b09dd710ec249497992f240cc825495f9dd6257c0ca8efea067067c796502f8e821012809cfa7266248127ded151213206647b94ea18b9a175c2e08ea092c71d042028fbd0b4a258cad495a7202605cc2c3873f0876166c96d50138b4a10147de800b07ae60dc9084fbd8b4a37fc005873f078e0ec49279709271d3eee4d7834a9e4b064c0cf8f249eaf1cdca6d4ef39de63eaa77dcf5b033e41fa244c62f0c7e122275ac62f0c7e124217fc2ff262d3a86aca860c942b28548098a54986f30dc56042ff85fe0cc273ac7d3244939aeb32948b0699284636386c5142138c60cd91249bfb28d498b4de7996a0c5c18991de97172e2c88884c71741376e74f914c93e7011c7dd467f9df2432214bcf57033e41ea144d02f207908f60f289f283d343ac0d7913a8387132426b8ba08023507482381951e19002e00885cd0a3e1474287851b03d20b446ff800b0512024cab58665038617a432095a72d7208f41e882a5099a5aa2144c00b002217346ff82d10a3a147c28781e90a3615cc81980b50cca16640e185e90c82569cb5c823d07a60f44b6682a52d8e46aa11ecdfd0d721904363870d262e42344458def07aa0bac10296e9047a376c7058e5f1d4a055405896f2838740cc332800b0022143c28e870d038618f439a86cb05120f4419082a4851300440e1867f0b9a1cd428e86871bfe379a0e1c60d002207a48198473016a17346ff82d10a36143c28e870d0e6e1ce436595bf04be070c0b983070b0e291c0368a54838707a4144800b25de0f5a005c0110b9a37fc168851d0a3e143c0f4851b052e0a6c14782a12a7e52c41e683a9078e0e8400580932ad6117c2399583031e4bf408b90e1205638c431b86b92d725b3439d9695038538c6386957d0e6a1922005c0110b9a0f1c1d483cd1bfe146c28e81e929620a8414782970a3e3ad422f84731c2a17a431b86b900125ae4b6690e10e7602c4b4a8db302aa002c4bd8e309c2b37fc38686490e6a1a1c33f8de790121f460b392d68beb17d46f341c383865a9400493b312f636cc3e88e6b1d42385418a96ec83d307a4ad4801103d23ef42e694830b0e05cc287851d25fa146c3328e75091a44dca404e758cca19fccf386ef0bd21c3432388fa90eb21d473a8efb311240da775c95f207136d678e819f207507a6008851b0a3e17340f48db505a23bac1e89033209a4c5c35e873b2dce67ec249504da066199477583d1002217346ff81e90a36441c0278167209a27bcbe75107802217346ff8eeb05d60f447d3504fb0323dcc0cf9098a06700447dec5cd0e7e166a775c1e91b6a4b043064db5802217340f4851d0a3e1c3439c873f1dd60f446da8fbd06621c04a6582869f7b0bac1e887370e1a))) (q (ReplayFast.packedGroup 6 0x1b2447046c38d6a1b0a817c6db205d39ce0aa8e729d1b05dc746513d8caa484a52dc65314b544de327993a845b08b4a9d509b8136426a890c14d2b81446e37994daa22b08dc8be503182d268ba7fac15520613b9e0768ee69fb308b4bd6423d847208f2209c45908253ede32898589d8f19c4aee46a3876e1a8a194c6d30651273e33589ce94831bd45204e079d8e06cc71e4ded9c0e37b472c46ff9fea1bfc7db81b71fb10dae1db836aa22366348ec51078d9655f4ac04fe99fd2062a255c4ab0032128c665909b242943fe7d191e723e5340e04b8d0286d7639c1b550178096011480b50ef81d603b491750eb812203c47fb96b52e0e4becadc824aa1c7040427b50e1856a038406693f905c53fce07b99fa8ae315c421a841c9fd31c3ca88400380065a9a248c66521ce12420f5d51f03d65d7a7a8c2b31ea13e7e7cf8ff3062a3fa2681cd0325e91b0e36186c71d4542fe34498d32f4d210e42185f2a143014c0188a1307c214da84fd17b22f208d48c7509b858a4c3a7c0cf8121510af6aae96e92e565c1c22982bca1334d349ab885693770fac004852300224344b8380f12b9a5bec30582711b2e17dc4dd4edd9dba410c76f95cca10f5caccee9706a0ff18b431a82ca83eb3cfc8cd91272382462c8c18089056207d283aca3f30f941b60aa812a937726ec7038ded832638e24ddcded234e46248c08315137541ae9339173032e4762718d06b1c6241740cb90469c6341ac0d08e30a0d742548d881932299418e0ad814f21dd41668b990b903264762821cf9122e606548ec502fac26674ca8c502d9d6e065c71c5027af424af2812d09521160c4483650138e3e1d12801c45b2ed107b602881ed14293f1698f87d9239d3ec60299713082a42fa7cbc1012b093e4e326865307493e3e992834e85ff0bfc1074f778222063a51ad02524f206fc8ba40b3816602dc51a83b09e87341c1c38cc490bf18dcac3851d10bd3ce681791da9e4b41ac8ee4f0997525efc5d24ef98c9e19445774ea1833e3d0a61bcea12335037661b80dc9dc3172c2774ea1a05a43aa744c1b1204d36d66da819503263c0265accb520863c948904cb5996a3c940ca8f08996b3ce482c4297852e46520f4c1e9233532a66548cb49cfb1994986818a9caf380cb8e84ba9c1f067c77b4987930e427a6f3c3090061374e7bb91ba9aaf45ac7ea849922c9340e332828f0c9133265b98b39071a2d8a4afc95f213532a66f390750622418a652cdd3199130de07591fc94230134ae6809114212f1e33292310a36123251bc19903363dba4b7d04b034a3cb2154c6650551246e332825f054d217e31699268fb33e5c5e347d181c23a823e7c4fd0fb10bceb5f82f3302119fe72b8d032361185e0cb8193213114468ba81951f2510ee2928ea2857f12bccec405b848a522a008c0111cf9002e33f8ef912de5052000c00b2c860002005c74100b610fc2c3817302ce1cdc870800a853f0ad4458400b80b6000425484a50e8210fc2c3817302ce0b4461b84c325de37fc39f800b0ae639fc14f83d705aa0bd49d390e3310a3cbc17f87cf0db2185a14fc74121c60f2c977874100b610fc2c38167000212a473f84a50e6e05cc1688c371bfe1cfc342800b0e1a15ccc428f2f0c9a446c14f96cb0a3a146c5339012853f1f9487f921e80b71d046ff82d100021a1402d816d0a3e161c5239483057e6794ac4863f053d0afe3a0805b02da161c03680010a3e0b446ff8a470d26441c29292ef0e7e1a14005870d0ae61cdc51b970710be0afc652891b24fd0afe7708ea280b7000402d9642825f191c25b405ba5de1d04168873f0002002c386873700b65dc40c5812f057e0c0c0e242bfa826062c1688dff0b361f9415f817307ae0bd433389d0857f37fc1688587148e10ec743837928be262a0e2c1c50a3a143c28d910f0d9507163f29280825f016c0c597090e6e0f1ca6d405b8e82438c02d40a3a23629a432e8a8080b7028c005874105a237fc97787d102e60f5c17a93a702ce052c000873f0d0a1c342b982bf0a36166c22f82ff26a2144425996951cfe383c02d812f038a21d2288c4530d0a621425d970710ea1234325911b219a355a15fc0a300161d041688dff25de1f440b983d705ea4e9c0b3814b00021cfc342870d0ae61f9415f845f08a60bfc9a88511096639fc65494a1303e383c02d9269025d385680181971fa1383e74490a09953123c43a864b2235144634284bb05820d2a15fc7e505a237fc17a8573018221d49808e7f095e199c15f40a38e82438c1e587d102e6059c034807f0e6e000497787411bfe0b4439f868500161c3465484b32d2a4c44288851d0a1e146c2cd86cb01460716a5095be81474bbc73f87411bfe000434285431c2a028c0e28415147d071667c96fd038914469889695096615cc70785112942607c8ff45118916123cad885210a22561c1f097152cde028c0f695f7006132a61e587d102e6059c034800125de1d046ff82d10e7e1a140058573310a3e3c28d8ca89f1f383c22984bb2e0e123c32590d1210e433488d4e0f9f6644523e8c73700024bbc3a08dff05a21cfc005870d0b0e1a4c523843b20fe5bdcb77802502324bd48889137099a21d47c78fb11c1e14742cd910f0fa1383e3268e0f09160f3c7e284d324c249c41b3916aa26f0f1c1d891e50646) (q (ReplayFast.packedGroup 6 0x2fd456d4c0197ea30041c88c96a07b0e3454750138c9e194c54d500d966e24ac54e4ceb870e33aa7fdd4cd158e2ccc1c48ada9fe701ecca64fe9844e0d2a7eac6df2af13f268fb91da9f7f06dc0dc8fbe90e721ccad14fc58772350c2b74fb386c20d7c0414bef872e2fba7d0c38d07262ada7ced27324da16bc8df4f539ea63e745c347d78d9e1f5a7cec3b918b53d4e1db99949ea31b8c9a186fc9e5f33d46778cd913aa3412792d94924ce3b4c7848f9104f209f491a9351240d3c26956961309de18cc316902f2cfe4682779c66d09e9076e83181db21b53bb693191b10b5e4972769ced323b13ba612f80309da74a742d792a09073112c41c98fe9d472fa456d4e8d9fca070486e4e899cb206546e54a019402436a743cef31fc5381e7a99073033e4622262c4c515d92ffe69f80a9185d217e5ff905f1e7e0664893454990be0edc2a44ca5994a381c15882b51dd1381e7a88eec994b31840cc8ca505620ad47e44ca59f9a0acc8984c619f3a41c41598fa097ff2ffc82481951e1d2ffe0cf81931e552fa61db8bc6863f22a43e388ab280a07e49559957063d2f1eafe92b929fd2abe07b84f6952b44948e68fe3238e44148e84a358cba094c3ea49bf937e2aba4f9c9f3036e06d480649f3a1f606e47e049bf937e06dc0d79156937f43240d990fa937726ec8cc80e71e7926ee07580e51eb5261e00484251da125e6010801f009a013c0c48a67194a22d24aed3d92f01243e0268053097121de8ec9023036245ca1b9c3730d95217e5c283b516b9199e38c8a950e2d155e38286e928e24f1a2a5d37326ea1c5a2a4c3b918b112ae2298bc685870b0c97843ed8c9e4eb21f4d1d9221a06d481143c98c9e5e1caf6401987960062059c6b5069900661e380b30d721b1c1a780b300321c9435c86370aa20f22059c0190e4a1d148f080b281ab3a345ff903c81670064059843f2b3e130c3928745079a5ccc5f48ee109ee3fcc23684750a3a141403387452e661bc438683830ae63fa406a8551231a1cec1f4917881ab39fc7848f2f0cde1934346886f10ee1d3c3a895ed0b622f32059c019344e006439287450de202cc2a58551231a1cec31d851b09260fa42a5804f0de21c3428e86cb0606201c52280b5076102ce00c87250e8a1bc438680d50a8e153439c83ed0906121c23995bf1a060fa428e80670d960dcc05943ed80321c943a280d50a8e2fa437883ed00321c943a286f1079a14747f48fb287db1c941e685730a3a147c8be8fe9038725e494a40d580321c943a286f10e1a0f341f697050a9214748838f250032147c85e80190e4a1d143789705246e00dc2b980190e4a0f343a297330de20fb406a8be91e121c341e385490a3a441c8be84ab008a14840e184cb23ba00cc9264521a3a6064c8b544ab9fce064c7ea43ed80321c943a286f132e21cea144ce071cb9092e2548ff283eb045ca8e401980321ae431b83c703ea1cec2a8968e83eb1f941e386b90d8e1d141d599b4814328fc1a7401980320f34125870d0de2028421d81f503160dd48f083a11e722fa4bf480932b9a5dc41448189268a01e445241f58496028438686f108760f348f090d08143092c8f0824b03ea0f3400c92a50e7e0f1c5f497330e1a1bc421d85850a0a160c2a8854d0e7240ac7d997d103163fa41d0899f06ea0ddc29091eb041a02843198667038a024c87581890fb227cc7e28107130d02867d9936b2f2619240c480a1020e117c0e295cd12ba0fb2125c7450746062c1e383ad0e461c2c0fa83cd0a0a092c25585570392182a2abc5511cfe243c84d834a89574a942a88fb284970f340fa87450e461c2c2d492a50c1652c4630911083eb07d48f081f508860f3400c85730e8a404c3858723075a0eac1d183c7031614142c284ab0a6e092c2ab80111376182c34084191ce261da2abca8314da19b437195f10da658b2255cea30dea182a125c5a90a6e4164b7d85a914f229cc53684cb1da642ba0fac3cd0ae607d438686f1078e1cfc5f4917d08763ce4868809303160624107c117223507d61e680190e8a404c38583a3031607d486892a50aa2476c85d90ef21d907d637c8ea28033006412591e10c161bd42c28505079a1d14809870b1fd207d49c1820f2b9e55ba125c01923c2182c37a8505079a130c2b9874520261c2c7518fe922c245ea0fad58f296100661e691650a0a161400c81f52e663feccfd8ff309de019c12585251e7107d61e383cd0e8a404c3858723075a0eac1d1818b03ea458200cc3c70b0a45941e680190e1a1bc4b998ffb33f63fcc277806704961ad442f98e50e75092e378870d0a0a27fc7518fe91d0e39fc1f9918280330f1c2c29165079a1d14809870b0e460eb41d583a3031600640facde9026a39fc0128ff301ee12aa00cc7450e16141429b968703ea00642a785571e4900662828585041e573cab789bf041a092c00c8a34841f39fc25484a72e0907d62c285052b1e3fcc2d48e7f0aae573cab7820f218a07d47449176a307154439d9179948a18f44ec5165879a130c2c2918322ca1d1438686f11ff645e28b2c4c322ca460e2b9917b0e7e2fa48beca812f7e29f28bdca7915061b8c97393aaa2f310ec79c51658b0a14141e6870b0e3e0eb41d583a30316458493f81350a9e0094af4851123b9458629b968700214516367935a91c3) (ReplayFast.packedGroup 6 0x42440cc8f6a8f571eac87e4617a0c2185a84bc505321262027b8d66d0a3e15aa656c42f0eb5327664e8cac996332446584ca7a29e425c0cc8f70993b16b464e8ca6a45314a4246521facda14ac294834f0a8623ea6e6c0fb1b9a56fa242d21f090e121429852258332425290fd655012e487cb9b507782d2515a7aad0771eaa066489a40418cca010290fca1304be19243d084732437607c298465983f219641424997a92a265a90ad2890a82440a18fc6d9063d484e85991d5033e3e2a72dd5db26b244da42dd2f91cb6221c30c885aa423132ca20520788963cca8ffc1772ce947f6265849ca3f30b641e451f78e4a45ca4c7c4fd131d47ce2ba97bea3d30e2c5244bef871e2fba8f0d72b0021420661495f29eef1cc4a784c99a43647a418a908097ef300c5fb8c9898070e441c38395180530a645588a7185222b25fcd1e1184d24ae7bb892b072a2fe28f6d3070a6947ae0c98faa9087193442151a7817e65840605199a33244e40ca8f5aa117422c8d3819f1ec947962cb9948a3c302a469c51df987a527c6d251cf8d9e67128dec65d259d46ee37b93bc814f029c3a35191a32200427bbccd1072230fa5f8c397072a2fc2406c683059d137e40684de91274e6c97488928d17194c129818122d61124054868a8b231124315838b0b210a0e41f88ad33d1093e32982d9049e0a0a2abc5e30aad164634c85909ed315cccc7453da35a3da429e81951eee451a5fbc38707162fda413c6cf0df5189636786e705f21894a6e46ed8dc61e5a2c8c6a50d3e1a9c2c843fdac821bb212cc5e30e06193c36786e53382488444e889b10c2209440798610bf21a34c2f86fb045e0ff4267849702be1d5c41387ad04ae096410a517ba2f620f443086eca36b20fc44f9514a3572054451487d85f221f28cac2d530c92f9e453874f17cd189644a939b11361c0c27e862491871b3c46151918ba232d26bfc66d2ed932461ca838f1921307e6c08c771976307cc718d7ea31f06048c586190b1d1fae3a487eaa3171c5444a939b0302163c2c686290d521f52313c13102410db61da836c8b23189c2c8482181c62084aa25189affe0d52230c65108c10dc617c8370a3070be436986278e12189a8bec8a92be545ee0c09822a2f30eb4ca4516b89fa640a33bc6b90ced459637b82273199458632786cf336144fe1f5913c9e631a1c0374db59b6a3cc27c0cf81239944c643a851f0cfd4186898819703364182898d04b034244a230bd1510c2e46d288bc4fd2c0541468e89167032a3e1279fce0508753cd6b638e4e9e2700443928874843f087cae24f05a57241ca757cf131d5e3cd40c98f049e6341447988199222d35b679f8d6c86db541c95c836c9e7f13a479f81a11e1d448ea0f8efb056a3a1a888c04511614216842925694ab451c84781991ed1285e50b8a54a10b454491e922921ee47e44ad87d29ec33d848428199227d443e3f28d030d8214da886cd830302342285cc38107613c2685c8f092381442e37996e7206d442672280a0a20f3fd46ec905aa20b2f0c5be838916d543f600483eb221d43e6caa9392a1df090c1a546778d621b1c362867688ab39141a780a10d92115284ec6c707860ce2659c575196540de03f807709ed3f3e7e7909c9f373e6c0df9036a1db4e9ca7146078cca564c303848c9d6b00241f58eb4a1bb437480781bd1f8543ae12e9680940b08cc11b8a052cca47b2737ce6f237a39bc89181bf1fc143760df900e99932834baf4c97992e332286bc1b9037e44924ecc26913b142e678490b8a01f403c8ac81bb21f9431e93a910b037a45ba835c43d1b2d3efe7df9566a0a726c401497509f733ee40d992b09f7345640dc8fd29e133c247dc90caa017012c0228fdc9f9f3f3c0d981af21f13f3e8a981b7218d3c260d981af21f939be73791550362402a737c1b303723f3a64bd053070a0e4c5c341d583aa1d142d38e6f2c264ab43258c9720d62c8c5818b1f15ce27545874c979e12325c9334f0996462c6c6428b1e998b284ca5f8030985733146158f089e87403c87e81b52381325e8ec8c9703460444c298f909e4b06048a64c858da219b4af9942f11560d5c41295fb07ad30b61d98c84985733141ca839717e5304e7928c13072e0e3c5fe4c13985a0e2c68349f393e6435cc4843f787ee3d0c1fb838f072a3252604cc09182630aa862c3b90fad080e1ae8203001d42f678d83d69e4b2c84bbd8a929e132b041c98a92998b30b45908391198926be14983d690e71b5c17c87d483ab1d142d392671da621cc784867f1f224a84b0999490db64314297901f0a621aec792827903aa48d44d798cc9e133c2476948738b4e1d1485e8f9121ba499c8ec81a325423b4cb099949255a14c47a6901f0c6618d4088827910e648d286ed0c51da521ce27795a310e60de4219997f25d5431621c9613255a13bc27c8e032e3a18b4a9c50bd8b4e3b4c784874488df03f423797b0a03f15d454743e987d2407a237d4a108dd42e689381bd21b9278e07689e2918f55a496243e9a03616bc7f141d5a3b24a840ae80e51da60fa481181d5010e09e40639235055e21ca0ead1d92542408c072815d010e231c0ea43e9afbe0fa2857c15d029e442284dc6bb0a5d41ce1da92f6a0e32b7456483851535418e27284e11f6513166d084c4992f47640d090b897eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c17a854f0b0a3e3a17ac9a70a0a14bc33b847907ea001430a94d720fa1a2404b907885e7076c39f85a90e16062c39287210b325afc17a845707a20bcc06080bf00f6009c01280951456519c30b42f38b325afc36d8e37057a16a4385839d05e6146c99084130642025c51f432186425e52179c9030a0a16a429a83e105e616a222bc18b03b61cfc2d482f50b321c84392845730223c7434083e288af3fbc0ed43e1b02a01ec72b42f58b32469c1ce85290826147c39086db0a0a1c2cb3696bf05e6025c52242f389625df2174c02d004a41e20edc18b0a0a076c17483c70cfe21d42cd966d28c2147c29581130e8a1bc42d189ff0f5615b2174c1db0a0a14ec0c582e9079619fc43a859b2cda147c29587450e521c3437885a30e7215b402987ab28ae01fc03e8077029640dc1798bef05ea5ed47dd82af031621d4b368e7f13b214f41e087ed0f0a050487b42f38cca487a174c1db0a0a14ec0c582f3303619fc00883b12cda09c43a2870d0de25ccc39c82e91d6a10ec1f0856c85d313bc4df82e9171641421f0c67707c2563c81b813528ae00ac296820b09210f86918848b21ce4cbcb30851885e7076c282818b0b360f5c1d886650e8a1c34378873905e615342a8851f0a36147453389ff1c8a115413188fa85e7062c0ed83d707621d1439c97330e1a166c179804f2cda15846da8e6912be1e845fb823708ae5dac29283e108da4a0c48d850d14290f8606e895f196a10bc1f04525809e1c34282852707e629121f0c66504e23c1c24690e706760a44652946285e7062c0ed83d707621d1439c97330de21c342cd85050ada1eac17983e108af199492282a70c920cec22b97ef01b10f863a286f10a0a15b41d8976b0a4a0f8488445258a0a3d6429a42f38f56014c332852b28ae40dc90f41db8a0a14ec0c581db078e0bcc2a7854d0aa2160c3a2870d0b461ce4aae959d1cfe182471885250a4642a46de8a948c13062c2cd851f0a3a121c3048bef1e6a56fc3658097294207bc0338307142918260b980b7141a1e2c30b42f383b60f1c1e8850503161d1438686f10b461ce4aae82f31c6219dcb369461022a15b473f802b004a14b4b3e846f081a02ec2778ff323b618248ba8b8b032e4972304d4cd1dda2f2a237c18b17de11bc648440d816e562c98192d485e7062c2cd82f32cda15841a0860907c7182c30b42f38a0a15b4bf3955d03161414241848707c60bcc97a807900ee185c19ec52b264a0cf41aa42f3816e0bca1f1c02528c21aba179c5050ada014c24380b505e61e84b2a95bf0d6a097c0908031081a3eca179d4610a5600ac08986cb2cfa47ea0edc18b03b60e0c3a297332aba0bcc2a880191cfe2e145d38bdf178246d4cac42f38e8a1ce40ed83b12e661bc438682a105e619dc832809707c614c47a6966d0ea90bce1d882a1345211cc05b80b51a0617acd1187a12cda41e20edc18b03b6153c2a885850b061d1438685a30e7256741eb82f3210638c429285230912515a0edc18b0e8a1c3437885a30e720f5c0ed966d1b9b38c43d08dcd0b35076e07d85050ada4c0c841818b03b632467768dda83b755740c58e7f17de0fdca668c9104e20a4c26592412402474488181db1f05420e2cd968f1b99288651083809def3bdc86f4cb19962465a7afcf5f2106067c8ce511fa146067c8e051079c061af42b651019bf23a6285dc59b23c141e637c80a0a0830984a50503bacda1be49d04f238bd21bd483b4f0b9e4641040cf911e9cd33c2c7344f71a0f2485c18a91e29e3b1c2c1ce80fb21753c462828f709e033c040ce81a520753c06780819b1e3925be4b7819b033a3c4285dcdcd3029406680c92bc88e34eec92943e388e20f8a854c54f24fd424e91d9141033a3d9250cd5b1091e28641c042e9a33208dc4dd82e90f821e1491a90db1e2a0654864479f81d61e7a419c833148941f637c88088d5f1e8429a86af012d3fd60af81572125392621692589be737cc7244dc38e1e624a6d9c0091b6625ec0cf8dc29bb33fd46ec4f598d6a1d52675c51f1e261d12658d07d033e3d62648cc9119d632c2843d171032642da832c28f0542192282dd10125fd381e8ba819b21752806245980f210e6082359c6ad0d6615aa0c6cf6f244a4532006d213031a2804743800d1c0d41168df81951ef5405e8b68f8b9f1606548ea43e9ac2665248d3403da48e405c1f482b5007a16bc859819322d900f68e6905d23aa00f401b9812a06b198c33097e8a05310bc213928ea0334bcc1eb4003808e1e643ce878100061d6280ad0a90326458a7a7d92b21e538de23e91a12d925a1c71b8025026a3d3a7f7c72507ad3ea6b0997e89bb337648838153205139ce739923925353d26025804520311f7678387590fba48f494d4f178a0a5d8c9d04ef79e2e067c81a4ea19fce0ad47bf48cba7e61d642bf80451de11e6e1199065046e3a82003c1d90f361d8c7399667008a001c80a8fef11963bda785cf491e1606548224f49833e064c7934df39c4a064c6f94e73885e490a5fbce731e923ea25f7cbf718062fba7f0d1af245e452a7d4d1a502ae056c82d4ef19de23ea47f0524388564a1a91ec429085a49f291cc42d2509423e8d691470326423a7d4c19f1f513db68a58f6d0332424a91bd6c51c9d48d60a88140a45f06547b65091a23216bc8a55061a292) (ReplayFast.packedGroup 6 0x5daca2b81150d960a1c155988f00d207bc2528a1682d700f41e580bb0b4e1ce439f911d031605ac6e64173ae0e0bacb74416b807a0f441e580bb0b4e1ce439f911d2cda05ac841968f08dd05aeb47829901f64474c0a94cb1a7500f605d85a70e721cdc39f911d0b4a062c01e80011bfe05ac1e383b103d605cc50e843b0022166c28e84ab2e3e092c73f417384e20b4415081db0d6217a4362863f00125a5430590a707d6261c0b980812e565ba422f8489055e147c10582e50f821fec1f783db1da1082e6f88e470326388a0f5cbb504162f7a0b9c2d1343e27dc8cf910e82d737fc16883d702e6161c523843f2262025e04097072e565ba433293d705e2644a040d11d09763d144b581ea807b02ec2d387390e7e44742d2818b01020f1c1d8803d012e0894b36816a844b12bc2548a67217619943038ccb1fe6070a0b5c5a50966169c39b816b1f1e1ee4c39416b8b4a12a425783b10b4e1ce439b911d031602443039a290825025e01e80bb0b4e1cfc04083b1078e1cdc88e85a50316400c0b5804f2cda0044533859b0cca025c0e18ff30f720524b97802d0a4e41d4c4784e11b2d05ae05d85a70e7e02041d88765007a09c41e385a5092a1ce439b911d031639fc0b585e9044a36d4008895f1d5e39a42cd82372996438494194171dfa09bc65a84a509c25202137c42f0b5e24d401942258176169c39f87370e7202041e3803d07621d940b599e703161694801822506963e3c9d7807f2f3108963028415014105ae0c585a70122025e30581c2812305ac7d3403d8176169c04083c70e6e447401e804d012257342f587a12cda028201ec0bb0b4e1cfc04083b1078e1ce439b911d0b4a1d9404b803d0f4241940ed807b00f201dc08c84ad290104660a4802b0232589201ec081078e02ec2d3873f0e6e1ce41d88765012e2fdc150829b051e09c42d28495223a062c73f82250bd24c2c8329a29095a1284c018f0321ca438401e8e9f1fa108962d3873f07621d941e387390e6e202403c81db0d8e1d520edc2a1223a07ac832409787620a8488e85a50b4e59b40ed85e933ce419404b8459014107aea65981483b759b4404816b80fa3e3a040c0bb0b4e1cdc88e818b07ae020433f88750a5605aca2b8121a62a0bd2040c0bb0b4e1ce40409707012203c4b7490eb04ba222a040c0bb0b4e0f5c39c873f223a16940c580812cda05941a08e3102920b241af859b090e11f4239802b004a1e8432484bb04de02dc5058616810302ec2d383d70e721cdc39f911d0b4a062c0ed85e933ce0204718859b090e11f473880970822105409097d903d5048650980312caa1ad409040818bd244742d285a728c205aca2b802d00560094295852d08de59f4ac58225010201e41248cc92901089611286151fe6110496a4225831661cc252917523b63a7c0cb8eec83b7076c0c583e284172dc45c286251781076e1eb835f07ae51840898509005605ac19e83550cee5ffc3b2846e8177076c1e694c927320f541e980bb0a9e15342a89a3302e203e4079820b0e7e1ce4a40818b1f1e3e9c2868765240a2fbc28d818c8417076c05d9a3301e6040407c80670aa215342a7854707a60f54a6483cd031616a47a283e11e8e1d1436d90771436522ca5882f28177076c1e983d527320f3415f86f10e7e168c39c80bb044a271c2b080db01e652040c5966d06424e6487194c90c26082c19d82a3222a2fbc7aa8a551eda41847fa842f1ee6401c4b1829e8417062c190834d05220c149cf859b0082082c5f78efd1eaa3db48308ff520ce10bc4ad967085e343acb3242258176168c378870d29920bc41a7834b044a1ad43648f2320d24ebc22b44799c0e063222bc18b04160bca178c6f10e1a0d3c35a86c90ada4cbc3639077284102ee81880f9138e0bc42cd80bb0052530a178c5a301f2370403489c720621bc438682f10bd20fa61a786b509090bc6aae82f129923e9a178c765059e09a4b9b42bf83b60f4c1ea939929920f342d484950e8a0bc415f89c7147203cc1f4861529ad0fa60c5966d0642184c853896f1eaa29549328f7324c2401c7fa842f053f011414f43e1a5824b2425d43219e023d8215fc1db0e8a0f4c6a782bf0a0a289437c8e030ad90bce4b7908485e31c2c2d494c9057a03e44e381e100d2353ca9080bb0cc664440138025012a28ac83e42e9883241a215fc16903c204d403382e883b7062c0ed870b0e7e16a41798f132cda141415f83c728c219fc36d802d00420094675883307c23c4c39f83c70cfe33aca3081130db60f44385810505e23c7c17a8558857f062c0ed82f31e261cfc38582bf0e4a1c8c38f83210a9e3cfa190d66d0a0a16a4297832107d1104e305851123b50fa62d498311c060bc6282966d2ef90afe0ed873f05e6062c33f8ceb0e423c4c282966d0b521c2c1eb82f101ea12cc25a82bf0d7215b2178c3d70316076c1798f132cda1cfc2d4867f0a52104c675850505e25df4029855f07d2022c83c43e99e363e3a178c5a9031619fc29484130a0a59b4801978305e20fa4029907887d341a483e43e189665df2190c4a52ef90bd6b628e5e85e7076c39f85a903160bcc19083e9078e0bd2190d1790db6141415e873f1c62678429b83cb0a9a154400c96871cfe2d245b88be1170a42fc2a48bc685eb45e436d873f0e1659b41f491a71bba)) (q (ReplayFast.packedGroup 6 0x4438793c326c6446c4ba863504da599415097ab01b2332c2d180770b36092cb9742a1854206e40d98ee5033e3e62150cf9b282e06fc15a8f19222609dc18a8be4853f070c9d78c490e8a004429394811fe6110465a898b0a8634f464e8d1d18125f2c62f4297a18240e486741c586061be43aa409fad6636dc72781a51bd500368c4834e800f010400386c70c820de41e680070d8e1904020837907461c3c006859b21fa5ea422f8745079617a430583c7214e504c72f80dd013e1eac81b93070f4236ccb88902a813f117c00483eb0d8a1ac42d184a509ca138404f807d1bfe47b204fc0090106052c4bd8ed0801b0034cb387e4801b381433b40078082001c00693992992027c39f86150b52169ca6b8d43258a1be44529568813f0104003800d013e0f4c0e2409f813e596a0e2c00d29925f44020874527321854bbf8296801b0714a098041053e003204fd51b0616517a006c041000e027c9629569022e0f44006409f80820714a09809f053f1cfc38e90890b4d027e0038041038a1c3c3a2859b0e6e027cbd4951b061655f41bc824b8a4e150a04fc007008207143a28739268a166c1eb873725e64daca09870f258a0c0c1af809f2ad228bc4838117114a147429383550a86418c2d290692b663d5a0e2c007038a01046a18041053e0f4ccb393990496584c87c429f80821d141e992c53166446a14bc975223608a4d1a856131090a3e09c957705450a361ca83971671092e89594c92e2207561a59663045107160038041257a59b498392272032071439f83a72c261b6c0ea8f1b28fe1414883945e838b010400392bd25e61d14082d66d2235001e1e6800725e659b402083a3001b446c3a2400780820dd41bb83a307420e0c387800d0b360f2c1e387450e6e1ce414681c5000e169428289ff0496149c36685a500820d941678105022a0a3c2b0911a851f14ec5fb8695051e429c7a482d10fba1e7414b84cb16b207647508f5e851f1ca4be8820d1dfa5e64211828f052e132c14ccb59179a277c5a1429796e22f4c5a48c0517bd0a3e5fb86951ba60a5c1df8a050fda1d64465804b129e251c7ed892c822b2d4c5d48ba713be2cf2082c5270b4a14ec5fb86950e525f442cd820d1dfa117c0bb804106ca005c08281170ac206240428115214e0afc7a482d11efe132c65682a123ad04567c9860b2f3217dc21181150cde0a3c2658c1f2cea20f441f8825113e1a3caf69218851f19bc14b868d10de4dc43a796752bda309416c8c7a822b2fdc34a8efd022a0a3c84f879b03a2356c658428f85360744805875900ca1db43fc840b1fba464c8dc82b5019504565fb86951ba60a5c5028115239625ec8e241158372074477889f90eb50416082853b17ee1a5477e8961022a0a3c14f8a0b275e08ac7da82990992132c3ad8fbf1ef1001e020859b051a114c6e1824b000d0a6ec028a3b145a26846028966800f166c240849517ee1a54be8820d12d60a6c8538e73057e0b447af82ab1dfa001c2d799a285a3474c858819f1f110afe73990a717ee3d7c7bf82a105573f9c75091111e810a860dc8e0f1f5d0a7e7bf8ef7036e3e8a14dc041275e25d214ccfb517ee1a5477e86ff051e0a647df842f2f6660143d281d120b60b641de429997ee3bf47bc8f75085e5b5cc02877b03a2415486a8c1922410a3e6e990d912ca3f7c0cf8eee851b11ec2368dc2850f532c25d400d80820e8c3a283cb078e1ce4143800d0497083ca8d400d8d2a3bec84582370082507c3a283771d0e041416782b504962fdca0f8e870e8a14c414685a51e7210f43dc97991b2e15844f9800c851b0ad48568495008a484c21788b11e7a06e42d78b58850f3bec020941f0e8a0ddcbd48e87059e0ad4125853100820a1c277847708d6370a143c04126d612846e186dd1e71092e2b9824b019a2d72125d41f1d0e27cc0dc971123a90896112824b2406434a137d01123ce470a0b9c3eb001205cc168424b836e06cc8614225a35a43c40d791468417058c08c41ef81b2658406b41dbabee55ba0bac395071e2d8a0b9c54f2b0d05ae5bc83b516a504562c28174819b006400040bb81fe1f82050cfe11e76068c0cb8f26812f395471a81951b8d022e33284e530620206294988e8083062c01ec03d079a0f4c04080bb0b4e1cfc39b83d501164e64a64804117de18547de4041880a532402082a3031614c4b7d8478808301042cd408b82d259b47c74081807a02ec20285a70e72447481880810f4203e4a509521206256fc90d4081807a40c405d84050f4200f481880bb01f20f4c1ea840527320f342d387390e6e1694040808b2f22025c7018530811740c40c5911d01f2271c50885a5299602d4146808b33ae103422a408b816a03e40f080690141020601e80bb0b4e1ce4818911d01f2271c0f0806907a6101439b873f07d2166a01ec0bb0b4e1ce439f85a5031600f41e5808b05a20004c9f8dff03d644c40b98e7f02ce1f2c4f78080811700f41e883cb0176169c39c87370e7e1ca488e85a5031605ac33f88750b3614a4b3694cb011612a4c4786651f75022e22f818b10ea59b433f85170a5214ac73f81db17de3f8491b9457022a1b2c03f80691e360abc045853d0f72392406684a508f6305450a40cd892a12ec8d18fb1083e0f641e087ed0fde1fec3b783ef019a3ffa0edce630cca) (q (ReplayFast.packedGroup 6 0x341e142f38d8e0b42172c6c70666680419e42bf87a2049a13ec2a5262a049c1de809f057e0b941ce83c3213a685c1e88def150e3afc73b827d1ba10b961de8127054a027c16a86c707a24c5c3808def06790afe1de8127054a4c5415f83d10e010afe00483eb25b2027c363833907a237bc4628e5f01620b947058e77066a3a9204fc6c70bda001c04f952d06710a961e58127857e1ae40938169077e0a941ce83bd262a1c9409382f30bda0f4c87e82f5000e0834d00832085eb0a941ce8725024e0f4cc9b42f3ac265482093c2a5057e4c54179839d342e1c9439f812707ae00242f483572d7a3a6475f82f5074a30e473b85ef1ea10bce1de82bf054a4c54392851f1cbe0bccb6f96772dc50bce0048e991daa3b6cb5d8df902ba239c7e342a5857e1ae4152816905e60efe08089c107a63e3a179c3bd07b20a941e980f913825a3a152c2bf0a3e0bcc1eb931505e60afc320862f0bd20d5cb5e82a51cbe0f8cd0b8e991d7e0bd41d283bf15362a5c73394a8877f0efc75f43e3877a190436383791d7e5aec60942f3877a0bcc15f43d9a1fa166a179c04100120fac2f4860b1d32397c6fc83c71d923a940ad82f325b216fc4c342f38162002401d82f31c3a59b41cf818b1c7e06cc45993b485e7011c8db42bf85e60ef41f1839d0bd2182c15f83d887c71c94179c3e30f420bcc0b883bd0bd2182c1ec82bf25ca03e4b7c43e3879a0bca15fc6c70bda0afc10642f385e60f5c1de82f3262a0f86b5b83d98c821b1c3178339054a001c74c8ebf1cee54ac13a8a8685e71e8435c86c7078e0bccb88834e85e70ef43d09315078e5a544c3804107b21d1417980cd1c163a6472f8ea51c7e3b2411588f702ae24221ecc3bd00821e8436383370e8a0334b468ac6857f0afc98b43bfadc2397a1dec5bb06ef4c547714373846e368a1aacea504623a0a19ec5e915862b1456487c3158d0cd611a923e86432ae45638ac109a63b5217ac27504f236e2172c15505c90bce35c86c50d7e17b43589a0521190b960ad8df4808b0114d08877c85a30ccc168413b821a06bc09d42bf8bda554a025c2bf066a3952022c04b008a378216bc1b503b10b46b36968e857f057c0ae8e4a855701b403384f8854340d4393429fa05a396214dd327001e0d2c37b98988533062cab4932a84530e2c1cb8b86812f0d740074041879a0f2c00383ab0e8a1ca41e38229008217a4305839f07521ae435f82990b4615442b0818b130e1e84c6686770b36117c14d80972d76397a04bc0092b1e685c9c08e5f012e0abc058815d1d9207441e087ed22025e8a14dc18b1d3e38fa14cd7df07521ae43638efe8453010435c82288497158c2ad899e84535dd400341db8d9e396a020c0070756010438687448083001c02081db045103763058ff30c2a282c2208e708083001c02083ab0e8a0f1c06e4229800e0eac3a241db9bd226a206ec2fb14521ff2020c3a9000d00362cd86652451001e02080dd0d8e19041bc80dd03b6001c32086c700820e04b8386b90c6e1b1c2f485ed31ea65a49a2800c83b70e8402040dd8082037495980170746010200bc017049505ce1c88b72802f1d140ed800700821c3c1d08017234e145c29587390e6e0dccadf401787960104003870f2b9a1d1439c93450e6e0f1c06e99b926c6446c4ba904100f208a414f8017078e01043a2800701ba4d8c820807712ea0f2c38795cd0e724d140ed83a10c6a61dc241807b0c8e0f34d0b872906ca168c25d8587275e2fdc853817305320a6c8e491c31fce27343f783be853716bc84340178e8a01041e3911b000e03749b19041337225d41e5870f2b9a1ce49a280790452076c1d0863530ee191c39b83cd002e033414d829f9fe618142b085a48537001c020870f2b9a03747378bf703b6120c22f966514a2685c3ec84950b4612ec9d790a71ce60a6c0e8912902f63f9c65981bf18310a6e14d82998a4242c20edc1db04970374959804083b703740208745079a0f1c88d966d03b601e403d861521a1076e020800701ba0e84a509362820b1af436140dd8082001c06e96292ee5037606e80410746001c7d4962900810376003809300821c3cae6962906065e84bb897fd00ee4c1c3a287290e6e1ce49a293950eaa4b1406e951d2afa14747f98041020a05cc6ec810706ca076c6ec824b1fce470c8ce90df056a2282125c1a1216216bc85b41db820e495c1df87ed0f0a04ec87b417385322f2a082cfa303a230ac8f3900681bb010400380932ee201dc9ca8729260e5ff4bf483030e1e0d947f581731bb255a4083847113e60efc3f6878502763d3c86d400781ba1b1c00380410c820e0206ec00700824acc1e6800700824b7c38780dd274e21d41bd86b50d7a0c2ca2b94612179037602083a30e8a0f1c08283c7000e36d41e5895f046e3abc008804107461d1439482a133724b7c387836527864d8c88d8975077e59943f687f11dfa0aac0668e6917ee070c9d7823f0f725bbc0ed824b053e03742bd89e10eae3c2c022900b03263e92155c2370542001c4a38bcb16922dc45ae82d706b21d64211857b341e39a2150c00700824acc150966d00820aac1e3911a855701041d187448543001c02092b3079a001c020887507461d1439b83cb078e1ce4150895e84971ad41c094a70952092c2cd42a19b6a3abc43a83a30742) (ReplayFast.packedGroup 6 0xc863a086cf2bb6225495783212be62bc2190c6cf2bb62274a0282550306081456f962933a22a745658251a93e2caa08ac6e5078500ce2d685bb0e8204540198d371786364c32886e304a233f41db96731152229c95a92d12976643c65f82fb1cda361a128d5f311565014b1499d1184a32fca4f8d868067094429d850506aa2f8c4a78b99129619b4371865106422f6c0198b870df206042b383f9073a21a2019c94b129e58a4ce88bd50c162d2cbf68b7303f239cc1c88989041a09fc019918486432e64224866d0dea58e42b38ba906420fe4b0499e886ab141429d817b063229846a68a6506aa19440c599751aca58e46d6866b0dca1be42b383f907860e7642e933f10c24dc4438888d302e6194346869b09aa617c37d823707750c6629d866d0dc657cc45588a9114e2184412880f26e21634b3a858f0d3618642248d2113d22794b1c83191a890d5637c9629060667446d38c3f125633440fc827f293e638c4c482d5109e32341ab9981105211b41a6425187b205ec1648d4d04a2062c8af916908c60d5479542c99de657cc69688a708926452128c3d902f635f4b4b883d280a58a4ce88c3f19a2527c6d341158e8216ec08a82510a0a0b245c78bc50d9e576c44e8861104a1be42b383f910d22efcb1c8fb7173d0b9609c8b408593045412885050c9e1d042dd86cf2bb6227444d889510c2203c95782c905ca19b437186a33186338cb1c86f906ef592c56c42e58012062c28287410df24e8414483391bd25cac1ce91910c1658e422c42c98d9e576c44a92af113a5014af9962933a23624613949f198109463a0846b0d9e576c44a92af2be61d042dd825103160ce4b958f092fbe217a128cd390d9e576c44e87b7102a58a4ce88bf1184e4d74c7b8d5518fa224434482671a8636341e5940f136504563a085bb04a20f841f186e30d9e576c44a92af269a4e6c969889b101e227443085050c9e16ec08a818b059210340b586f92fc2159c78883f910d22b645b78bd10c160604a008897209505ae37c856707f221a4172963902d50b965ad83b515b10b2600485050df2201c1ae82fb0ace0d341fc93af10d263ec0c08e40822b16ec209840d02720454133945f07020f2c17282c90311045636795db113a141437c81150ace58e41fc83768593026479082c9101a1a2410889b317490b96088811705c9103635a86bd1e2250821f1cb9b04aa10442098b752c522f5c6028b4c87c316b43a082510a0a05ec1f686cf2bb622549cd967526660aee36795db1136203c44e88250a76193c4f889ed1a4658e46a3866b2f7e26ccc32985f05761a321ddc15f1959095636795db112a4e6c9994251881a1b3caed889d112a1edc9cd92af07c61b8c4e9934d171a09446bb83e102ee104c96f8b69167e63e49e18b5484a3274c36795db112a4e6c95792d3173a19b444e88250f6e193c352850109fe295c126825116f60e3c489862b16aa2cfc34497d505d60b2c1df8bb284a32494490836508262da4b148b3f31f2095412887eb07750f8e9cd86cf17722e6c27e916b1aee2e240bb841325be2dd45a698f907c510360bd86cf2bb622549cd97dd2d2e103469743d997c619b41ec446db11a36b2235c8cf1789116669c84c71aa9115e34382eb0186127a22acb9b1a461b3c0bd841fac9259d220ac1112a35104eaa7839f053259aa208c17b1db11036224943b0b1e05ec5dc440b8c526612202cb1715de1dac58543ef94ee29c4540820515050fa65c79859173d0f8e9e18b6087c32e345bd990317590f665e18bb70ed62e621e1c66b0bf10efe10889b2877b0ea4266439d86aa070a1bbc7b710c221a45b78b47172a63e45ad4355ae560ce219ec6e30df90ce619c8fb9224e06fc7f243399f72470219ad11f1ef90c865d484c717310bd6336867915f50b5e0a782d685e7138c50042e58b023c5a168c38910e50afe1c5868a854b1d0488541f782ee437205bc14f03ed022e05b808a84fb1aec47042038752080a102d34f1a164eaa0fdc65110c9050e0a1989c83ef06dc0fd40c781be031a0a1c61f0c3904fe0a9813e824f10a45034121a0fe2652058d0271c61027e7229074809710a425f40458cba1cb2009c2350025003611a8e0880135414006800907a64fb2006c00900ce007c006839d008a147c97a8978808b00341ce8009013e019c00f92f500960112006c009001a027eb418ee2801b027c004801f001a5b24025409f801217a447f88f111e6011436794a90dca15ccb15404b877a0024034806700d601b432086c7008204841bc8c10808b688cb418053009e050c46e400d877a0024b4186c7001a147c022800700824c5c04f83e0808b01340298f452d0617d446a400d8012688c1de968300d2019c035806d0c82003402280070082526460896df1cbd011600485e911fe237447991f311d10036d11968300a6013c0a18a0e80130ddc093800901fe27040fb4009854a4c5409386c7001a0b44004839d0786685c1e883331d7e39dcd009a0d1ba100261688127001a09f41529315057e0b941e1851f0b7e01141729557061a012c4c3800900760bac72f8ea5040a02c41aa96f285cb0b5417242d1824e0ef415286410d8e17b400382bf066654b409083790315003613e82a5024e1b1c006839d07860afc168400d84fa0a9409383bd0c7e17b415f82f32a5a)))) (q (q (ReplayFast.packedGroup 6 0x2cd453f859315b517e637186e7161917d6b3986e3133117be2c098748bdb06040c18a6a8bd70e3c792426384c63ba200dcfd7003511de23b90708bd3417c7d681b1209103260718499019116fe367964e88234f4c56f841119fd165e2dc855e8b2319c48fc456f813a10322b1d3c316b9157e2cb80328ab705ec77a45598a0a6202125c17b03022e1a004c0090495005e00480168a9f0024c3f4547801241da2a1c00928ad084e00482128a7b00247ea443b801210ea29ac0091cf914be00498768a57002493f452580122742191c009064514860048de88a3300244034515801255c2288c00913fd13fe0048d5289f30024b9344e98012595a272c00931151386004935289930024bc944bf80124e9225ac0092f1512be00495ca895b002428c44ab8012267a251c00909451286004957c893f00243c8449180124b32244c0092b99121e004959a890b0024adc44838012564a23ec009117911b6004952488d70024665446980124cc2209c0090ab110360048648880b002436543ef8c9e64ba1f4c17b2ce900ce2e8803287c70c845ee40338b2a00ca1f0c25728910f6671d856e877b2a749638aca851b1b3c14643bb8c9e1b3c12a42c984221be4a0342bb8dbe0bf4510428db19626ca12ac38f231507ae39894e682d719b43398da880671d04019412f8e564f1c3758b06812b0d5cc2f4033812a00cc1f58515025e05ac2dd8255051a2b7459983ef306a07aa146c1eb07c20aec1ec8183159909562d68b3715e20ef459a416b812a05ac1468255059104be00480330a4e145404a812f2a4a0eea1f0c3ef14fd0f6610283e0877b1b3ca23889d102a240429d832111462cc4b1c8afe877705ac1dd84050cf60c621ddc25502d50c669e1856e84ab1b8c1468255114e4eaa164c66d08090a3658a8b3313a62c22097c5bb0066149c28a8095025d09563a794d5077504be0bb812f03d62cd459b8af104aa2c620f5c5ad03d6233c58a83e115d907ae5998319162d04be004817707d605ac0f592cd0f7a1bdc0978383051a19b461a412f86060de499d812e8577233c58a428d881a10120f5c16b05ea1b8c202872b109622ac5728b1523562bd20b5cb0d166e2bc4a1e8b18812b1d042dd82bb006614a428a828d012903ae0c08590812b02540b583d8812b02541c1838f072a13345b14095812a03ac0b5c6f90253380c2b340eb88261b8c1de916103d502561f5809517862e645a58b870152197c114825308d2224c408409588b2545444e882510c220541f583e3031616b4a76846d0cda03ac1d88875017e030404a80790c2e4afc09496392faa0fa4847854b02d504a622c82c907c503ae00483eb08b2545444e8815112a4abc1f1818b061a11ac40386f9099a159cc6683cb275e37cc7308e0d01d604a4720446ba9da11b4c74846a851b58a401985270a2a0aec1f599d108fa05ce1468173169511f600483e32a4a1b8c1ec94ed2a2a227444a8815255e4eac236cb971692293c5e0446b975a2e345278b3e87c72e6c5f18bc52a2a2d3432d83e287b30f645ef43e381524d7c23442c98dc607ac1ec866d0ea611aa15dc033057614a4164818b0b7611f2164c5bb0592002429385150a52549442f962908d90b262dd82c91b1e35246d7844907c50b2600485270a2a549400481770a4e145429483eb33a258a4966846d181e1b846b68383078e120c33682c90e5634dc65f8c25115602a453181f11d15120e6a68d93187e11242c780a932c90aee01982bb0b7614a40c5847d86725cac42f42bb857600ca1cec39f13450aee00485ad0a52145429385bb05760e7469a8d390d9e576c44a92af2a4a63a4692439d8a4e145423e839d1b2111f600494d5112a4abc23e98e92a4a4b3450186f7064235a223ed4d5113a50141f58455ad5a362215dc5ad08fa0aec2378d4a857705ec1f684550d9e1254aed82bb112a34bc9cd969688fb05ec1f584490cb6163c41e883f102a227c23484e929d111ee0bd983519f911661cb845888db5fa42364479b0c615ba1ddc3bb15c911de7d08a8907122a1a239cad107122af2237c6e30d9e4aecbee446dae5602fc06080d5004a01dc0a44459871e2cea209cbb917c62f145cd84fd0d9e10446bb440daa2a225495795f087772bc44e98ae286431b3caed889b101e2274412864f2f7e26cc4e7986530be012411784d5077500ce01983211b1e2ccc6a4844907c61d046d743e397be05ec371858f108220fc9ec88ad14a632241f18d1731864f1c6b088911b510f8e5ef86e314a632241db92d1270e30ecc588da8864300cc1908b1515da1d041f0cb3513a64de4a55934f16122bec27d93c70b3a58e4596432180660c8469a839d0e8236421cec65b0d9e511c44a92af17821b8c5298c790fae4f1c1db8d8b1c7633ea190c74100661b3c1908b9717c2511c4e99379113a226c5da8ba710c2203c282859d2c720d565ec86730df2592a190c0330d9e16ec1908d4b2fba1b8c95d432182f61b3ca238d77113a225427d86a10d5213f4a02886127364ba4bee96751af6358cb1c8dab0df2159c1fc840f064234641c78733334a322c12686230d1217f41088a4286436744b1491df199d00ce01983210e822c5c59b8a812be622ac3368ef915de112445393710b161a9452b824d0b1e060c9bd8adc86430c84467874116310c86190874107dd) (q (ReplayFast.packedGroup 6 0x227c3a887e503b627d23f2c57524225efc4fd4191809e013402984b9123e0354010801f06ca06423eec95925151f66224866d1e651f2e33c92068f8722d4026804f0f861f2c3ebcf43128a3a323e5c3d31c891f0e03480672e9222d43e0c04d009e504c73f47bd8b021ae23d5c3030de64fd23d4d3d10e3104a6acb81290a611e8608e8de7030d1e76371962d2ce51e6ea2a8bde8e4f114c3934791809a014c48799f305551c9e332840c893f0bec24f4591872e164235fc66f088e131c24e46b392e210122cbc5bd0b2d192e2b486b30a0a642ca3f45838d124d122a6c1d102f20e1c89383cd229d14ae290852b0ad5119611b868e88171d0c174c4e9074e16642a685830e7e09cc2d486330a0a1b6c385840b15e22b7c58c865109a61124a87883d27362054412884508ca16c41f58573284214841748e2b1661102eaf988ab104a102caff8acc881757cc45392b526e222ac41283b72bfe2b943b8858f0816627a319cb1515b62cd44b48aec8bd3394467f45838e161ac22a6c3a70b321c2c358850784c61cfc53f8a711d822a0a25dc8ab104a57fa22dc385150629bcc6d862e874f1b6c22d94c1074e1cfc2d48505079a1c2c02083c70a420ba44df8a8314fa1be41a58211317d116e1d3873f09d2006402091791b762cd453f8ea315310e9e39f85a92c26116c2a68583074e141c7cb84ba874f1b6c39386350c5a1c2c81783a68a0f116c39f85a90aa2160c2c285072706535c7f98d968a0f19fc36d87270c96182c2839279219a41ec86f4507950629fc6428a7a89771b6c393862d0c6612ec2c29a02890f0edc1d98c6288b71b6cb0985050e1651fca608e030a425df21d7c0f30fc10e9e243896a854320f445592d284e71cfc1318b0f16460a84b098ae7089209cc74f895715a909ce139951685432c8c1c18593075d09ce39f82630db6062c0bb8b0f16461b8c22d83a304e62c6c2d38b1f331e1844282991e84e70e9c5498b230db61c1cb0982a10e4e499c5738f911636192c2248b1f04e6184433684630c7d116e392859915ce11247e294ac8347035429085e88343449c8a781a1034641247958521091203521ddc50508f90ebe1d18ad484c72f2c53c8bbb0d7e2dfc13183bb1799098e20b8a790082001c35f8b7f17762f2c49b870b2c2614645c88baf0b4e169415f847d0d0a2d0c28485070cc60ebc131840d0a2e09f422d90aa8d7f105c53c86bf0b4e1e2ec5c80068d7f105c53c89370d7e001a20bc78b16fe29e420b8bcd071e2f2c327879116b2244c5e7879b2b522f223cdcbcb0f222d643388a79082e2f343c58b7f071e193c49a893112262f3c37996e704b22e823c8d837082e1d123c5d629082e2f345e58a7916860e5c3c58bcf2b522f24335922113660b5416c82111e622d623c5c8df082f2f2c49b86db0e7e2f3c33684170746584c5dd8b910ed642245d7441797961cfc5e7866d0e1629e45bf8417075a2eec0c58e9f18422ebc28c8b6d070e453a20bcb7f17961cfc5e786e30cda29e45a18253082e16645dd994316da22bca5a441796fe2d0c5e5873f179e19b453c8b9101d62eea111d7d5044e4a9c341822304d2105c5208a3f028e53d2193c32709591e16356909a8efb10bcada477b885e057c3ab44b1896252223b8cae5159a060c538476f85464b0487544418882365a3a9c1172a351cde9f9857e8e671294a44472d8492282a38fc1450df216142b5471d929a3f0a380c2d91d8d1b868b985c522cd1b2e0c089fd1b921a84354883f2f7618a431098268d93077c0ee80828d8f15d46ce447797de11da362c42708c61fd43d445b98e0646f2019c5bd0b7200ca361d3a728be0bac79099ce8d7f1b7c51e94988d73013ca1346b18a32001a357c66b244117ae2f5865b1a5917ae00b85eb0e8234ba2f5c5eb15c51a8e36786e3312d17ae2f58cd50d5e58a4603865d171a1b3c35187148d5f0e5cb148c068d4722549cd97dd1a4917ae5c6838f0b2634922efc55f0bbd005e571865b1a5a2e34692859b02f6005c66a818b0bd601048b940178d46349c5c6865b0b362b8c0e880172b5247649cc94c90c264a9200bcae30cb6674400b46a3971a3494571817b0cb634b469783ed1a551a2e1d48677899a14844d4465b9a56196c603873f1a5e1b8c571866d171a4bb466a93ab11565014ce88c9f293e34a232dc73f1a5e1b8c69593ab114e4dc445594050cb60eb4571936f1a4a33540c097bb012e163430c81f11a521a6c2f9465b9a561cfc69786e315c6327c5c693ab114e4ad469294f32c523352324c3b7071222e41b48895114e4b0a2b7c1f1012d0366a53856f01b119061d983b915bd18fe2f088628c6f20fc3a8882d2d2e16cc2d889e3276118be55085ed156a2aa4317863715660eb453589692c262a8a31bcaa90bda2ad45508c3114d518be55885ed156a57e4af988a70e9e18bcaed8ab28c5f17b455a95f31156501454286530dc62ab4a4f8a9f07560bec4cc462b8aea4822312c70b0a3117b653585ed154a2aa43128aab2bf21cfc55893f7156517b63158aa9154257e42d18aa70bda1cfc5588ab30c9e445c389462bac8e189455586f315625b9c0ed8aa48c4b57bc5588aa1155217b41f696228c3f193cb26461d8d92145c98b461786ba0a6a0f2c00f03ca0a6a304c7711349181e32e87148c0b07e490445fd962a) (ReplayFast.packedGroup 6 0x2d42315c2dd075a4794b14866d0e1609cc66c8d31184217ac28c8ca3070e164c13142dd85ba1d0c69f42dd84d60eb416e8d41001e07c438585191a5e1b9c31542dd99c216b45788cab000e2e6c16dc18b0a9907ee33884d303f616c42da82dd05b615f42bd93b48c7f19c412b863e8f43132c4214797847243ba3c8cc49069514f637c853c8e7b0d74c66834b0df25f7a38ec5190bd51c06c4f86a9076e538235cc64d0d711b2632986e3076e50bc84c95d50f3a0b7c17084d71b451ae637182fb133257ca2e8d81d1139141e577873f15e1028e31e863501ee11aa04ac0a31506025454086b9112a4abcaf98a7e88b719eccc34095812a29a43a183ad0a0d02562e88a6d0d9229bc17c80a3012a116a364c0a315060254317867b0dc61cac45594050ba229ec5369629293e29a204ac0a315061b8c2e88a6d012a29a453f93ab11565014a4f8a7a812b0bac04a825d25ba0af4167409585d6028c541874304c629fc3418a7d0dd219a43448a730e5622b43a884cb0b6a072c334868314fa028c54186e90e5622a440785d114da0eb41eb86d301290b363318c17057a0b322e8c7430d9117362dd85d10baa17342c846c98756141e283961314e1141e22f85068d7352a453d40a381460e0c39f8a810e1a1ae4b14867714d20e4c53646b98e7e2a0405183830e1a29bc1c4867714d9028e37986c92dce168c39f86b90e82028a364ca730e82098c39f8a810d7229a453f86cf0c0e2274412984d14f51ae6b14873f150229bc3a08a7f04c6193c3678715113a218441286b90c5e095c379868b14da0be436496e7327629ca364c73f15021b3c53f864f0e2a227453b960514e6168c53a86e7131d1a2e386868a8d7329fc12e82eb27ae0844c3097f514f9177e367885a800b00143d04597800a165a111c0050445170e00286c88b2300142ef4033800a00ca2afc0050abd0aee00282ba8b0f00144764525800a286227bc005198913ae0028fb289cf00146fe44b9800a149220bc00509cd100e0028de287930014ba042ef800a170a099c00502650aae00284ea850f0014b814191800a28ca0c7c005146103560028a2e810700149db406d800a0bba018c005006101ae002808280d3128414c4067a4ea16bc93740538aea01463738636802f16b4b4b858f0892005a027c66b07865914346404d8de65b9cc1b86f317522d4cad48ba50ce21d04367864f082e5efc3898575113a226c5ce8861101e1414b2540218ca61c0200fce6d10e10016002873f01aa007c493818f000a1d0c026802114bd0136a1f88a726e20134cae8a1e809b00143a18021803e0354034806d04c6161c0274005809a014c028800509720354034806700d601b41e48021123e25444aa99f7125d008600f80d5031e0084493418f81aa01340298051000a12e448f40218792679c06a802104c600140288053009a250c20192932516131c2ca8916809f00140288053009a013c26587dd0e3900861e4801f22fe679c026805300a2001425c80d50fca2542002c0050e7e0082002c0050043007c01085a6800b1ce40028021003e0144143859a800b007c06a802104c625244938051000a0004403873909a60a1c48b4021803e014406a87c300d2019c035806d0042249c4aa99e70fda1642010c01f00a20354029804d1292249c33686eb0042247c497872b0ed622ac48b9405339a1654c0783eb127e5de436a874312a1008600f87291b89007e06a80530042007c027818f129206442b487bd0312102a0c8c581031f0aac02880d50f8601a403380530042007c026806b00da13dc90786b9031e24bc48a81811aae1fbc0c846b98f5613de06a806900ce01ac03687450e16255427b87eb122913de37180d50f8624cc48687970a322442174c70f0a310aae034806703c10146028873d09ee008400f82ab03120ba2155c0510e7a0aac33084f70db6035435c8949003258c227bc4f70e7b1d0c02844f780a20aac2cc82ab00a219844b980d5124e2524034806b00ce01b427b89550f8663a44539371122a5a6449744f781aa24bc02887fd0e7a019c036879109ed1ff63e180d5124e01443fe82ab0082584a3fed9e701aa250c4a484c30b42247c225881c8b23250c48f892f22f61eac48a405180a217142c847bd81aa2544327806900ce01ac036859f0b3a25544979377123d164606a8951079201a4035806700da16444aa866d00a224bccfb891f09c6245c3b587bd124d16463a08050897f58fc38c43c981aa2522028c0d51292019c03684f7097e164426180d50f8601a4028804d00d625444aa89150c9e19b41c78913079266f4486459181aa1f0c3c885a31292254448a892f124e193cb4c93372bbd12fe155806700da13dc26180d50f861d1425f86851292254448684e10b22242a3e0c66f04b10356034806701aa07843e047d785d2169a06ac7d701aa013402794130ff9201e029804f242a4a5a3ebc5c901ab03540348067009a013c0f087d681ab013c026801f0042062406a8807101b432c7e981c1201d201e3e1817b02f226e206ac01f0042062403387c300d2013c02680d50042007cb3592df0baa04d497a8e788fd71be43f547fd8b76002a3fdc72931d23b323fad2e70e551fc6375989a8fdf168c48f44bf9c2230cc25f47ed8b42243a3f5c30327e90a1e029804d050e16923f2c6cf2bb6))) (q (ReplayFast.packedGroup 6 0xc821e1cb370dc6630c455882513b62ca2190c6cf2bb6227441289db1655074e190845f03a6171427741d3864212ec2e98473078617b420c84470ca2117c0e98b2f103a616458588250b3e12f41f741d3888e118441e85b107de167c58b8095161632bc71d81d28b63111c22f84bd8b5a212441e80950b362c5c2d885b50b1e15cc0e5868288331b3c20c85d287870f0c36785d3012a031435f881b07f31d3ca2343c3812a174c06286bf07861d041f743c3903221b425d85d3309a2ca2190d5a9097a1d0425d85d308e614ec1e183ef11c60c8458e43c38a0a19441e1857307f21b94c2c8871101e209c37d86cd0da6144417d8ac887f32cbccf88b128787111c337855907f20f0c59794d52c0e22721e1c6e5078512f622f874109de174c2238473000256a425e881d253215d458e43c38ca20f0cbfc98588d4f4d644ed45858b0a084a25dc73f09371d0c2e9871107de12ec2e9871107de17ecc26886d255e67a458685050ca2111c23988190cde311424d857307f2219a25dcb2b097667a234fc4ef1dc212422e9c5d315fe1a6623986512c3264ba2e9c5d30e7e2bf22e9c71108e6117c2e984ef15ee535444a889f27361d442da85b1039615cc57a859b012a11242c7868383663e722e9c74115fe081457a4473898e11cc57f845f0e823682239c4730d9e26dca234473898e2bf422f87431b410fbe1398b2080431b3c01086e70aea2c64389812f8c6e227a010c6551655005e58480171606007c3a08b0c802f008458586cf0c9e007c5868ad1025e17b400b8af32bb62274412993a802f1b3c38680951602060caed889527364ba400b8e91095e40f2097c02116161b3c56880951602610c44a95da80430fbc00fcb0900422c0c239801f025d11ce3a18b0a825f19b432784732ed9007e568866d025e007c5858a8f20260e34bb644e183f2210a1f7c73f16190f961d9844b03061e5435286990d3e1a9ca4643a78d0a13821b9c64d1331007e39485f907520bec582864d003e04bc585864f061a19b439488d711b617e44ce83ef0d1e07c40779209130610bc1b9412f80421d0c139402180423b042f54021874e57cc45580950e5204bc1f2862f1ab2008454743a7812a19b458583a7151e174c453874f258e2af434099d115a11a061db80448ba7025433685d2874f2c2c04a83a72c522b421d3cc31160104be336812f11562094aff85eb0cc21664b09917908fe0e8c5478abd074e2b421f2cb0d0d0657cc45588250e1602543368e3b2b1a4a9c37b822715a210dcaff85eb07ca120c54783a7319a2af22e9c12f2ce6096c1db862f1c762b4225ecb090e7e12f458544918ba6157a1cdcb7503f22d3213cd58d0dee21647f493970f7261442348148842b0e84361420d842a1eb445f41e7a086469c82c40d584d60e8c39f87432c26035427485a7041a366433996292a2e4b14ce8817704da079c05f93c70312044413c88d907aa35b458a849104e509e660d8c230ed63032106c26b0cda57cc4558825041a58a47c9868c841b0e8c895826b0e8613a439f85a701aa182cb0987112c5249acaf988a9101e22ac41286e30cda0d947c9885701de0e6c1d2827504f2482c7ca873504190e6e4128861280a1b44a3b9469323a279c2f9803b085611940af8311073627743f1986112da1d6233ac01f2bfd03561d186db01a9124633a88a681ab4b1437b80d5092119d69b8801689cb05ec99943a7b1ba0edc4ae41d38e82074c39f8d0683a71d041d381d319de66246728d05097b1b3c20cc46132bd074e1d3841903a6134c25e94d5113e1d449ef8ad0897b66240e984d30832535444e889f08c21d449ef8ace83a710641d3874108be0abc67989c9138a662403a84ef19d233ec36794d533e2342ccf788950af615f440d8847110e4e6c2da96750396074c0bb8e97036606c466d8fcf284648ac33a82c12f6e2b6220ccb85074e2dec5be998916f267bc4379136874f50f45be8741287a2b4c3679447113e1d44a4b8cf483db18bc0f68c4f18a213f41d38c530aea20dc5a743a798b207b43a18c5b189e1bb43de437782f65a5a0f6c1ed18ba0ddc39f8c5a83db07b462c83a733d222ac6298825309a31520f6c1ed074f0ddc3a18c5a83db31640f683a7115657ca1d3cc530a765014430882510d257fc40296ad18a907b66298c4d18b20ddc62d870b0a762b6462b86f50d0210649c1823f2be622ac41295ff0a0a1b6c62584052bee19842cc845311a207b427283a7310d121e2d184c086ef121c6298c590c9e1b3c2828713113a226c44a8861104a203c95795f318ba44dc62685a306ee072425e43778de2168c0e48376890f1ef43718c59169e31449d588a726e2121a3dec74118b91bb65f398e88c570fe4cef4487afba18ba1b0c38728b5063e05a818e85bb3c1422d41a39dba416409181a285373564021c29b0cc60eb43d583d12c520d7c1ae83ad0316121c16e972b00850b761e983610e161b6c16e448794e21bb45cd42dd9cfe0ce4b77851485370b7433183ad2c521eac14d8aa3159a0ed4b3988a726e24ad457292b714e10a6e33183ad0f5658a416e862b0e16121c10185190bd663a4454880f10561bac14d81370aea394c9d88d328f571a2417597f0890f062c2d680070dda1eac243854d0d9632823d5c18b19ae312c0bd83b922b11bb65b28b770dda) (q (ReplayFast.packedGroup 6 0x1794017810702221d1c1be8e28805f00ec0b48801026a3ae42e480131c26011c02a87e10176036c7428065046e08cc74d832d1cc900ae0cf81931b7e38a4bcd8eb28027015402b8eb1002639ec01581651d4e00bc754805f1bee00fc115822f1d7a3a14041819101fe03d407d8ead1c9a377c6df85af033e06e415c81d6807f017c6fb8037005e3aa40158165002639ec02480571d6201542f385e50bc608643d7875f0f5a1fe404f8243017a3a1401f8ead085e56d43ab8dbf01b6038c9068ddf1d56557424a8406807f10e4081803e817b00ac04f82430bce178c0098e7b04321d7c3cc805f1bee00dc0178ea91d4e012402b8eb100aa5ecc7568439147200fc72680fd01ee36fc6ef81b933f1027e2f385e3002639ec10c87a70f4600bc754802b02ca015c75885e11cca3f64138809f085e3ab475e819104923a1405e82771b7d027e2f385e3002639ec10c802b00be1eb46fb8037005e3aa40b2804900aa1d5c06d84031d79017e0178ea900560d1419f8db1095900be0158ea702ca004c73d80571d62179c2f285e30bc210b40178df7021e051c1178ebd1d0a0fc43ff87f70f5a200c10d82b91bbe091c21b8eab081214ec0a4402f80ae3ac4216802b1d4e05940098e7b00aa179c2f285e300be1ffc3fb88010f5a200c3bf8219043608bc15782b91d7a3a146ef824701ea10dca368eab1c52101cab684952d6a36fa015ce9b002639ec11885e70bc608643d387771d7a05546fb84010f46055c732815b2d3600bc01380490bc200ac04f8b2480575a6c0158027006e179c2f285e1024a1d240c48e292b7a05fc0be8cf682b75a6c015802700aa04b408581891c51055e2f385e1062a07fa0aace9b002639ec1188ebd1b62043c0b081471d5204d421e800f064e0914ba141478bce178c0098e7b04321e9c3f480571d6217942f08e1e802736c41a383490026051c4b884050a2e3aca0a3c34100260584087800f0269004e1a08e9b1bee100400987cd1d7a64a41568e64802737dc74d85e10eee1e8c009833b1cc9017e2f285e107e1015e02f8db102aa015c0a3851480af3a6c02b81478a3a3aca02bcea902aa055c02b8db10bce178c29b814702ce17942f087a70fd223949118eab1d5a15542e586931d79055e6d88231046a39ec732834706921aca0aac50f1d6505362e78eb2828f086473d834706921012030cea900bf146c759405780be015c74d81671b6208c4030405facda059c6d885e70bc6017c3af821900c339ec1a4821280bf015c1868e9b00aa681a02bcdb109f101566d880551c9a05540ae815b029e37dc7588e9b09f2384a02ac05f0bce178c2f080551d6205640a9815f1bee384c74d83411cf608643d387a32cda0c34196814680ab015c02a805f1b62179c2f285e300c2384c0a681511bee3a6c1a18e7b04321e9c3d181571c5204343a4837d811a02246ef84891b7d055e2f385e132ce21440ab434380c2384c0a88e9b029a37dc0a58db10686084a0abc30d028f07fc732406180ae015402f85e70bca178c0a38ddf00c2041c08b810f1c5237dc04681570e923a6c3d38341064b086473d406180c2017c0a58db10bce17942f1963d2b864ca429d8eab0812202c3d6821906f9051e030805f029636c42f285e301e6051cb1e95c3265214ec755840910161eb4192837d9cf60d041a38e9b09fe055c6fb414780c2017c0a585e70bca178c0168025028e3cdc08780d3055e37dc24a81571d360d041a28e7b042e1ebc3fc84071d5610d43968cc8864b179c2f1821884b31af41928542838709cc38686b10a0a1bc438681c30a4216142b541c384e61cfcad48259055e0fbcb99837d2dd2035ca7e8e9d03850df6378873b0c7a09cc39f826304b20fbc2828339079a0f54a64939906fa3a4c20f82870792666220fc63d06fa09cc9608c1314aa3f2c15a913487df5ccc28286f10e1a062c9b584ab000e56a420f852107dd107e28285710ad50fbe0c581170312024c18186f10a0a062c25580070e7618ec31e862d2b524dacb9983790a220f34a0c859b0a3a149c2ac95a109190966239983719021bc412c83ef04e61cfc6418d0729f2537c00343ef84b2098c37882730a0a1b3c1f7998929f2001c2558cf51d26107c67243ef8d9e31dc0bd841f07dd096637882590e7e320c23994f884b309cc12c847384e6106638680410cee001a12cd5a90de253e463f866b0de253e44c28981071e09641f7d73318cd09ce20c8383163e0fdc53c827300e20fbc32786cf0e2a225423e939b09f62c3c749858c88330fdc386867704e50fde1f78b1f164611cc1f68b0e84e729e40388ad504e612f4317427395820fbc58f807104e60fdc20c8ff1113a209443084ef0c4612ec549825d0c9e4f5c10898612faa2c7220cc4bb15260fbc560807104e60fdc58f8b231fe22254c5892af083113be0388ad515820fbc58f864f08e60b4225ecac107de0d8c58f44bb80e22b541298ac105f20fbc36b827307ee26d444a92e906de11ce0388e9e88b71bbcc5b4071963e0fbcb148a9300e218bcce88ac12f962c6a038d62915260fbc58f864f04ce01c4591866d29be2b04963889d112a209495797d508334f1c58e40719a860e0cb148a93163e0fbcc1b80712376084458e86cf30c2590430343c388b61f7cc6c43218dee0c1c20241d38ba612ec0e983c30d32) (ReplayFast.packedGroup 6 0x44cc160913880c7018c03dd167095245ca031c5af024e01868b184b322e5017e01d80612e9e459c892806322da16bc2178055020e38e429090c900be12cc8b18541137e4ff202fc03b01064574030974f22ce4494031916d0b5e0154089802d1e52039471c8521219200d4069808900f614b4093805f22c5020e01d80612e9e459c892806322da16bc21780551e52039471c8521219200d4231809f01060224bd78822813f125425991630a821b12044c67f00764f148cc83c7010f08dc8a04083a2ce45b421784db092a034c7f9917480c7018433f85c10081018601d917280bf104cb7540578ab6648c67d403b80760f3402a80571d12148202bc03b079a26fc030810d00ae3e2c0a983c73036020c4f58f3d0f021e6402f81d9079626ea02fc5ad00823e4202bc05f00760f3402a83c73036015c02f803b079a01547448061208a0f2c4dd9199020a13fc356851302da04344df981b13d61f4c3c48787061a1f1409a8087055e0b1c16282e705c609c485c96650e461d0c031840d04c601041a98277285a135c7c34087804a669cafb408380760f2c02f803b079a01547448061008e606c0a8810d137e27ac3c387830ec6015c04481950f021df4828808300c600d48cc89bb2dfe04fc22f8dfb2399020e07b832f015a59944dd827105160a74b6b80af0946471c22f84f280af08d411b8063015a466201dc0550cfe03cc0b48083013e1484043813500ae1f843a180250b920f54068803b0ede300c933409f9b96067475b4087861a020c02f803b05820792041c3d30cfd017e02a873d010500ee849805f0076067473a925281070154041867f2cda67b2041c05501e605a402b87e1026a17241e6874307aa0094068907f182e2fbc9334063a30206547a540619e2a065486d405f9e2a0674879405d84962f0a02bc0f302d259ac09a8025061654240684055802201541e6818d146e06747864055a08e3ca40d2818d079a0042025c5c722e500fe11881e306220d6c29c403b9e2a3d6c7948f7b0fa63d9201cc427019100de1de8b36805f1774871402b8a0a04a2009ceb3007200bc009805f1c9a00ac754843908ea5e42017c03f0072124475940138026384c01d8df7021200fc7588037027a1e0c01c85e3005e12540258eab094a3ae2017c5e50bce004c709803b1bee042401780470e9200ac7548039087231ac6df80871d66377c23a84f0806f14ec01c802b1d52004c02a8e12805f00ac7548037005d01562a08eb90e663aaa01cc0391d6200fe0158060807300ac75480131c2600e4084802e807301740098e1300c6015c726805d010638a40158ea92eee596c75980390b5a062c06a84b90902166a01ccead00ae393402e803f010638a402a803b1bee36c42448dbf2eee12542b980390026384c02380e9085e179c2f2857f1062356c053882e8107004c70981bd1d4d00e60158ea90026384c6d88037007200d46fb8e651b7e14a407c84891bbe06ec714996702225ce4049884d0a5a04cc10084f6807f01740098e13007e018e6ef81c11d4d017602b8e4d1d5a00ac754805d005f00bc6fb403f807e3ae202ec02b1d52004c7098047006e042475c805d0a76150401f8eab1bbe10c4a4484b12622038c24a8063010e02346df8e292e7214d4bb940638bce1794a28405d9d72004c7098109006e10bc0158ea9008e179c2f285e310d602e43c18eab0e920214759973d1b7e021c0448ddf1c0238a202bcead0b5e15cc02b81cb1d66157c131403f80563aa40098e130a761504b6c8eaa807700ac754802f8a523aca015c5e50bc200bc0158e1f1d6100ae01785e50bc20fc402e8ead087e00ac7268171020201ac115803f1bee109401d8ebd1d561e9c2c397290f463a6c0ab8e6480570174756802b00bf004c02f8e12805700fc6fb805d1d5a00ac00981ad1c25017601785e50bc2488a01fcebd005e17942f083f1088605b42f385e100c6017421584251d5a3aac0c88e85007e393401d81010f4e01acb9487a31cca07fc0fe830d04e209dc6ee8dbe807f004c709803f00bf06bc0da8e291bbe5ea475c403f8886015402f8ddf01ee129c01f875f0f3207642d682d280bf05b40c88e850886004c709805f05de365c74d87d11cf5017e2f385e301fa36fc02f8e7b0566182410b405f8c063a7201fc5e70bc605b46cb8324805f00fc758802f1bee147c759402f805e393402b87f70f02004ca6c8e1280af004c70981b71d4d00fe0178e4d10021dfc0098e131b6215cc01f8df7021241b4ad7802b1b7e3ab475984890b5e157c6ef81b504c500fe759802f0ae6157c0098e131c9a1fdc01f8e29082a377c0da8263005e39340098e130fee00fc71484151bbe06d43c080550aea050201fc7810026384c02a813a805f1ffc3d6802f0077178c216842b084a3ac47568ebd1d5605c408084412e5239ec1168e64805f20043bf87f7100600ec0098e13008e179c2f285e3005e37dc084957b0e8e00fc71480571b7e021c6ef977701e612542038eab2db63ae202bc02f10021dfc0098e131bee55ec2f2803b0fee011c2f381090e8e448401f8e2900aa36c424497731bbe015c0b78e9b062a39941498e85046e0384032405787d668bc02b814d1d61015ed1785731d7216f4298403f9bee004c6d88177033202346df8a111bbd00be3fb803b0026384c0238db10bce))))) (q (q (q (ReplayFast.packedGroup 6 0x4160c18103aa2a1c6c080c89527363a42078c10101fa040c083862f01e219749bb86e30d9e274c08294ef0ce605dc9e18acf1d86005a078c1070c5e2b4c18186e30d9e53dc44d8895101e4abcbf080f0820f19ec082c6cf200257c2081ca9115121b8c36792bb26ce05dc9e180952a26431431741018b32040c2cc80fd15360414317867b0b322b7458b859504e6183c45594050e1e041c58585050a7a0402083c6e31b9220b43a884fd0fe251ec2ba844f0a8a16cc0a7810d131a0614aa0878c820b04142cc81039666166407e8add153657cc45594050205041631783b90129040e2cc94df02030164a4f8b2881fb03f407fc3b7012903f62cc80fd162e025430788a7256a372441f870081fb03fc548838d2a4e225445c809481e34f1c589405980b22b2407e8ac680b31d0c02c8ac704e62aec07c8acb01f62b0a02cc101156e2afc02c8abd01f22b2c07881050c5e040c564859915721124a3d867311222b12081c0f915962afc02c8abd09fa1baca4a88950205041607c8acb157e016455e80f10cf651ec2248ab90b32274c5644103a9522b0a080cabf01f22b2c02c8abd09fa627c04a4059957e03e45658059012a040455b818b1862102c564410181f22b2c2748ac902021a6c35088d3158d04062748ac901f22b2ca558abe80b303e4565850503922b149e388a9101e01642b980bd1585016607c8acb0a0a072456293c71156218437c805881fb230c07c8acb275603e43718aca81e303c455b8ac701f22b2c06a8ac901fa1a5c37486eb2bb62b1455e8895012a4e5c957825b0c5d03f656380f9159603c455b80d5159203f446940f1820203c4564410181f22b2c55f80ff9862025207ec6d5158503c656380fd01f22b2caf988ab104a57fc56380f9053603c455c40fd84e603f455c809501f22b2c1b28ac7157e164caf988ab0e86501423b99dd07d65ab456140fd84e603f43a18ac881fb2b1c07c8acb040a2afa07dd9e926ae613207cc74104e603e455e85750dce1cfc5648ac70c9e16fa07cc73f0e822afc56486cf158e09ccb998abb27ee0252078d61315862b1c54388c1118a1cfc1d1874315962adc13986d10d920252072cb4116d62df45de80a904a6527c3da8658801b47d484a923b001a4532023c3a9008d0386386867681bb24ac80640db802a3852069c3230481032635a8258817b1b44cf540bb81be0b5a05cc5970b35028e32280a2816f141438f40b3860e62ea048c6f3012102be384887c815b1ee406e4003829e000a053c38f231d027e6c78d17038e358204ed12b1a860752044cb8907122f8a041c3b7077207b203dc6b51d01018e35680b280c3495485181a51ef9017e1148b4a80bb30045fa4055a1ea453c0de92548097005471c804b053e37940258e590362191431c870f07963b141678e95056a2d3c0c08b5680971c3c6f286450c720f541e68ec51d2a0b3c75b81bf056a0d9c5a74015802a12240258055078e461a02ac01509125c1c02583a9079a59b46f6404b802a012c71c848880970054b8395230096122415e86b71d8a386475b9775007606f40ba404b802a5c1cb95866501e21224b74975b2aba191414f82eb329e058c165823903c23fdc1fa93b8808f025c1ae89ae807711ec02e40258b02192a00ac03b00aa005402f8169008e009439e8134808f00ec030913900aa005402f913322ae0ac471c8521219208bc79480e701e605a43f098ab01a2125434482cb0c8e09940259167008e04d401886df0b92176c1f384b6808f38e429090c9008e05441e99140808f044c0168e39008e10bc213917522da458c30084fe809712542ec84a7013e45b2023c0e70b5a011c01a946301526014025916680c30f5400a405f81e61f847948e331c72148486480f302d21f842ee91670b5a054c8ba8d9720d610dc8ae916308c60f6c3df40158076015471c852121923ca4892867f00be0c34197832b225a4504030801500f6018c8cc407b85824bc200ac0610076015433f805f06564504197912d046a0c348928e390a424324794801522da10ec031913901ea08ec16086f72dc9018e13b80b722ad018601d80550cfe017c1959141065e44b41868f29224a38e429090c9029e011c899806322da10ec030807b010610ac291915c810708d407280352de501860f190c9046a4494072814f008e020c8b38061084e10ac8b1915d0aa65222041c43f0bae2aba031d0c9226608d4794912501ca053c0238035002a018c8b380f728360abc4d6875f0e9a108c069941b0052027404d80a680c7078c11a842f00c308344c882af25e244e200acf29224a03948648495002a018202fc03b1e524494072867f00aa38e429090c9006a017c0148025013a026ca308135228201fc0b6916d010602240318e390a4243240a7804703de029c8b385af195a049c29d841b22c5029e0238e39155e16b409391632ea2107429d82950bfe1d6c206842d0dba4572044c055007619fc02f802528c24504041813502da45b403b807f1e5244940728e390a4243240a780350112466405381ef055e0b1c4df82f1225a09dc3cf85ad0b5e2abc8b340a79e52039401a8062813f00548b140898582018c06b4083846208d411b9133225a02b489c405f80763ca489280e500aa38e429090c9006a017ca308135228201dc0b680d301a245b40318231046e) (ReplayFast.packedGroup 6 0x134c05e80a90192055c138873f08be09ac38581130a5e19a468780eb1b11044e00c84d3017a02a439f826b1ed60e2c08941518822062c7678f28819309ac00c873f017a054426980a904e216b422f80c907561c941e680410316055400a83390735032613a827101920304bd88ff324c1054626980a90cbe2fb443788130f66652c2338cff0c5263c2064c1f104ea11747b78f731fe65c6205ec0190e7e02f406483ab02a2198c312815b0ade1b4426981571086645c05286710fe65014438888d17da394c16a8c1718e9056e6c482b71ae9055e32886d11086645c310881682ab36247288bd682a31cfc0648019017a1c2c61382b70a323072064c019017a1cfc0648b4d1ca2309a064c3ad0e7e006413599490822062c06481138bd22e22064c4d30b5a117c0648bc5198207441c3911919ce4522064c5ad000e134c22f82b71ca22dd45dc83870a0a452434f81c922a23a74b8c40bd8b5a1cfc1358d19187a02f40038ccf05b62f8205ec73f0e1602f42ba85191af502f600c873f075a09acca48d191b221c2c28c84cd1b4a35ec28b916b1ece20ec643880f0179006639f80c900323502064c113003209ac0a887431656584c2cc8181008203220a8c66104d616648bc874308fe00dc0038bc50316360c2a68cc0822709ac089401984d6006439f811399c21d0c135814d15be104400385990193062c8b940198e7e09ac38880190a0e03246558b9b03161d0c69f80070a99032600c8d390e861c4400c85070e1634fc38e969928ca394a00cc019166a2f840bc8b3517c209ac0c596130e860f346cf804103a2449a00cc66104d61c2c36d85992c261d0c8bc847f079a0f1c0898151003203220a8c3f7185e44340a78cc68227054461340c982aa15d45868c1d197206040a740198df2141400c8405298259b406481130ada01dc3dc93031f9105569e9818b0b4e45bc826917682a333049e9814f85f2527c129838531a105362cc9942829316042c84147898a09ca0a0cae503a62c5209fc13f056a326209fcffd1f5a0c547f6413d8aea344209dc6ef0e1a4a9c113958d10b20d2c03187b908d25d9209ac41705562cd40e98af08267025431792c50c8104a60bd81a0824f001c04a4125860a0882089c6f92a660d3a087d9fd23de0c5c91d410d8b9a1d12078d2f328c2044c1bd406780ce4702029c0f51a8651b2028ca9900a609cc0788a8d0cde132c1d2805107d61d82028ca8d04e601440928a9a80a309cc0288a9d00421b6cb0980cd28fe17ec54740f180a2014c08680f115350436028873f153903c61d294a91136203c1398a9d1ca65ccc54740c787ca18ba029c0510e822a72028ca9900a22a6c809866d00420e9437195f30c22663c194976d07d615cc02c83831e9a2662028c021074a014c36c805080a7008401b8a9900a63e4c1d286db0cda22dc45d845f2be61844cc7942f11560fac0af842d104a51fc346868f08ca2a3c80f80ef32f26012029cf6907490146ca18058806f00dc58b80510e7e2c6201bc05116321c34548803716021bc4029889d280a127c02c949f1621014e963849f00b100de02980c7006e18ba063ca91162a014458c80c7071a0e4c0878ad2818f0b64910403795222c5401b94df00b20e4c7f88f63162100de58a86cf00a22c64548865315a60e3438a889b101e00dc046c74104e5014e58a86cf00a22c6454886710cd619bc3178b1315ea60dc2d08273006e221c3a792c70c0e01641c6845b15a5014658a8a910042014c580808d00a22c5a046c74304e663a4a98803680a72c540298b170db6584c3a1801928fe0fac3088b1080a71ca438887450b022c4460280590dbe0ba4a3f8ad307d60e3489e40518d9e19b437186530e56594c45589e7162100860108a910b322c5c2ca82730d9e53dc44d880f113a20940788b19162a00dc58080512e662bd2028d84d162100de7298b10804303c4029810d006e01442ca82730e1e14640108b0c80a3014cc5c803780b203c42cc8051153a00dc44e940504a1014608680590dae014c2ca827300a24b1c44e8895113e501440f939b0ea2049c046949f020e2be4b998b04811b112c265900932f64fdc337858f093a16d4046815d018d049e963889527361654139810716125ccc57d844b201211e42c740518dae2a64aed889f024a5ccc547901f00a104960ed8a8c821b16640788b3700a60434087d8b900b104362ca82730b32014c54d810d16662c2c2ba86e70c0a2ca2086c0f10b322cdc54d859504e62ccc08685050de212ac02c86d31c765ccc594862f15fa07e433e87a0821b165413985991666141437884ab00b21b4c597866b2e662ca457e81f90f41014e078859504e616640298b37021a005c04a85750dce13f456e81832d2e20ec41593b1026e26a402c847723050436282859900a62b740788b37021a2bf42d18095031607240c1860b22ed0436282859900a603c459b810f0b32014c078810d166d043e23e8476821b112c56e8a9b04a61c3428c805905f202549e693550f25014e0868052820f1b9c2ba812e80a7014c5448acf0b2a09cc36794f7113a209489b8ada80a703c42cc8107021a1b3ca7b889f0b2a09cc0878053002d043e078973315bd04362cc80f1020e0254084c253071a060c38d8e9106de20fc34e889f1369041e54e8a89012a04141c180e108ed)) (q (ReplayFast.packedGroup 6 0x9c0218383075a007c02e80830dc64eac4559405114e3e4c05086d101f617cc59e81f916cd020e0218027003e062c02e8007075a0e0c02380190dc64eac45383cd0e4a410c76e905903ce37747c980ad010602865de8a491701020e37193ab11562094cc791dd0b5e64ba02ec05d004e010c00f8007075a00640c5808301422f02041c18123ed017667d80270086007c003818b0ab647da021c027003202a400f80070316010c2ad914f0f9645cc02e8721016e2e14674961322b21eac04140b78d960e1c76b40438152009c00f818b008e001c00c95f32102229c02186cb030229241db9173070e16645b24043ac26009c00c80470152007c84095f3114e4dc405b818b000e1ca43858b4516ee13f40bd96750252010c8b98cd307a6532437c8f11053639ac76540b7ac26323a054c01f0032011c3719613015233ec66b8b7d0cda1cac9659920815300640238027003e584c054818b000e0e1c05b8057229d02de00c8047004e007cb0980a9070e0be437186db000e1c2c3369685171e134c09e8bad0a0a1be405b852b017a45e407240bd8a0a1b6c92f9403233e413a054ccbd192632845b5866d09a60edc0e89528814332f45f48c22808f009c0238d05008e007c0c58e9f00322f2c1db800722b1011e00c86e30cda011c2cc801f004e098c74f80a9076e0284b398387114e328c65d937109c902a667a87d919b1011e38580470756007c003826303160f340d140a184c6517470b9684808f00648bc9613255a18d400f8027008e098c0bc83b72ce6229c95a92d106c22fca023d8d7192a34045fe949f109e1fcc957887110ae296c9e382d503da5fd456c404380860062013c3ab2c26007c00c870b0a32011c7978027008733b467990810cb5009e00c86e30aea009c0218cfb027a335a021c57500320eac04b81f10dc613f441b8997292a1ec45c287290cda63a46148ef328f6010c0ca81970c5218641428bfa808f0064394804704c63a7c0c580bd00eb0edc8ac404780ea011c1ae83ab012e1c2c37b8f670c3a0a02023c57500320eac26686df003e1fec45687510152674c28f85b30396011c0c580a081530eac04b93190e7a133203ac0190e1614641d59613003e196c3948075030211241e187cb1e6619b43398c731aa209e464340759ad61ae46b3402780ea1fd4336867919d1007e00f8027029a0162013c01f3366007c00c80270c5e1b8c054996f12ed02a600f961300322b6caf988ab280a0eb4544949f15ad007e00c801f15da009c31786e301522a2c16c865321320ed406a8acc8153006400f8aed0e52010c054874307ed02a600c801f15da2b8407d8ae8804f007c00c80a9004e2a2c1d6866331620bac3d5812115d62b84108887b33d1009e00f80a9277e2b340138059070a0be400c86d315da2b9433682530dc657cc0a188ab114e1624c6040a981aa02a46ac8050815302fc13880a9004e00643858adb01fa1b6cb0983cb078e182c37b92a72fea571c7f4846904d259b485040bf84e202a401380590da600643a187292b1a2b6c02e8d9901fa0be436d8673164e57c42ab84fb063d02ae54c84af15f502a66ac80510032009c02c95f311565014a4f802700b200640548ad6804f1d0c0a6801904e6007c371870b15da146432d857531d222b431b8ae4803f1d0c06a80190e52007c24d845f05ea2bec5938adb028e18cc0a084470bc2195c1508815103e275c9b080aa803f1d0c05f80d5075609cc00c870b003e009c58882b70a322c12013c6510dc6009a00fc01904e61b8c394870b05f62c9c58a86d10a32112400f857528f618dc33d8673111e18bcbf08d98817f035405f801908be1ca43198094817f00643a182731c8600643a1827308be23bc47580d515ae02fc1d283ad0cc61eac588862f12d2095c1da8cf103f502fe02c801901532fa404a402785f619d200cc26b004e1cfc56f87090152016405f8019093619443858b2b01822a741d686630e862c64139844909a618fc317825d329e0bac344833b0599030659585e105f21b4c3848905070a51aca4f89cb029e3d7466187c910aa213c16f82e10c5e042c1ac88290ece04ac3ba82790f4a2cc41e086e5022a0fec0c186ab07fe140a05fc0270e7e2cd2054c0270e7e2cd43a1873f004e09cc135801916321c2c15b8519002d009e3a180270e7e367c013873f1b0609ac68480bf003202a461780eb057e19ac3378d711b3613046ae40a984d6009c0c5873f0822098c05f80a90e160eb40d040bf8e7e09ac3a180bc81531cfc1358743015202f60c587d6815309ac0c58743004e1cfc13583cd221a367c684801908be098c9cc979132ea357405491590cc61eac61640a99a1230bca908bff07160542013c0190e7e09ac05e80a9004e34641c580bf0e420544135873f1a320064138845f0e1614bc33480eb1b2102fe05e826b0e7e009c68c838b04e200642d6845f017e5caca9097e9018245340c08d9081831cfc020833917c102fe05e826b0e7e009c68c838b003202a47b783cd1e7a07445f04027817a09c400c845f0152134c0648113004e5ec4135818b0e7e09ac2088f28804f3e1490080c1017e01e40138208822709ac0c581550226141400c845f0e7e1a7c20581c9017a09c4d0b80a904d610443058f2c82ab02f400c84d3015203240ab873f02b5044e39287210032) (q (ReplayFast.packedGroup 6 0xd7400781f101c62c641c78d89266a2274a0284ec8357309c1cf8cff04a62c641c180e30cba0d745fc91cf113a227c3db878f050a06ac0f88123243907fe07186cf1b22193c1f58713113a501422a41fd802a002c00841a19c7a06820fdc267294d07de19a85211e8507be0c5829902220e7202fc45900bd002e290800a821b52a4aed8d72803300640864173803205ca0f6c0192b7500ee00c803a813f006404f405f8032017a026c019009907ae00c879a83cf006436341e5803211da0b5c01902d5037600c80dc83c7006464d41e180323be20ecc0192171075e00c91048397006464b41c780323d4a0dec0191ff506ee00c9012836f0064a2a40b9803202e20dac0191a3506c600c9940835f0064c1a41ad8032531a0d2c019129d068e00c894a833f006447c41998032311a0c9c019176d064600c8ba8831b00645af4185803236720bfc019162d05f600c8a9a82eb0064585417180322b720b7c019165d05b600c8afc82cf0064577416580322cca0b0c01911f9057600c8bc282b70064666415780322f8a0a8c019166d053e00c8b86829700645ed413d8032320a09dc01917bd04ce00c8d78825700646b0411980323222087c0191b5d03b600c8d1681c700646c940df8032363a06dc0190761034e00c8b72819700645cc40bf8032337a05dc01917d502ce00c8b4a811300645ea408780322ca2042c01901122dd2031cf090512148403184cd05120ce4244808500321bcc30697eb2dce0b0c9608476810b4acc00c847705120ce424480850c6a18f412e825f096a0f5cb3e82a2810b006464d847705120ce42448f090a4221d47fd808505d604cc00c82d52bd65c2a042c01908ee3fec64d805907ae1dbc1ab81330da625f2031d255229e06cc8d940058032062c05c802104c2165c504800501fa1d12002c019017200840c586650b2e4dac50485a90e7213240028138809700642cd401b8e821bccad4804b2dce183438680bb067202cc05f97df281a61ac03f807d02960a948d484210c26021411e8e6b052242944ba827d00c609c4c29808701a61eec34a804728c6006c7bf40bfab521bcc19c80b3017e032c18187552fd5032e00c83390c1a18f43169853010e0ec41e583c7054e08f41a540bfa8c2024205dc85328b23c22043c33930a635b2042d5a90de6046403f82a502ce184c98e404ba9920f4c10588088073001c02c4033821e4092004c5cd22e5000e2cf8009006600e400c8033000605dc004859f089604ac2c7828317c500e609d8bc4806700640018177001216745cf812b1751000e00c8003001217142e485c10b3e167401985ad002a3f8c8e891d5224a10bc01c90db0ac2473424c8b9f01c62ea201cc0190006172401985c523a217048ea842f224a002429d85ad05d9000e00c80090b921704019853b0b5a05340018383032e036c718916d0a42057486493ef0175000e00c8033001217142e485c10b5a00e400c853b006617042e485c50012021407685ad215e021c001804b22d9021e00a90c91f8243cc0ec83cb0f3243a487d87691355000e21790af01da00542d680bf1fa2453405d83cb078e000c0439138817f03b42d6804a810b053400a85ad0dc24a5c80d924702ba037c290910300975cfcd104039829a005429d85610a42405492384270096064c85980391f55012e213916d1fa200e60ae857f007220d2004c019001200cc00a801900121724019804b0016055c29081508013006405f8a0900120abc2e285c90b8200cc29d85ad027a15840fa81170a4242b490981892a36507c7739029010a055c0dc80cb20ba1db40ac8736817f006401985c90b8a02fc09ec18b001207146a140bf941215840fa81170a423e04856951b093204f2004c019029e17142e4859f0b3a00cc05f814d02ae002400590d70ac214849238e310706056c24c90152399056e00c8c6518da31bc0bd81ea8013006401985c90b3a02fc0ab814d029e17142cf81770316056c2b0852103ea00247c090ad257a12641c18c6518da31bc7bb8c4082b7006401985c90b3a02fc4f94157829a055a0a7c0190b92167401980bf029a053c0abc15513e604f6290813c82ab3f8c0a6800b1fa214848f5414f803200cc0a6859d017e17240a7852113e5053e00c859d006602fc2e48151029e27ca0a8d0d71e05053e0fa912307964af20a6ca090095051e22592c7113a2254ce485b882870054005413d83ea3a1a071c0e309325c3c4108bab0ee6081426f413b80322f0ccf488a70e9e52a45de412b8b3e1674095936707da20fc44f812fa9522f4a095cbab0896163c41f889f025352a45eb411589fa1b3c37385752bb620dc097408f901e2094430865d04a61f54381866b0dca1abcbc28d5f022a617c37d8e2b05be0b841ee808f0b1210a40af845100c900663a18018824345bc85a81991f19044e003938e8217014454540fd8d0a1c9a07dc13b306d03ae1ec8b2c81cb5fb43c840d5a9be2d82064c395012903061db818306e102fea2c8014817b05eca299696816f1b4c17c87ce80e71c5c38c869b0d3a186c039836e815b40742d790208153195459340a18c9e12fa041c1f7101901763439344808f48b47fc81b92335010ebef84cc804f00643a2401f803200842cd401981aa009c021801f000e1c2c0c58019008e1c940d14047879a010a00cc019008e) (ReplayFast.packedGroup 6 0x5940468167006e63a4455866d010e02544f38592811b016c0b280bf0019016e006801300b6013c1c680510bf9016e006804f0dd619b41c6889880272a64085866d0ed62a42006c051166a014454e815103da1b3c303889b101e0864317853b0bf22414480804f0e12003459888270dfa19ac35789b30af215dc118831d05c20be4b79400d80a22a740a881ed0d9e181c44d880f009e094c32e808d0e124594ac697e100b2036c02d82f705a2173400988270dfa05dc43f853f06ae0034b3690f2811b009c028c08d00a214ec0008095009e16b40c580ab016e18bc1d9836300b21a2c2ba801f24e502de2d6853b1386014429d8001009e062c05581090d0e025438680fb016d04262ba85ad0096193c0c5804f24e645b41b3877109a61ea205bc5ad08a6120c00f860b22ea060c01b40ab812a14ec00081af0aea45541d9862f01f6182c8b8405182ca0254028862f0e821a1c386853b009e2c54306943d0b4a2bb40848495015501463738095009e0ecc58a943d016e2bb482b80510d16016205fc9d502fd02a632780a88143007c9294097831606bc88c404f82e22b6c367804f04e6028404b99c1112a4abc56799e90789028656d804f04e605c40508adf022a005c2ce8ad3040a57cc05f80191156641c49188610c55045656d80a115be19b437181710c9e1b3cc749653070601bc02c82fb13322b5a050c08d009f2b6c569819f02c2028456f809502e2193c0ba95db113a013c08a8016809f209443086850b46121c56c86e5009d067e0b080a115be05c42298ad3159a0adc2698017139e121c56c41758d9e05c20b0cacf02e21b3c569809527ee2b6a050cadb119e05c204bc741012e07b437180a1159e230cc6140a182c20e34028409780de016417d864f0706025c5678aff15f21b8c4cc80a0812f01bc02c82710706025c0f882fb0d9e193c33781751192233456f8ad707321b8c42187e72412260c73684cf0ef621c4232417580de0164367864f02ea2cacb1b80a082eb01bc02c8383012e07c4276884f255e0284063416182ea058404a86cf2bb622549cd88cf15be2bc4a878b1882eb01bc0b7c059070603820b0c06f00b20e0c070806f00b20bec0b881e107060544371804522ca18bcc6f8999010d028601f98df22ca18ba048c03f166101be048838900de2b6405081b5018b1b4c3ae40a181422b3c3a0809504e62e0c56940a18e82121c13980172bae041c569409182e20be4037816f061a0794369809102a262c431798df114e4ad483981af01290246c58817102fe1d04139862f01225ccc04a818b02da06bc1d980c51f9a132ca0d9152812305d437387cf012901be18681e5070617dc0378045036a02841ab83110626024438682eb0ede122447a40918bee0c3431780912cda05c404a818b076606bc81f40a1861a17dc0378045036a0794369947330be084444293d70c5e05c40bf9843012901be369864f00de3754c2f406f871201bc38683cf061a07941c1835706261bcc05082d507ae151c1df874127ae0d2c317816334063182050c66b228902467d3809106961e5c11f906e80df1b4c0da942f036a0e241e78357061e00648be87030dca1b4c186933f101e357cc30882709f608442b985332cda0d2a024c64f0dca19ac38a80a1113a226c07788610f8e203cc30985b104e617c024822f084e057ca318a4b119101160b786e302c201140b8806f02da630c52688ab02ea50bc430835705926182037c04502e21b8c336872b115621844129861042201bc3178a5b2c5205f2037c689042a01bc0dd919482c31b4404340658e52009a022c5e302c2067c371866d0e0a011404a83b721324d34a9b897d2baa1e7411b88ab1152229c21480ef02be4ad46d1806531ba0be43fc94631abe0c74c9283df092e5cc2022c64d010d00fe371864f0d9e00fc022821b01fe625a10dc3830712016417d8e6d1649011645480ff2ce500fe8be864f0cda1b8c36787f3267e203cc30985b32fa209cc2f82310852057c10d80ff0d460114aea8389007e03bc27688eb1b45086e32786e301fe426210cc2d904e219c40f6922102a1085e1b488a7071255249ea92c284271bcccb9420da6e21d3c333420b84aa0252104c38f012907fe67d82f91979073e0fd9459070101c60208070818f054432a80272c522b7c0e786e50bf22cc4c83916516322bfc0638094839f2cd40ff862f07520c340a886550daa24144809165133a0bec59881f11cda19ac0e741ff87520c340a886550daa24144808671133a0bec0f88e6d039f48244c1884310e2057c2178d1481c701640a88adf03c65dbc89e889b07d6203c41394690ae60d5c37b85311e9a66d205fccdd017e038c4678ce0839b52a42f8889d100a65da0d5c3010c4d038e07180bf035617ac5bb8cd7022a33720d5ccdd0e8202fc3678cd716ee33649fb973319a5038e3a08cd8801f003c1cf8cff1632038c1d48c2704a619745e287db0f6e10440c58209070607fc1ae830d1446289c1e681ab0416389c7178e251c5a0a24710823703a2073c0e681b91b065bcc6eb85cd0b8210b4b83901684170bec1ae8521066e07c414280a50022173428c85a710bd06ae00783cd073e10440c58bc516320ea40ff835d230e3c24b108e7f008216ec2d584890952122c0d542098796003ece8800e840316b4013400f99fe)))) (q (q (ReplayFast.packedGroup 6 0x14140e482bb024d022e03a801b0e2e22549cd808b170a62e45b897330156112c2c7817725be2d240a38562811701d400d8717112a4e6c04540c981b222540688be100ea03241048b84819301d4c5c80c916e10366097807481a30e0c03a801b27364abc9b3860f02ee0d9c9598b8480af015c03a40c180ea006c5da811517c24d1c02bc6d517a5006e00d850500ea030402b8cfb05d211b4b148d85197a1b3461183931ec6181a02bcd9106ca034428c8a0917822c541db80571c5903466c88075197a19245e040c1962a01d400d850508fa32f436b87410df2537400380e3113a226cad4866910c2203cb258d8a803701d46b5801b162a674467d838f01a211f43a089a909f6360409b86e70aea030444d882b0a8903466c8801b162a01d4ce88cfb11062f0200dc075197a0344b148c230726006c6c880c1112a4abc5e0825b278e31e471d8d8a803732f43a08d81162a006c5e040d19ad633ec06887411b0201d465e86d70712302c06040d180ea32f467d838903fe35ac37386d71b225ee41db8bc0818301d499a8d84814f01d432a8d948037074400398370035027e2c796970896354203ac16500ea061406080d1021e5ccc09d81d1014e027c07d8118814f0594068810f01825ccc09580df00ea04ec1f4883d103e0614c5c80e3000e1a1c99d938f02320f3405394d081a31ca4013807581be03043a0810f01a203b40b28003030204ec0c5807481a31d0408785cd0182059400180d102760ee408c86f933a24f0c6a196d1079a07140fa941881a303040b280030b9a49da060c0df02ca034408781330182046433d813b02f613d2068c1330e8206140f380df09fa036409d40c1826604ec068810f01ea056c06f80c101da38ec9e1816b338d034607a98370e82034207ac0f5021e26a4c1b8741008601040b240f582ca6744076813b076e45940bc860b0316456a06cc83702c903460038164814f132c24a945903620592045c0a70129017e3a081c280a714841c1816102ce014c2e68f0901a2022c0b9966b00bd03462e68f09070603d4876805f05d64bc4068809b009603f400c408b89124b24960804b0906199406c808b08d5014e0b0838300a60264088818707ae67449794053813204441c18053030d059e0b083830912105433f4161875e10542ea801482af397471e81951b9d04c607998a301a10456131804d176a177c5e040ff809a055a057c38d14690136044874104c601344129405027603fc0c686710bc21934c2686d10d1e17cc03981eb03e25cccb14899d032605740a780d309fa1b9c2ba80ae809b01343a08262809b04ec02684cb00e61a142d6810981c6025205bc6f30e7659ac003404d82ba1c1c026814f109220f42da80b7019611249e093330d4a05dc07f818d027602540ca819725be264c05940b782ba01340a786f3107a0254c5b80b7074e4b7c8ff8072816f034c09d80ff031a19c40db80b302e6194c044869110f216da026c83d02ba013405b8192809b057441e804d0b4601cccac8094809b057441e813b012a656402640ff8e82025407dc68701c7106430640c78076025205bd6990129023e3a0808f02762f045cb937917c1023e3a080b7018e1b7c04740c7892a1734063408f8d6a1b34071808f01f60ca45c940fb8cde131c9bc8bbd23e2138417281d681c72e6c5eb86a7288d02de05b80ca818f1604a608095000605342908024817f2f5ccfb8bbc816f055ccf48461115502d63b5815c811f2d949bc8b6a809301cc02481931772193c9bb8bac809301cc04780b500e61b54024943f17ad012632788a700922ef205ac073011e187c70d8bc4811f055c046d97902b901ce047809500e6023437998b701562e741318ba70aea064400397bf2b522e92055c07305d22d9c03981912c5202d2047cba7011e0644aed8895255e57cc5d5408f8d9e0642039c1910d9e2e9c04682630322576c44d880f00e62e747298ba280e722549748b79011e2d4c12b80730e1a14640558b66811f06440398ba70c9e1c345bc808d04c6247448c82af0d9e576c44e889b112a209440792f9173a14645b382f9071202dc5d2866b2f7e1abc4d9808f0d1a15ec2be822f09b2518a039c073175502de0c898b1016b2cf49638f63174501ce5bc8191012a0e3c03940ab973e52d404a408d811a1d045d5408d811a02ac0468b9d31fa0254ce88b7918422e7a055cb9d03222d9c36b9347173d02360c885cd00a2025400180250b022e9c0c88b672cda26f4298889d328e2e8a039c72f173d01461748519119e1ca404a818b00ae006471c4049a6e21d3ccb69348802f4cdc039400d801a005a009c151001a005c367808d153a07b410c86070c5e2274430916505f60d7437c8d13166100360288013001a0064046801300a22cd4028801302a2013c02c976f11360be4367853b0bf21c240248671063a2cc40718b2a8093004c02881e300b20544367800d04e218bcc588b3100921aba046c0c7165500de33282a9293a02d401b405b8cca52740c78030806f00c409884e68027004c006853b006e0ea410180430c2d00de375804f002618bc1da867b2696229c95a805912ee09ec03781648027003400998b1006d004e0278051001a004c100827331620bac10b805907520d7430583d70b9249ea01bc04502c9004e07f804e801b0034027801300b6) (q (ReplayFast.packedGroup 6 0x8645392b501fe1b8c1b28033003600840c681c720e60db41f082f70706034c1b980888043229c9b8815d00664ccc065801b06ca22a440788ab104a218401b86f9008e052cc308211319a034c369985f06ae0082023c039006e62c41118653016500e601b80ff0cf619e4339818d00e64e5c0a54037806e05dc07f80390cf606349e180c6807303fc0c98039011a01ca01cc039019603fc05a8192807312540c980ff0dc606940d1845f01121b4439588ab11522094407801b323a394c32685790aee1bf4c97885708ca66a201bc193006e229c9b8969702b900de07f86e3006e053c9e3872b029619ec71d818c806f011c01b80ff0dc662f40c68365278e00e40a598b10395011e17c80d3007303fc37198bd031a4f1c8b2814a806f03fc371803710824f641b786230e5500de07f81930dc61cac310965902b900ce1b280c68043053c07f88a726e202548f486cb1492656405981c707060e1c039825d05d6034c4d3803680030004c1c8038800300843a080010de618bc00380332cd500e60108741000218bc01c966b022500e601080010c5e00e400d87410de600cc10995a9008e0e0c1e68375009a1cec394805d01fe07448ee405d8c9e076c38c8c691136203c146404d827a319c0e18c4318e231fc1fe8ff0808f1bcc3a08021000218bcbf580338e1e00ca01cc0210e820004379870f0d0a5b9c31780b70067010400386df00d100866a186f30d0e0f2c1e3805d27863c849b5875322110006010800107964aca010c0010796231c00083d1041d001687f826e80030004b1483cd0e82532400292b3079a44ac1e9874101520e74003820700b200cc01080b8800b00041e697ea8003006c00082d90e820abc379800500725b9c39d95a90c7a084cb14830306f20e040e780cd078e045cb3689752cca0134a06987100fe01dc15286132ee2011c1398bf3027e3dfa026c9752b521bccb738741055e070c023958f2551011e03382b5015a3f9201cc01b0002001416c874101160e0c1d0839f008201c40be8059012a3fc4548817d1706041c54685a3151d0016002912b06121bcc3aa40058de624ec00282af007256a4bff911a80731ce43a08108800b00e473f86f3000a5fac1ba8754800b39fc3a089f30f16001201cc01b00020b643a082af0de600e439c97ab008e02dc96f8fcf04e6134c08540478de61c3ca2c85a32a36047408f84a1027212ac366800704e62a44547817d020e576a01ccf092dce5162000c741055e1bcc00d804d0072011c05386ff052e51642d1951b0002047408f84ab0272001c04f40a78e82029a054d8b932cd011e01c8741008e029e1e694c907a60272023c039009a0abc37981e9186e58eca2c4039809a0abc01c80a706064e2c0e78046814f1bcc02680a900fa5bbc255873900721c3c2908741055e006c071962901160d7c02c80cd12ea027c11c80a681531ce402680390e1e14843a082af0de6006c07196293172016404583c7019a027c73580a79ee225fc0dc8f9e813f09cc00f97ab2465022ec5a92c480731c3c290874127320f34a64816307a60a1c895808b073a081cbf58ca900710136026801b012a62e43a082630c9e1bcc00386cf2dce1c4c2e880728117529414740758b2a17ba02bc5090355006e04f80a90156022c44a939b00ae01d400d8b3506ee35ec1f48d63014e641c6d5817b0e624ccc2c78da50c420732053c01b015602a404f808b112a4e6c03a8057166a0fa40bd889f0f1e1d4444d87c7113a501452e8a591b3e07449ef9333089a163c2c681a7035216cc21780e909ba3694227869b0d5214040ac882327c61de43a59991025a07cc18d409f818202f4053817725be027c03a801b15f62a6480483188183027c05580752a2a1d0400d973304e6041c58440a7813e02ac03a9515112a4e6c00d9697014e5ccc58440a7803602ac03a9515112a4e6cb3a8afb013f02ac03a80bd2a2a227c3c78751112a4e6c3a086f300ae006c0bd80a707d24ccc2c681d127be13ec0d381a90b66130c2558123014a15cc00396432b521cec04f8d1f212e124c2939594817b02ac02b801b00ea032406880d90182037c68688950daa4e6c05e83e901d633ca068c01b00ae02ac054808b01a23462075d73319d1037e055871900e9036600d8057030602ac081807481a322549cd92e91d2103260558057003601d40828ada818332dc03a40a780ea006c0558057014e070c38c8d6f112a4e6c1bb40ab818201d40558389071e05ba060c07501560e3c06040ab8156032456d8075317203e41c996291531032605580c181522cd2055c0ab00ea0e5c0549629187a62e40d640ab870602a468c80e1037902a600d807500ae11bc593805700ea02a4055862f31de096a055c38300ae006c6a1804f031600340de83b7030638b428c40a980ea2c9c36a80a900ae1ca42fe871533a258a444a805915324abcbe993c701d5015e02b874117c2006c03a86cf01564d1c5da40ab80ea03045c299d116e258a45a492c71136203c44e886100ae1b3c5f080ab00e614142ce990706a9030603a86cf00362f4c32a820a8157015c03a874117c267a4453874f025d022e03a93351b49005e225838f0302005cbdd405780ea006c064820d114e030402b8717112a4e6c0458be10a96183c9e3936700e62f640bb80ab272e1522055c0c10dea) (ReplayFast.packedGroup 6 0xbc0049053008d00be017848900226744006402f8b9a007e02b800f0672007c02b804d00a21484017401f803e014400685190011007e02b800f06724acc0198057009a0144290848910be09cc00f9363278600ec051918d1da5015e02b805b879a4aca02bc009009a01442908eea80a31c3c028404b80960532028d12f1d3e38f2026c04d00620f54a6480490012015c00783d3010603cc1d79a33262e0cc49cf807b00960fcc02d82fe809b0f3401840498e1e003c9b193c30c6a18f4018854f010500ee31e86470076529a023c303070200f631e864703f6099c01dc0a3096d00e601b8f4280670ea4019403792823a32019c3a1001100c6784800e805f122442f402b80560e541c880ba80572f941cb81988053108c6cb401da4aa43d40e090048013062c004400b8e820102004c00f0016002400e828909120ce200ec01d0052165c0a680090912007401485970016003c73f966d1e06008600790d702a90026004800b003a00840a681570b2e0102010c00b003a003c010885f2cda3c22010c01d001200840204029807a0072010c00f003a002c2cb81fc8013002c004801d001e0894031966d1c621734003400b801600241e6914f1d760074007925500aa06fcb3690050912329a005c5c9000e0072004c01d0706003c00480210342002c00340258b52000c2d5400b803a003c0048021070606842cb867f1c620a7c244800a8013002400e8021004e4e64a64801d000e56a430991768013172400e80090043003c0bc817b00760e54649401d8036007402c804f001a003c0c58021035e05fc037859302a21d041399399005600942d1816d21c6132c8a44021803a0164027800d001e0e247f88363112a18bc9cd92e9005209cc9cc86491d222c6437894f90b460094017802115ea007c265925c80530164027800f001a1d0432486f907123fc444d87c714962254974880f113a209443083630c5e193c36b82f9163224143c9824d0c461414bea80912c961f042ce8afe803b0074027805905f2003400780290b3e1674018862f006605440f18901120a4f4c57f86d70f8202bc59898b1153900ce02782f9076e085c0d7806f06d500c617c8363035e0b740a84029803a00342c08059009e16443a0803300621be40144031801e18bca0d8363320e01140a84029801a00742c087410052159c28586c109f615a40a293232da2062c2868591006650b4027800f00c6036c1e38125069a00c4242821d019e04d4c4f8140805300342c08591006603dc2198029094e13acc4a953506a2506a014c00d0b0216442198145006603dc25389b101ae01ac014809b00da087cad04033801a16042af818b10ee003a00ec059009e0034007801d00560e243248ff106c62254317939b25d23a4458c86f129f100ae007804f031606bc0bf802b11120542015c04f001a1bc4a7c862f0766456200ec059004a01bc0c58273009e0034007801d0b4608942a8802b0042028400f91b103664532015c18b009e003c0d7809702da05fc8a39091037219bc225802b09390096139804f00b20034007838301b600742d18021035e05b40bf80250057670c40d40258896132c33794d123fa115c317402183a61c347f88363113a2254317881f27364ba43b286871d22030c57a8ae50cde120c22291fc803b003c00e93d302a22c6438d81011fe1007617c8649035e0daa00bc62f05b205f2007c0170e82003a00bc01b0042005c00e8b9b025222549cd802517724f3c5e240258042005c00e8b9b12a6003c2d6853b011e01ccc8383e2803b025400b800f0042165400d864f003a2ee40248bc509c613f45eb81290daa227444a87b7273609542c58b890c5200941f599dd09162d3405283970cb2093c06a8b74804b006c010801702522274a0296ad17ad007600d800f0b2a025400b802100062f5c094889d280a602c2c0947f0f0a14c436f96d0802f003c00d801700e6012404780210036005c039809533ee003c2ca8049000600942c0801d00a22dacb368395227e14c200ec0210036005c05f8072802f006c33680210c9e003c2d68495003a117c2ca84e3002e00cc2ce950300ea248c1e9840f0c160bcc2e186e307d608ac8a285bf253e492c2f880ef085e057c49e89393009005e04a8021177a1b5401599c5266a0e3c00b40338042274c0108bb10daa0434015c9b70035007600785cd0042007401585eb13a62e3a015c00f0b021674015800f0b3a0084028903a803b007400d80210d9e19b4327963f288e008200ec0210d9e1b8c00e801b006e24a4496866d0c9e13542688827067a57ccbb688ab114e20943a784650066368a01bc02107f2221a019c3932ede005a00ec021040a006a00bcb7d2c522d02007c0370066005cce88b8900422f5c32a86d50416003a00bc033006e2f140108263002e177c5dc4017806e005c019801d17ba049c2604017804200cc01b8bc516ea1b5c039844b002e20f444e858f0e2e05dc1c192b30109005e0398095006600dc5e2844b004200745ee8b7529ba005c44a8b89273658a471d9349169a2d8435285b8803b006c1318021006e00cc5ba866b0c9e1b5c37281db2f7e15d400e81cd17ad00de01b80730d0a042201bc02100361b3caed889d104a44dc13140338036233c010c0ff0dc600e43958021029e22aca02962933a202cc069949f0111))) (q (ReplayFast.packedGroup 5 0xc4b7497711d3a001201bc00d2cda503403f807d00ee5dc430a8f3880630034ce880172cc600c40728f388063003c983807f00fa01dc309946d0009006e006800f002e1c3ccdc9363256618d431e826d078e006c2978011005f14840ea99a71cfd006e9b18635001a005c29296e90041005e6a183cd278600340008017004a00d42cb8d430606006c1e585830ea61704acb8754802f350c1e680351a8617341e5800d278658a4387802f00465064290801680271c3c04980990025008e04c800d00465062017c00d2e0e07d400b401b801a350c9e1870f0a4204440c480990796005e00780010b06009401b4013801a00e42908d6c801b006c0098001005e0032009c017002667440274013802e003c0188365002600ec3179165007d00ee018864f002e0d9400989130706095c1db94ff114e4ad417d803b110217d4588403b802e00c41b28013076e53fc453874f0d3a576a018c0170062013c006803b0e8205440bf86e3008a003c8b29907076e06bc317816d0fbe20e201dc031001a01940a8802fae6600bc00b4031802e00040a8839f05fa1b8caf98373010d005e004962900b2005c004800100622a746028b2a806300c400b81bb1afd005e0188009000201640a8817d008a021c0fc827f05aa660400b40358002009a018c009000201640189629018a0372018c009000258a406e866d02fa1b8c04389e711561caa016c18b005900be000818b003e00bc02f9032805f00040c5801f0b5a0eec2d240298316007e00f8031006a1484014802d001e173493b81bf204600ec1e6802e806b003c01a803d00a900d6016800f010603cc0188489006a15cc014838321da01240ce8046809300241c1804f001a0d9c2b4953507a60ccccc1927a808f066c0298f0e806b00b400f800f0bb6431c0188521006a007c01685db005200c40078121091240840df9274806b007c01685db0052003c3a09275037e408401d804f076e4f4a014c031005a007c00785db03ba077c1ea8047010612240248009061a0d741a5913b219645bc4cd8f2b2286054c01a80e72ce200a48bb4047808e002402d802c808f00c429084cd007b0f34016403ba78604c2016c02d0063007c2e68ede805b003c0168338805f1334004402d801e00b42908f08805b1224016802f003e003c2c080090abe00443a0801b009e004c33684cd070600cc2c98a910d0205fa017c031005e00b41819629008e15742b289b10956026c0ec837e805f00b40a4801e805b00bc0168049001100b601d802f0012122400f800f0b225fdccdc806326c64b7c9e1802d023600f479b8cf900f20c84103851d00220f1c74780588077) (q (ReplayFast.packedGroup 4 0x6ce8802d0002674400385cd0006010c0c58143001d0006003800f000200240708026800f001c005800f0002002417d83cd0066004c3aa80410b2e000cbef818b00223c0cb8380208027010400c85c1031600540c586bb0d6e002436f800f1cfe14842994007801e00041e6802c800b00240078001b3a2001400f800d000e001400f859726c609b49598001002e0f1c00940178b92007a009c00d278666e4387802f1e05001601a99d1000a0f4c979800d00020f1c2e68470800b004cce896290002598c1a580170b9a0074002823f00350076006870f09121054a0f401b801a3a74309977100fe4c1ca0f4017801a6744cb396292ee600041e685c900c1004e00b83cd0025005e00b81f50e1e148400680010b9a507a00bd9d100021c3c00680070ea607d40fb4013822e231a000c035002e004c00d801f2cb600340078001079a0f4cb1481ef06060de4ab48117003a03741dc802a8027006c00f800f002e173400980230071004e00d801f001e045cce8803100260622018c01b002e003400f800f079a1734018803903ea59b4a0c4031803e008eb74802280376744b1485c50b9a172400b800d0006006c01880372cda61ac05883d6806f003401b80f1260e01f404e4037801e4af4b7489f2806358a400d99d1001e005c1e380372cc6) (ReplayFast.packedGroup 1 0x340028001000e13340b499d101c2000c81894030316007c01285a70a0a14f43188643009602042474003800a0004ce885c90051)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37216 : (runProg 6 (evenMask 217) (s37216,get4 s37216 0) p37216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h52 h60 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z6995,(R u1 Z4 1)⟩,⟨Z892,Z4550,(R Z7553 u46 46),Z892⟩,⟨Z1779,(R Z5111 u120 120),Z1779,Z1779⟩,⟨Z2647,Z6145,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z173 68),Z3839,(R Z7115 u47 47),(R u68 Z173 68)⟩,⟨Z1099,(R (R Z4749 u78 78) u79 79),(R Z7801 u52 52),Z1099⟩,⟨Z1967,(R Z5294 u120 120),Z1967,Z1967⟩,⟨(R u117 Z2844 117),Z6426,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4045 u78 78),(R Z7275 u47 47),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z4868 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z5566 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R Z3076 u52 52) 60),Z6737,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z609,Z4225,(R Z7407 u46 46),Z609⟩,⟨(R Z1499 u95 95),(R (R Z4973 u79 79) u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2269 106),(R (R Z5819 u109 109) u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3422,(R Z6865 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7028 u47 47),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z4642 u109 109),Z7644,(R u91 Z954 91)⟩,⟨Z1816,(R (R Z5166 u109 109) u114 114),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z6236,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R (R Z7141 u46 46) u95 95),(R u65 Z219 65)⟩,⟨Z1122,(R Z4770 u78 78),(R (R Z7843 u46 46) u47 47),Z1122⟩,⟨Z2005,(R Z5355 u109 109),Z2005,Z2005⟩,⟨(R u57 Z2921 57),Z6506,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R Z4085 u79 79),Z7301,Z436⟩,⟨Z1316,(R Z4887 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2176 106),Z5661,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z3198 128),(R Z6770 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z664,Z4287,(R Z7435 u95 95),Z664⟩,⟨(R u96 Z1528 96),(R Z5005 u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2435,(R (R Z5853 u114 114) u120 120),Z2435,Z2435⟩,⟨Z3488,(R Z6892 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,Z7061,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4672,(R Z7719 u46 46),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z5197,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z6288 u52 52),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3985 u78 78),Z7176,(R Z280 u78 78)⟩,⟨Z1161,(R Z4792 u78 78),Z1161,Z1161⟩,⟨Z2029,(R Z5396 u109 109),Z2029,Z2029⟩,⟨(R u121 Z2940 121),(R Z6578 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4102 u79 79),(R Z7349 u46 46),(R Z518 u27 27)⟩,⟨(R u91 Z1375 91),(R (R Z4913 u79 79) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R Z5697 u114 114),Z2198,Z2198⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6791 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z722,(R Z4400 u114 114),(R (R Z7458 u47 47) u95 95),Z722⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R (R Z5032 u79 79) u109 109) u120 120),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u128 Z2486 128),Z5990,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3547,(R Z6913 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,(R Z7080 u52 52),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z4729,(R Z7757 u52 52),(R u117 Z1058 117)⟩,⟨Z1931,Z5251,Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R Z6344 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4020 u78 78) u109 109),Z7204,(R u4 Z340 4)⟩,⟨Z1198,(R Z4838 u78 78),Z1198,Z1198⟩,⟨Z2057,Z5531,Z2057,Z2057⟩,⟨Z2999,(R (R Z6694 u46 46) u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),Z4146,(R Z7375 u52 52),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4936 u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2233,(R Z5748 u120 120),Z2233,Z2233⟩,⟨Z3372,Z6829,Z3372,Z3372⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4494,Z7502,(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z5053 u79 79) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3599,Z6941,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7003 u95 95),(R u1 Z9 1)⟩,⟨(R Z913 u114 114),Z4594,(R (R Z7562 u46 46) u52 52),(R Z913 u114 114)⟩,⟨Z1789,Z5131,Z1789,Z1789⟩,⟨Z2665,(R Z6158 u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3860,Z7123,(R u1 Z180 1)⟩,⟨Z1105,(R Z4754 u78 78),(R Z7819 u46 46),Z1105⟩,⟨Z1971,(R Z5308 u120 120),Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z6466,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4050 u79 79),(R Z7283 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z4872 u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5571,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6742,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4230 u114 114),(R Z7419 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R Z4978 u79 79),Z1507,Z1507⟩,⟨Z2313,(R (R Z5827 u109 109) u114 114),Z2313,Z2313⟩,⟨Z3428,(R Z6872 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7038,(R u65 Z30 65)⟩,⟨Z966,(R Z4648 u109 109),(R Z7650 u52 52),Z966⟩,⟨(R u4 Z1827 4),(R Z5172 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6253,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3883,(R Z7154 u46 46),Z248⟩,⟨Z1126,(R (R Z4776 u78 78) u109 109),Z1126,Z1126⟩,⟨Z2012,Z5361,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z6537,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z461,(R (R Z4089 u79 79) u109 109),(R Z7305 u52 52),Z461⟩,⟨Z1325,(R (R Z4892 u78 78) u114 114),Z1325,Z1325⟩,⟨(R u106 Z2180 106),(R Z5674 u114 114),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3211,(R Z6775 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z676 u46 46),Z4310,(R Z7441 u47 47),(R Z676 u46 46)⟩,⟨(R u96 Z1537 96),(R Z5010 u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5864 u120 120),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7065 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4686 u114 114),(R (R Z7727 u46 46) u47 47),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5207,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6304,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z303,(R Z3993 u78 78),(R Z7184 u46 46),Z303⟩,⟨(R Z1176 u95 95),(R Z4797 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2036,(R Z5407 u114 114),Z2036,Z2036⟩,⟨(R u121 Z2944 121),(R (R Z6594 u52 52) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4108 u79 79) u120 120),Z7356,(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),(R (R Z4917 u79 79) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2217,(R Z5703 u120 120),Z2217,Z2217⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩,⟨⟨(R Z731 u47 47),(R Z4407 u120 120),(R Z7466 u52 52),(R Z731 u47 47)⟩,⟨(R u96 Z1646 96),(R Z5037 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2490 128),(R Z6014 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3568,Z6919,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,Z7087,(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R (R Z4733 u78 78) u79 79),(R (R Z7764 u46 46) u52 52),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z5263,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z6366 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R Z4024 u78 78),(R Z7234 u46 46),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R (R Z4843 u78 78) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2065,(R Z5538 u120 120),Z2065,Z2065⟩,⟨(R u57 Z3010 57),Z6718,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4164,(R Z7385 u47 47),(R u68 Z583 68)⟩,⟨Z1469,(R Z4943 u79 79),Z1469,Z1469⟩,⟨Z2237,(R Z5791 u109 109),Z2237,Z2237⟩,⟨Z3382,(R Z6839 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),Z4507,(R Z7509 u47 47),(R u65 Z845 65)⟩,⟨Z1706,(R Z5067 u114 114),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6106,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3606,Z6947,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R (R Z7007 u52 52) u95 95),(R u1 Z14 1)⟩,⟨Z917,Z4614,(R Z7586 u52 52),Z917⟩,⟨Z1797,Z5137,Z1797,Z1797⟩,⟨(R (R Z2716 u114 114) u124 124),Z6174,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,Z7131,(R u65 Z202 65)⟩,⟨Z1113,(R (R Z4760 u78 78) u109 109),(R Z7824 u47 47),Z1113⟩,⟨Z1975,Z5329,Z1975,Z1975⟩,⟨(R Z2883 u64 64),Z6474,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4060 u79 79),(R (R Z7290 u47 47) u52 52),(R u65 Z418 65)⟩,⟨Z1299,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1299,Z1299⟩,⟨(R u106 Z2164 106),(R Z5577 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3158,(R Z6746 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4246,(R Z7425 u95 95),(R (R Z651 u79 79) u109 109)⟩,⟨Z1517,(R Z4995 u79 79),Z1517,Z1517⟩,⟨(R Z2320 u46 46),(R (R Z5834 u109 109) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,(R (R Z6878 u46 46) u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7048,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4654,(R Z7676 u52 52),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5178 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6266,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z257,(R (R Z3974 u78 78) u79 79),(R Z7161 u52 52),Z257⟩,⟨Z1134,(R (R Z4780 u78 78) u120 120),Z1134,Z1134⟩,⟨Z2020,Z5371,Z2020,Z2020⟩,⟨(R u121 Z2932 121),Z6549,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4093 u79 79),(R Z7323 u95 95),(R u106 Z476 106)⟩,⟨Z1335,(R Z4897 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2184 106),(R Z5680 u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6782,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z707,Z4380,(R Z7449 u46 46),Z707⟩,⟨(R Z1551 u78 78),(R (R Z5023 u79 79) u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5914,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3527,Z6901,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,Z7071,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),Z4706,(R Z7736 u95 95),(R u53 Z1030 53)⟩,⟨Z1893,(R Z5227 u109 109),Z1893,Z1893⟩,⟨(R u53 Z2756 53),Z6322,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4004 u78 78),Z7191,(R Z328 u79 79)⟩,⟨(R Z1180 u95 95),(R Z4817 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2042,Z5417,Z2042,Z2042⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6646 u52 52),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4116 u79 79),(R Z7360 u52 52),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),(R Z4925 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,(R Z5721 u120 120),Z2222,Z2222⟩,⟨Z3337,(R Z6809 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z762,Z4418,(R Z7475 u46 46),Z762⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5042 u79 79) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2494 128),(R Z6022 u52 52),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3585,(R Z6928 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R Z7098 u95 95),(R u68 Z165 68)⟩,⟨Z1076,(R (R Z4739 u78 78) u79 79),(R (R Z7785 u52 52) u95 95),Z1076⟩,⟨Z1957,Z5278,Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z6379,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4028 u78 78) u114 114),(R Z7248 u95 95),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z4848 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2078,Z5554,Z2078,Z2078⟩,⟨(R u121 Z3037 121),Z6726,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4182,(R Z7390 u52 52),(R u68 Z590 68)⟩,⟨Z1473,(R (R Z4948 u79 79) u120 120),Z1473,Z1473⟩,⟨Z2241,Z5801,Z2241,Z2241⟩,⟨Z3388,(R Z6845 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z864,Z4511,(R Z7520 u52 52),Z864⟩,⟨(R Z1736 u42 42),(R Z5080 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2581 u52 52),Z6122,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3611,Z6964,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7020 u52 52),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z4626 u109 109) u114 114),(R Z7639 u46 46),(R Z941 u27 27)⟩,⟨Z1808,(R Z5159 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2724 53),(R Z6220 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R Z7135 u52 52),(R u65 Z212 65)⟩,⟨Z1118,(R (R Z4764 u78 78) u120 120),(R Z7834 u47 47),Z1118⟩,⟨Z1984,Z5338,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z6486 u52 52),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4077 u79 79),Z7297,(R u65 Z427 65)⟩,⟨Z1308,(R (R Z4882 u78 78) u109 109),Z1308,Z1308⟩,⟨(R u106 Z2171 106),(R Z5583 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6764,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z657,Z4270,(R Z7430 u46 46),Z657⟩,⟨(R Z1521 u32 32),(R Z5000 u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u106 Z2391 106),(R Z5843 u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3469,Z6885,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,Z7056,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4666,Z7691,(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5183 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R Z6280 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3978 u78 78),(R (R Z7167 u46 46) u47 47),(R Z275 u78 78)⟩,⟨Z1146,(R Z4787 u78 78),Z1146,Z1146⟩,⟨Z2025,Z5389,Z2025,Z2025⟩,⟨(R u121 Z2936 121),(R Z6557 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z506,(R (R Z4097 u79 79) u114 114),(R Z7339 u46 46),Z506⟩,⟨Z1339,(R Z4905 u79 79),Z1339,Z1339⟩,⟨(R u106 Z2188 106),(R Z5686 u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u128 Z3245 128),Z6787,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z713,(R Z4392 u109 109),(R Z7454 u95 95),Z713⟩,⟨Z1573,(R Z5028 u79 79),Z1573,Z1573⟩,⟨Z2481,Z5974,Z2481,Z2481⟩,⟨Z3534,(R Z6908 u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3783,Z7076,(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),(R Z4717 u120 120),(R Z7746 u52 52),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R Z5231 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z6336 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4014 u78 78),Z7197,(R Z333 u79 79)⟩,⟨Z1186,(R Z4821 u78 78),Z1186,Z1186⟩,⟨Z2050,Z5525,Z2050,Z2050⟩,⟨(R u57 Z2955 57),(R Z6678 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4122,(R (R Z7367 u47 47) u95 95),(R u4 Z561 4)⟩,⟨(R u60 Z1410 60),(R Z4930 u79 79),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2226,(R Z5734 u120 120),Z2226,Z2226⟩,⟨Z3353,Z6824,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u32 32),(R Z4482 u109 109),(R (R Z7483 u46 46) u47 47),(R Z783 u32 32)⟩,⟨Z1659,(R (R Z5047 u79 79) u120 120),Z1659,Z1659⟩,⟨Z2498,Z6042,Z2498,Z2498⟩,⟨Z3593,Z6934,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3832,(R Z7109 u95 95),(R u68 Z169 68)⟩,⟨Z1090,(R (R Z4744 u78 78) u79 79),(R (R (R Z7792 u46 46) u52 52) u95 95),Z1090⟩,⟨Z1963,(R (R Z5288 u109 109) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4041 u78 78),(R Z7259 u95 95),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z4853 u78 78) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),(R Z5561 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6732,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z602,Z4206,Z7399,Z602⟩,⟨(R Z1495 u95 95),(R Z4968 u79 79),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u60 Z2252 60),(R Z5812 u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3415,(R Z6851 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z882,Z4527,(R Z7529 u52 52),Z882⟩,⟨Z1765,Z5087,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6130,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3633,(R Z6979 u47 47),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z6997 u46 46),(R u1 Z5 1)⟩,⟨Z895,(R Z4589 u109 109),(R Z7554 u47 47),Z895⟩,⟨Z1782,Z5113,Z1782,Z1782⟩,⟨Z2649,Z6146,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R Z7116 u52 52),(R u68 Z174 68)⟩,⟨Z1100,(R (R Z4750 u78 78) u79 79),(R Z7805 u47 47),Z1100⟩,⟨Z1968,Z5296,Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R Z6442 u52 52),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4046 u78 78),(R Z7279 u46 46),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4869 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2105 u42 42),Z5567,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6738,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z615,Z4226,(R Z7408 u47 47),Z615⟩,⟨Z1500,(R Z4974 u79 79),Z1500,Z1500⟩,⟨(R u106 Z2270 106),(R Z5822 u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3424,Z6869,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7031 u46 46) u47 47),(R u65 Z27 65)⟩,⟨Z956,(R Z4645 u109 109),Z7647,Z956⟩,⟨Z1818,(R (R Z5168 u109 109) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6246,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3880,(R (R Z7142 u47 47) u95 95),Z225⟩,⟨Z1123,(R Z4772 u78 78),(R (R Z7844 u46 46) u52 52),Z1123⟩,⟨Z2007,Z5356,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z6514,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4086 u79 79),Z7302,Z440⟩,⟨Z1319,(R Z4888 u78 78),Z1319,Z1319⟩,⟨(R u106 Z2177 106),Z5662,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z3199 128),Z6772,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z666,(R Z4290 u114 114),Z7438,Z666⟩,⟨(R u96 Z1530 96),(R (R Z5006 u79 79) u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2444,(R (R Z5858 u114 114) u120 120),Z2444,Z2444⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,Z7062,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4676 u114 114),(R Z7720 u47 47),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z5201,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z6294,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,(R Z3986 u78 78),Z7178,Z281⟩,⟨Z1165,(R (R Z4793 u78 78) u114 114),Z1165,Z1165⟩,⟨Z2030,(R Z5399 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R Z6582 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z523,(R Z4104 u79 79),(R Z7350 u47 47),Z523⟩,⟨(R u91 Z1376 91),(R Z4914 u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2210 u47 47),(R Z5698 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6795,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R Z727 u47 47),Z4402,(R (R Z7459 u52 52) u95 95),(R Z727 u47 47)⟩,⟨(R u96 Z1643 96),(R (R Z5034 u79 79) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,Z6002,Z2487,Z2487⟩,⟨Z3548,(R Z6914 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,Z7083,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z4730,(R Z7759 u46 46),(R u117 Z1059 117)⟩,⟨Z1937,Z5257,Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z6358,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4021 u78 78),Z7205,(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R Z4840 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2058,(R Z5534 u109 109),Z2058,Z2058⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z6702 u47 47) u52 52),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4158 u109 109),(R Z7379 u46 46),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R Z4938 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2234,(R Z5749 u120 120),Z2234,Z2234⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R Z4498 u120 120),(R Z7503 u95 95),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5056 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3601,(R Z6942 u46 46),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7004 u95 95),(R u1 Z11 1)⟩,⟨(R Z914 u114 114),(R Z4598 u114 114),(R (R Z7564 u47 47) u52 52),(R Z914 u114 114)⟩,⟨Z1790,(R Z5132 u114 114),Z1790,Z1790⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6162 u52 52),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3861,(R Z7124 u46 46),(R u1 Z181 1)⟩,⟨Z1107,(R Z4756 u78 78),(R Z7820 u47 47),Z1107⟩,⟨Z1972,(R Z5309 u120 120),Z1972,Z1972⟩,⟨Z2869,Z6469,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4052 u79 79),(R Z7284 u47 47),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4874 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z5572 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6743,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4232 u114 114),(R Z7420 u47 47),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1508,(R Z4991 u79 79),Z1508,Z1508⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5828 u109 109) u120 120),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3430,(R Z6874 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7042,(R u65 Z31 65)⟩,⟨Z970,(R Z4650 u114 114),(R Z7654 u95 95),Z970⟩,⟨(R u4 Z1831 4),(R Z5174 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6254,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3884,(R Z7156 u52 52),Z249⟩,⟨Z1127,(R Z4777 u78 78),Z1127,Z1127⟩,⟨Z2013,Z5362,Z2013,Z2013⟩,⟨(R u57 Z2929 57),Z6541,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4090 u79 79) u109 109),Z7310,(R Z462 u42 42)⟩,⟨Z1326,(R (R Z4893 u78 78) u114 114),Z1326,Z1326⟩,⟨(R u106 Z2181 106),(R Z5676 u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6776 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4374,(R Z7442 u52 52),(R Z677 u46 46)⟩,⟨(R u96 Z1539 96),(R Z5011 u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5865 u120 120),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3503,(R Z6897 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7066 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z4690 u114 114),(R (R Z7728 u46 46) u52 52),Z1018⟩,⟨(R u53 Z1885 53),Z5223,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z6306,Z2753,Z2753⟩⟩,⟨⟨Z304,(R Z3994 u78 78),(R Z7185 u47 47),Z304⟩,⟨(R Z1177 u95 95),(R Z4798 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2038,(R Z5408 u120 120),Z2038,Z2038⟩,⟨(R u121 Z2945 121),(R Z6622 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4113 u79 79),Z7357,Z546⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4919 u79 79),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2219,(R Z5704 u120 120),Z2219,Z2219⟩,⟨Z3321,(R Z6802 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4408 u120 120),Z7468,Z758⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5038 u79 79) u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2491,(R Z6016 u46 46),Z2491,Z2491⟩,⟨Z3581,Z6922,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,Z7089,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z4734 u78 78) u79 79),(R (R Z7766 u47 47) u52 52),(R u117 Z1067 117)⟩,⟨Z1951,(R Z5264 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2807 53),Z6374,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4025 u78 78) u114 114),(R Z7235 u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R Z4844 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2067,Z5540,Z2067,Z2067⟩,⟨(R u57 Z3011 57),Z6719,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4166 u114 114),(R Z7386 u52 52),(R u68 Z586 68)⟩,⟨Z1470,(R (R Z4944 u79 79) u109 109),Z1470,Z1470⟩,⟨Z2238,(R (R Z5792 u109 109) u120 120),Z2238,Z2238⟩,⟨Z3384,Z6842,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),Z4508,(R Z7510 u52 52),(R u65 Z849 65)⟩,⟨Z1712,Z5071,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3608,Z6953,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z7013 u47 47),(R u1 Z15 1)⟩,⟨Z924,Z4618,(R (R Z7628 u46 46) u52 52),Z924⟩,⟨Z1802,Z5141,Z1802,Z1802⟩,⟨(R (R Z2717 u120 120) u124 124),Z6193,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,Z7132,(R u65 Z206 65)⟩,⟨Z1114,(R Z4761 u78 78),(R (R Z7827 u46 46) u47 47),Z1114⟩,⟨Z1976,(R Z5332 u109 109),Z1976,Z1976⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6478 u46 46),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4066 u79 79),Z7293,(R u65 Z421 65)⟩,⟨Z1300,(R (R Z4878 u78 78) u109 109),Z1300,Z1300⟩,⟨(R u106 Z2166 106),Z5579,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6749,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z653,Z4250,Z7427,Z653⟩,⟨Z1518,(R (R Z4996 u79 79) u114 114),Z1518,Z1518⟩,⟨(R Z2321 u47 47),(R Z5837 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3460,(R (R Z6879 u46 46) u52 52),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7049 u46 46),Z35⟩,⟨(R u4 Z982 4),Z4656,(R Z7678 u46 46),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z5179 u114 114) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6270,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z258,(R (R Z3975 u78 78) u79 79),(R Z7163 u46 46),Z258⟩,⟨Z1135,(R Z4782 u78 78),Z1135,Z1135⟩,⟨Z2021,(R Z5382 u109 109),Z2021,Z2021⟩,⟨(R u121 Z2933 121),(R Z6553 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4094 u79 79),(R Z7328 u46 46),(R u106 Z482 106)⟩,⟨Z1336,(R (R Z4899 u78 78) u120 120),Z1336,Z1336⟩,⟨(R u106 Z2185 106),(R (R Z5681 u109 109) u114 114),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3237 u47 47),Z6783,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z708,Z4386,(R Z7450 u47 47),Z708⟩,⟨Z1567,(R Z5024 u79 79),Z1567,Z1567⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5958,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3528,Z6902,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,Z7072,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4713 u120 120),(R (R Z7737 u46 46) u95 95),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5228,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z6326,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4006 u78 78),Z7192,(R Z329 u79 79)⟩,⟨(R Z1181 u95 95),(R (R Z4818 u78 78) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2044,Z5521,Z2044,Z2044⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6662 u47 47),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4117 u79 79),(R Z7364 u95 95),(R u4 Z555 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4926 u79 79),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2223,Z5723,Z2223,Z2223⟩,⟨Z3341,(R Z6814 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z767,Z4420,(R Z7477 u52 52),Z767⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5043 u79 79) u114 114) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2495,Z6034,Z2495,Z2495⟩,⟨Z3586,(R Z6929 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R Z7103 u46 46),(R u68 Z166 68)⟩,⟨Z1084,(R (R Z4740 u78 78) u79 79),(R (R Z7787 u46 46) u95 95),Z1084⟩,⟨Z1959,(R Z5281 u120 120),Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6382,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4032 u78 78),(R Z7253 u46 46),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R Z4850 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2079 u120 120),(R Z5555 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6727 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4186,(R (R Z7392 u46 46) u47 47),(R u68 Z592 68)⟩,⟨Z1478,(R Z4950 u79 79),Z1478,Z1478⟩,⟨Z2242,(R (R Z5803 u114 114) u120 120),Z2242,Z2242⟩,⟨Z3390,(R Z6846 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z866,Z4518,Z7525,Z866⟩,⟨(R u106 Z1743 106),Z5081,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2582 u52 52),Z6124,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,Z6971,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7023 u46 46),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R (R Z4628 u109 109) u114 114),(R Z7640 u47 47),(R Z943 u27 27)⟩,⟨Z1813,(R Z5161 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R Z6222 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R Z7137 u95 95),(R u65 Z213 65)⟩,⟨Z1119,(R Z4766 u78 78),(R Z7835 u52 52),Z1119⟩,⟨(R Z1998 u47 47),Z5339,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),Z6493,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4078 u79 79),(R Z7298 u95 95),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z4883 u78 78) u114 114),Z1310,Z1310⟩,⟨(R u106 Z2173 106),Z5586,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3183 u46 46),Z6767,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z658,Z4278,(R Z7431 u47 47),Z658⟩,⟨(R Z1522 u32 32),(R Z5001 u79 79),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5846,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3470,Z6886,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,Z7057,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4667,(R Z7693 u46 46),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5188 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z6282 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3979 u78 78),(R (R Z7168 u46 46) u52 52),(R Z276 u78 78)⟩,⟨Z1153,(R Z4788 u78 78),Z1153,Z1153⟩,⟨Z2026,(R Z5390 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z6560 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4098 u79 79) u114 114),(R Z7340 u47 47),(R Z514 u27 27)⟩,⟨Z1340,(R Z4907 u79 79),Z1340,Z1340⟩,⟨Z2189,(R Z5687 u114 114),Z2189,Z2189⟩,⟨(R Z3263 u95 95),Z6788,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z716,Z4394,(R Z7455 u95 95),Z716⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5029 u79 79) u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 Z2483 128),Z5982,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3540,Z6910,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,Z7077,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z4718 u120 120),(R Z7752 u52 52),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),Z5233,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R Z6338 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R Z4015 u78 78),(R Z7198 u46 46),Z334⟩,⟨Z1189,(R (R Z4822 u78 78) u120 120),Z1189,Z1189⟩,⟨Z2052,Z5527,Z2052,Z2052⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6682 u52 52),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4126,(R (R Z7368 u52 52) u95 95),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4932 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2228,Z5736,Z2228,Z2228⟩,⟨Z3355,(R Z6825 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z784 u32 32),Z4486,(R (R Z7484 u46 46) u52 52),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5049 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2499 128),Z6050,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3594,(R Z6937 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,Z7112,(R u68 Z170 68)⟩,⟨Z1091,(R (R (R Z4745 u78 78) u79 79) u114 114),(R (R (R Z7794 u47 47) u52 52) u95 95),Z1091⟩,⟨Z1964,(R Z5290 u109 109),Z1964,Z1964⟩,⟨(R u53 Z2821 53),Z6409,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4042 u78 78),(R (R Z7261 u46 46) u95 95),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4855 u78 78) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,(R (R Z5562 u109 109) u120 120),Z2083,Z2083⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z6733,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z603,Z4210,Z7400,Z603⟩,⟨(R Z1496 u95 95),(R Z4970 u79 79),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u60 Z2259 60),(R Z5813 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3417,(R (R Z6852 u46 46) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z885,Z4536,(R Z7533 u95 95),Z885⟩,⟨Z1768,Z5103,Z1768,Z1768⟩,⟨(R Z2635 u52 52),(R Z6134 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3635,Z6986,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z6998 u47 47),(R u1 Z7 1)⟩,⟨Z901,(R Z4590 u109 109),(R Z7555 u52 52),Z901⟩,⟨Z1787,Z5114,Z1787,Z1787⟩,⟨Z2660,(R Z6154 u46 46),Z2660,Z2660⟩⟩,⟨⟨Z175,Z3858,Z7118,Z175⟩,⟨Z1101,(R Z4751 u78 78),(R Z7806 u52 52),Z1101⟩,⟨Z1969,Z5297,Z1969,Z1969⟩,⟨(R u117 Z2846 117),Z6453,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z384,(R Z4047 u78 78),(R Z7280 u47 47),Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4870 u78 78) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5568 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z620,Z4227,(R Z7409 u52 52),Z620⟩,⟨Z1505,(R (R Z4975 u79 79) u120 120),Z1505,Z1505⟩,⟨(R u106 Z2272 106),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3425,(R Z6870 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R (R Z7032 u46 46) u52 52),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R Z4646 u109 109),(R Z7648 u46 46),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),(R Z5170 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6248,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3881,(R (R Z7143 u52 52) u95 95),Z228⟩,⟨Z1124,(R Z4773 u78 78),(R (R (R Z7849 u46 46) u47 47) u52 52),Z1124⟩,⟨Z2008,Z5358,Z2008,Z2008⟩,⟨(R u57 Z2926 57),(R Z6526 u52 52),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z446,(R Z4087 u79 79),(R Z7303 u46 46),Z446⟩,⟨Z1320,(R (R Z4889 u78 78) u114 114),Z1320,Z1320⟩,⟨(R u106 Z2178 106),(R Z5672 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z3200 128),Z6773,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z669,(R Z4298 u120 120),Z7439,Z669⟩,⟨Z1533,(R Z5007 u79 79),Z1533,Z1533⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5859 u114 114) u120 120),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,Z7063,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4678 u114 114) u120 120),(R Z7721 u52 52),(R u68 Z1012 68)⟩,⟨Z1871,(R Z5202 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6298,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z301,(R Z3987 u78 78),(R Z7179 u95 95),Z301⟩,⟨Z1167,(R Z4794 u78 78),Z1167,Z1167⟩,⟨Z2032,Z5401,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R (R Z6588 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4106 u79 79) u120 120),(R Z7351 u52 52),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),(R (R Z4915 u79 79) u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2212 u47 47),Z5700,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6796,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4405 u120 120),Z7462,(R Z728 u47 47)⟩,⟨(R u96 Z1644 96),(R (R Z5035 u79 79) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2488 128),Z6006,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3550,(R Z6915 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,Z7084,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z4731,(R Z7761 u52 52),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),(R Z5260 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),Z6361,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4022 u78 78),(R Z7224 u47 47),(R u4 Z345 4)⟩,⟨(R Z1204 u32 32),(R (R Z4841 u78 78) u109 109),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2060,Z5535,Z2060,Z2060⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6715,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z580 68),Z4162,(R Z7381 u52 52),(R u68 Z580 68)⟩,⟨Z1447,(R Z4940 u79 79),Z1447,Z1447⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨Z3375,(R Z6835 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4505,Z7506,(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5057,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6088 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3602,(R Z6943 u47 47),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R (R Z7005 u46 46) u95 95),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),(R Z4606 u120 120),(R Z7576 u52 52),(R Z915 u114 114)⟩,⟨Z1793,(R Z5134 u120 120),Z1793,Z1793⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6164 u52 52),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R Z7126 u52 52),(R u1 Z186 1)⟩,⟨Z1108,(R Z4757 u78 78),(R Z7821 u52 52),Z1108⟩,⟨Z1973,Z5312,Z1973,Z1973⟩,⟨(R (R Z2880 u52 52) u64 64),Z6470,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4056 u79 79),(R (R Z7287 u46 46) u47 47),(R u1 Z398 1)⟩,⟨Z1288,(R Z4875 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z5573 u114 114) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4238 u120 120),(R Z7421 u52 52),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1509,(R Z4993 u79 79),Z1509,Z1509⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5831 u109 109),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3445,(R Z6875 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7044 u95 95),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4651 u114 114),(R (R Z7657 u47 47) u95 95),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5176,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6260 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3885,(R Z7159 u46 46),Z250⟩,⟨Z1128,(R (R Z4778 u78 78) u114 114),Z1128,Z1128⟩,⟨Z2014,Z5366,Z2014,Z2014⟩,⟨(R u121 Z2930 121),Z6545,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4091 u79 79) u109 109),(R Z7316 u46 46),(R Z464 u42 42)⟩,⟨Z1328,(R (R Z4894 u78 78) u120 120),Z1328,Z1328⟩,⟨(R u106 Z2182 106),Z5678,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3233 u64 64),(R Z6777 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4376,(R Z7444 u95 95),(R Z678 u46 46)⟩,⟨(R u96 Z1541 96),(R (R Z5021 u79 79) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨Z3505,(R Z6898 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,Z7068,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4692 u114 114),(R (R Z7730 u47 47) u52 52),Z1023⟩,⟨(R u53 Z1888 53),Z5224,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z6309,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z306,(R Z3995 u78 78),(R Z7186 u52 52),Z306⟩,⟨Z1178,(R Z4814 u78 78),Z1178,Z1178⟩,⟨Z2039,(R Z5413 u120 120),Z2039,Z2039⟩,⟨Z2946,(R Z6638 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R Z4114 u79 79),(R Z7358 u46 46),(R u4 Z548 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4920 u79 79),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2220,Z5707,Z2220,Z2220⟩,⟨Z3325,(R Z6803 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z759,Z4414,(R Z7470 u46 46),Z759⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5040 u79 79),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2492 128),(R Z6018 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3582,(R Z6923 u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R Z7091 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z4735 u78 78) u79 79),(R (R Z7783 u46 46) u95 95),(R u117 Z1069 117)⟩,⟨Z1952,Z5266,Z1952,Z1952⟩,⟨(R u53 Z2808 53),Z6377,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4026 u78 78) u114 114),Z7238,(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R (R Z4845 u78 78) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,(R Z5551 u109 109),Z2071,Z2071⟩,⟨(R u57 Z3013 57),(R Z6722 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4171,(R Z7388 u46 46),(R u68 Z587 68)⟩,⟨Z1471,(R Z4945 u79 79),Z1471,Z1471⟩,⟨Z2239,(R Z5795 u109 109),Z2239,Z2239⟩,⟨Z3385,Z6843,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),Z4509,Z7516,(R u65 Z851 65)⟩,⟨Z1718,Z5072,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6112,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3609,(R Z6956 u47 47),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z7014 u52 52),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4622 u109 109),Z7633,(R Z938 u27 27)⟩,⟨Z1803,(R Z5142 u114 114),Z1803,Z1803⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6206,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R Z7133 u46 46),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z4762 u78 78) u114 114),(R (R Z7828 u46 46) u52 52),Z1115⟩,⟨Z1977,Z5333,Z1977,Z1977⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6480 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4068 u79 79),Z7295,(R u65 Z422 65)⟩,⟨Z1302,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1302,Z1302⟩,⟨(R u106 Z2167 106),Z5580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3180 u64 64),(R Z6760 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z654,Z4258,Z7428,Z654⟩,⟨Z1519,(R Z4997 u79 79),Z1519,Z1519⟩,⟨(R u106 Z2385 106),(R (R Z5839 u114 114) u120 120),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3462,(R (R Z6881 u47 47) u52 52),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7051 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4658 u120 120),(R (R Z7682 u46 46) u47 47),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5181 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6274,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z264,(R (R Z3976 u78 78) u79 79),(R Z7164 u47 47),Z264⟩,⟨Z1137,(R Z4783 u78 78),Z1137,Z1137⟩,⟨Z2023,Z5383,Z2023,Z2023⟩,⟨(R u121 Z2934 121),(R Z6554 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4095 u79 79),Z7333,(R Z487 u78 78)⟩,⟨Z1337,(R (R Z4900 u78 78) u120 120),Z1337,Z1337⟩,⟨(R u106 Z2186 106),(R (R Z5683 u109 109) u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u128 Z3242 128),(R Z6784 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z710,Z4388,(R Z7451 u52 52),Z710⟩,⟨Z1568,(R (R Z5025 u79 79) u120 120),Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5966,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3530,Z6904,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,(R Z7073 u95 95),(R u4 Z145 4)⟩,⟨(R u53 Z1033 53),(R Z4714 u120 120),(R (R Z7738 u47 47) u95 95),(R u53 Z1033 53)⟩,⟨(R u117 Z1903 117),(R Z5229 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6330,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),(R Z7193 u95 95),Z330⟩,⟨Z1182,(R Z4819 u78 78),Z1182,Z1182⟩,⟨Z2046,Z5523,Z2046,Z2046⟩,⟨(R u57 Z2951 57),(R Z6666 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4118 u79 79),(R Z7365 u95 95),(R u4 Z557 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4928 u79 79),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2224,(R Z5731 u109 109),Z2224,Z2224⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u32 32),Z4470,(R Z7479 u46 46),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5045 u79 79) u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2496 128),Z6038,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3589,(R Z6930 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,Z7107,(R u68 Z167 68)⟩,⟨Z1087,(R (R Z4742 u78 78) u79 79),(R (R Z7788 u47 47) u95 95),Z1087⟩,⟨Z1961,Z5284,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z6390 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4034 u78 78) u120 120),(R Z7254 u47 47),(R u68 Z366 68)⟩,⟨(R Z1231 u120 120),(R (R Z4851 u78 78) u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2080 u120 120),(R Z5559 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3039 121),(R Z6728 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,Z4190,(R (R Z7393 u46 46) u52 52),Z595⟩,⟨Z1479,(R Z4951 u79 79),Z1479,Z1479⟩,⟨(R u60 Z2248 60),(R Z5806 u114 114),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3412,(R Z6848 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z877,Z4520,(R Z7527 u46 46),Z877⟩,⟨(R u106 Z1749 106),(R Z5084 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2585,Z6126,Z2585,Z2585⟩,⟨Z3620,(R Z6973 u95 95),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R Z7024 u47 47),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R (R Z4634 u109 109) u120 120),(R Z7641 u52 52),(R u91 Z948 91)⟩,⟨Z1814,Z5164,Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z6226 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R Z7139 u95 95),(R u65 Z214 65)⟩,⟨Z1120,(R Z4767 u78 78),(R (R Z7837 u46 46) u47 47),Z1120⟩,⟨(R Z2001 u47 47),Z5352,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),Z6494,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4079 u79 79),Z7299,(R u65 Z430 65)⟩,⟨Z1311,(R Z4884 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2174 106),(R Z5657 u114 114),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z3196 128),Z6768,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z660,(R Z4282 u109 109),(R Z7432 u52 52),Z660⟩,⟨(R Z1526 u32 32),(R Z5003 u79 79),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2432,(R Z5848 u120 120),Z2432,Z2432⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,Z7058,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4668,(R Z7695 u52 52),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z5189 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z6284 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,(R Z3982 u78 78),(R (R Z7170 u47 47) u52 52),Z277⟩,⟨Z1155,(R Z4790 u78 78),Z1155,Z1155⟩,⟨Z2027,(R (R Z5393 u109 109) u120 120),Z2027,Z2027⟩,⟨(R u121 Z2938 121),(R Z6561 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z515,(R (R Z4099 u79 79) u114 114),(R Z7341 u52 52),Z515⟩,⟨(R u91 Z1369 91),(R Z4910 u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2191,Z5691,Z2191,Z2191⟩,⟨(R u128 Z3293 128),(R Z6789 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z717,Z4396,(R Z7456 u95 95),Z717⟩,⟨(R (R Z1575 u27 27) u32 32),(R (R (R Z5030 u79 79) u109 109) u114 114),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2484,Z5986,Z2484,Z2484⟩,⟨Z3545,Z6911,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7078 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4719 u120 120),(R Z7755 u46 46),(R u117 Z1053 117)⟩,⟨(R Z1919 u109 109),Z5234,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),(R Z6340 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4016 u78 78),(R Z7199 u47 47),(R u4 Z335 4)⟩,⟨Z1192,(R Z4824 u78 78),Z1192,Z1192⟩,⟨Z2053,(R Z5528 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2979 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,(R Z7373 u46 46),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4933 u79 79) u120 120),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2230,Z5737,Z2230,Z2230⟩,⟨Z3357,(R Z6826 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z803 96),Z4488,(R (R Z7486 u47 47) u52 52),(R u96 Z803 96)⟩,⟨(R u1 Z1672 1),(R Z5050 u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2500 128),Z6054,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3595,Z6939,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,Z7113,(R u68 Z171 68)⟩,⟨Z1093,(R (R Z4746 u78 78) u79 79),Z7797,Z1093⟩,⟨Z1965,(R Z5291 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R Z6414 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4043 u78 78),(R (R Z7262 u47 47) u95 95),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4857 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5564 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z6734,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z607,Z4218,Z7401,Z607⟩,⟨(R Z1497 u95 95),(R (R Z4971 u79 79) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u60 Z2261 60),Z5816,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3418,(R (R Z6853 u47 47) u95 95),Z3418,Z3418⟩⟩,⟨⟨Z887,(R Z4538 u120 120),(R Z7534 u95 95),Z887⟩,⟨Z1771,Z5108,Z1771,Z1771⟩,⟨Z2639,Z6138,Z2639,Z2639⟩,⟨Z3637,(R Z6989 u47 47),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z6999 u52 52),(R u1 Z8 1)⟩,⟨Z911,(R Z4592 u109 109),(R (R Z7561 u46 46) u47 47),Z911⟩,⟨Z1788,Z5129,Z1788,Z1788⟩,⟨Z2661,(R Z6156 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3859,Z7122,(R u1 Z176 1)⟩,⟨Z1103,(R Z4752 u78 78),(R Z7810 u52 52),Z1103⟩,⟨Z1970,(R Z5303 u120 120),Z1970,Z1970⟩,⟨(R u117 Z2847 117),(R Z6458 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R Z4048 u78 78),(R Z7281 u52 52),Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4871 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5570,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6740,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4228,Z7411,(R (R Z646 u78 78) u79 79)⟩,⟨Z1506,(R Z4977 u79 79),Z1506,Z1506⟩,⟨(R Z2293 u124 124),(R (R Z5826 u109 109) u114 114),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3427,(R Z6871 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R (R Z7034 u47 47) u52 52),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R Z4647 u109 109),(R Z7649 u47 47),(R u91 Z961 91)⟩,⟨(R u4 Z1825 4),(R Z5171 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6252,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z237,Z3882,(R Z7150 u52 52),Z237⟩,⟨Z1125,(R Z4775 u78 78),Z1125,Z1125⟩,⟨Z2010,(R Z5359 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z6533 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z452,(R Z4088 u79 79),(R Z7304 u47 47),Z452⟩,⟨Z1322,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1322,Z1322⟩,⟨(R u106 Z2179 106),Z5673,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3209,Z6774,Z3209,Z3209⟩⟩,⟨⟨(R Z675 u46 46),Z4306,(R Z7440 u46 46),(R Z675 u46 46)⟩,⟨Z1535,(R (R Z5008 u79 79) u120 120),Z1535,Z1535⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5862 u114 114),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R Z7064 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4680 u114 114) u120 120),(R Z7723 u46 46),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z5206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,(R Z3988 u78 78),Z7182,Z302⟩,⟨Z1174,(R (R Z4795 u78 78) u120 120),Z1174,Z1174⟩,⟨Z2033,Z5402,Z2033,Z2033⟩,⟨(R u121 Z2943 121),(R (R Z6592 u47 47) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4107 u79 79) u120 120),(R Z7353 u95 95),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),(R Z4916 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2216,Z5701,Z2216,Z2216⟩,⟨Z3317,(R Z6797 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R Z729 u47 47),(R Z4406 u120 120),(R Z7464 u46 46),(R Z729 u47 47)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5036 u79 79) u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2489,Z6010,Z2489,Z2489⟩,⟨Z3566,Z6917,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,Z7085,(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z4732,(R (R Z7763 u46 46) u47 47),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z5261,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6362,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4023 u78 78),(R Z7229 u95 95),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R Z4842 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2061,Z5537,Z2061,Z2061⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6716,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z581 68),Z4163,(R Z7384 u46 46),(R u68 Z581 68)⟩,⟨Z1450,(R Z4941 u79 79),Z1450,Z1450⟩,⟨Z2236,(R (R Z5790 u109 109) u114 114),Z2236,Z2236⟩,⟨Z3376,(R Z6836 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4506,(R Z7508 u46 46),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5065 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6094 u52 52),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3603,(R Z6944 u52 52),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R (R Z7006 u47 47) u95 95),(R u1 Z13 1)⟩,⟨(R Z916 u114 114),(R Z4608 u120 120),Z7582,(R Z916 u114 114)⟩,⟨Z1796,Z5136,Z1796,Z1796⟩,⟨(R (R Z2715 u114 114) u120 120),Z6170,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3863,(R Z7128 u95 95),(R u1 Z193 1)⟩,⟨Z1110,(R Z4759 u78 78),(R Z7823 u46 46),Z1110⟩,⟨Z1974,Z5328,Z1974,Z1974⟩,⟨(R (R Z2881 u52 52) u64 64),Z6471,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4058 u79 79),(R (R Z7288 u46 46) u52 52),(R u65 Z415 65)⟩,⟨Z1289,(R (R Z4876 u78 78) u109 109),Z1289,Z1289⟩,⟨(R u106 Z2163 106),(R Z5576 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6745 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4240 u120 120),Z7423,(R (R Z650 u78 78) u109 109)⟩,⟨Z1510,(R (R Z4994 u79 79) u109 109),Z1510,Z1510⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5833 u109 109) u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3456,(R Z6876 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7047,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4652 u114 114),(R Z7674 u46 46),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z5177,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6264,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3886,(R Z7160 u47 47),Z251⟩,⟨Z1129,(R Z4779 u78 78),Z1129,Z1129⟩,⟨Z2018,(R Z5369 u120 120),Z2018,Z2018⟩,⟨(R u121 Z2931 121),Z6546,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4092 u79 79) u109 109),(R Z7317 u47 47),(R Z466 u42 42)⟩,⟨Z1331,(R Z4896 u78 78),Z1331,Z1331⟩,⟨(R u106 Z2183 106),Z5679,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6781,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z706,Z4378,Z7448,Z706⟩,⟨Z1544,(R Z5022 u79 79),Z1544,Z1544⟩,⟨Z2472,(R Z5871 u120 120),Z2472,Z2472⟩,⟨Z3506,(R Z6899 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,Z7070,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4702,(R Z7735 u95 95),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),Z5226,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z6310,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z323,(R Z4002 u78 78),Z7190,Z323⟩,⟨(R Z1179 u95 95),(R Z4815 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2040,(R Z5414 u120 120),Z2040,Z2040⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6642 u47 47),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4115 u79 79),(R Z7359 u47 47),(R u4 Z551 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4923 u79 79),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2221,(R Z5719 u114 114),Z2221,Z2221⟩,⟨Z3331,(R Z6804 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z760,Z4416,(R Z7472 u52 52),Z760⟩,⟨(R u96 Z1649 96),(R Z5041 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z6020 u47 47),Z2493,Z2493⟩,⟨Z3583,Z6927,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R Z7093 u52 52),(R u68 Z164 68)⟩,⟨Z1070,(R (R Z4737 u78 78) u79 79),(R (R Z7784 u47 47) u95 95),Z1070⟩,⟨Z1954,Z5267,Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6378,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4027 u78 78) u114 114),(R Z7244 u46 46),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),(R Z4847 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2077 u120 120),Z5552,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3036 121),Z6725,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4174 u120 120),(R Z7389 u47 47),(R u68 Z589 68)⟩,⟨Z1472,(R Z4947 u79 79),Z1472,Z1472⟩,⟨Z2240,(R Z5798 u120 120),Z2240,Z2240⟩,⟨Z3386,(R Z6844 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R Z7518 u46 46),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),Z5074,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2580,Z6114,Z2580,Z2580⟩,⟨Z3610,(R Z6957 u52 52),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7018 u46 46),(R u1 Z18 1)⟩,⟨Z940,(R Z4624 u109 109),(R Z7634 u95 95),Z940⟩,⟨Z1805,(R Z5144 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z6218 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R Z7134 u47 47),(R u65 Z208 65)⟩,⟨Z1116,(R Z4763 u78 78),(R Z7833 u46 46),Z1116⟩,⟨Z1978,(R Z5336 u120 120),Z1978,Z1978⟩,⟨(R u57 Z2914 57),(R Z6482 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4076 u79 79),Z7296,(R u65 Z424 65)⟩,⟨Z1305,(R (R Z4881 u78 78) u109 109),Z1305,Z1305⟩,⟨(R u106 Z2169 106),(R Z5582 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6762 u52 52),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z655,Z4266,Z7429,Z655⟩,⟨Z1520,(R (R Z4998 u79 79) u120 120),Z1520,Z1520⟩,⟨(R u106 Z2386 106),(R Z5842 u114 114),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3467,Z6884,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,Z7053,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4660 u120 120),(R (R Z7685 u47 47) u52 52),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z5182 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z6278 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z270,(R Z3977 u78 78),(R Z7165 u52 52),Z270⟩,⟨Z1143,(R Z4785 u78 78),Z1143,Z1143⟩,⟨Z2024,(R Z5386 u120 120),Z2024,Z2024⟩,⟨(R u121 Z2935 121),(R Z6556 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,(R Z4096 u79 79),(R Z7334 u95 95),Z493⟩,⟨Z1338,(R Z4903 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2187 106),(R Z5685 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u128 Z3243 128),Z6785,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z711,(R Z4390 u109 109),(R Z7453 u95 95),Z711⟩,⟨Z1569,(R Z5027 u79 79),Z1569,Z1569⟩,⟨(R (R Z2479 u47 47) u64 64),Z5970,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3531,Z6905,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,Z7074,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R Z4715 u120 120),(R (R Z7739 u52 52) u95 95),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z5230,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z6334 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4013 u78 78),Z7196,(R Z332 u79 79)⟩,⟨Z1185,(R (R Z4820 u78 78) u114 114),Z1185,Z1185⟩,⟨Z2047,(R Z5524 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2953 57),(R Z6674 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4120 u79 79),(R (R Z7366 u46 46) u95 95),(R u4 Z560 4)⟩,⟨Z1394,(R (R Z4929 u79 79) u109 109),Z1394,Z1394⟩,⟨Z2225,(R Z5732 u114 114),Z2225,Z2225⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨Z780,Z4478,(R Z7481 u52 52),Z780⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5046 u79 79) u114 114),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2497 128),Z6040,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3591,Z6933,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3831,Z7108,(R u68 Z168 68)⟩,⟨Z1088,(R (R (R Z4743 u78 78) u79 79) u109 109),(R (R (R Z7791 u46 46) u47 47) u95 95),Z1088⟩,⟨Z1962,(R Z5285 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z6394 u52 52),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4035 u78 78) u120 120),(R Z7255 u52 52),(R u68 Z367 68)⟩,⟨Z1235,(R Z4852 u78 78),Z1235,Z1235⟩,⟨(R Z2081 u120 120),(R (R Z5560 u109 109) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6729 u52 52),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,Z4198,(R (R Z7395 u47 47) u52 52),Z599⟩,⟨Z1481,(R Z4967 u79 79),Z1481,Z1481⟩,⟨(R u60 Z2250 60),(R Z5807 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3413,(R Z6850 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z879,Z4526,(R Z7528 u47 47),Z879⟩,⟨(R Z1761 u114 114),Z5086,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,Z6129,Z2613,Z2613⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7027 u46 46),(R u65 Z24 65)⟩,⟨Z950,(R (R Z4636 u109 109) u120 120),(R Z7643 u95 95),Z950⟩,⟨Z1815,(R Z5165 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2727 53),Z6234,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R Z7140 u95 95),(R u65 Z218 65)⟩,⟨Z1121,(R Z4768 u78 78),(R (R Z7838 u46 46) u52 52),Z1121⟩,⟨(R Z2003 u47 47),Z5354,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R Z6498 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4080 u79 79),Z7300,(R u65 Z431 65)⟩,⟨Z1313,(R (R Z4885 u78 78) u120 120),Z1313,Z1313⟩,⟨(R u106 Z2175 106),(R Z5659 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z3197 128),Z6769,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z663,Z4286,Z7434,Z663⟩,⟨(R u96 Z1527 96),(R (R Z5004 u79 79) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2433,(R Z5849 u120 120),Z2433,Z2433⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R Z7059 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4670,(R (R Z7703 u52 52) u95 95),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z5192,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6286 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3984 u78 78),Z7173,(R Z279 u78 78)⟩,⟨Z1158,(R (R Z4791 u78 78) u109 109),Z1158,Z1158⟩,⟨Z2028,(R Z5395 u109 109),Z2028,Z2028⟩,⟨(R u121 Z2939 121),(R Z6562 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4100 u79 79) u114 114),Z7343,(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),(R Z4912 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2193,Z5692,Z2193,Z2193⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6790 u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z719,(R Z4398 u114 114),(R (R Z7457 u46 46) u95 95),Z719⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5031 u79 79) u109 109),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2485,Z5989,Z2485,Z2485⟩,⟨Z3546,Z6912,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7079 u47 47),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4720 u120 120),(R Z7756 u47 47),(R u117 Z1056 117)⟩,⟨Z1924,Z5247,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6342 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4018 u78 78) u109 109),(R Z7200 u52 52),(R u4 Z339 4)⟩,⟨Z1195,(R Z4825 u78 78),Z1195,Z1195⟩,⟨Z2055,Z5530,Z2055,Z2055⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6692 u46 46) u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4142,(R Z7374 u47 47),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4935 u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2232,(R (R Z5739 u114 114) u120 120),Z2232,Z2232⟩,⟨Z3359,(R Z6827 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u96 Z804 96),(R Z4490 u114 114),Z7501,(R u96 Z804 96)⟩,⟨(R u1 Z1674 1),(R (R Z5052 u79 79) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2502,Z6061,Z2502,Z2502⟩,⟨Z3596,Z6940,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R Z7114 u46 46),(R u68 Z172 68)⟩,⟨Z1098,(R (R (R Z4747 u78 78) u79 79) u120 120),(R Z7800 u47 47),Z1098⟩,⟨Z1966,Z5293,Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z6422,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4044 u78 78),(R (R Z7263 u52 52) u95 95),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z4858 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),(R Z5565 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6736,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z608,(R Z4222 u109 109),(R Z7402 u95 95),Z608⟩,⟨Z1498,(R Z4972 u79 79),Z1498,Z1498⟩,⟨(R Z2264 u42 42),(R (R Z5817 u109 109) u114 114),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3420,(R (R Z6854 u52 52) u95 95),Z3420,Z3420⟩⟩,⟨⟨Z888,Z4546,(R (R Z7537 u52 52) u95 95),Z888⟩,⟨Z1773,(R Z5109 u114 114),Z1773,Z1773⟩,⟨Z2645,Z6142,Z2645,Z2645⟩,⟨Z3639,Z6993,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37216 ok37216)
