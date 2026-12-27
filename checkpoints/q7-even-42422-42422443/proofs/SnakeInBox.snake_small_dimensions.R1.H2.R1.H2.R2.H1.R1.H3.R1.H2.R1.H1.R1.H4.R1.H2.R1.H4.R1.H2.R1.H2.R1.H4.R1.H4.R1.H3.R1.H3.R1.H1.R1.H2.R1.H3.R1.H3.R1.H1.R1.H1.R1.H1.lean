import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37396 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391773) (lf 990895281644470286) (lf 90117)) (node (lf 810740302977712260) (lf 119852807913477) (lf 7010609516003201613862) (lf 810740302977712260)) (node (lf 55531042021443) (lf 9371981911925203976236) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 1022413882503069718) (lf 827491) (lf 827491))) (node (node (lf 1384581) (lf 3260743) (lf 8191183112428646236180) (lf 1384581)) (node (lf 103915728511141) (lf 1144013269854748700) (lf 7674737355146901635140) (lf 103915728511141)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 1022418282294476848) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 3408249) (lf 6493974574551758274586) (lf 14026940559)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 8265105217603160948794) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 5903597691702104670220) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780629) (lf 17046757502) (lf 6936804522011184791584) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 139652339056726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 9372026979807314968678) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826975096895) (lf 7969786150348663422988) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1335429) (lf 3260711) (lf 5903651739295679725588) (lf 1335429)) (node (lf 2751782949) (lf 1080987064797626464) (lf 7305757426680649449520) (lf 2751782949)) (node (lf 14430036163) (lf 1008901980485500974) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288167) (lf 1022418280818081818) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403029131) (lf 3359063) (lf 990906277163565076) (lf 10403029131)) (node (lf 34637904994343) (lf 138552155930652) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027382927) (lf 1135039059573211188) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 1022431476971077688) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 229383) (lf 1044926383350136858) (lf 10403094675)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 112156897607756) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631))) (node (node (lf 102264984453258) (lf 95666437537838) (lf 7305793446681575456800) (lf 102264984453258)) (node (lf 12685058221) (lf 17046683748) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218701) (lf 1022418279878557708) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089185) (lf 1044942875085275148) (lf 2089185) (lf 2089185)))) (node (node (node (lf 565253) (lf 3506485) (lf 6936696429023057936404) (lf 565253)) (node (lf 8560118009301034123428) (lf 688156) (lf 1044957171152568368) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 9150548926545760272430) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1022420480244023328) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136398098436) (lf 3375457) (lf 6936696430122569564182) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 138553095569436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 131948912214070) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 972881979761164350) (lf 16175177961) (lf 16175177961))) (node (node (lf 83418980840616371656237060) (lf 16912539676) (lf 1044938477978222618) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1144037459110920276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130793) (lf 6936669403027247153164) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478020867438799962132) (lf 918833288956182580) (lf 127558114082848) (lf 10478020867438799962132)) (node (lf 17114325167) (lf 8043591158634331406380) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 1022407284896333838) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 6124994650483552600078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3244349) (lf 6494001592850987663380) (lf 204807)) (node (lf 6862972516324592599178) (lf 1080958476085461020) (lf 1044939579771568188) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 98961684086836) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 1022424878559035428) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 3457387) (lf 990893083158052886) (lf 11745222795)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 1144040757645852726) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 1022435876628267088) (lf 2007267) (lf 2007267))) (node (node (lf 117657878806662) (lf 14630838362) (lf 990882088712699936) (lf 117657878806662)) (node (lf 1116994424494424216) (lf 16913104972) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 1008926170010091610) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 990879888347234316) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476967587) (lf 16912523318) (lf 7231970443788607258660) (lf 11476967587)) (node (lf 1548465) (lf 1144008871808499756) (lf 1548465) (lf 1548465)) (node (lf 123710025212065) (lf 1022418280415428628) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 7674566188674247294990) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 990900779202691086) (lf 155655)) (node (lf 30239724216359) (lf 8926298196) (lf 7674701309857208188966) (lf 30239724216359)) (node (lf 55531042086981) (lf 810743594062610478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1022424877619511318) (lf 1859747) (lf 1859747))) (node (node (lf 1646737) (lf 3440973) (lf 7969840197942238478356) (lf 1646737)) (node (lf 130304007577741) (lf 16911876124) (lf 1044953873959813188) (lf 130304007577741)) (node (lf 130306960629901) (lf 8855419039062914973748) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 1022425978875985968) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 3506553) (lf 7305631313796454940698) (lf 11879587985)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 8855419042361449857082) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 6936615359831718608908) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563942553) (lf 94566925910060) (lf 1044936279357587488) (lf 14563942553)) (node (lf 33539064504349) (lf 136354072559706) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733439131) (lf 124807724097604) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902398014) (lf 7010591487311040937996) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335431) (lf 3457325) (lf 6936669407425293664276) (lf 1335431)) (node (lf 3825541157) (lf 16912523364) (lf 8191201142220318539824) (lf 3825541157)) (node (lf 1646665) (lf 837765193840148526) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476787339) (lf 3211609) (lf 1044953870738587668) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 123151745450012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 1144052855897833524) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 127558584041528) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 102263507337244) (lf 7674638252865355120666) (lf 12013723795)) (node (lf 134702322458773) (lf 12482723894) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1144026463994675276) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 1044916486805815308) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983751221386) (lf 918829990555516974) (lf 1044942876427452448) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 136355548954736) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553297944780) (lf 1022425976460066828) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072801) (lf 999920072951316492) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1613957) (lf 3178809) (lf 7969714097152671875092) (lf 1613957)) (node (lf 3959808043) (lf 819228) (lf 7969840217733447778360) (lf 3959808043)) (node (lf 15638143177) (lf 1135026964542472238) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022431475360464928) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 3490145) (lf 1044923084546768918) (lf 112711552868493)) (node (lf 62125695688721) (lf 138553498271772) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 1117010363385823286) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 1022425980218163268) (lf 16175145137) (lf 16175145137))) (node (node (lf 810731505810817156) (lf 12080021511) (lf 7969930273233320935450) (lf 810731505810817156)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 139646433263700) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7969687071156861091852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528777241) (lf 1008905281503756340) (lf 6789194542823244169252) (lf 53328528777241)) (node (lf 12819341473) (lf 94563637575724) (lf 12819341473) (lf 12819341473)) (node (lf 1144037465621479638) (lf 1022425976594284558) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293449) (lf 7674521152677973508110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3277119) (lf 6936768486617095995412) (lf 335889)) (node (lf 26941055082509) (lf 138550142418972) (lf 990906279847919676) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 7527109350565335220276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859755) (lf 124809335046180) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3441009) (lf 1044938477709787158) (lf 2214731791)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1144050653250650166) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 127558584238160) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 1106020) (lf 7010510433512864399392) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 15033172052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 1144034160576069722) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072827) (lf 7010501415318493364236) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 102263507681338) (lf 1044938478649311268) (lf 8338730055520019054755)) (node (lf 1515681) (lf 1135024765384966188) (lf 1515681) (lf 1515681)) (node (lf 123709890961617) (lf 1022424877485293588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 7010501416418004992014) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 127558113935374) (lf 286731)) (node (lf 88859811120682653817520134) (lf 16912523348) (lf 990910676418101286) (lf 88859811120682653817520134)) (node (lf 109964384813188) (lf 8043591159733843034158) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 124809334931478) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3260753) (lf 7969849205141493235732) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1080966172666970140) (lf 990910679236673616) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 8855446060660679245876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 138003474677808) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 3359103) (lf 1044923084815204378) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 139649654702126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 138550948167738) (lf 1761367) (lf 1761367)) (node (lf 138555110105268) (lf 5682263784414951669772) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50031738724379) (lf 94563637493767) (lf 990895282852429856) (lf 50031738724379)) (node (lf 1423171021246464044) (lf 131956428636256) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029675210) (lf 1022398488668962828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114718431) (lf 7010609501709550452748) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1597579) (lf 3211569) (lf 7674539170375017906196) (lf 1597579)) (node (lf 12416524455) (lf 138555109187704) (lf 1044939578966261808) (lf 12416524455)) (node (lf 5436416069) (lf 1135009372356165678) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 124809334964250) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 6125012669280108625942) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 139646433132572) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 1080966172666970166) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662171728) (lf 1022431477239513148) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7748434236364146507923) (lf 123151744991239) (lf 7010591495007622332442) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 14630469686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 138552827101268) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 6936651388628737638412) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477275) (lf 1116988374025961518) (lf 1044943975939096608) (lf 33537319477275)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 124809334849548) (lf 69825498701915) (lf 69825498701915)) (node (lf 1144052860462170336) (lf 6051198666989325418510) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 319495) (lf 3309881) (lf 6789140490831622602772) (lf 319495)) (node (lf 11611234467) (lf 2064412) (lf 990899682509619256) (lf 11611234467)) (node (lf 1679563) (lf 1144009971320258606) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 138003474546720) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 3424613) (lf 7305658333195195957270) (lf 918828891447050372)) (node (lf 97318524526761) (lf 16912252956) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 1117012562409111606) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 1022439174357893188) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 442375) (lf 1044953871141240858) (lf 10256632912558071889926)) (node (lf 94300641405253634983526424) (lf 16912957498) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865737) (lf 1144050653250650196) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114361) (lf 6125039685380314759180) (lf 16712114361) (lf 16712114361))) (node (node (lf 1297089471455625232) (lf 1116991672560844852) (lf 1044931881579446308) (lf 1297089471455625232)) (node (lf 1564857) (lf 837764094328520748) (lf 1564857) (lf 1564857)) (node (lf 53332689952801) (lf 138003474399246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 6936669404126758780942) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3178821) (lf 990888684977258516) (lf 598057)) (node (lf 90673421184014633310388236) (lf 918833285130780700) (lf 999920076172542012) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 918833285667848244) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 1022420480646676518) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3359091) (lf 1044939577221431318) (lf 3288473613)) (node (lf 12550840499) (lf 11543543852) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9371864826031473524794) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1022439175700070488) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 16644087928) (lf 6789194540624220913696) (lf 5972893717)) (node (lf 105016045559963) (lf 2064468) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 1144052858447970394) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549853) (lf 990882087370522636) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528894341157) (lf 138550948438074) (lf 1044942876695887908) (lf 55528894341157)) (node (lf 5570601027) (lf 1135026964408254508) (lf 5570601027) (lf 5570601027)) (node (lf 123709890896033) (lf 1022435872601735188) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211543) (lf 7674638246268285353998) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 6936651393026784149524) (lf 548899)) (node (lf 1035920284480454790) (lf 1008923973335646294) (lf 990893084902883376) (lf 1035920284480454790)) (node (lf 12027664485213765386246) (lf 837765192095285294) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3391829) (lf 990899680093700116) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 112155823800348) (lf 999920078051590232) (lf 8707709976289488486540)) (node (lf 14966989003) (lf 138550545514548) (lf 14966989003) (lf 14966989003)) (node (lf 8523735087) (lf 1022420481854636088) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 3473791) (lf 6936723453919357091866) (lf 5570207763)) (node (lf 103915996995733) (lf 12080283700) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641470535) (lf 9372062984415078187066) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957988797898440714) (lf 1116987274514333740) (lf 7674701306558673305632) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 15435874404) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1022407284762116108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114833121) (lf 990895281510252556) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 6051252713483388846100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 12080021532) (lf 990906279042613296) (lf 15637749925)) (node (lf 14027399367) (lf 9371864819434403758126) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 1022408385615937568) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42334217805837) (lf 3490139) (lf 990876590483390486) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 138552827101212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 1117004865827602486) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657386792527724592) (lf 138003474776124) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 46732801187861) (lf 131950321729564) (lf 7674692296060883664922) (lf 46732801187861)) (node (lf 31339772796967) (lf 16107044918) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 138553095569492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583256) (lf 5903651734897633214476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888187405) (lf 1144009971319816199) (lf 990910676015448096) (lf 18143888187405)) (node (lf 1432213954964701230) (lf 1135002775152082988) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025195735) (lf 1022398488803180558) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 6936642382528994508814) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3473723) (lf 7674584206371291693076) (lf 1368199)) (node (lf 12550791339) (lf 837764092583575580) (lf 127558114279480) (lf 12550791339)) (node (lf 1663171) (lf 9372026949020989390894) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 1022408385884373028) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3359079) (lf 7674638250666331865110) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1144046255204073500) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 136347495727158) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 124809335324742) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 13691314252) (lf 6493992592248802672672) (lf 118207768879251)) (node (lf 12416622745) (lf 123158993305676) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1144031961552814166) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712016089) (lf 7010483400919983849484) (lf 16712016089) (lf 16712016089))) (node (node (lf 1335331) (lf 8926167094) (lf 7674674287159932289060) (lf 1335331)) (node (lf 12685090993) (lf 981879282807242796) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401457250336) (lf 1022405086275698708) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 6125039686479826386958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3342661) (lf 7231952420594004721684) (lf 1384583)) (node (lf 97318390292621) (lf 1035926877187244060) (lf 990906279982137406) (lf 97318390292621)) (node (lf 130306155323589) (lf 1080962874132299828) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 1022431475763118118) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 3506547) (lf 990910675344359446) (lf 5436219409)) (node (lf 12550824083) (lf 139649520484396) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1080966172667183162) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 15571116252) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 2064517) (lf 7674638256163890004000) (lf 10268893333)) (node (lf 105015911211163) (lf 14362116182) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1144046255204073572) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 6789194529629104635916) (lf 16980353213) (lf 16980353213))) (node (node (lf 99517413499043) (lf 112159112331340) (lf 990888686185218086) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1135030262943186988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 127558583746580) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 1044931880103051278) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 1044938477172916238) (lf 155653)) (node (lf 810742502000967812) (lf 119855693643860) (lf 7674692302657953431590) (lf 810742502000967812)) (node (lf 46734412161093) (lf 1135039059036340268) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 1022418280549646358) (lf 843875) (lf 843875))) (node (node (lf 1646725) (lf 3342663) (lf 1044936278552281108) (lf 1646725)) (node (lf 97318390243469) (lf 102258474139676) (lf 7969885260326791331908) (lf 97318390243469)) (node (lf 130306960629957) (lf 1135024765921837108) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177901) (lf 1022420481317765168) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 3424633) (lf 6789122479731647971354) (lf 10805715085)) (node (lf 31339638579221) (lf 11677630510) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1135024766324490298) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131061) (lf 6051171644292049518604) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 783720902088310828) (lf 7010591498306157215776) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350227) (lf 9372063008604333998182) (lf 122610379350227) (lf 122610379350227)) (node (lf 69826438225983) (lf 990888684440387596) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597573) (lf 3309863) (lf 6125012668180596998164) (lf 1597573)) (node (lf 3288670247) (lf 1080987064931844192) (lf 7674692308155511570480) (lf 3288670247)) (node (lf 15503777987) (lf 1116988373153005614) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 1022420479841370138) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3408215) (lf 1044949472692011028) (lf 11476770955)) (node (lf 26941189316623) (lf 1144026463994478620) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845521) (lf 9372026952319524274228) (lf 16040845521) (lf 16040845521)) (node (lf 1958119) (lf 1022435875017654328) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 1105948) (lf 6789194537325686030362) (lf 12013707411)) (node (lf 134702591025317) (lf 136351522422836) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1117004865827668044) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 119857170497674) (lf 95661135872007) (lf 7674728328156437577760) (lf 119857170497674)) (node (lf 16980091061) (lf 136354877866086) (lf 16980091061) (lf 16980091061)) (node (lf 123160135155916) (lf 1022420478901846028) (lf 123160135155916) (lf 123160135155916)) (node (lf 16980582641) (lf 990900779068473356) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1155205) (lf 3522869) (lf 7010483405318030360596) (lf 1155205)) (node (lf 1400875) (lf 14362001436) (lf 7010609525898806263864) (lf 1400875)) (node (lf 15638012101) (lf 1135024765519183918) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1022421579755667488) (lf 893003) (lf 893003))) (node (node (lf 95117487743115) (lf 3408225) (lf 7010483406417541988374) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 1144034160575987740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 136347495596086) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177937) (lf 1022435875420307518) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516071190675) (lf 139646903238684) (lf 7969849208440028119066) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 12482936890) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 131948912345172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 7010456379322219577356) (lf 16712130777) (lf 16712130777))) (node (node (lf 10478020867438799962124) (lf 98964972666932) (lf 1044957170078826528) (lf 10478020867438799962124)) (node (lf 140200551866543) (lf 8855247897879028072492) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612375) (lf 1022413881966198798) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 6789077437138304417806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598023) (lf 3277117) (lf 6936723450620822208532) (lf 598023)) (node (lf 1417261) (lf 1116987273641295900) (lf 7969876248729490063420) (lf 1417261)) (node (lf 1679437) (lf 1080962874132054068) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 1022425978070679588) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 3285391) (lf 7010609507207108591638) (lf 783705509597364358)) (node (lf 132503030833297) (lf 98967589650476) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 138554572144694) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 124809335406672) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 15033171973) (lf 6494001599448057430048) (lf 1253401)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 8855446081551400173658) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 1044923083875680268) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 139646903238710) (lf 7674692301558441803812) (lf 12013838499)) (node (lf 1548449) (lf 8043744281021662281772) (lf 1548449) (lf 1548449)) (node (lf 15101321433) (lf 846758100450377748) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 7969714093854136991758) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3244321) (lf 990906276760911886) (lf 286727)) (node (lf 56628540203047) (lf 126450682986503) (lf 7969849215037097885734) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 6862999539014284247086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328208785445) (lf 1022425977131155478) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1384601) (lf 3457357) (lf 990895282047123476) (lf 1384601)) (node (lf 103915460010125) (lf 139646432886812) (lf 999920076709412932) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1135026964945125428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 1022431476434206768) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14027071633) (lf 3187075) (lf 7674566195271317061658) (lf 14027071633)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623764) (lf 1135026965347778618) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980582645) (lf 7010402336126691033100) (lf 16980582645) (lf 16980582645))) (node (node (lf 14564139161) (lf 837764097616855084) (lf 7010609512704666730528) (lf 14564139161)) (node (lf 33539064438813) (lf 16913219674) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245066955) (lf 138003205611608) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 7231952416195958210572) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597575) (lf 3522861) (lf 7010456383720266088468) (lf 1597575)) (node (lf 3825606697) (lf 139646903238756) (lf 1044938479454617648) (lf 3825606697)) (node (lf 4899528773) (lf 8043618181331607306286) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 1022431474957811738) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624270987) (lf 3227993) (lf 999920073488187412) (lf 13624270987)) (node (lf 97318524510351) (lf 131948912214044) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939791) (lf 102260219002934) (lf 14966939791) (lf 14966939791)) (node (lf 1958063) (lf 1022421581634715708) (lf 1958063) (lf 1958063))) (node (node (lf 14161207443) (lf 102258473926663) (lf 7969786158045244817434) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 13690830902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 9372026965513663807564) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 5682272791614206427148) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 95666437783598) (lf 7674737335355692335136) (lf 981886983751221386)) (node (lf 1564735) (lf 16913399920) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 1022431474018287628) (lf 138553499295948) (lf 138553499295948)) (node (lf 2040049) (lf 127558113918988) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1105927) (lf 3211577) (lf 990879888884105236) (lf 1105927)) (node (lf 3959775267) (lf 15435874332) (lf 990895284463042616) (lf 3959775267)) (node (lf 1663051) (lf 9371927869829187059758) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 972865487086747680) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 3514795) (lf 6789140491931134230550) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1144037459110920220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 138552827101238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132506789224625) (lf 1022431477776384068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966046916740) (lf 12080701492) (lf 990906277566218266) (lf 98966046916740)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348809) (lf 138554572144724) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 990876589812301836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 53328528777233) (lf 1008905279020367879) (lf 6936768495413189017636) (lf 53328528777233)) (node (lf 1564861) (lf 1116987273641377836) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1022431474152505358) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 5903651735997144842254) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3309887) (lf 7010555462912068419604) (lf 598033)) (node (lf 33538393350157) (lf 1144009971319816220) (lf 1044949475376365628) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 837768492375031860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 127558583877668) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3457393) (lf 7674701301061115166742) (lf 3288473615)) (node (lf 3691421747) (lf 11543412780) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 139654889193526) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 120960775381080) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 15436144742) (lf 7969741125347505913888) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 819284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 1135039062123348058) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 7231862344203410636812) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1080966174076698682) (lf 7969849213937586257956) (lf 1351717)) (node (lf 1450145) (lf 9371909854331165917228) (lf 1450145) (lf 1450145)) (node (lf 15101305049) (lf 1130511268542185492) (lf 15101305049) (lf 15101305049)) (node (lf 3293461) (lf 6936723447322287325198) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 5682272796012252938260) (lf 548875)) (node (lf 127005338427555) (lf 16912539732) (lf 999920074696146982) (lf 127005338427555)) (node (lf 112163408068740) (lf 8855247898978539700270) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 138003474464790) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3293521) (lf 990896381558767636) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1116994970222805020) (lf 1044953874765119568) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1135030263480057908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1022439173015715888) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 3383707) (lf 6789140494130157486106) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 12080037940) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1135033562417643578) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 10404368996933625331722) (lf 981879285692973100) (lf 1044938478380875808) (lf 10404368996933625331722)) (node (lf 1423171020843745308) (lf 136354475212896) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 9224371956933029675162) (lf 1022399588180606988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114587327) (lf 7231970430594467725324) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1335443) (lf 3244337) (lf 7969687075554907602964) (lf 1335443)) (node (lf 15637749927) (lf 1144050653720461432) (lf 7969876242132420296752) (lf 15637749927)) (node (lf 5973286981) (lf 9371783754641110941742) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 138003474497562) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3391835) (lf 6936669408524805292054) (lf 1155085)) (node (lf 96218744414351) (lf 981902372551442460) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 1116994970222805046) (lf 16040845455) (lf 16040845455)) (node (lf 1657386792662171696) (lf 972880880249536572) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220629) (lf 123154362794012) (lf 7969822186842263846938) (lf 1220629)) (node (lf 9002857884217955877012) (lf 15033172022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1008926169741606996) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371723990) (lf 7010438364923710062604) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15944730714125) (lf 138550143131694) (lf 7969930276531855818784) (lf 15944730714125)) (node (lf 69823216672815) (lf 17047715966) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 138003474382860) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 6124985643284297842702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3359035) (lf 6936714443421567451156) (lf 581639)) (node (lf 12550774955) (lf 17046683676) (lf 990906279579484216) (lf 12550774955)) (node (lf 13758980291) (lf 8855473078959908634670) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1022439171941974048) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 3457381) (lf 7674593214670058078230) (lf 918828891648401540)) (node (lf 11879702701) (lf 139646433263644) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 1144034160575987766) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 127558584139844) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 1105974) (lf 999920073890840602) (lf 10256777027746147745798)) (node (lf 11511308765289750265880) (lf 139650460008506) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865689) (lf 139654889193556) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238745) (lf 6493974566855176880140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10625756950164750401552) (lf 138550545784884) (lf 6936804524210208047140) (lf 10625756950164750401552)) (node (lf 12819243169) (lf 1135009372221947948) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 127558583697422) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 7010456380421731205134) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3195205) (lf 8191147083631627206676) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 98961684070428) (lf 127558114312252) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 981883680853753908) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1022421580158320678) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3391859) (lf 990899680227917846) (lf 5435957261)) (node (lf 12148170915) (lf 131952938975276) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 963872580610719802) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 127558584303704) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 16643981319) (lf 6936768493214165762080) (lf 3825475609)) (node (lf 103916399648923) (lf 17046683732) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 1135039062526001248) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549821) (lf 6936723446222775697420) (lf 16980549821) (lf 16980549821))) (node (node (lf 88253503491431971867082756) (lf 138550947823623) (lf 990910676283883556) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 9371927868729675431980) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 124809334915092) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 7969786151448175050766) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 7010438369321756573716) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 119855693725786) (lf 1044936280431329328) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 95663149203502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 1022407285701640218) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2885902347) (lf 3424597) (lf 8191237155624174780436) (lf 2885902347)) (node (lf 8707709974640019669132) (lf 1008918473160097820) (lf 127558114541656) (lf 8707709974640019669132)) (node (lf 14027415695) (lf 1144013269855141940) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 1022421581366280248) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 3506559) (lf 7010510430214329516058) (lf 1812127763)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1144052856300486714) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 6789068428839538032652) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426299748362) (lf 138550008913964) (lf 7969849211738563002400) (lf 10404369013426299748362)) (node (lf 103916399665325) (lf 16107044964) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890977997) (lf 1022408384273760268) (lf 123709890977997) (lf 123709890977997)) (node (lf 2089213) (lf 1044938477038698508) (lf 2089213) (lf 2089213)))) (node (node (node (lf 106501) (lf 3375413) (lf 6125039689778361270292) (lf 106501)) (node (lf 12416589993) (lf 442396) (lf 990910677089189936) (lf 12416589993)) (node (lf 14564270279) (lf 963865983540953134) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129196200) (lf 1022413883174158368) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 6125039690877872898070) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1144031961552699420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 138552155930678) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194345) (lf 127558584074300) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 131948911755271) (lf 7969840201240773361690) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 16643981366) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 123152013983828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583224) (lf 6125012663782550487052) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537319477269) (lf 1144009971924451374) (lf 8191327234213792120864) (lf 33537319477269)) (node (lf 1432213954964668462) (lf 9371729710346070769708) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101321435) (lf 1022399588314824718) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 7010429358823966933006) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3506491) (lf 7969732111551181389844) (lf 1630343)) (node (lf 11745452171) (lf 918828887084204060) (lf 7231979464182001549372) (lf 11745452171)) (node (lf 1794251) (lf 9372062977818008420398) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 1022413883442593828) (lf 1941707) (lf 1941707))) (node (node (lf 1215997189231337478) (lf 3424615) (lf 990888685111476246) (lf 1215997189231337478)) (node (lf 16174686383) (lf 138555109081116) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 139646433263670) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 1022439174492110918) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 1089620) (lf 6789140497428692369440) (lf 83573018345606)) (node (lf 16711622837) (lf 13691027532) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 1135039061854912598) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712016057) (lf 7305631306099873546252) (lf 16712016057) (lf 16712016057))) (node (node (lf 2617548835) (lf 8926298166) (lf 7969822192339821985828) (lf 2617548835)) (node (lf 12685090977) (lf 1008900880974118956) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401054597152) (lf 1022407285298987028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 6493974567954688507918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3162439) (lf 7674674278363839266836) (lf 1646727)) (node (lf 103915460059301) (lf 1080962874132037660) (lf 990910678028714046) (lf 103915460059301)) (node (lf 114912724033677) (lf 1116991671688134708) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1022435873809694758) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 3539315) (lf 999920073622405142) (lf 9731956877)) (node (lf 837768498751226002) (lf 98967723868206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569923) (lf 1116994970223018042) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 16846225628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 2064391) (lf 7969786161343779700768) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002698) (lf 1144050653250650212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139104664395965) (lf 6936768482219049484300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413531813) (lf 1117004866700378188) (lf 1044931881713664038) (lf 99517413531813)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 1022401787874983958) (lf 15101206689) (lf 15101206689)) (node (lf 3162395) (lf 7010609502809062080526) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 990896381156114446) (lf 548869)) (node (lf 810742502202318980) (lf 119852807913479) (lf 7969840207837843128358) (lf 810742502202318980)) (node (lf 55530505183301) (lf 9372026947921477763116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1022420479572934678) (lf 1892579) (lf 1892579))) (node (node (lf 1253521) (lf 3375437) (lf 7010609506107596963860) (lf 1253521)) (node (lf 130304007577765) (lf 112155286749212) (lf 990906280384790596) (lf 130304007577765)) (node (lf 121509793800333) (lf 9371909858729212428340) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1130506872374657072) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 3449251) (lf 6936696432321592819738) (lf 11879456909)) (node (lf 33538930286629) (lf 117659421818926) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 8265123232001670463546) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 6124958620587021942796) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877013) (lf 810742499852582956) (lf 7969822190140798730272) (lf 14563877013)) (node (lf 1548349) (lf 14630551642) (lf 1548349) (lf 1548349)) (node (lf 122610379350219) (lf 1144052859253276774) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529118) (lf 1044931879968833548) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1138823) (lf 3391789) (lf 6493947549655459119124) (lf 1138823)) (node (lf 3825541159) (lf 131950321729636) (lf 7969840213335401267248) (lf 3825541159)) (node (lf 15503909063) (lf 138550142484526) (lf 15503909063) (lf 15503909063)) (node (lf 135805189808295) (lf 1022421579353014298) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624254603) (lf 3424599) (lf 990910675210141716) (lf 13624254603)) (node (lf 34637904994319) (lf 117653516222492) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988943) (lf 1135043457619787828) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 124809335210040) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 98959536390151) (lf 6936768489915630878746) (lf 14161191059)) (node (lf 134702591025301) (lf 16912908340) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 9150548943038434689100) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 119859250946194) (lf 837765197128482862) (lf 7969876233336327274528) (lf 119859250946194)) (node (lf 16980091053) (lf 16913317990) (lf 16980091053) (lf 16980091053)) (node (lf 138553499295962) (lf 1022421578413490188) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072825) (lf 990906276626694156) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1220741) (lf 3424567) (lf 7305631310497920057364) (lf 1220741)) (node (lf 3154485291) (lf 14630469660) (lf 7231970454783723536440) (lf 3154485291)) (node (lf 14564335817) (lf 8855419035764380090414) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1022424878290599968) (lf 909411) (lf 909411))) (node (node (lf 112709673787531) (lf 3440993) (lf 7969714098252183502870) (lf 112709673787531)) (node (lf 1450033) (lf 123152013983772) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 139646433132598) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177905) (lf 138003474792510) (lf 16175177905) (lf 16175177905))) (node (node (lf 810731505810817156) (lf 139647037456412) (lf 990896381961420826) (lf 810731505810817156)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 136347495727188) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 7305604284502109274124) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478020865789331144716) (lf 98961684070407) (lf 6936723459416915230756) (lf 10478020865789331144716)) (node (lf 139650796044462) (lf 1135006073687015468) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114587355) (lf 1022418280012775438) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 6936651389728249266190) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598021) (lf 3309885) (lf 7010510426915794632724) (lf 598021)) (node (lf 26941055131685) (lf 138550008184860) (lf 990899682778054716) (lf 26941055131685)) (node (lf 44535388872717) (lf 138550545137716) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 1022431475628900388) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3375473) (lf 7674692293861860409366) (lf 1187857)) (node (lf 16174686353) (lf 11543167020) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1144046255204073526) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 138003474939984) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 15033171975) (lf 6789149504627947126816) (lf 1677910037)) (node (lf 34638710399003) (lf 14362001492) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 1117012562409193562) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007707) (lf 6493992581253686394892) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 139647037456438) (lf 7969840206738331500580) (lf 11476983971)) (node (lf 12416589985) (lf 8265105209906579554348) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 1022420479438716948) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 990879888481452046) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 990910674807488526) (lf 548871)) (node (lf 88858040197222780681601030) (lf 131950321729620) (lf 990896382766727206) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 7527082325669036064814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382426180) (lf 1022431474689376278) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1646745) (lf 3211601) (lf 1044938477575569428) (lf 1646745)) (node (lf 130304812884133) (lf 918836583665713180) (lf 990910678565584966) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 9371927873127721943092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1022435874480783408) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 3219847) (lf 7969714100451206758426) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 1135030263882711098) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 7674485122781442850828) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822190145161576596) (lf 918828890909671468) (lf 7674692299359418548256) (lf 7969822190145161576596)) (node (lf 33538661785629) (lf 139652607492186) (lf 33538661785629) (lf 33538661785629)) (node (lf 122610245066907) (lf 15571116155) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 7969822179145682452492) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3457327) (lf 7231817312605183361044) (lf 1204363)) (node (lf 11342766245) (lf 1144040758250029158) (lf 7969849220534656024624) (lf 11342766245)) (node (lf 5436416071) (lf 8264979110216524578862) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 1022435873004388378) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476885643) (lf 3277145) (lf 127558113984532) (lf 11476885643)) (node (lf 97318524477583) (lf 136347495596060) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845511) (lf 981886979388424246) (lf 16040845511) (lf 16040845511)) (node (lf 1974385) (lf 1022424880169648188) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 8926167068) (lf 990888685379911706) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 688182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 9372062994310682837068) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 5903633720499123699724) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 95666437914670) (lf 7969885240535582031904) (lf 18143888236565)) (node (lf 34638576148527) (lf 139654083887216) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 972854491970469900) (lf 1826911) (lf 1826911)) (node (lf 2040033) (lf 5534689832924518449166) (lf 2040033) (lf 2040033)))) (node (node (node (lf 122887) (lf 3227961) (lf 1044923084412551188) (lf 122887)) (node (lf 3959775243) (lf 16107044892) (lf 1044938479991488568) (lf 3959775243)) (node (lf 6107537483) (lf 8855446057362144362542) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1022435873407041568) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 3375461) (lf 6936714444521079078934) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 131948912345116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 119853479051318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16174948529) (lf 1022435875822960708) (lf 16174948529) (lf 16174948529))) (node (node (lf 98966248267908) (lf 442373) (lf 1044949473094664218) (lf 98966248267908)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 1144046255204073556) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114409) (lf 1044919785340747788) (lf 16712114409) (lf 16712114409))) (node (node (lf 1297054836503805968) (lf 98964972798004) (lf 7969786163542802956324) (lf 1297054836503805968)) (node (lf 12819308721) (lf 1144008871808253996) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 1022435872199081998) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 6125012664882062114830) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3350935) (lf 7674638249566820237332) (lf 335897)) (node (lf 33538124849165) (lf 98959670804508) (lf 990910677894496316) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 1135009372758818868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 1022413883576811558) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3482023) (lf 7969849206241004863510) (lf 5435957263)) (node (lf 3959857203) (lf 119858310889516) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 918836585276473402) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 124809335472216) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 16107217008) (lf 990883188224344096) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 16107044948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 9372026973210245202010) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056411) (lf 7674584201973245181964) (lf 2056411) (lf 2056411))) (node (node (lf 55528357437477) (lf 1116994971095728186) (lf 990896382632509476) (lf 55528357437477)) (node (lf 855787295642878112) (lf 8265123224305089069100) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890961569) (lf 1022425976996937748) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326229) (lf 990883187016384526) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 5903633724897170210836) (lf 286739)) (node (lf 783718705347707014) (lf 139646903238740) (lf 127558114132006) (lf 783718705347707014)) (node (lf 112163609419908) (lf 1135006073821233198) (lf 112163609419908) (lf 112163609419908)) (node (lf 13208400242012121219142) (lf 1022439171270885398) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1006739467) (lf 3342673) (lf 1044939577087213588) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 138550947823644) (lf 999920077514719312) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 9371954894725486215220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 127558583975984) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 3408255) (lf 7969732114849716273178) (lf 1812111379)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1135039059975864378) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404369013426366930962) (lf 94566926286892) (lf 7231979448788838760480) (lf 10404369013426366930962)) (node (lf 12685107381) (lf 16913268832) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1022401787203895308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9408965512754617893054) (lf 7674692288364302270476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3260721) (lf 990876590349172756) (lf 1597587)) (node (lf 11879653541) (lf 11543085084) (lf 1044942877501194288) (lf 11879653541)) (node (lf 5973352521) (lf 918829987132964910) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621465800) (lf 127558583795738) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 24740957921293) (lf 3440987) (lf 7010456384819777716246) (lf 24740957921293)) (node (lf 105015105904783) (lf 1008923970718318620) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978771065159878) (lf 138550947823670) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510795824) (lf 1022435875286089788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004465171) (lf 8926298140) (lf 990893083426488346) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 819254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 119853479051348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 7969669056758351577100) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 138550142418951) (lf 990906277968871456) (lf 33537051025429)) (node (lf 1432179320012849198) (lf 6641611587432091074604) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825364451415) (lf 1022439170599796748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 6493920524759159963662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3391803) (lf 7010501419716539875348) (lf 1171591)) (node (lf 11611234443) (lf 810742494416699420) (lf 990910677626060856) (lf 11611234443)) (node (lf 14698520779) (lf 1135033561612337198) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 127558583844896) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3506533) (lf 990883187553255446) (lf 1171471)) (node (lf 132503030849709) (lf 1117019159478976540) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 138553498271798) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 1022431477910601798) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 12483338298) (lf 127558114033690) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 13690896460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 1008923970986836054) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238713) (lf 6789122472035066576908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 1144013270325116980) (lf 7010591500505180471332) (lf 15100813457)) (node (lf 1564849) (lf 9371864818334892130348) (lf 1564849) (lf 1564849)) (node (lf 1585320401457315920) (lf 1022399588717477908) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 990876589946519566) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3227973) (lf 6936804515414115024916) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1008905279020367900) (lf 990899682912272446) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 1008905279020630068) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 1022424878693253158) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3424627) (lf 990900779739562006) (lf 3288604689)) (node (lf 12148170899) (lf 136350985551916) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1008908577555513402) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 124809469722718) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 16644104312) (lf 7010555469509138186272) (lf 5972959257)) (node (lf 103916399583387) (lf 119861129461846) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 1144052858850623584) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980484317) (lf 7010510422517748121612) (lf 16980484317) (lf 16980484317))) (node (node (lf 88255274378863047984037892) (lf 1144016568860000314) (lf 999920074561929252) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 1008900881242652716) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 138003474448404) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 990888684574605326) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7969669061156398088212) (lf 1138821)) (node (lf 1035923583015338118) (lf 119855827943514) (lf 7010609521500759752752) (lf 1035923583015338118)) (node (lf 12027736550504451858438) (lf 963865983540707374) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131407277777063) (lf 1022408385213284378) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5033385995) (lf 3473749) (lf 990900779605344276) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 112156897542172) (lf 127558248792158) (lf 8707709976289488437388)) (node (lf 14966988999) (lf 8855473082258443518004) (lf 14966988999) (lf 14966988999)) (node (lf 1974511) (lf 1022424879901212728) (lf 1974511) (lf 1974511))) (node (node (lf 3422773267) (lf 3539327) (lf 7969741122048971030554) (lf 3422773267)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 963882476215369804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 6936642381429482881036) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 1144008872278605868) (lf 990896382364074016) (lf 120409073868947)) (node (lf 139100906021045) (lf 16643981412) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218715) (lf 1022413881831981068) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089209) (lf 7231979437793722482700) (lf 2089209) (lf 2089209)))) (node (node (node (lf 172037) (lf 3424565) (lf 6493974571253223391252) (lf 172037)) (node (lf 15637815465) (lf 12482723868) (lf 999920075367235632) (lf 15637815465)) (node (lf 15638012103) (lf 1008901980485746734) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 1130500274231050272) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 6493974572352735019030) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 1008926169741606940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 1144026463994478646) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194321) (lf 1022424880303865918) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980732527781374738436) (lf 136348368306204) (lf 990895282449776666) (lf 83418980732527781374738436)) (node (lf 34638441930775) (lf 2064438) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 1080987063388209236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 6493947545257412608012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537319477261) (lf 98964972421172) (lf 1044953871543894048) (lf 33537319477261)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 1022401787338113038) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 990873291411587086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 57349) (lf 3522875) (lf 990882087907393556) (lf 57349)) (node (lf 12550758563) (lf 963864884028997660) (lf 7969849227131725791292) (lf 12550758563)) (node (lf 1663115) (lf 1144052855495180334) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 1022418281489170468) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 3457383) (lf 6936804516513626652694) (lf 96216999387275)) (node (lf 11879686313) (lf 1144050653250650140) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1117019159478976566) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 127558584156230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1106004) (lf 6936714450018637217824) (lf 963853893275631750)) (node (lf 16711622825) (lf 131955086458956) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 1135043459901489238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16711884985) (lf 7674566187574735667212) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422855203) (lf 131950321729590) (lf 990893084097576996) (lf 3422855203)) (node (lf 1548473) (lf 94564711563308) (lf 1548473) (lf 1548473)) (node (lf 123710025212121) (lf 1022408384810631188) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 6936696425724523053070) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3211591) (lf 7969822183543728963604) (lf 1187973)) (node (lf 95119232770189) (lf 1116991671687872540) (lf 999920076306759742) (lf 95119232770189)) (node (lf 130306960662733) (lf 138550545383476) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693613) (lf 124809335062566) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 3252619) (lf 127558114000918) (lf 10805715087)) (node (lf 1482805) (lf 11677384750) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 138550948036666) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 127558584352862) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 2064519) (lf 990888685782564896) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002650) (lf 139654889193572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9335178535360133824700) (lf 7010555458514021908492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6641602578041397330052) (lf 138552156397644) (lf 7674674288259443916838) (lf 6641602578041397330052)) (node (lf 42336097181763) (lf 1144008871808630828) (lf 42336097181763) (lf 42336097181763)) (node (lf 8302034753247350751392) (lf 1022405086409916438) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 7674692289463813898254) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 1044939576684560398) (lf 90119)) (node (lf 1368103) (lf 123154228576340) (lf 990895283255083046) (lf 1368103)) (node (lf 55531042054213) (lf 1144052855360962604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1022421579084578838) (lf 1859779) (lf 1859779))) (node (node (lf 1384593) (lf 3391821) (lf 7674692292762348781588) (lf 1384593)) (node (lf 103915728511117) (lf 131948911968284) (lf 1044949475913236548) (lf 103915728511117)) (node (lf 130305886822541) (lf 8265123228703135580212) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 1022424879364341808) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 3473785) (lf 7010483408616565243930) (lf 14026940557)) (node (lf 33538930286613) (lf 119858445107246) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 981886980059775034) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 6493893502061884063756) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 810742494416699399) (lf 990893083829141536) (lf 12416458905)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350171) (lf 1144052860461236344) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 6936804511016068513804) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3440941) (lf 6789095454835348815892) (lf 1204359)) (node (lf 3288670245) (lf 136348368306276) (lf 990895283926171696) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1144009971319881774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403045515) (lf 3178841) (lf 8191327227616722354196) (lf 10403045515)) (node (lf 34637770711055) (lf 119852807913500) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 9372062981116543303732) (lf 14966939847) (lf 14966939847)) (node (lf 2089199) (lf 138003474743352) (lf 2089199) (lf 2089199))) (node (node (lf 10403111059) (lf 8925921308) (lf 7010555466210603302938) (lf 10403111059)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 138552156127308) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114800375) (lf 990873291277369356) (lf 17114800375) (lf 17114800375))) (node (node (lf 119859250946186) (lf 837765192095219719) (lf 990899680899006496) (lf 119859250946186)) (node (lf 139100905971885) (lf 139653412798566) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030266232520908) (lf 1022424876948422668) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072817) (lf 990910674673270796) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1351813) (lf 3522871) (lf 7674566191972782178324) (lf 1351813)) (node (lf 3959791659) (lf 15033171996) (lf 7674692312553558081592) (lf 3959791659)) (node (lf 15638077641) (lf 9150566940944269787182) (lf 15638077641) (lf 15638077641)) (node (lf 1007727) (lf 1022425977802244128) (lf 1007727) (lf 1007727))) (node (node (lf 112711552835723) (lf 3473761) (lf 990879889018322966) (lf 112711552835723)) (node (lf 62125695688749) (lf 1080987063388209180) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1035945568885194806) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 127558584090686) (lf 16175145169) (lf 16175145169))) (node (node (lf 83572884127876) (lf 11678048302) (lf 1044939577489866778) (lf 83572884127876)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 16912253012) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 7674539165976971395084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 981883683739484212) (lf 7010510435711887654948) (lf 1318945)) (node (lf 12819341497) (lf 9371756731943835041836) (lf 12819341497) (lf 12819341497)) (node (lf 17114587351) (lf 1022424877082640398) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 7305586271203111387150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3162431) (lf 990883187419037716) (lf 204817)) (node (lf 33538393350181) (lf 1144008871808172060) (lf 1044942878306500668) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1144013269854765108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 1022435873675477028) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3408241) (lf 7969840199041750106134) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 102266124582956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 138555109081142) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1022439175163199568) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 15033491552) (lf 6936723457217891975200) (lf 2214797335)) (node (lf 34638576115739) (lf 14630469716) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043033) (lf 138553095651418) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 6789140486433576091660) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 102263507550266) (lf 990895283120865316) (lf 12013854883)) (node (lf 1515697) (lf 9150548925446248644652) (lf 1515697) (lf 1515697)) (node (lf 15101321377) (lf 1022421578950361108) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 1044923084009897998) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 999920073085534222) (lf 155659)) (node (lf 88859811084653856798556166) (lf 136348368306260) (lf 990906278371524646) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 810743596075876398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134604257418382426148) (lf 1022435872735952918) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1646761) (lf 3244369) (lf 7231979442191768993812) (lf 1646761)) (node (lf 130303739076749) (lf 1008908577555300380) (lf 999920076843630662) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1008905279289163828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 124809335144496) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 990879889286758426) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 16912859182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486509076) (lf 9371954898024021098554) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549813) (lf 990869992742436876) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 94566926155820) (lf 7969840204539308245024) (lf 1269787)) (node (lf 11658617006051033448476) (lf 15033204832) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 122610245001371) (lf 1022395190134030348) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783967) (lf 990893082486964236) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1335435) (lf 3178801) (lf 7305604288900155785236) (lf 1335435)) (node (lf 11879653543) (lf 1144046255673950320) (lf 990896383437815856) (lf 11879653543)) (node (lf 5973286983) (lf 9150422825756193669166) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 120956614631450) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624369291) (lf 3342681) (lf 5903651740395191353366) (lf 13624369291)) (node (lf 105015240155279) (lf 16912121884) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966907023) (lf 1008908577555300406) (lf 14966907023) (lf 14966907023)) (node (lf 62129856716849) (lf 1022425979681292348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 117656804573212) (lf 6936804518712649908250) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 14362001462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1008923970718318676) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 6124994649384040972300) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236557) (lf 1080959577006932014) (lf 990900780410650656) (lf 18143888236557)) (node (lf 69823216705591) (lf 16913465464) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1022435872064864268) (lf 53332690034775) (lf 53332690034775)) (node (lf 1974497) (lf 5903624714399380570126) (lf 1974497) (lf 1974497)))) (node (node (node (lf 188423) (lf 3277113) (lf 6493992585651732906004) (lf 188423)) (node (lf 11745468587) (lf 16643981340) (lf 7674701319752812838968) (lf 11745468587)) (node (lf 6107521091) (lf 9371954891426951331886) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 124809335013408) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7010501420816051503126) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 136347495727132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716473473078722576) (lf 1080983764853276726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8892402629997261095088) (lf 124809335308356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 1089590) (lf 990910675612794906) (lf 1237015)) (node (lf 11511025036863824265240) (lf 136351925076026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769429) (lf 138555109081172) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114393) (lf 6051252709085342334988) (lf 16712114393) (lf 16712114393))) (node (node (lf 10625756950164750401552) (lf 1080962875541815348) (lf 990888686051000356) (lf 10625756950164750401552)) (node (lf 12819308705) (lf 7527109346167288709164) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018337) (lf 124809334865934) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 6789095451536813932558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3547567) (lf 7969786154746709934100) (lf 598041)) (node (lf 90673421238059478307651620) (lf 837768490630152220) (lf 1044953873422942268) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 9371783757939645825076) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1663147) (lf 1022418281623388198) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3539313) (lf 990896381692985366) (lf 2214731789)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1135019268766269498) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 138003475005528) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 16107233392) (lf 1044926383752790048) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 16643981396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 9372063002007264231514) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 7969732107153134878732) (lf 2056379) (lf 2056379))) (node (node (lf 55528894308389) (lf 138550947823621) (lf 990899681167441956) (lf 55528894308389)) (node (lf 4765294659) (lf 8855419034664868462636) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 1022431474555158548) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 6936768483318561112078) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 6789077440436839301140) (lf 548883)) (node (lf 8486285992611741450374) (lf 1008923970718318597) (lf 6936804530807277813808) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371756733043346669614) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 127558583762966) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1812045835) (lf 3375445) (lf 7674728321559367811092) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1144016568389681180) (lf 127558114476112) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 1116991671688265780) (lf 14027415751) (lf 14027415751)) (node (lf 7449927727) (lf 846777891659677752) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 3441023) (lf 990882088310046746) (lf 3422724115)) (node (lf 103915996995749) (lf 112162266251316) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 9372026955618059157562) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404369013426366930954) (lf 1080958477495304236) (lf 7305766425083811184672) (lf 10404369013426366930954)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1022405085738827788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114833145) (lf 7969840193544191967244) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1044919785877618708) (lf 1597603)) (node (lf 12416524453) (lf 11677319196) (lf 1044943977012838448) (lf 12416524453)) (node (lf 13490512069) (lf 1135019267960963118) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465768) (lf 1022407286104293408) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 42333143965709) (lf 3473755) (lf 7969687076654419230742) (lf 42333143965709)) (node (lf 105015105872015) (lf 1117010363385823260) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 1144016568389681206) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792661942320) (lf 124809335242812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46731190542357) (lf 126450682527751) (lf 7010609509406131847194) (lf 46731190542357)) (node (lf 34638441930803) (lf 15435874358) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804653068439) (lf 1080983764853276756) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440164409) (lf 990874390789013516) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537051025421) (lf 1144009971790233646) (lf 1044949473497317408) (lf 33537051025421)) (node (lf 1432213954964701238) (lf 783720896786710572) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1576312652513886294) (lf 127558583681036) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3227907) (lf 6789068429939049660430) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3440955) (lf 7231862348601457147924) (lf 1237127)) (node (lf 11745452195) (lf 94561624227868) (lf 999920075904106552) (lf 11745452195)) (node (lf 13758980235) (lf 1135039059170557998) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 138004279853088) (lf 1941731) (lf 1941731))) (node (node (lf 1215980696489771014) (lf 3539301) (lf 6936768487716607623190) (lf 1215980696489771014)) (node (lf 11879702697) (lf 138554572144668) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1144037459110920246) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 12483354682) (lf 6125057710773940551712) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 119860458373196) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769369) (lf 138552827215958) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641107641) (lf 6936696424625011425292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123156108083344) (lf 112159112134710) (lf 7231952429390097743908) (lf 123156108083344)) (node (lf 1564833) (lf 963864884029325356) (lf 1564833) (lf 1564833)) (node (lf 1585320401457315872) (lf 1022401787740766228) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326221) (lf 1044919785474965518) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3260741) (lf 7010591491709087449108) (lf 1253511)) (node (lf 97318390292645) (lf 98962757812252) (lf 1044943977952362558) (lf 97318390292645)) (node (lf 121510062301381) (lf 98962758074420) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 1022425978204897318) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 3473779) (lf 990906277297782806) (lf 5436088337)) (node (lf 12550824099) (lf 16912842796) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 102261292957754) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 138003609256030) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 2064389) (lf 7305703374689027883040) (lf 5973155865)) (node (lf 105015911276699) (lf 123159664394326) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 1144040757645852772) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980484285) (lf 7969741114352389636108) (lf 16980484285) (lf 16980484285))) (node (node (lf 88255274414891845003001860) (lf 112159112200268) (lf 6936768496512700645414) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 8855446056262632734764) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1022439171136667668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 8191147080333092323342) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 990874391325884436) (lf 1204357)) (node (lf 1384489) (lf 1117012563281772634) (lf 7231970450385677025328) (lf 1384489)) (node (lf 14430052551) (lf 981880382318624814) (lf 14430052551) (lf 14430052551)) (node (lf 135805324288199) (lf 1022413882771505178) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9597722763) (lf 3490133) (lf 7969930269934786052116) (lf 9597722763)) (node (lf 1433647) (lf 1080976068271767580) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 9371981916323250487348) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 1022425979412856888) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 229381) (lf 990883187821690906) (lf 10134659219)) (node (lf 103916265447573) (lf 12080414772) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 1008918473160163404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 7010429357724455305228) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868939) (lf 810743599364210734) (lf 1044939577892519968) (lf 120409073868939)) (node (lf 139100906021037) (lf 2064484) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766861) (lf 828739303894351884) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089201) (lf 990896381021896716) (lf 2089201) (lf 2089201)))) (node (node (node (lf 303109) (lf 3473717) (lf 6789122476433113088020) (lf 303109)) (node (lf 15637881001) (lf 13690830876) (lf 127558114213936) (lf 15637881001)) (node (lf 14027399365) (lf 1116988373153251374) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664621220008) (lf 1022418281220735008) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 6789122477532624715798) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 1080983764853276700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 123151745450038) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194289) (lf 1022431477373730878) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980840614172431630340) (lf 16912523292) (lf 8191201130125690634266) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 17046683702) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 138553498271828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 6789095450437302304780) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537050976269) (lf 837768495663366196) (lf 999920074293493792) (lf 33537050976269)) (node (lf 17114325179) (lf 810742496564248620) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1022405085873045518) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 6051207674188580175886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3195197) (lf 1044925283435839508) (lf 139271)) (node (lf 12550758539) (lf 1008900880973791260) (lf 990896384243122236) (lf 12550758539)) (node (lf 14698504387) (lf 837768490630168628) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022420480512458788) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 3539303) (lf 7674674279463350894614) (lf 11745239183)) (node (lf 11879686289) (lf 139654889193500) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 138553900974134) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 972891875365814352) (lf 2023669) (lf 2023669))) (node (node (lf 117657945956486) (lf 14362402902) (lf 7010501426313609642016) (lf 117657945956486)) (node (lf 16711622809) (lf 136353133035596) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 1144052858179534934) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 7969714092754625363980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 136348368306230) (lf 1044936279626022948) (lf 11208532131)) (node (lf 12685025441) (lf 1116987273641623596) (lf 12685025441) (lf 12685025441)) (node (lf 15101321437) (lf 1022413882368851988) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 7010483402019495477262) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253509) (lf 3227975) (lf 990893083023835156) (lf 1253509)) (node (lf 103915460059277) (lf 138550545121308) (lf 127558114328638) (lf 103915460059277)) (node (lf 121510062301325) (lf 8043744285419708792884) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 127558583894054) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 3375481) (lf 6125039693076896153626) (lf 11879456911)) (node (lf 33538930286643) (lf 102266258800686) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 8043744288718243676218) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131109) (lf 5534662810227242549260) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877015) (lf 17046741118) (lf 1044931881311010848) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 16913186902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844702937114) (lf 1135039062928654438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087))) (node (node (lf 774711505958748292) (lf 117653516222471) (lf 1044936279760240678) (lf 774711505958748292)) (node (lf 55530236715075) (lf 8855473077860397006892) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859683) (lf 1022408384944848918) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 7969840194643703595022) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc7d753c1804a009c0d153bf86b60caa9dec9111199008601082ba8d2f180c34b87230416185a9ddc2e105394ee61708253052d20a64768828a76f06cc70c52aba20240f40d98f52a1ff0924955503ba1fe3d440d9903a9ed3011402180471ed1441627885b50af9423e2da87849f3b01140218049211e46540dc8f9c9eaf3d047ab81b322093d060d681b91e8122a628388a8a76b379c6d281b91c854ece3b38249075a0da27b4d05522be06e47b453b1861a234e46988ed107d209e4688905104d1ef63de86dca75f07c472f53ad844239fa9d0d3a100e54eae03993a10181221609c893e88cf221423353a991da234a06bc04d01ad4e9e34a86149123133c0e8889111c620323e2c8fd0f8a01ca407c895039e21b440753a5899e4e169c28072a71301cc9c481f2a74705f404848a7914e1fbe48587ee8ad715ac04848f3921e23cc36e5393a7261fca454c55f027a22a43f2c90d0fc9157e219855ea7434e3c3e1539f9016074a3f0c837117e1f829cec11302a54e6e16683530f9f213441945938b261f3a9ccc427097d21164828844a72f1c1c47ac90511ea1b72455c8fd11554e5640387d992161f629c9c8fd10154e461d68cea911b22349c7c90d0f9d4e3619f9310a7170ebc1d88c24943b042c0484a1b943a286c048538990261f0a9c2d3850f894e1e455938591fa223a9c1c7dd102b23f440a41a7820202420d2c1a7005a06929c0c2d526ff1a7c15f537d844e07ca9bdd3670b2e19c427e84fb04aa094401c445785f20bdc22b53798ece0ebc46448a5920a22929bbc10d01214dd6437885ca6e70b4c15d537185a60afa46ec8ed11b94c6e3b383af26354dbe2128626a6db13c42d7857aa6d74cac338532d8ede0f0c35486710b1e118422f932d07054da638e86950f094cb617b932ca6cf199c37a8596a6cb116c33853638d5619c29b0c4d509714d7e228848aa673110c04852a18ede4a7c1c092a105ee0be499c47fb92161fea9aec80d0f8f1f1c039529f8ede19bc12e825f253d4d6e405884d91fa2132428c8bf10a14d66311863a91c31a443c2465391c2194a9abc68326ab116c9a253358ede1be417b82f9266a16629a9c4fb00714d463b78259077a0dfa9a7c2590ce14d363b7825907861aa41bd86ed0f2922c648988b0a5931dbc0cf846125924d323c5c7630f154d363b7825f033e0e029a5c089011a075a95fc76f257d4d2634e92f291931c843c447bf8f7e2322987c073261e0d529a3c12702c115c634887210f0915b62b6808d0ae115063b783bf0f2914ee2a086eb0a751e1e34c87630e420ecc3c353458d3a19c29a1c45d08b200e29a0c7630e3a1a543c3533f847a18ea30cc6030c314cf630286a3084a1cc4317533b8c0a182410b48b98f7e22e2459c90f11654ce62309334a66f02bc0ce933588be00e222bc45708a600e2999c7850f771eec4595331806a068a997c39f0d0e0a52996c2f90071236e46d8916a657181c3048038911723b4445532992222392993c68925e54c9634893238ec61e1a990c259057d4c7e37c854291b7241446d42a9848a0b1c154531d8cca19841cc837aa6370bbc1b4531984920bbc1b7531782fe056a3c2c7630f0922164588913110920b6476882ca62b08543528218a627016410a86a5259d4c461a98073261f213c3e3c8e30f8d0cd6023822d03be0802195c32b0dca0cd2065c043050e032a986c7e50b272434404419789ea164a0cac197001e0652985c0ef03994c2609281230df54c1e178837aa60b0114386814ca6071bb437c8538a35b148429386faa35746ac8d6842d236546ae217843523554c060228183012114ce311843d0a654bfe0ef81fea5fb0cbc195870d047218ea97dd2f30ce21db40d552f9845e08b414a51a1a34210b421591a2a34346ac21891a0a5ef1a0431c51b1a36210ac8d452f583ca0982979c76f04a619c2978c18b08924ba2977c6a325db114433851578446089c8ab52eb80860a3c24080ce8a67016429952e980b208c4048414582420512973c22b069d4b960d081a306f24b8e2c78670a5c304840c18144a5bf093c34484550ce114ce10c8037084d14c629985310df54b7636384e4a5b7016c21e8090a5b30a2c96852d7a5a203343448294a5ab0dc40d052d3888e1d6c363863ca5a3010c0654813921a204a010c05900414b3e11692ce8003004400081f30cfa07da967c05903be0862010c2190042024243dc059045e086a1afc90b10f509d60f8838d04e90d761ae835f0121222622380908f7b23d4482885684eb102438280b90c02184446887bd104e222413a865108d94b36042856ea59713a42a3851c90a7244c42952b5a56a17523ddc7bb12294b2637c85988c6f18dc2cc52c7884200e242dc76f04a60e5c1bf48558ec6215442d87bb0f7e245445c87850c9215fa13ac67f04e94b1634383a505314b0e1788332a58302cc0f5829aa57f0df41bf86e50cba1df295ec7f311fa1f7295dc76d08aa165a954c76d25514ae63b4868508aa1df43718596a56f0d6c19752b592222302959c76d09ea170422d8590a5631db427a85c108b61662957c915255b243c42a4275817209d2955c2ed06d14aa622d84f50b314a9e17b8218a54b1d94275857aa5470fcc21b84109223244c48852a18b2e1be41c0529f8b2e18de27d84fd007118d631a808f0c6d) (ReplayFast.packedGroup 6 0x509aa34c64d0af5519e3538794a8cb027c01c54398d5250e2629c69918a551761de945ca8c705e40ad546191b61a5aa2fc2f106f9517612c9424a8b721843f3813aa6bb4d740e654598f8a1f72a2bc08f011615da95bc70d256d51563378298a8a70bbc1b5545182fe057aa27c103091d513665083891a29512e043808b03ad5126650838d1805511e0c381d7010e0d829b5c19f033a0de49b55445810a1392a21c2f1065d51061b881a4a87f0f8415d543d87aa1e52146c28d0ce150ee0bd815aa8730f043ca54378fca1f02a1ac3dd0ec150ce129837aa8630bc437d542f913622fc47a850b06061cf29c2d385099950b61299424a857028c968542983f20a529dcc4552771509e21284b4a84b0e549835423877a4ff2a10c9110af619243c2541f917215f2a0ec6a50c4d506e0f181fca8331a84396862f0c4e08cc31f40dd84b6037415f541784660852a0ac8b30af5504e205886d00e5504637f860ca81f02ac25c540d914223faa05c3450659502605380e2a80f1bfc39d5405847e18f2a01c2bf0582095c10c5401906e1f0a9ffc18302914ff612c837aa7f700bc0d053f9a61205229fbc7c3106e0b3297fc67b25fd4df69be92a4a7eb245445992a4a7e710242a384e90e0a14229f8c15527df1fbc3dc53ed89a64fae22884b4a7d318349f3c509113e23529efc10b03ad4eee2928574a773166c2c853ab8606142a9d3c23504094e7611e8638a7330b7c16e8090a6fb142444d88b4a6f7049c0ad536d8e02153c39c532d8f8620dc16753198b7213d42c852ff8812183225bc663096d4b5e1f98426a5ab152439c52a5889a4a92882c05327bd43fe01d93aa9e831db49bd491384b24cb2100c237040102ae02a80aa921f00949cc46378eda18da486c04725fd242e02192d6920b06ec7a049038ece43fa47ec04f273923ee30193a691f31a0c9dd48f78d064ee2476c763220923ae3b2936c91c700fc9be42a98d260aa246cc3ad263123263b188c8919f028496a460d8c02183209dc03d02751856301861483eb00fc0fa41f7807e07da0f9c03f03e5102e020840a881b010420640bf807602fa05dc03b017502f601d80bc818300ec0604155809e05520a9c04f02a5055e027815682a3013c0a8413f807a04fa06cc04d01b1036e02680da841f0144107421180a20842106c0510419050601e8140827b00f409e441b80a6106a20cc05308311076029841c8f131d8c3c44825921e2092400c90f1001221e48788869133243c44c48cb921e233a3e4c9130f91228648988d89103244c450487791c621da410c8e31041205e47188168fa7238c3e9483591c620d23efc8e30fbd21fe47188808f6f23f43db487591fa21d240fc8fd103d1fce47e87f28fcf23f43f3486f91fa21fa423c86f108d210e4378842905721bc415489f9196227a402c8cb1009194e476865291a323b447548bf920a240a41ec9051079226e482889a90f32414468486d90da21e2457c86d115d22564368894910721b4441486b917e21aa432c8bf10c920de45f8836904722fc4114819917e20623dac90d0f6921ce486887290bf243442f47fd921a1ff23d9c90b0f65219e48588669037242c40d46dd91f61b72478c8f90db91f2e47b86dc8f9323c436e40738f9601ca3e1c7c900e51f063e180728f731f04039401b8f72006a3dbc7b700351ed63da801a88db102433d870508da02cc14d81eb0c21217642e886f123a1e3230bc6030c2d0da63b3836886df1d9c1b7436b8ece0daa1b6c76706d91e363b1878c8aff1d942bf457b8eca15ea2bec7650af916063b285808c1f180430746118c02184213ac67f04e94c5e02b9316a78b13549e25381849e4e02989c22d26254c5602c931481970414065532f84a64cba9a3c057268d065e3b68196a60f1dbc98353e5845a4bfa970c04525c114ce1198532828b01140a252eb820e4baa969c23f25a54f8e05092d8842b016410a421780b2085a10cc0590431087602c821c884f016c21347958ed61e5210dc059043507fe02381fea54f016495345958eda16521c1c76f070516663b685988b231db42c845978eda165a95cc59f2571034602180d0819b010c06641e98c1207a21fcc60707f1052e022814a828f01140a3462f8c0a18ba0aec05702b9058602b816082bf015c0af40e380aa038a067c043019d034e02180d2829301140a4415b80ae056a0a6c045029918b6302862c8c57181431546298c0a18a2313c6050c4d07f602381fc840b011c10253e1808e0802101c0470405103e024840e8827012420944118092104220ac04908290dee3b7837a86fb1dbc1be437f8ede0dfa1c0c76f07011df63b4877c8053011c01453678eda4d9a99dc05926754a8e02492a28f671ecc00d53df885a4e92055c0e3015202ac33853dd8b0e06929edc4270c0e0fdc37d53d99e5a40540d990aea7af1bec09893d0a7ab19a412f825d0df64f4e27b84f900714f4633493d0915305c402088a8a7a3199c058932aa79f47dc90b833f21ad4f3602a8059057909be33e81f104dd4dbe5ca85b1171535c63b287631ae118c6395869d0c0a18c49b753cb80b614ea9e4c6090cd2080414b4c558d321a5462a5399806211749cc456b9f3e424c0dc919c8ad315a42b553c7835a06e47a553c58d3a114425d53c38ace14ea014c079005208027d7cfcb1e02)) (q (ReplayFast.packedGroup 6 0x45d4a84919b0ac610a41ff9195085610c48cf9197233208f436592db008618cc24f84a1092e53dc249865d25ee1a2431182c305cd18ce1ff9195233e008c8ba843123321b2ca84919b085217d427243ff804645d42b1804907fe46642169197233e08f496d43ffa33a10a423b8414804710a40118f5907fe465c216842b2332465423d841487ff10a40118f5907fe4664218919507e6103c242919c89c323743e543ff8ac654248cd84292a1a467ca8487592335008e8cf802322be011ca84919b0ac610a411c83ff232a1054208802b07e6138404843ffaa12466c3ac8431233254248cd85630852543c2bb43fd825a1bea194c1130279083e37d813583c64f82032c23900664c2419493e080c708b410a40238ac6008c82180632a2a441a031c26900e2467c1078023208604d4119916903b61f3417e81f310320ffc319919508624664035806500c6025c05f846307fa101400d81112a211f362b1814c87ff18cc8ca919f04d2083c0119043026a08cc8b481db00e21f443e6881511c607d417e83ff0ac601940318149028a04443d98097220d18ce8cf8269041e008c8218135046645a40ed856300d601c42148147029a00d409082fd081e441c0f98463012e2054a7c4135808a158c2148091004e051a011d19f041e09a42b184292a2e4674011916903b604d48ca8f9d0c663f7c04a82a327064b6c0489197005610b4207847723314e0e0358071047e460c18481f327060362319d5092336158c2148055267218cca8191988c6717a423b85770c66139209ac42b0862465c8cc950b041e467ca8b919d004645a40ed826900d601940318071012a0a8ca8c88e303ea04d41ff84050f6e53e63e880be804754248cd856308520164119809100463e742158431232e466431184270a2214b425090c329f23f7aa8bd19f041e09a4a84919b0ac601bc03584292a2e004400a81db017645a43e8805904661f9c99c813b232a0c24a8e91830ebe15daa8bd19f041e09a4a84919b0ac610a43ea8309230608fc3af85772a3a4654a8b9338aa3b54248cd84312a1e46623eac06f00d601c40f988190fd61f54a8dc13b001e02eaa8bc42900561042a51c06f00d6004400a94a2aa1b17d42bb420fa33e09a4214950d232a10ac2189197233204047ef820f2a3654641519516aa37465421891990856465c038842903ea076ca8bd1690c46545a107d50d232a10c48cc81011fbe10ac8cb826908521014a8b86130c4645a40ed820eaa3301ac40887d929f5545e04384dd0c7154560908146aa271d7c1b0550daa12466c2b18429082210541f984e1a32e10b48cc84e12a19544613495092336158c035807103ea20543e880bb028e410c8ce81bf0bd216ac3bc918aaa1f17a48ce550d8eb215daa51c0bb294604f2a85c4a11fbd22f623b840e903b1f7c45e420f80d601c41518095041e02fc9c7881c8ac7158c8cd95098866465421a9199085210bc8cb83f32a12103aa83c0a10199541605681a28ac7158c8cc84312a0953fe40c87ea8ac717d48cf85630eb215b2a7ec09501ae02f49c787daa95f04eca5781528ac702142b194fd29fe4654a8391992a1311dc8ce5507a9fe54168ca84292a0710b48cb950187e61042a7fc567011610a42158431233e465c8cc842509aa18f2a7ec429233e53f496e9198a9fb10a42168431232e10842079194a9f7025406c54f980de01ac47e87f50fbe035c04980951eb2033423f8485233210c48ca54f7885217a423f84771eb24654215919709423f7c04a94f9011605fc0c581852186460c82194f7084a159c31e54f99fbe10a43ff856ea9ef01bc035811301ae1f743f98151067e14cc8b447ff812a01bc03585110a5a430c06b87dd0fe6054c47e8111028e410a0c9c11b0326054c3f987fe8da71b4c36c94f5a6464abc1b454f3814653c608380cca9df08d49f054eda68652b2a75c23703fd53a60b394d902361f743f98152a9cf076c10886130c754ce60249338802f1f1c03987f51106055400b8418a9cb10d42e980f7274937ae01e80411bd5538e45f873a98f71c1438386ff18f553863b287631add537e38d8719199553763e488fea9b703ac0749178a9b3026406b54d781ee03b47ed5233886a10c491954d58a0e29caa69c03d008200fc82b54d18c0e123c21b8410a99f383428a8ee6a99b45f4a65d23b0ba648e247dd3d30a79236e38e934111b623ea96bc43725ad53261288670a98f22fc48b54c583b607caa61c28303fd53066fc830b1cd552fe3b88411091552f60c2814ca977094c1bf54b98dca0e02a5bc2f9070152d62a38139296713a428554b18206034aa57c7e50fe152b63518670a95702840d154a9814e068aa53c0fb01a5529609c830e8c2319ec30854a38fa61fa2a50c2590705527e38a878889ff04bc27f80310345527646285d6a7ab4f541bd488d911a02faa4dc12702b952663908b38a92f04e40e25495810a051aa49c1eb0c1d52463518731084a189aa47c4490c7d523609c8ad8a91707c4383860ea9130bac47a54878e9a189aa42c3972865520e12782bea903093c338547f83e20c32a3ec4eb0af951ee35483c30f2918462048610a8f314c425c547785e24f54983547586e61beaa39d3430ce151c6419884d06a951be44c8914912720dc449546da7aa0e02a35c7310df5509e26984510d46) (q (ReplayFast.packedGroup 6 0x58e633483e705313bc61f38ef0ac5758ac6d181b91bc958ae0dd962a9de3581419082fd046e57141d286050c12098c10c8e552c5a3ba473f8df900a205b401e80f71dba3bc421688650f8558de01280750199589e32f86670969571634386e1074a1df433495c52c4e0f9c14a95f586425812ae2c05b0cd2181430385ef0872109c8cd829b0532011c11b810d2b8a57d404856278d0e0e9433486050c12589cb1ad2f90431589e1f39626ac5706f46c85551aaa21acab13c687074a19a41318299052a581417e96272bba58bcb1556339caa58c677485d31de558be77484351de558aeb14962d1caa58ac774562d9d2a088c73f562b81ee37e401e816d0f8a2184778cef11d7558a60288e7eabbb10ecaee56278cbe199c33484bb01f6027c1e882bb01c53bc60dd83929dcf3b9c7268e530b9a3922773cef11dc2173c7734ef18ba6174477856259be2174c6f75623831610ec2bb56218fea054ab0fce45035a389ab0ece49035a38aab0dc1ad2c33045445456178546374a46fc67511bd58560b3816d1c1e56c46f855b780fa56dab09c18102995846090814aac1f051403b95bcab6305e4ad8560d8fb20362b05c593039d582640396078fde0542b02c6092b7d580e429883aac033a8474e84651b4157fe01680ccabfb059c0a955fb80a6013c70555f981ea4cb2afbc02d029157d60be95f38dd21bd429f849d0a7957c63028609043157be72795ed9dc6174c77655eb8ca21602af4c6092bcf08e49f053e98cf610249f455e59c8a141c72655e3832257862d784f10af9577e3038410abbb18143038525084d576e9c780baabb311dc21f840eab7b0114ade55d79cd637e41848ea8abab060c0a64edb9db629caae9c43f020e11ec27255d1922a4ab41b555cf8c0a01ec03c8638ab9b36c40dc8df2ab9756ec3b0519b820e466aad3c7c52b4d5726a0082caab8b062c048823b2b89571e19a82baab8b08dc14b55c38cbe199c02a95c180b612faadfc23727c13b6e71f8e370612376270acedb1de2145c70a55bd8242028499555bb8c0a56e6046808b0c7156de043810902064f22682c6910e2a4c8a680c5b50b62340267fccff0b6634129acc43d26b156d63e1885125cd56ce32a865d057d56c608f8148ab5f1f9409f55ad82fe14b421d8572a6b308cc9ac55ab88b612eaad4c7e50275569e40581d0ab4b08c410c55a3823e05e40ae55a183be07f2acfc10525a1567617b825d06f5566e31794170c4d5666344829aab2f06140a254878e52521c37d559587da1d143a886faa89f042ca2755938d02138c0818490ab231b341f6558f81fa50229a9c66f04ba4d4c2c853358df24cd2ac6c66f04ba097c31b558b8e424c8aac4d52f11fd561e22a8590ab0b08dc102558391fe1cf2ac0c08502bd55fe0bd815caafb1be42c1858d253e0e0aabdc425292255b42a1862f262e08ccabcc033042955de2e18794aaeb5544358557382fa057aab8c38107960e0a2a0c6a70a814cd62cc8461266914e627a8538aadf07e4a9b556d884a1cc429c508f8e3e423aab5c58d25414e7e3e2939eaad302841bf52ef8c0a4bbaab3c9172acb22fc39c5563a6ea24749915561a926183aaafc5b9277155763e880baaab703c416580bb271e20c2aacd4930e71555e39c940d0c295556991864b06d1140e41e88bf11ea0c3c281873caaa71cecaa8c8bf11d1553e3e593a90c1d0c0e18187c8aa9b08e4102554b85d61f22aa4c6912a8f19dc26286b0aa8b091c1b45543858a1aca46fc6910e2a237c9915541852a0a6c16f80ccaa7f134c9af553d847218e2a05c919122e4ea445f860f0e7607aca05553b8dda0cb2a9cd533123154de17892c3065a060c0a348cb9196239aa71d4e3122d54d6307873b2927232c48048efa752524a415c82b11dd54ce46886b2aa631bac3b0552f92221e12a96d3290f0930a6614952b875e306aa3bc76f28ed237e99486b0908f1a5c10588df108e0d0a47dc12902561d1e3a987470df50566019802d02b223eaa94c0e90399549e18481f2aa4b04ac09486faaa47027c07d92d1019a038c8cac4510d564652a90c0ed017a1f444378418aa3f141c089813eaa3b1954331848e892b125432d848caa33122423a8670901f03dc40784caaa2f0bdc12e8380aa2321443f5515f88560fbc09e915f0815543e0c08146aa1b223c265550b9036083414f80e2aa1300ec07987b88937110c24d867108f2103a295c61f0a56109aa81c0ef0076013c08987c10fca269a4dcc18701fa4ce24d3c1b90279103608a81ad027907be0f7840c9107220c3fc44bd8a0e0fbc20544b7896e12f24d1c6a10f2921b64dc89a7075e268a3ebc40b10da1f5aa7bc08b0ae94e0e08684e4a5ef02142ba519b88fe13928cbc151002a08325f3c6550cc612425ebcbe70a9e15345eb4be797be151c5f351958d1252028afc86d0fd93f7e0c485749f3b1fbc47e48e3824e4c5a3ffc65b0cde0a523e6c6870c671c3c3be461b88e212043384563845200fc02781690f8d0ffe0b881130a2e0552011c429004645d41ff810d233210b42189197232a0fcc20795092336158c8ce85dd0c35158e011917507fe04348cc842d232e54248cd85630852186c292856e8c37008c8ba83ff021a46642189195020a3d6407f8fdf233e10b48cb95092336158c22884bb0c361ffc96b43ff8046) (ReplayFast.packedGroup 6 0x14c1f79412a5bb111c2f792dcad8f0c549f056c5847e18ea2b4c4db0ad118a63518628a20b08a401f817301ee4412b61c31f27fd10360b6840cad83028c0528670ad6f14a4b5b56bf88861042ad0c22d2b415af6045815e872700f41c956bb807a05c421a8392ad73025423280bead6f05fca4d56b581f64b42b59c04302060242446c43101da119404a888d099959f621583ef0832102c439887c8f9b1aacb3e42b1874e1f32155c2ab056219c2438c429011221c425e846301995ac628b8152ad5f0454184813a9de3089477856ad8bc2075ab55c17f0a520572b54c7c310a20d3ab53c229067a0d3ab52c185028d4b3604492ccad4708840ed81f6800b21fc3e380050831569e07a95a6a61b073c986813c9113043444456a1808210cc3e3569f81320362788c3252ba924164828f1103623c72b4eca53147a0ec451b569b8e1e4f82141c7a505054cfe99f81bd03623652b4cc6690c125a140668087020a5a5e9f08294ad2b145c70b56939b56174c6d74ec39d86174c75f56919de6173c77e568f814e4caaa74c0e929d15a3671685d31c555a163349684ad173a842e98ea2ad13376c72e8e9906163782b43c0e91b955a1614d966f05315a0e6ec81711c995a0623280f3018159ce183816f027554360b293ad82260542778c33b069d3abe76984311dd137c69d68e6a90db00540f948638616531242fc6c90c69211e0ba816d1be10e4e3e387e902790a0e34383a50cd2098c778886d2c920a0c4238eaf052a543475481731d763a5471a822b01ea599470b96730726218c42f883510120b2ca94829f1ba659fe07d967d813e038ab39c2fd060e56c46fc566582e6181408d81cd100e1fbc0a8833f259e39faa86c3a52ce13abe1d282832c9221b4b388ef10506592475482dd1d5d211e141964910da0e944239665267f388c0d78da2908f1a1c1d2866905360a6411a82832c923bc499f4283874a19a43438283108e0a6c11a8298908f1a1c33483a505064be410f808b010e01e430386e10efa211c208964910da541cade84630b4211fcb1e85771dd239fcb17963101ee01446fc816d28b71f14a8642838d0e1b841d2877d1de20a0c03a945b2a0e167c9e0545b80ee009c34386e1074a19a437b8609053659b49f042838d0e0e9477896572c9221b4334967528b60a0c75d81bb2ce53e767ce87b8a8b71a1c1d28ef10dc2592443686692cea1bdc304826305364f8417e832f02424cac049945b2cf73aecb3cc1bd1b6d59de74c81bd1b4159d602380430535211eb24886d1de21a1c37083a50cd21bdc304826300f6020c04788472cae59d4141829b27c20bf419781212656024ca2dcebb0726218c3e98db701de02ea141c26305060284ade932b02223aecb398ea902da376ca2d8392aceb3aec0de81bb1b6e59ceade8df8acaf19a437b86090dc20a6414a95bd2cad211eb24886d074a211cb38cebb2ccb06c471a565b9d3206c47104847811e59247788847267f3aa4757c3a52c9221b477882630dee19a41c086091d7638d475793e11cd60c1453783d506ca3b1a757cebb0dee182437082fd065a0e4ca6188631b6e1f4c49bc0ef1257025c05d48478dee19a41d283810852023cb24886d1de21a1c370877d0c0a182413182952cb64f8417e8ea902e63aec7698e951c6a010411580f507262184431884d0f8a20d41aa92e7009e24ac49b82cb0e2e0bbc1b288469c533abc0d88e2890db1814b32886d267e59a4436566f8c1253ba436c6870dc20e943be886d0bd65994b3586f71de20cbc3348609052a57a49f080870116075c72a566b830a15dab32c6870dc20e944368ef10cd21bdc3048089011a023cb32966b05320a5406693e1005a59b60a3832eacd71124b34566590da112404786870dc20e9477886690dee1824b32832f27c20a54b34c3eb1ca9599630386870dc20e943be886d2cbe199c222848f0bd61124047808d01123bc437b8609297a0cb4a61966503ae0fb2b33c0f901d6372ab32c3d71ca9597e2208410acaf0cbc9f0486d874a1a1c370877d10da596c3d383eb2cad596e33486072b8a0a62436c7a90f4e1e6cb2d83eb07ae21b2b2ec6f70cd20dec75d8e951d8e39fc71a82a10676597a436c6f70cd20e941bd8687052a0a6430286351de21b843be86092cca0cbc9f08335011e087cb26886d1d52181431a8df90c0a18d41838eba90db181431a8ef32c7a181431a8ea90cd2197c15d86050c6a05dc7698e951d8e39fc7748433054221b419d965caccb1a1c33483a50532598e08196618302075ab2fc3651831597607c95b4acb718143d39654acb305e408f8146acaf1814b2ac6351ca9318619f8c609bb759546f283051bb5595618383091cbd594e73883071bb9594699680531c8d593e04581fb029959362f7919aac973ac42e98eb49de33bc4b24c6050f4e18d2b23c47f01995916020803f1cc14e260ed9388ac87590c0dd81b11bad590e6f281ad1c453bc61f487a71de1590607780f71b5558ee3e287c10fa2546e3f2951a9de31a1c1d286691de258e61f38294ab8b121420954d5a9825352778d5c50d0e1b841d2877d0cbe199c30482371de217bcb1c847f2986041c8cd9507019a0234222802d013e12fc2d185c102ba3954b1d8ef2ac7f1f143ee80d6ac7b00f40208de8ac773b7474a8e351ba6385c07a851729d1)))) (q (q (ReplayFast.packedGroup 6 0x4bf431193cf02a15bbe00f80e525b6061c190d17301ee03a4b774201a0d200d4b898201244a0c84b81487181e6488a190c16500660fbc190841b8a2e1f8c191c35f08310806b89887120d20594027803d00ca00cc7418e850892223490f83ef2b5e1ee41af93e105ea0c8c97e832f0c261c3420d8511040156be0a78027003e00cc07280910316062490b93cf22e60cf410a80e92b5d5c4e215888d243d21c6019887127c15b9e23f9226ac471fd443f841891071fbc0aa487185ea41a44389225111a487c1f7844902ca04447418e8506460cbc97e870d0c26220c288851b2dce15b2441c1551106106a191c2f5089200b4013801f00661d7caca83230c764f4ca35488d806a5afa438c033006a5c0c1ff87f10fca0594190d7132a3d01c60b2804f00ca00b422384432446487ca8488711ef50196019821f111a435c03892170452472c9158321087a11242219221244a487c03290692c465c4e17e93e080cb01c490b922b0452472c11291f7043e00cc7418e8500c90c860389217245608a48e5822523ee087c0198e831d0a0c84032d71300c95c8695e8150864301c490b8229239600cc10f832127c15c660c496b2864300d4038921724565afc90f9069044a47dc44690d705fa0bd419792fd0dbe1b8c386870f0c4604c49109623244a08042a192270bd65c6a100c56d0bd6489a0eac61d042e1a7c31e4071911a435c0368069043e044401a8201244201c417e922b064241a4b5f921f2c4648940c5875f2b2a112428885772dae172c0ea9718864348ac03882f5043e00cc7418e85024a0c9419086fb23ee5c4e3108218ac47145c036951f0fc60d7cb89551383a6546c4044873890a489a3a4c02d25a101c691587490402488410f81ef00e248923aac3d1243901c644690d7043e00cc01a8e831d0a4f848e5822123ee08643098621261241a4038970283df062ca89407187de01c428b841b10fa1f9443981ee8e93087c915875506c2023438882098f4e18fa100d22b04121cd444690d700e201b410f801f006600d47418e850e921d543af9711261248948fb90690442472cb5f921f0a0e0804b6382fd2a3e1f8c3f687d9115e588c2ad57118c460862b11c88d21ae01a401a8e831d0a144428a96e92452187c25786fb1fde04bca6c912484135c44b11922500da01a4b8f81d1100e1fbc104571f8ba6173c911849d2451082644690d70222082491485152bf9082644690d700da01a410f8111006612bc24e8fef2446174c0a881d1100e1f6406d829f04125c7610a91f6ae37161c2d25623911a435c0368069043e0444013801f031610ecb1180910ae6172c0ea85112e3345ccb8bd5fd2e2b4e4c0e8571380e25c361f7841883df01c4036951f0a0e07bab84c1b32df15c0eb5f921eadd310f4213560983663dec08195a9890a0332acac18b0ebe11242b952f1ac120732446c1290256087c446921702fa4bc41b083e91d063a141e89594921b040c066488d823e41a4093912500da087c0888033006a08948fb922b0432188c91096bf243e2234046817f02f648948b98507035a56a48af851308c65c0c914488da456087c019822523ee08643119221006a08a48e583352d7e487c1f782fd0c26047c834807100da044444692250a0e04fc3f1835f083614440af488d806a08a48e5922b1d063a1410f8033044a47dc10c86212a4a0cd4b5f921f0e1a047c486826320d2049c89284490ae62234b7481ad22e55ba610f8e831d0a1444ad4921725e20d8439595250eaa48aaad4c11f20d201c4036821f022200cc112822923ee472c91582190c46184c91083ef066a106c17e95a910f92236013801f012218fcb5980fd02161ab47bd8fef111a488a978c17d2e1204ac7418e8525e247dc11091cb062a1cc40af52f185fa047c8348127224a01b4034811125e25c348b955afadd23fba978c21f02fa047c91597090c4648840199315042a184c17e906900e201b40888027003e0f3cb8980fd1372057c978921f0a22489420e85072b5e21f2b89c29f023e41a4093912500da01a4088802d1fde520cb4f87dd0fce04ec0d98f7b2e1f040c9685709a4560bf408f906900e201b410f8111005a3a0c742970f2a4a1c34b84863aae1f0bf408f9069024e449409481110dbe0cbcb87971187d245cab87c06d00d25c360d6970b82761f9440481ccae13022421e84470892110c9109223244a487c283813f0fd221dc25e846308ca5c1e0668f7aae0b04ac019831527c15c0e0b880352e02044409e87e510121f8c03481d300d2174c91187ef0fb20444252849d1fde4884a6c96b121ae049c89257018a0e5bfe207921eadfb0fcc21b840eadf703cc23280bcadf3025c05e56f78e5e171ca3356f587d2485ab79c42d08315bc642887f6addf488cb76c4a11fdd5bae04a80e701ad5ba615b921ca6b707349ad8352adcf178c91456e5aa463fba9d6c113009e00f48b980872dca04fc17e81d1100e202c3f787c5275a0d1c1b09216adcb1f9440481d0adc7027c07d80ccadc3128491083ef0a361062b6fc23925b55b764c0897f01210c861128221242e0c848e556db8142242ab6cc1212d495b5e00f802701215b569848146862b0c8c18a86faaa374e3ca8d56d3aa220502b68c085011215dab67c04f26b94c160a4930526115b36242840ead971cac3948426ad93) (ReplayFast.packedGroup 6 0x203c231852b08665bfa295d06900e23dec14e880f08c610740888065072610a409e87e30fde00d491296ff0852044401a8e831d0a10ac2189221244614acb5c952522e6435cb9395fd0a225652202c46308521014b7f480f883a04440328393085204f43f487d3006a3a0c74280bd0026025c04a91251fde049c097812d21ae1bec40792250e8e14ac910915f085a22f690f92230c7e1354207480f8222019409e96bb0836488c3fcc4a124410a7620e80710402472c834803d00ca04440138035053a48940b88507243e489c221840f08c611dc91180f3086a1f1c3e087c50fd24e3c447813b017a0c2404a92171fde26e48b985d309950a760388201239641a49138449006a3a0c742829d21ae05fc47d8577026e56b42e585e922e64884911816d082210b490f8465101d0a76032811102ca0a7439a83158ebe485c184813b0fd621441aa429d82ca112401e8111026e45cc077829d02760c2490b818b0aee0c542e59714853b013c2248065022200d43f187e90fde1f1c18a9729244210ac216829c862b04dc8b992330ae504de2f681890aed01c610090691d063a1418a81370ff23dec0d99125244e049c097812d21ae01c445e92250bda06243a38576917b01c401a8507111b104490f47f9805a009c08180cd0a5e48942838873243d14be2249718826f04dc01e8065022200b401a8e831d0a45cc0d681b9224a3dec9138127025e04b445e90d7009e01c420192250e8e5b3490f852f244610c43e3880d0fea57f4288856d0b960742297c10708fe53cc48544038a0e5c04242921e862b08048e59069007a0194088802d062a100c86b81650a5e45cc0d681b9224a3dec913812f025a223491287f9244222f44d384350866488c90f847729e1269e0b2804f007a01943e3880d2e3e074245ec0e501ee541c23f92228ff3013c21785172d621fd43fc87c7115e072c2ac488da2e6059401e8065005a00d47418e850e8e5b3490f88bd2442269c0668085111948ce28895fc934f10ac231847f2d9203dc91148bd9d063a143a3816502222234b94818b0fe2485c3f28309027d223601a96cd243e0594b6b857701ca041c2e5922308624eb2297d069062a100c86b820123963a0c742852f224a04bc0969227111a5b5c45e92250e8e269a45ec10b244603940b2804f007a019408884350f8e1fa409f83092de922368348201062a100c86b888d1ef6489c0b2804f239600f40328111006606240c39225242e0c2409f87e9102e22f40f994c5003247dc20d97112441106e217841a917b019401a80b50f8e5a8421a829da43e22f491142938526197414e488d82ca472c0328111005a009c01996b302064b440c3890b04c6485c1278309027e1fa440b94c52e3914be20190d702ca0194016802703663dec91396b302064b44066847f2c1206240c3826308c6488c90f9225242e48cc184951f0fd2205c43b81f30032102a201c027024e44940d681b322e63dec0bd96b2862b0224214843d088e112422192212446489490f817100e20c5486b407188924894221921f087a48841f78447244610a428b807106be5bca18ac03d00ca00b47418e85024e44940d98f7b2a4603347f7846325f90806834803d00ca00b40138e831d0a080486b8127224a0c54201917302f614bc975888d03663dec91396b30206548c066847f2c1210f47f784632446487c91092fd81da5b22975c17b006a3a0c74296bf243e141c912922711f611244d3c5ed0aed2236834820121ae14bc20e840322e605ec18a8065022200b4013801f111a0e4c90f80e501224b6c22392212446457c07984632e0d14be7418e8502e205bc91292172e0a125e2979594883b00cc24b4403806a5c0c834820121ae049c89281ad02da0c540328111004e007c0198e831d0a100c20e9223088e02440bf92250a0e125c1c980ef01d2136eb728f7a892f014c02892212e2247da20ec20121ae049c892906901ee125c912817f0892107224bc0f7035a05b40888496880741a410090d7024e44940d6816d062a0444044808501ca100c911841d244a125e28385d326191076834816d0402435c7418e8511f60c540949069007a019401995ad0ae64884288852f00a65c143dc93e125fa0d7c309841c880703940428089024e44940d6816d00ca04447418e8502023fbc02683930a0e489491388fb0bd215da18ac20121ae10a4b899221111a487c2198431244a488c0bf852d2dae136c2b74201a0d20804910888d243e0c5421892232dda05942199225003e04442189223087a5ae48b989a725b65ca43f8802d00663a0c74284031ef64bac24b849f0ce209f40ff4403812a100a4d3c431244601ac0b28101020e3fbc7bd809508061f6c06b4403837201ac9c787e5017a100c4d356b98312042cb6b431584024884446921f087a41a40b2804f007a01940138033006a5bbc2959725010a03943dc87c50fde1f4418a972722e65acc08580fd1ef6488c7f796b904c607fa18ac02d004e007c0198e831d0a1d7caca93d3062a0d82b92c165009e00f4032801f25b65ca43fa97250f8d5ca60c4917303165c9e088814f2bfa05442888533279d5c960c48320addf5bbc9125723810a5acc0858f7b08ca488ab77c2012442223490f843d20d20594027814f007a0194088803327c20bf417a951f0fc61fa43f787c72dde)) (q (ReplayFast.packedGroup 6 0xfc8e58237045a4f3a09ec41b027a45cc258c5fb096114be037808f006a141cb80852f243d12c6a25806e8837488c20d8169242e12a6037841d847e48aa20dc071006a106c834874b02424494027806f010e0194088802d1d063a1420e921f02a61fd43f787df0f8e0014a8494d9007e48847bd92d1019a3fbc8e584b10952121c26dc27d0ce11076038804f00ca044424b96208837013c0328035083601c424b921f2d7e48aa190c309298a098c968413d809e019401a8167027a44940909069007a0c8491180f70e963e7220dc7f511f90c8609e9125024241a4096812f022257f40b3802d08361fd443f803d009e01bc045808f00ca00d47418e8509b63fbc074841d0f8e487c219922524561d1c19044db89424884438921f085615a209ec1112bfa1fd443f94e91fde04f491184db00d615a4438921e8eaf076c10646138c3603322b4c4a52dc248a226dc13d2446013c0b381112bfa1fd4a748fef00ca21c490f80410f8e10ac3fc413d809e059c08895fd0fea04f43f8938f00de023c032803501ee489c24b921f2d9a3dec309840e892f010421887c6827b01bc0438065005a00d40d78f7b244e136c066921f08fe010491180f70e961f1a037c13d22e601bc09091250eae488c24b9225030a22f44398fef023e435c013801f29d214442b985690add125e09e917310e63fbc0748757244601bc08f90d702ce0484892804f00ca00d491395d9243e01042198496917b04f48b988731fde03a43ab922300de047c86b8167009e01940888439088a10fc9109225243e5ac4b5087f490e71d5c911810110e63decb7396e290e701bc3ab922311f64894439921f023e435c09e917302ce0484892804f00ca044407781af117a073cb5087f52d625c7c91048fb804e007c0c28445012122f6439921f008201bc08f90d7027a45cc0b3804f00ca202c40687c52d4210a491281852dad21ce3ab922310e300d4aec9226901f582c05e4757a45600d40378123024a1d2c09e917301ee047c86b8167009e01940888e831d0a203c3dc87ef0eae054c91085112d6248940c284490e8e15ca407c03500825c0a3abc43d022201940378121224a047c86b813d22e600d43a587551ef603dc0b3802700661f643f781512e224f3c98094d901f63fba3a5c4290e951d560d7803b01ee10de0b396ce827b01bc013803503021d54911813d2dae5acc7bd84370e9710c444644378242449408f90d701fa3fbc04b803b01ca013c092812300ca3a0c74280d70fba489c3e2816902d6485c9128f110bda59ac37d872b25990c8e3a58757261104f609e9225011201bc0c085f903ad04f621480890eaa488c0378181023e435c09e9221086e487c19185152452075c2f092268647010408f90d702d6013c032811102a61fd403887c6827b01bc3aa9223027a487c221922a827b047c86b851708520fbc1918041023e435c0b5804f00ca3a0c742813c8eab01bc0c0810b244e17c40eb406f80de48aa309c4632df111de029939e8807141c90f9227086e5bf4201847710e23dea2adc463099514be23b92268a5711ec06644dbab52489a038ce831d0a03cc03844bd893a12bc91180ed1fdd125ea2c94d8883b103c231847b29fa3dea20dc1b91ef6489c108c1072c8d08063a787432a4907561a08754827b1ee4a84807181da136a037d069004e01bc038816d02e245cc297922480e301bc20e80710402472c834803d00ca009c00f81d5027a4894224852f22e60844048857301ca03ec08385111fde488c19088fd21ae049c296912524420264216963e86431fbc40381cf0b9615da108c44900ca0444019817f0316435c90b830902761f8c3f587d910362144b53921d04220c84ad78215053e0adc06d8fee8643044418ac13b2c0e1f8a108d1f7279e539a09ec1d500de1074038906900ca044400f803507fe04f43f187e9103621dc18a841b08c621cc90f84332d4212f42059221003210f496d93590c7647dc3098211064205ec0c393ce883741a4038841d00de00d41ff95ff062b019408880e5020e5aec91141d580de01c410091cb20d200d40ea8315244a0ffe283921f244e110cb6643158e6a01940888314853b0c241aa41d5840201c43ad90692396485c195830914e501be1ff874d20d201c420e8f7b053a0ffc037922502e2125c088813d0fd2019401a841b03aa5aecb5088bc83ab5b5c912817100d603bc07980e722e6488c0ea8fee892f01940888429088e21c41c9441b822205c409e87e9083a019401a80e52d765a84911921f0c7e138c207406f883a01940888027003e00d422487530822487c03790d702ca04f43f187ef083602442b980e50a220e4c21892232d7257f48b9441b82ca01940c4972922e64884215950280df112420e80650222009c00f817f012203940378393085656b4910406f824e449404b801f0892009c0bf809100de05b40b79173242e5ae4b9180fd2b2a488c7f785110a5a48841f7952087ff41a47418e8507fe05940b8816f21ae489490b84972a490ffe7bd829d00e241a40888027003e04f429580e500d603bc07980e722e6488c7f784472d72024491281d582f6061c3fc90d7088e1fb445787e30fde00b401980351d063a1428b83ff0836156c9e783ef0e6a038c0ea82b30936487a295cf7b053a01c40889069083a019401a83930852) (q (ReplayFast.packedGroup 6 0x7fc04582372cd954ee36f953aa8530944a145621a752234430782670d65585612c930699871c543908cc2ac1b11542ca560b89f6117c2c8560988aa4c9ab03c6832b6f094c14a55afaad6545aad6d4e31a09566611f863eaa731a4433a95391a09565612786830ce1562e3839520a6931a0c22d9348aabf13d4aaf54ef8d125664a778298aad700bc01981a2aaa7554c35955698cfa1c1ca9094932915558e06880a32ad155161d995212a53531c682552785da0e1caa2552186921c6c39d4017885e005aa76c60529d9000e0278002a8db1dbca3653d58ede4f529b5c76f26d506ae33581aaaa3f1b94a42535388565b2212fc25f26a5521e3029486aa13195cb2b54bf8d0a52faa72c17529c94f6e02d93daa43b1c8490e5503810a5452680c1672d4d33fe6808cfeaa03195cb4c415980fe0562a7ec1732a5153ee2c1956a8da7191436954d18d0a53429bec4eb26f94f2632b93c8a3ef0bbc8fb452f8d4214baa78c6912b153c463978f108c5b05ac31647f982de1fe2254c057095153a60b796ae87ff11fc1ff54e781da035aa6dc16b2d6104f622f813c90c7088443154d782ea5852a62c2292a4d530e38b9406a94708e4457448d873a1232a2cc2372d8d07be11f81eea8630884a6254118cae56da9f2c67528214f3e32b9684926f06bc49b53ad81ce53ea989c23529854c3607694daa5fb03e4a6b48fd82ca23f246cc76711b14bde07582cd2c1a20ba3e6c0fb0f994bae04f96b4a4671104aef49a38e5a268a914c1df2625488602393e4a43b0ebcab1931aa3ef091c1d783688a5f1cb4acd41ab87fa02bc0d542f585ea14ba8afc1910afd435e2bf87bb0f193fbe3d38d3c9f3b11242bb4f118d42268c29a862e9d0b111c3658a1d847a18fa192c183029a0c94b6a49b9886a03e43dc49a7820e034a45ec6850ef922be221863a8c5b145c08d8154802f0104029816b111a5a843ee87f501b2003cb5840058e6218b2001c017000a000c3fa8154911b013c0b587c491131aac25c487d82ee1f1243ac6830d9d21ce0a3814d005a5b5c0fd92d090e3010443a87c5001a102a406c10502511f56a5187d48ff30c240a047ed820e11fca8347b58caa199414a4753906a20323a5c72b0a851d1e11e88888c5302bc05686708ae7043411e86cb05cd15a608584e48a5f0bcc01c406383be018a295c69d08a21a0433844bd8c6e12c60ce8038895305ec50e42ab8ede50c207fc2ab01fe02aa24dd4d902365c82160c08925ed0ae6160866505711236983870f083b19743be4405922a4ab4a2944038d520f0412c83eb057d0ffe3b6848101424d9cb60407180e2122a194c4fd0b210c8ea80848c864319d430641d585b64dfa09ec031006a13ec0d085968257040c094c0a125a101c634492d1092901be0b2832880cb1f1c456855c803301bc00c8511027a5af486b401983aa04f486b811f20d200f4037808f00ca044400c9221025248ac1198239047e01c48fb91cb242e48940288309025604fc3f487ed0f8e22bc25e85592452173491192270d8e59347bd84a101ce3fba095c06f245608cc8fb80510032488403892250252075409e90d7023e41a401e8127224a023c032803508060ffcb8087c11ef6118c9c79708825348ac01a813d21ae1d2c911806b03aa047c8348127224a01bc0438065022200b41198239047e47dc8e59217061201c4912852f027e1fa43e98817298a5a8c13184052e1210cc7bd921f08f6033a038c13d21ae04a40958e831d0a1d1cad6401980de023c01a80190856223200cc06f003215a48fb401980de00648e582392455006600c8fef00a60c8c19084a5244612a490b81d5027a435c08f906900ca0444184813b0fd201c40024323827a435c08f9069024e44947418e8506450c86254921700323fbc0ea813d21ae047c8348127224a01bc7418e85245608e48e583212d5e0c8e0d995231ef50c86037922b0472472c0ed84a9242e00647f78087005a038c355829f082e023c03280351d063a143f1835f1036106410683ef0676487c90e840f056a114424d84b4803304f486b805303aa047c834803d00ca0c8400c841906be1ee407480ed22e612c4911432180a6075409e90d7023e41a401e8127224a01bc0438065005a107420c83ef2456487c11c823f2396485c19187c70f861fa440c96af064206cc7bd432380de021c01680ed01ce0c8a20ec13d21ae049c892809900a6075408f9069007a01bc0438065022200b443e835f0f6a1ee41f780ed01ce487c191d2230a563dea0eac13d21ae047c834806f02de107490b413d80de022c0478e831d0a04f428881d502ca05a40b59069242e4894191857283ab04f4037808f0a22022c0ea92250ae61d0c3149217027a1444037808f0116075491285730e6a053c03281111d063a14915823304721d4c9e791cb261241a418483512c0e2122314c13d0a2201bc047808b03aa48943ae8572883718a421343fd825e0ff20eac13d009e01bc03281110a2e14549109229097a12749118435083644940909069007a1f1c3fa81510ff208c40ea91f68ff304f428a92290a2e4884037849d244610d4032804f097a106c892812120d200f43e387f5029e04440a893cf0ad308cc915441b827a14549148517244201bc24e9223086a12bc7f784bd009e053c032811129b21f743f987c502a2) (ReplayFast.packedGroup 6 0x140abf4c38b23ed323e64897e5191d52365a497cd075e0bbc5c88d050a022e3a957c2d329192fde1d782ef0b22165c2d6818f255e1e225facbf72fca2fd2bf3cac7158a5f962808d04afc7091c90e57e180660682be8c1390f925f42be6c7a717295ae627a85c12f9a4ac228fc71b0a925ae419e851eafb754940b0419789ea1664bed8196afbf21741b757dda59e0a52bedc4550b555f66aa595829d831c0476057d780c618aaaf5c1912bd60dbabead37928d2245c32288f4aab355649f257d3ac22052c17c837cafa320ec1874ec189d2152476088f4af9f1c0497f52afa55e0dbabe6c731084a55b498bc8e30a854b7e34f92df262d5f2e119821aa11f082c30b48ed8e2a23823ddc8ed0f76423aa3bc70f073a51daa34c7650f0a245ca348914acaf1354b2b577b8e0213a4bbd57c98b3e4aca413c675058e522c137c82704dd5f1e1638e94921b028448648d383e2522c4698312af8b1a7426a97672f874a8c24557998d0a5e62b01c2ed048e07c41b6960306255f060f8838d20a553d6176871504930ec434c824929e95efe31481a0af7b0b1c35943018cea1c543808300af770b1ca9c43019232245c28093a9117e183c180873aaf7323d445a857a8a03180438a87630e02246448b93a9117e140447a57b78cde0afab58c2c70d265ac4359485390a62332725c915255a549a3dec3d71c951cde27581390e020bb40c883890e6e1604328864d0f7a0db29c9d39302ad5ed63328298ab6b1a0c14c46198d2a18625bbc5b516ed23c611595b48e6f0bb438088b5117622e444d883d26ea142c187836d0e6e193c47857b38dc2488419657b181a222f4052859695372a6c2048ac4af5f012402296a6af5b011c0228332af571714a3355778e5e55dabd4c18f25615e9e380887925fd5e9621287310d46566abd1c4252b355e86398946ca6674ccc952579f91724a92bcec24f0d064c5e16a9316af3713ac36e57998b3e1df2a34c8f5116651a2bcbc69d09aa1b3a36ec7630db95e5634c9322af134d9cbc48596aecf1354bb39786af271db434f92deaaab215caaa46dd8da61b7447a93752aab245caaa46d38c9e1b4abc8c69f269d5e3e04a80e7017d565634f9594888311042bb42578a7a14ec37886f509f213dc02d8256af1b067c0ce932aae8318a4ba04841963a2104599578b86ea19c2bc4c4fb09fa095e12b8670af0f1a0426a9488af0b1354bc1c451091d105621f8414862b044c0b28314af034fbc0a94f39837e3ce2bbfc39f28654ec67ce844927615df61e193fcaa971c6caa5577b8e32537496a54818d0e0a0ca40577991a2231abbbc54f0e025cdcbbb93a90daa241c39c57778e0210249f39736aeeb0b140f5932eaee703f405557718d265542bb7c07500715c9e2749726aedb1154248576b835a44aabb4c6f10dea14aabb3d2eb09715d96b6080d0aec71b3c043863aaec3199c37d575f85ea1beabaec45b0b295d6e95184b4aa631b8ca98575983663d82babc13913a95d5637286ed0ec1140639c850127c95d4e0d6850aaea313d495985eb2ad95d3e02c805b0c5d140e38d8502ae9b1134235450385d6140a5d1cba304160aa20efc1df042d185e34787170c2d14e63978538901f025c07781af101d5d2e08a813aae9300f4020850cae8f1c5c39d5745810a57faba1d3090295095e12d825700715d061fe81a0ae7f04cc285573d8a0e46e2284c509113e23c2b9dc7b50d9d5ce627a86faa5ab1c0496a56b98e025ae240cc70110314d963559364ae6f10249f25735805a051ab99d29108ca3e9a96ac71925a920ae41586b4ae6302349d8c08b0c7d1b5e33c81f12a6a183c36b93b090d721ac3fb48cb91961ac2b97c1ad22695cb642b85810c9a23d2a46c24f291a4c5cb95d22905295ca60a78542aaa319d4aa8958a9033180c38b96988037206400d57278a92142ab92c767116a22ec47a93750c9e0dba281c7010a055c8e32d866f05355c1e2289706ae43011c0218292adcb00c401a81a09a4f19dc33a8d26a9131144248512788125b92420c71b291120164208805038919fe05c867f04e541ae11a81fe9efb41ac89381b31ef95c7e8458f9903724642b8ec8dd0d2d5c660df9190ac135824a83571583065452b89c1b522055c4612982f107360e02b83c4d30975563612c837ea66b563499a8380ae0b2e9459e820b161d121e838912d03663e0a239c473090e19c2a50c3c329415c0e30187c8addf13acb775701a26a461c0d78f8e88db4ea4445846caa6b19d4a9a56ff837606f479456f58cea183ab77c44d0b015bb6b6080ccadcf1f644dc5541aa82028414d56e58cea4f9446586b2adc31f2446656d7820a034ab66c6550cc6122a20ec41d07015b2634986b2ad775aec8b9533180624cc2b63d101036e3d4ab5dcf7b035e4492b5cc7190a921cf2b5ad17d20e206b489656b3820e04a2b58c8cb2915228645088e4ad5f1aac15d540f8cca19a4337940ead4f495483f850724a1523614c96e305714c5e14c96e32905328ea468ca2a6074c0c98b8542ad430bdcab58382ad331d9427588f2ad0b022c1188147066159b6ac693350705595e340869d08a24f1425a92eb2546123aa0ad08f09e216d4a0a8914917b028406845a18b4222f2477c6ff0cea54e468282c5123223bc14a564785e2591c09092c329d60cbab23c2f12a6e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8caf5828516e10fc612786830eda2f0496f8605259d0daea6497a4869b19ec12397e9071602e4281921d10b24dd4324888b123a11ac2e69378850b1ea41b58855050a29041d78d05122a4ab4186871b05de064432597e906de2f6c1218687069723bc69d4285875e21546828915255a0dac3d48285154e28045028d332fd22f6457982b10b46118c69a83af1a0a24649d489170e360bbc3b386010dfe54e4ad688df27ca23d407c834d0696131c1f8941295e70ebc6828917117e2bca42ac36b0f521c6c5f788550f4e2aaa42ac3af05de3fbc325c1910b6221543254bef86d60a143d38d3686d71ea41b5948d0a9e1c0438d83af0dbb559c682436b8e361c043d4948d177e153c14287a7157e1b74644836b17de0ac42d1871b0e0252345df828506d62fbc1418769232a1c6c3808bbf0a9e3114ab397f286d71c6c380854f06d52efe1778767177d07d60c881f4977f16c427597d495e734d4ac58c728a8b46740de8f9e850b1e9c3d4830d075e1c6c1428b6d1a0a245c48a88bf255a151434297990b3e4ae422a86e30e1e063c5fb94530486091c5df88ef18e231da2a2c3af061a2db46828917117e24649d4871b16d231c45798e4b0a9a4c5c2628d1d1a4213d42e086ff0cea151298bc8df16d5392e6828917117e2fc45b54c71875e341448b88bf2b162daa5f8c6ff0e712bce6388bdd18ed1b761d7871b05de0d2438183890e7a22fcaaa45038dfe1c6c1b5d7e92aca215a142c7a70f525234281830d0a9e0ebc17797e51a0a246c3df87010e36245c45f873d06922c7c3879799122a4ab448c888b06d629241778b5b0cee131472585db0ca20a121b5c6dd06d613a40c792b116f1140e186871b17e2140c387979915e6116c5c793172a42245a98bd7f31615140e98b850316412fc6a46830d17e21c3cbcc95d107162932ae8c3af0e360bbcaaa952196ba4fd6bd38b9a9c9713142ed81bd08d52fc62a78701075e1c6c1778e4b17e12e3e3b48b8ea62f2c841c48a4c9c97098c5e1838b070e392a8fbd5950789435e37f96209c975f9453b4d7f871629da5dfc3af05de2f0c57897e52b162efa0fac7670e0213ac98b401b803607d26b5d3f50f19192e1b7864b0ca2435a6a1c6ff0cf6183a5e1cd4317860e245304d43870e0e2c53d4ca18e0654822dcc6ab29050c362dc830d16e12f06127869f05aa0aea09fd437027d0c361c285b9074a0e8c18687031a850c361d183a5070a0c3465083af05de1ea43d38bc1048e47dc90e93750d2224746488c890b624de25e0cbc114aa2f0c0c895d11a09350e5df8247243a1a443d38c7897bb131446f430d870a1c6c1d782ef0dba139c1d183a50b720c345df845b048e1de45fb430d874a0e141d782ef0e36555445f883d0b720d2418687a7075e350cac58bdc9a87392c0f88d4299430e1438d83af05de555464cc8bf2a41322e212854298071a7434084d507c21b3a2dcc5b90b021c6c380854f070a0ebc1778bf1aaca55522dcc3850e020ebc38d82ef0b721ea43d78c0307425e6c5f88d6b048e5e8a601c7a90b720e1438083af0e360bbcbcd8503191516e63808385075e1c6c17787af0f521b7428184e90b72356c6418691074248741238be88b730e143d487af0b7232641d08ca11806091c90e86952ea235fa650c3af1a0a245495697a928a532661c283af05de140c65097e519315f167c39181035e44babd1c691243930561c48c14ae5b5b8c15e5725810e02141b0428583620dba13bc277050a19c2b7ac6b30d6226e439c44e18c06138434b55eba91a57ac5a845098c02102428455eb875e0bbcaf597e5173d3286650850307122b5aa13c5bd284d5b86b5c8d768a8b183c39d873903d60d142a2953b0656596429e55eb8f5e2eaaa46c58116652b1e38086012dc1210622897c48b03160442083bf158d4c5eb92972d2bd514e698b8538991f163c9b54841972a1604420879b07892106420858107822e5a5c7c6ab29012b1e5cb8841971e5234be68581077a0eacbd1891710822b1a5c7cb95291a0e64be68581077a0eac380870f05e20f44bd1832d123207ac9d48b912dea2e3a420c7630e021b6c36c884097eb09ac0de8a5e958f323c5ca948d07322b1c09c83490b020ef41d587012f46245c41e8311061e07ac1c68bf507aa4cbaa35c60528d52b1e38d858107561c0456397e7158a341417482eb0cea5fac53a57a38e365feab93c191170555660c786a32a2e1cc4bd1551f8e021024aac45818b022ccaa77c7012e4d4dc635493709ac304e41c6908a8b0316043cd8b948b0316045cb4c4d810a0b9a577c2f106660484a9b4581b0022e5457786872fde0e643d3951f290a0ba442d82532b3a53bc2c0954128b24f8411a944b07d916060c7871b0e025e6462697f90e02245428085811ac131366268d632fe6160448a54efa90a0be442d825307325674bf8979929de031c0d14aefb0022bba2c0c8b309d616043269698aff35fe46825801972a5fbc1cc942d05e21c3c1be959d2c8d5ffe3b7852aaffb10841fc57fbafe6341462657f987662c22bfbc18703ad2bbe5c78aef2ad22c72bfac5770a7d5fce1d99794afdf2e543cd97ef172d5fc634392aeadc35b84b9b4e4b9c963412a35c4f528d55fbea468b32afdb11542cf97990dc61642bf5c70f2815140e1a483af05de1c543b395550da6) (ReplayFast.packedGroup 6 0x180438782fd0dfa246448b89152752234444d88f511665d24a3e92a50af6027408e86430c92113ca2e8c37281636b435886b30c1e154407c84cb0456077444788150f6e07cc16389b4986f1c3c5d545dba6f21c3448e942f291a392c38786fd0bb631249d9945d186d315e4768baa9893345468588ed281624642a493a91a064bfcaaf8cee986f1c3448e942f291a392c3878c37072a24643868e4b0e1e1bf434c88d127522eac33a8dad0d660b1c3078345058a2bdc0f5832b05265c441299428986f245c45f89192752315c624973725aa30dcaaf8c42a8d70ecc51d4421884212d2a2cc1210341176e386942f123a176a544c2851511514e1428b38a8730a1459e542f8e1e2dc2a14d5032db5502e38a88ed298e2fc248ec70d0e2a24749d9d3790e1a1c5438787850d324e265a8945d161d247648b88bf0e1a1c3c48e53798e1a0a143878b3ca6eb151ca59521f84d2487a9b2d22720020a8c9035363834a541c1298298a68316642f08596985f308c1d78c2e8a1b13ac204850c86870d0c20b97289abb151c6ae44678cea102422692a5098a119a991c6910f151c36387870d175d4c5e08a92df82da5c2a8cbc5c728713fbe22a85989dd7123c2d54edf8d4655ea760c3bf284a19943ca4eb3872a0df2725c70f173d38be58782c715ed36b638a94e311d9362e994932286030c044764d7d91da35e626292b49acf12d46afc43b084d356609080a70341355e17095b49a9716cc38f88e09a8f0bac38488f29a8716c49994d398e4e1e5269bc22127111fce3f9881f232d34d6143880c9a6706040a2413f82e2045409f4d31836a448a690c45109aa122a44cc5af0a92240448488b311321efca3e94ef035a175a64dc7312e853266016808502911afe35f96c09917108c3994c8984b24d8a49bd3a1126d0b5634f824f05aa5cb414c4c7d82260e4a63bc6f72f6531ce3b7979098e306e4b8c4c5584ba5a820acc07702b131460d894fc97b3199ca684ac78eda51aa308c7050c21186638e861894271a04bc24a058ed25202475c70525fd22ee33e948a9147078ca2c47bd8dfe502a397c703285d1a86043863e8c9f19f4a459493298518ce1d68b108b0322d445d88f526ea193c1b641f583ca08720cbc58109d2065c0fa879b16fd160638d81f505de18cc2c0879b173e153c3808767140118ce3d081f583ea1a8414282ef158e1d9cbbd41f58f4e07d22edc7af291907d60fa84e90d41147e2cf83698d0a18ca0fac51f0bb616042a78735032e15b477581f50b461ec43bc8eb30eea362c2ff86030c9e180439782850e360bbc3b38d2915a635e46bb84c507163b7c509845b0d462e3c3388c5129e60eb46d683691d8206f43de41f58e6a176c2c0854f032e15b43d88eeb0b3e1934300872f050a07d46b488b311d5147e3b382ef2ef61cba0fac54f0e021c6c480873d0692228c14282ef0ece281438783a32f3228045698d690b5e147c0fa472f8bb616040cb82850e360bbc3b387010a9e28046ac45db832e0a142ed84e917011a860cb82851701176e2ed85490e020a1438d82ef0ece1ea45008d7c8bb7065c14287a91abd14e61d68b0a832f2f643cf8bd90bb6170c397943909ea065c350957a832f31545ec85db0b861cbc27a871b18e216040cb8bab174a1a3c9b6890711ba185420b853898e31e845ec4c558f362f6260bcbab2a3e2e7a5fec8bf26d92f665ec8bfc980b5f3ca49936c97b31e9c5ec8bfd850a2eca5f7c7b32de92f6656887a90b022f6438d84c50cee2b042a7951f0bb60a14b704bd98bb60a14be48b628c670e8c3194ad1850a2eb2560c68f15a1176e56085db1715215e1e096f68bb71e6c5ec436990ae23141b783690362176a560cbd90e360bbc1b18bef0b022ff40c8879b0b4a06947178ac097fb2f645fbc79b14a12fbe3d08bd9850a2f645c64bdb875a305a5eccbd90b021c6c14282ef0a9e13ac380876714022e825ecc2850f522eca5eac71b211e2efea06936c95e754940ad4ac18e022b02568d57526d92b1e3008d7c95835a64480936c954f0bbc9d94a13980a2ff45638bd4940b326c500c60129ba2fc242ac113295d11ae3988c8a87e30b54367430d8a9a34c2142c28508d6172c18683f110a9192e34e84b8869b131433b86b4861b0c342358285075e0fc49bc85ad140a192c5288af7069a595c5b0464b875e0a141f89379140a16b41869657050a0fc423593790b66172c2d592b31aad0dae34886b0861b11ac14283af0e360bbc1868a510c962e2a186c30d08d60a141d7871b0eda0fc4682932326f25fcc3468c550b66315c22d860518861a0c1b543f188d60a1438d8917117e2472186c46b0b960a14186885505de1c6c1d7828508d60c341f886ff122e22fc500864b26da34e2500caaf177e2b021f8cd670c962b42186c24f050a0ebc3b6830d2682281434193650c0a2e92186c30d05a65c84127846b050a0ebc38d89170a0622fc500868908aa0a6414a80c7154e50a40fd936d1a8e284c37f88ef0e72352c2a683f11a62170431b4aa7a6da31f2502cd051755280648c93a908d60a141868a050d061cd43bf8a00940b0b4c127829503d62d846a18b9e9403172c3d845038e06140a48ed36d16e1237e3b6936490ab4dbc9bc43f18d120b8414a869f279a5e4c1f883d12a1119ee34e94728a07326448b446b850a)) (q (ReplayFast.packedGroup 6 0xa7c10e82830f4e1e9431a8e7f1d8e082c1ea8c012f8e3602429c9bb0dee18143708a6b18660a0c3d387a51802214c6c0863507460cb4163906b1d2929ae1b186050c120a7c10e820b14d530ce3028d8490a718146bb8c0110a6327a535c3c51ce526ee37b83dd0cd20f441bd865f07ce537c15d83e918de181473f8ebb1d2a395476389bb054230cc61389b706ca0d0471a8e17024e4cac050967914d556b6ac18a66ab3756c470b55878c0e5762a6fc6050c125692516c6050c0e170421349e59b4e36bc2838d9085c7195c33496750cbe0244171887529be0a524ddc9e5145a082c4dd54c7abca37626c3c31f2ba9354ea638e8c98df1d6c6a94bdb97b631ba6a9c6050c1208fc10c865f0cd218d43d383e70f5e0f4415d8d410c0a36146758d8718ba2efc6a955839a360e2c56f48539176214ca9353b7a76e375e0dc81af1bad55ee11e8ceea0d7182483555759cca36642328e60aadf38ec1338e40aacb581414a555f8cd2195c1708294aaaf368c75684651d615556304860700fa5dbaa9fc233042d386e70d8e1f04d23652a94ce371c7e0c1472053b7a76e3762a90c44919dd540e117933aa9e3195c334829529e23a52a7ec089010e33baa79ce811cba09a46d04e5b845208ac72d54f18dc21bdc1968ea91cd63aec1828267178d538e37486e10d8e1d82a6fc0470cd2195c14c81fb020e0242a6ec6050c0e14b421354d1ac963902a64c3a103fd531e6ef85071d0d530e119933aa9731814a5bc089010e18e2140c609050241aa49bce451b4e389c077816d126d52ce093968ea95f585c73f5493860e0c248f34d419a822e4a4a1d7571285328e6518d4c904f09144134ca795ba329c09c8d50a91703bc0b681b903993506a468d40834f11140d35481a2c245f41348f60a8e752345c9542fa91a281aa10c93f071a274a9b0c7150b621c0428085532b0535ce2cf8c0589ea561a415c45b10552e463538451097d2dee34e805b00aa11449b04a23808e5b7a4b6d421169a25b45d68bab0f522dea4b6c96d1759288638b8c0492db13d43b685ad285e4ac4959819d033e28845b68bab0b3e2d744b687130e562e445d4496da566167c5ae92b1033a25b40cf896f26562db427a876d14462ea438a8b91980a2e6a511c70b172128862d68a21144635cc69e932b291a2ea4385872b17232e4437d542f8f522eaa963c05700b6150a5c8d30300b60bdc963930296f72dec2d98b90a6071bb4981484585a60a5a30cc6892a7d0d0e38e820b0f0e0ecc48c891711ba21141a18618a8534cac3b6811d0df613ecab78038a8431e6c5d554158b0e17229f5c0cd01a61a0cb6053e982b65fd29dcc45108f60fcc25c53b3ae4a0fb29cdcb3b07662c329bccb890b622ec2759c2f11d654d362cf87b0a5ff0e64bcc86e506f54a96343877ca32f497c7cf81bf2125142638285089f1308ac9cd417d82fa526a760d2652116141c9364e4b825a068a6adc76509d61c24be84d378d0e0e7c12994b90ef934561f0934c90571a9c25f467f8cee1a4c163882b0cfd344e21c842688c304743b6866708c25d7a67ac76d2ec21662321c71d0f1911be08392dc88d311bc321846899df181431d4ce3875e53c2440c24f110132fe08e8063042a08c41964cbb847207fa621c2f704ba0e0a61bd6c1019530967c481af2305305e3848139062524760a59611296d220635493728fcf028401c47b78eda5ce2387cb45032e2cba386c11d065a0c94199451d845a5a1208ec70f167a1c3448e87190dfa50bc2a4873911fe220448388dd09d2047438786df032e2d449c48ec1077e51741ca959d0d2e16b43c88ba50a3a105cacd40618fce1edc030813a97df0f2cb7b491d986e04742e386a7285e1c34671819706c6305c280948d184a0a7c725870f0dfa1e7c621891d0cea1a4c65f8cdf15822fbcaab84c11976105c9f54ce3986e047438786df19c633bc65a4ce38e1a50bc08e870f19ea344c6714bbf8e362efc34b4d13986e0474685c3bf2ded33d6386942f182e523461b8c25023a1b7c5ea8cef186e309414f811d0e1e24746894cbf8e2e1c6c66f4c37984a50bc08e870d1c961c3ca6f8cbf186e356c3d086750d260efca46936d285a241c5f488d12f7930ae0cb8c2a968f2d1c0cb8b30997f32fc6654ce38f3e310e67181971a293096a17811d0e1a1c3c36f8c2528ba310c8cb8cca9887065c8cb8d02984b30946218197186233be2e38ec0997f065c6814c57801607ca624c0511a6d1836203860c986f1e7c08e4c178f420476387811d17652fbe47593a9120e153c9b686d527d127ce0f0826093df11542cd848a936b0f9c195491d8dc61b7c2e38ede91631c54458411d823a14444da411d8e1e2dfc48e942f023a16b4386870f0dc616cca4693b916c216cca4685490e2a1ebc60b491d823a24742da89b5823a16b4386870f0dc61b7c59e8b7f050a4e2414f87871dbe2464b8e8ba4923b1c3c5c548b1aa522fc2448c2851659176e67a8285197d154e45894208a03153ca464401889a50520eec17501ee224208ec70d123a50bca4687af285e176c27593790e1a1c54725870f0dfa26d44f989ef1a2a23b433a8691281614046d68919122e24542a993a911a222fc45993e50c1e51f42bd84010452077404e811d17dd26d6386870f18ae50bc2ed84eb0e1a247438a87631c96) (q (ReplayFast.packedGroup 6 0x4ec1aa834f0012005408c81170e361c043e281f303ee1f2433e88cd0c1953963048cbb074257a211dc6052bb208ea736c0f5039924de3f68ece903701fc0ad475f855e502211dc81b102600f4a6f8e7500a23b0c11d8e8704460fa4722816d2a360a7c1518dc72cfe53941f494df1cea08ec743822300a21d7c01e8da71cda24daa72c23b1d0e537c73a803d00a2206c4098ec304460fa4722816d1d961d7ca8d82a31b8e0a7caf587c5111e5024044808529ca133c76685cb0eba15daa8dd5eb0ebe4fda736c60904c609a4a758e608477579411d8dc72a36369c04a881b1026537c73a8ec300a21d7c9c7803d02da39b473082212c7d546e1ec860926263984a6f8e751036204c3f28ead0616218c131959f0142389c08a81b5027605b4af2423b9036204ca6f8e751d861f9402a823b1cc20f94722816d2a36010c04f932b02225094756830b037604eaa8dd4df1cea206c4098ec3047639846d3961707b23ab211dc0550476206c9c78609008e58140ff9313063a0bf41318da71d5a06fca8d892b02ca389ca598e08ac2f09b44314ec39d96182407c80ed01e63a1c6e38da7284a4c4c7618ead1cc2098c431475f88521d7a40dd4df103557961f28e449cb310a437486f70dde18143708ecd085e57cc72c475f8c0a1d7c7654831805a056a40dc81b1d7a20c41e68e869063206c75e95e501ea20c2af2ce75044657943ad8ed2abcb206c75e8e7500a200f430295e50f8210a4b628ed2abcb05b4418c3cf1c891d7e21a8eaf1d9a1d7cb62481b9cea20c4150881a906339d441883e71d0e088caf28ecb01f20b34af5c6050d5a3b4c3ad8634abcb1814aecd2d31da5206e743881b1da5208e28886050c0e145428d8ecd1abe3b2240dc6050eb6217a105cde91c0a39d437b86050dc20d1440d955b04163984198830914f1206e40d81732b69206e40d8e09104656d2ae8c03b2d51206eb2c881aab6b0fac722559bacb238223f9c0db0fe61f7240dc3452ab6206c19d83d51d795376a6e8ec8aab71bdc3708281065e59ba40dcde902de089473081db0612083440d8849069d53c639a943f8c0a217a9d7c4292af63aba9b9c28b25d53b0e04f959e90474dcc19f822500a20d3c1a98ec31cc259140ed8305041a3ab440d8823105e4ebc07480ef01ea371c6d38e87284b027c06553af8e6a1f0c2148ed30c0a18d4abd86ad059a3a1a9b9c33f10921fbc40d8cb7002a0542761c33f044a0d3c74dc2fd1ce757a4769423d847a1b2431c4e6d850241ac7568263037a02ea72cd3db1d9132de112833f041931de1618e05057d31be1ee8eac97ff3aa473583051d752f1e07480f51b8526ee348869517fd214e0d6935c8c6726ec4298bc718de31dcaf48cb71bb639b45d083ab0cbe19a45938b5303e218cc9b98af898ef214c1d58c6f178e39b45a9863318ee2c9c4dd8e589cdf197c3348ddb287d39b63048c6f0dee214c1d5866906f60e5c1018bc713762c9c5d08af903e232da63bc65f0cd21814967966f057531be63b8c6f10a60eac334942518ba2f1c42983ad16a531de42983ab1376197c33486f70c0a1824370829f18ee4f3415d82bf04324b3c6ed821f065a0cc41d08ddd25d60f8c5e3885313763a5465b8e351b6e395404b8269035e556a63bc853075626ec16983e118ed396675495d7067a566a63bc65f0cd21bdc3708c77065a41ac15d4c6f85062f1c42989bb0c0a31bc3d387a5074618d463b8e219d520cec73f4cb79cba39ac19d8ddb1cb131be304828304062f1c42989bb0c0a1e9c3d286351d520cec73f8e0529e21de477c4bc793761bdc3708bc719d60a0c5e6906b07c230041968c6f196e0e1c6334c6f99b626ec37b86e1065a31ba5e3cceb1c42214c1d589bb0cbe19a430282830f4e2f346728e95058e309c15d92cf1cd62f1ca784e218c0a33ac3d387a50c69387630287ad0f5e18d2619cec31c85214e4298c3319d531be9d78c669867214c4dd86f70cae181430486e105061e9c3d487a5179a18d466b8ec707960f541eb8c330efa31bc75d8e951caa07fc197826b011e59ac6db964d2c612f1e66d828307462f340f88c6690a72f1c1f088529c0b1814304822f043137ee6fd8e6c9bbb01143048607014e048401c485390a62f1c1e5865f0cd2377415d485390a62c426fdc33f1c0137767638ddb8c0a18241198218978f2f1c4dd86f70dc237747028ddb2cb20cba6edcddb164d37764dd8e990c0a182419f8ddc9bb718143048ddb1bbb39c410c82331d75376e4dd8e9905fa182419f8e051bba056c045817927c2376a6eec2fd13763a6408f8ddb2bd23aea6c2cca91b032b7c1c48d1a986726ec6194c6f9376181430482830f4e080c3d2863518673b1c1ea94f0978f214c5e38a5318660e2c57c4c3396221bdca118b52978f0a0c5d94a6b9c3a37ec19f8e2094cf3a6c739833f1c0d251674c8e3f037659dcade8de090a7214c3028609053e08745358c33041639cc1ea83d7079638e468d8e711cda19a437b8381128a2f1c6cd826b037a299a5e3ce71137639bc37b86090dc231bc64f832f04062f1c1338e58993f56f403a8128928b1bdc33483811ce226ec7378657053231bc4a281bb1bba2604ade49458dee19a41c089bb0dc22a04a2189452b7931be17e960f2ca530ce3028ba6980319a437b83d507c20dea535c6050c12) (ReplayFast.packedGroup 6 0x154608b86e90dea1bdc3708cf50aa2369c083847f01a60a0c2d345518dee1b8437486f519ea045c00a8de90aa2061422287f90aed15460598e27016a045c76880151bd21ba437a86690cae3b342e7881d1c8a154429e83e307d63ab47438299036e09ac52e40b59da2045c40d8ecd103a00546f486e90dea1bdc37080b50af233d43f68da7110616dc6e3488380aa377240ec5110a2607b476445b79da25bac40e85b6904718d476941ed8c0a181c68940b590363b3408b8ed1002a37a437486f50c1259642d2823b1c12396429e82831b4e013c411816b02aa285c55a8d5517ca22b405a87c7043e07b40ff8e609037045c00a8de90dd21bd437b86e1088a0614b6c857719ea1fe63d285a4847711fc2d14117822e3b2c76880151bd21ba437a86f70dc217442e68e451d9a5b6467a823a822f00546f4865f0cce045c722818103ae03f425d45598236208c0a945518302011402b811f27a203f40eb4351823e011402b932b0cbe199c04f84ba8477199c32b950f0b4a168c0168283091e513c9684117802a37a408b81f382ce566a08bced11d9603dc00a8de903a2201c40587ef1156045c76681f32d49082e136826b1cc241ac74341f3802a37a4088811f1c12208cafe41179d9610d408b81558ab214042ae41179da200546f485111046568c70440bb81ee00546f481212db23b340ba81d11016213408b82fd01765c5474e4117802a052c6f440bb82ea181430480bb043e089410c8e74817700546f48121069e3b4c6ed8e75067e518c704401584763a740b780bb002a045c74381f31b4e010c0aa820b1c8a587c07a80a11d9e1fb476585511da217441a88ebd03a2570c405932b109a049c1a7833d1c1115462a880bb002a082cb0f8e451d9e06ec75687d38b0e18363bc85a48aa3172c1a88ebd0416391408b8e8701ea08ec74e81f31b4e05540b781d11016213477887f886a302ec00a820b1c8a06ec7568ecf022e3a1c07a823b1d3a587c0f98da702de0dc446793dd0222049c7688e0910465c5a105c20b0be63b3a105c1f31b4e040c0aa81171d0e08ec74e816f0cbe19a41eb8ebd2896075caf8817b031239d415d8e091d9a0a8419d8ef10226306c61088490a8e220a0f9c0bb002a06e472281bf062904662f98e44822f02ec00a81171b4e06e4ada411787d602ec00a8e452c3e06ec69a8eac817708ec74e8133045608a4743955b1cc1005608b8ecb04763a740b780151c12044c08c8da702aa04ec3f480bb102e23ca0aac23b1d3a182417e8309060e3984756828b0405046600a8e090226045c765823b1d3a05bc07980bb02760bf408c40bb8226013c765823b1d3a05bc01e86050c0e1f8c3f487ef0f8e10a4757842d1d92109c2888155067e376c73a4015822e3b2c11d8e9d02de04cc01e80570aa2183442787e91202206c6e3804d0f82204c05d8e61061253a409d8e27022200540f987e71b4e09a4743820b0fa60d423f3c6090c0e010c3f340bb822e3b2c480803d0aa208ec74e816f1036371c02687c1271e18343f480570c12181c0238e7305fa04ec088800f022a00e471380a11b4e02ec1318cbb1da5206e30687e900ae08ec74e816f1036398402394b31c4e045474d813a903718343f4881b1d0e045c76589010aa2015c11d8e9d02de00f418494e90276389c004801529661f0402188131b4e09a40f9481b80ae08ec74e816f0266556c730830929d204ec7138111103652ca480c0f901ee56d4743460d822e3b2c40b860d11e703e40768ec31d0e371c73a8855845e0ab499d460d807a045c765855104763a740b787c700a239d411d8e9d0c1a0cd473083091249183609986f70c0a1b8496783308aa310a421a842d29ba3b321e4c08b03fd045e08b8e27022a08ec74e816f0aa20bf409d87eb10a204cc37b86e106620cbc30292cf1cea3bc475e860d07923912306c1171c4e045411d8e9d0aa20bf409986f70dc20cc40b7813b0fca2024aad88f28aa3045c713811504763a740b7855102761f94404860d1c8a2154479ce6d1d0d215611d81171c4e045474e816f0aa204ec3f5885102820d543e9d4f11da518361f5860d1cc2045c713811504763a740b7855102761fa43e98e8710aa369c13485f090ab21544d3847f1d9d21563068e61022e389c08a823b1d3a05bc2a8813b0fd2205c13194310ff339d46ed8ed28c1b045c713811504763a740b7855102761fac42881332ab60cd47438e7525ce0cec1eb8ebc8be3025c07880ba8aa308ec74e8119861239cc730411784763a7408b8e4502320c1c18ac3e31d5907de1368a54823308ec09986f70dc2046419889371d3a07dc1058a6c83ef39846d386690cae3a1c14b826914a90466739823b0dee04cc370832f022e391474e866703ee382408c831483ef042c0bd812703ae55fc1ca85f12632069208bc23b1d3a05bc099811701ea03bc0748e871b4e371caad80431a6a015425294b32d123b44704882310a90506302821f04563b4c74386cb088e18e208bc23b1d3a05bc08b81cc8233181430492cf1cea0cfc704812702b6022ca64411784763a746c485ff03ee398473982fd04763a7409985ff1b1207dc730955b1d0e08ac405884d10121f940b7803d027605041aa834f0012046408b871b0e021f14479855112021ce20fbc80b109a202440987e502de00f411483090ff2)))) (q (q (ReplayFast.packedGroup 6 0x600087ed00aa233c021809f265604440a78e10800311dc02a8043013e4cac088819b10aa1b2c304931300be019c035806901ca005402086e90cbe17fc25284a11dfa3b7470b8e7f1c6a39ac6c683ef023e0abc0ed8df90f2a3b1c0d686330f021e0c1ec813b0fc61fa41af87fb0f66205c20c809d01360004b5185190b6a194c305819506ce1f2a1eccdf90c124c4c735830b2bae0f6475d42af855e038a365c4470d9511de04f805500864cac0888211029d0c76b118152829f053c033806b002a12942508a5d1db2054c1f79622833703d407b8bc71bd23a2c04f82111d1d035630286c703e501b6333865f1c29005600a9233002a181cb5f806c816b1824b1693131be101b6722847700da01a410f80b5002a066cac380d50c1258c46fc8da72c0a07fc17e831d04c63aec0dd8e612a2636da730c0b508ee369c304931329be58b2722c477016a57d46d3d4df1be111de23b8ef2925f1f049c781af2df1156ea6f8dc6872706b41c94477802a4a8c06a80150336561c77480f72c6205d4b1786071dba014c23b8db7007601cc44a855b082511de00a819b0c0e571205ac0150336181c23b80b52b8a36da1c9c115072511de10f86050c123aa411282191cfd02d649780d51b4e00540cd95872c5e02d406a80ef0076005495184771db902d606a8015037206bc6fc80b51c6924be06a80150336561cb1848ab8c0a22aa2c9c6051c8a33ba060c5930181179e2f3892e9cb3089c1158e6b2bea3aa2722d4e30c71066e0cd8ef89c4f38c40d68df29c2b016c25c4e0b9c6206c475b411f80ae047a704c70711a51d4e0e98753059537a607a80ef1b3937760ba81671c1d371e02980511ced369e0ba8d8982e63a8a63ac21f267637c260dc0f72d0d2b3ea468c748bcf3bccb4a8edc81ab005460d80d5159e03f432f866703ae17ec2f3975a94d706445354d558c12344ea2593e081ab066c06a8dd2996f1eac31c419b8336005260dcc1b0029327e7218e3710aa38e40ed8111013e03ec6ec86f50cd21bdc3708dfd02620d0469a950b1c820ccc1bd87e310220c2c431813b0716317a63ec3272bd1179604a92f68b6f17942db4c6f82ca31f2365c6050d9521f6217887c8d971b2c9ce4c1b8336395256acad5036a06cc6d14ad59b2206dc6f24acf811a577a541c3d70f29297677a8ed90a363842480ce150a27240428985151c15240676b851b1c1d233e02b81270fcd035600a80d5087e577a453c18903ad156633486f707ae0f8c1bd43158cbe199c25c423d8c0a08f20f9c7590c69035606a80150cbe199c95184b88337181cb5f41938bbe1de42d340b5824202d208cd6590a7d02ee32f84ba816b577c0468146802b3b3c05a8119016a00542f78eca802b005471380b50b9602ea00ac0b50bbe00546f496591da2064c05a85cb1c1215643f788070bde3b2c07b81d0832700540f98de8822f1ba437a805700b614fa065c05528c902d600a8de9019639140c080b51202197c3338c1a819700546f4959b062a3b340ba80b512023b3c2c38e27033615e42e080cb145a3b2428b8ab50326174c04980971d9608446d340cb862a066c0658117088e297218ac0b5120200546f481850b8215bc2248ed283373b3c0cd80cb120202d400a8de90dd21b842c38e27062a5a94a878e45036206bc7568da708fe041cb6192dd0ec10c5605a89010b0e389c0cd802d0422369c0d781b7062a39120cdc0151bd2045c72281810336208e08181d684170e84968419b816a240476785871c4e045c7228da7036e0c520a0c7790b55045e76780b5019624042c38e2702823b2c00a8de9022e3b3421a8ed32b3605d408d819b02aa229cafe419b8c0a181c28885172dd23b220a0cecb0ba63b3408bc7591da5032e48080b5002a37a432f86670cae2a0c3198c6f1c8a066c5c9820b02823b2c2e98ecd1d9e59acb528587022e11242d5802d1c4e1ec424781b10d9e032c756414183362e4c6378e45016a240454186330416208c74e81411d9e161c08b8e270f6206c40d786ad0d9a3ab46d38e87079611fc10896e31d7a024c6e3850f854a4bda105c5ad0c0a2b549b489171136143c7658ecf15b60a0c2cf8779134e298c756820b1b4d143e56780150ba62ab4382850e9047066c7678a4f016a24042c38e2718de233c72247fd888a59aa3edc47f0b55066e48080b5033617042b6419b833602d42528ecd1da631bc7228ecb0ba6208c3ed8ec903361e9c56486ad1d96015400a8de91bba389c0d88ead07ba539474e91051cc11f6e48080b5145a10f4769419b98de39146e380e9150618cc4808579016a00546f485c12b4638240b3819b1c4e5054767419b82360264a6c849b0fb60a143fe819a98df240405a80151bd2197c33381811837075c9a5810b01fa28b425c4a83816a171448048238c0a208a08fc11f265524deb9a92d0920324dc3d38900926f181449b882294bb00546f486e90cd21bdc370876106b6537c1ee83d125c256c473a8ead07023af47138e09142f0d941a08a82926f1e94480c5a51d9d23ce1ad8144919f06c4637482182d20cfc65b83531042213a455c6c70c6920760c08551a89e075a08bc283002a37a408b8da7193e1544713481b88fe269a08bc1bd022d15460d881178ef23ab205acecf1da200546f48117016a1544b6c8ecd0b9e39142dbc18127bd) (q (ReplayFast.packedGroup 6 0x2e409c8f1a93eb07c48eb49ef8042283c4ec828513ce51744e1805f80420a144f38a0900be55a44c749c9827224f2442c40903e247ba270ca1114621c04010871508c61d8c03f80450086012404089e109c251744e9836107b627244428f8b1e36367c28285072fb1272603f80830aee16acbd74885942228c4270945d07b6020403f836113a6011402488851392011402496a708ca17d49294885942228c4270945d07b6020403f836113a627bc2328045110a17bc83d49ef808a01244e4c88520f125564aa8020938f27c414289e092ff013c9f8495593c20a14a2e89f0929f2554142894e92e31b54470495b8b6223b24a1c451092520461d193be8f9718049cb47b38a9a1c645f84783a0923d7c0d9910c8f035064a01405f872e017a3afd15b06164602010c0210f3a25fa2ffd04b2eb2443a28cd1a72e7a412a02ec3a500b90f661c681912c050086010851907b117ee78e9041035e40a22fcc17320f916de5198a1500fe020c3d487790aee14044a180452149146628c89708a3727ac0cb89dc8a3300844ad879b09c327840cb89f0892f09b44c2447793b6065c4f443e58e2e4db2010c02112fd0f7e1cf805c80430084040807f28ba0d843cd80450092020c3d085770b8a169450883db2d4d008635483c304b201fc03e80810106268c68a802087b727844e9834914610f664f18a151466065c4fa43cf940616c4503426f93aa27242d889c680c322ec1c3826e80bf0b4cb90405d849e1a1cb3a400980ba00340058009000e017c18581bf00c255721b3d4c529fe53a218ec2a305950abe043808b2bee4b4212bd315290608520cdc0ed092d0656a5e811d2da9061e0b392f081cb51cc55440cb84f250aa05bc309211901ae39184e080d316ac7f785a480cf00040338dfd00d2383407c83eb1c0101a6034800100ce37f403580b708fe52c414185aa816f019c70840698002019c6fe806b002a0fec33386570bf638340768dbb2dc617cc245406780ce01a42fd806b00d202dc4d3847f25d6032c04e40b7830e01a405b86cb1df102de0338187032a02dc034806b01ca027432b8669052a1bdc370819b065e35520cdd6e303021344439419587c6019a0c3c28300d61f6c03440b787d2019a04ece8f01d6373a034c06700d603940348187013a02dc00a83fb0dea19a437b865701365b8c09897f7079e0f6c4f7837b0349061e00a83fb0cce195c24596e31dc603b46e7409d80ce01ac07286670dea0274a589507050616ac9a085a8813b0274065c3eb00cd0276034806700d6010c07286e90cbe199c37a86f70dde1814370809d00aa027c04d92eb02620a0c07180cb0b4a075c9a58587031205640a7d3db0969032e00a83fb0dd2197c33386570c0a181c4f785ed0bc2069412b84b5084e023c1cb950880d301ac03380690196039401686570cce00541fd80cd091606042f981d68197060437b86090dc2026c0a4809d26260f7c196406980ce01ac034809b016f0f9404ed6671b8603b47454069abea019c03580e50cd200b41ed83e51215019e035800100ce01a40728609013a02dc72480ed01f236fc71d809b11064c4c3af8c9e816f01ac04e80010fda393a04ec06b0002027405b809b1b7e03ac0c340b7813a0004035802d0422393a04ec0011c3201ac07286690dee392407680f91b7e38ec42a92eb284a38e41418e4107020274721834106ca32d204dc0430c12181c065406b80d603c404d814f032a57cc0f6819b1d1238040788e8d0a2e000471d80e52cc203c400a83fb1aa62a9405b967c8337065436580012cd106560ca806a829f01ac0a7819581e6000472480f107d63a2a0a7c19500d603c40738dc30942053c0c4844501361ba437a84a50a8615ba0cac3eb029f01ac07880011c7600040a7409b80d6000404d81950bee17a4727419581e600042fc8e4881371ba437a809b0b7a14f204dc06b013603c400085fb030f38ec0a7c6cb1ca9026e04d806b01e6000432f86671c923b8c2f084b4813701ac07986050c0e07b4b748ee880d701ac6d480011b2e026c6c780eb0335026e0008d9709420aba035cd9301363644089814f0a3600541f7806a829f026c0008d971b6a053c6c781951b5603e46ce88551b36061c18e85e11b61061e6c88d93002a0fec37b86e1030e0624aad8da113ca3664198830918c10c760008d9701ca075a0cacdb5029e12946c7409b9b26065404d8d8f029f03b40758dab029e367204dc0011b2e026c157cdab01f2066e1f58d9c832b06546d580f91b3a00041f58d96832b00046cb819b032a105c32f86670b5a12fa0cdc01507de364c4418d95023601aa0cac5b71b690006077819b000259040a7c6cb1b6d026e2508da90a3612946da4001833603dc07286690dee182437080432626000460d94251cca015404f88551d6239e404d81951c560e040a7811f055e0ccc6f78ebf06160d9458a41958c124c4c73295bd1bde218c131880c829f03dc0008e0d0336306c42a8e79284a3ac407286690dee38ac1c081b1013a285c75f409d813e0aba04dc0f7000218240cd93131cca306c42a8e7903b60154021809f26560444a12806700d2039440888170fd20274706950b01360cfc75f83cd1d4102767588043119e047cb218def061604ea04dc06901ca0d04a85406b80ce01ac18e400181d2066c00086cb1ba5) (ReplayFast.packedGroup 6 0xf9c35988e910f2183c03ec0b7249a0c2c8414047803a01f4023808104c60b1c0f882e723a101260108a2b0f4a28cc37f87a7145e19d400e89b70d26011402383cf065626741a289e3058e1c6caa940438ef2461a010c97900861e9403f802113a20e94343967504a627b4024838912790126024897900861e9403f83a50d0e59d412989ed0762289c1e68ba90cea5c84162802113a21a64481953310b1010e03f8979041201241e6804312f201fc16387a51751010e4bc802100fe010c3d289d0808701fc4bc804304131e944cc4043879a25e403f820900fa007404082e7008e07c43d28043126a472a021c979008e1e940218f65008a413c1c2839907c613840dc915884131e94513407f804225e41e68049003a01fc03e8043008e020439a826f06c2082417383db073211dc5128995139a0b1c1a49217239209b47bc4477879a012437f8477092e0b1caa28984892f020403f873506c2010c02389cf132e07c41a491d304d63d9a23bc3cd00921e1c48b88bf07661c54a9c89cf0692501a104c26f050a01241d9802112f21a1c1d297212cea0b1412982092a7227a2137c979129e0e6423b868704dd11de4a7897900921a64010871501020f3404187350c7e0e6423b807d003a0b9c28289db0086011c37f867523a2554c7c2922b060a125a282c3cd13b911de1e689dd12f20b141818049058e2622104c715079a01244f589cf07be0e2449c402192f20f340248699008a011c1d183cf04120cac1a280210e2a0f6c4ee89db13121bfc33a82c72aa50f6e1e6804907660a144f5898b2f7627a2010c97904120f3c01080490d3226644ef89ed140e5f8a1ecc11d25850f361e687a708ee0f644e985050f4e0f6c024893f07960f8c7b483b313c10f6e3d587a708ee0f644e983cd07b614160f88a2887b71e9c23b83d900fe011c040836107b6474a23bc7a7079a011402383850f5628c423b89d3023a4b0c4e344e1809224a4a7a893c88ef0bf4a1043df85da09221ecc049079a091434c820913c248744f843cd879a010c02387a711f2266a1e6c7a713360f343d58a30879b010c02383cd11ee27c21e6c715070a012412482ed0742274a024c01d13661e9c02483cd003a26cc4d78691079e260c1ef839d07b10f7e00e89b300920f3c4c189af0d220f3408e8045008e4b0c1ecc9a12fc626921e7c045008e0e9c4da9720879b047400e89b3008a011c1c292c31342269414280211361012600e89b300921e9c4d74049803a01244d54303874a5c82024c01d133e00744d989ad0cea1a443568707008a010c023808101060c0c4c183a505260b143d289b10c7e012438a9553016f0c1405b4303803a26cc4d681f10f4a012600e89ad0cea1ab438386010ec6011402380490102020c4d8863f0e2a54d4307905f23e22334282830284df094cb3a4209808a011c08e8395258506a63d685aa80bf2464468836a80bb1a443594021808a011c408401f809e31ba00ec9790f4a00740d4801f00ba266200fc1a9003a0f3401087630e2a01744c7898d132a1c0400f899309d6017c4c2811d07465eb42d082e90a02280202fc05d131e007c4c984eb004226243d4834900bd06a600e83cd0086011c4fe899b049e1a24422401d803a28c44aa89d313c255a4514401f8d0a010c02484550b3e124a00ec3cd003a289c4fc8a09003e2734010807f00fa020404189db08ee0d2412c83bd25fe286c3d484eb00bf4d84a17401fa8ba11da00ec0210efe0f7c00e801f00be06a42d6820913825fb43d4826e84131bfc01087150cfa011402180470102020c3d3832b041218fc1a286912a6a554c13382691f3506a601083df003a007c02f87a900421404a0581a904131e9ca2e851a80bf1bfc022804713ee270c08e87a70a3e0cac2d08a0d079e0d146d6401f803a0f7c0228047003e5f0409c805f13b1007e496801d0f5207c417e83df00fe02041b0807f008a011c04185770a02416c8f2830723b500761ef80210732007c00e8929050a249a00fc39907460f7c01081f1003d06a63d389ce803b0e641d183df0042007400fc9bf050a26f200ec39907be0204041801d13ce04e41048045008e417a00ec021050a275c1cc83850dfe1a1427083d90ef2010c00f801d008e01242498f7108aa06cc0d4911687b3011402383d91392280a270c2ed0dfe19f409c88d287bf01140238a0f13f61c141ef89d103e213841cc893d13da04e41ec8a1f1393167c82e44e187be27442708935871a24f2270ca0f008a011c4e4905287bf0084022801f003a011c1d1945d0a3e24f419589ed0352287c1c589df07a20ebc0c89136879b0084022804709c227bc1ef840900ba24d44cc89df13ea51741d189ed06560ebc1e68a07871624f21e6c043008e01248f0925b1f260f3490f49f593a209d449e493580ba27bc204807f008a011c0248081126a26240cb898b28ba0e641b08985069241e48eb830b248924d64f78021126a27d44de8275124d27d620480430092020404187a7074618fc4fa89dc926b27bc2048021008601240408083032e24d4a2e87a7074627ac31f89f4926b27bc0cb8409004201fc02180490102020c1b08935137e0e643d3863f139e27d634891271f4209ac9334935808e01241a489f487bf13844f7807f0102289c4ed847728ba0f7c1b089cd132a0d2449a80450086))) (q (ReplayFast.packedGroup 6 0x2b62617c139071a02e48458a0d1f31209e5518d291a5630e41c6882698372b4c56e8a8b03e20d2438d873f0a02152498c8aba981725546a6467f848a19fa5edc79b0f4a2ec25e3c3bd255d2bbe3cd8b3e95275ddc56e459d8b3e1e6c5b1859d15252b0644d949c95271e6c3d28a931a8129763d4879b0f4a350452e8a938f4e2e845b98bb12eee2eb252ec79b16c61e6c28f8b2694670234a224a31847208fc1984a2f98f6325c3848d448d2b1a543488c529457110c1fa84109453165c0928148944f2f6c1d783b31815044e08996728c27041c13e96c10c2518b6027862d085e4fba512c7150b621e12464c3812a2e1bdc17c867a8fe717640d7974c8c8b192432297b88faf5bec23287d68f1b18c42d8941e8f1318c42d8979e8c9b088c3f946438e4218c445c85b10ec613ac2bd86490c9a1e346a389148c6316c448d87890b62246c99194990c8628943d3891b0b621e24464871f0c61190e3d385b11236190c4648cde944b1e9c512436f85de06441b74a258b62246ca4f88c919cd18c63188cca943f298c53e95271525190e34a86428f9b4a8c3e64a1ba57a5baa50bc44709c91cfe37f95610e7d28562ea97790d61284696b84b8941f0b1cb64445388a60fe2506c0d101a600b4a4a4a09807600fc020803d20ba3c542429056940f1d0c0ca49af81420682431c2f913a10db636d836c8be305a419e89af2de24b9a0c3c0f5030d047e0788223274217c2009c8630616205c3f48012803b007408f41a7803a069a501c01d296527f600e942888c3007423049fb803a59b233dc01d0cf527e600e933493ef007464749f5803a5e824f8c01d28ed27be00e97888953007425442f5803a0bd225ec01d0979097e00e825e8e8f00743a349ed803a55f24f5c01d29f527a600e94ec93cf0074a3649e3803a4f524f0c01d27a5277e00e936a93bb00749e449db803a4f5a4ecc01d2731115e00e845693af007494f49d5803a3d02489c01d1225274e00e92a093a300749a149cf803a4cda4e6c01d265518de00e86369393007497449c7803a4b6a01cc01d0071024600e809093871dbc3b681a49383088c11591fc937f09ac1338f6c937b0a6412a8253034126de61783b3076232ca4dacca112b223fa4d9c01d0de60be417b82530cf526c600e844526ed26be0b48150817f025407387d10fba223c05f80d9058e13324d6c5cb26c1077621a81dc935719f486b41878236061a43ec05310f920861128820934b1be498149a1807e31222edd48d0bb50b5634182d4933f19f470449838d3a260a4c0c66d1301147608e851c896302b4258499d8de206522c9c76f1911066e026819a848f111c2c94061848e01824cdc17b03ad26660bd96ac8a1b1c14286401382ca004a494c1151251265e215970c81631174058400984da00223abc2210ead13de27b97fc905717144154881878222020e7c3c1039d265608e944285570474155432d823a0cb2199c11d06650cbe08e832e8e2304743884993823a579a4c7c2e1072e581a4c6c0012cc91ef608e87bc93170474b2349898c524b924c2c7171581260e228976690831a0442049818cba503a36bc7030dad25e63988ede92d3047457749678e12529239bc7650e6d2566381954a92ab1bfca9a492d8e0655120d5c667035521c602093528dfb0474a9b41cf849e4dc205ed4e70ba24e540e7407f8456569a009c1130275001e23288710fa202f4003801300fd1b46368862327b51b4608e833486431c24a5a4249803a5e349b3402b80aa016c25b89810056172402d805508b612e434e868d111224e403a802512ce257c4a3896f0e3e352c48c88d12a8e2564248897d06421bf43689799070a09244ab839f25a10c8622d805500b624e425c868d0d3a25bc6a5891911a2551c4ac848b07f64ea419089688057015402d84b70b5a4acc0158955125a25f24aac96112b201dc03d873512ba15dc28087012c6e5ccc9be494f8e161df249fc8ed277a4f92015c05b00aa114449c848b005601ec208493d8e1601dc02d805700f61b7c37197f49273195432d84b8926b1024942431d8446500418e492f850a254a496c7a512e91d2e02d805709ea1d2a3e6c4d327da12dc3e68be68963007412e84b083b7076c1b344ab896612ac3384929836a59ca198c11d0661249e294945090a700f407a8852921f243c2808b930a8e2df2487cb6916ca15345b7487f84d606dc2f8435d803a0d7220cc03b125d035e3ef887f01ae004c20c490382de0c241a7486b8076039c3dc43b582a221ac1da48f98142161c0d148f78112021c31e48e98e8a1d441fe48d3807a00ec7894195830a065243cc01d2f1a1eda408c0a7121d16de15282a3241916867fa8fed0542401228dc2d329060ae491487b48a0b00743798457269d00861758349004113860b5816924a9125e00e86ed0df24b1cbfe803888ef2e5c59983af169102060d780808163096c07080b087b71a1c1e7c29305320f360f093e086070f44a42426f803a015c9d1420981da036a05bc33d2a19020e3d38d4c810300ec077843680ff010423284312825012632a86650535011e7fc9231054e47ea00ec01d12f101160dc81ad1e790086383947e803b1e6c01087a5003a0e8c2db401d804228ac3d28a330dfe1e9c5178675003a26dc3498081010618fc022804913aa011c4ce8303058a) (q (ReplayFast.packedGroup 6 0x307a63fc76b0eda172263dc6570cce123a637cf5f036e4432630c6ab0789314e6299219044e4772629c2290456473a627c86d189e088c8ff4c4fa43621b6112822b23f521968b68225230d204e183830b23a9033e30d80ce8fd707349ca80d8853b08a414e415184520cf4680884910961fbc409886d02a10e3e0da974b06ca1fac432838e989b059419e80b72de20d3a4d6c4eb13592c0659583b316012da6a398b68989751cc69e4c4999423244650936d18f12e0e5c18b208f1b13ac3c649058bf606f44824c2f8e6214fa616d32311da4e6a431c3bd2846164cace8862984f06d40db8f128bf73d5c2fd464d85461932610c097012a3f2a003c431000d306e1428ad8956716c45594c0b89d616c4322946897e7041c9f54bed884622225f2cbe517ee294c1d78a3a97d728dc1d68a3a97cb0bc451e45058dee14125f1d4610f0d2f8609094aa979b05ac28b855c834f01540d34bbb83c207f25dbc17102ea05dc81f4b978cc219ac25c40ad814e02b415f4b8d807a58ea5c1cb3906922ea25c0c08b18992dde6a5946f26e92dd62a38d4b0b664ad25a4c5471a9616cc6bc4a158d2216cc50a4b11a056441c0dc8f42951b467484981ad22890bee01782fa86db0db457341e783ce0862542ca8515460ebc5464abd82de05cc80a48278efe2bbc4134a15898a2852413c82717d92ad655a85b515792bbe57785b10b662f8a577cbf30b5e2faa549c03302912976390871d0e3e331a4cfc3ad076232f24acc1b3035e410a24dc33d093525563ce85c8923b291cb938b488e7b19f439e8b9691af114446ac6a3097123361d8952a85f700b417d489d9182175a44cc2eb0e4251a2421c0590466024241dc5b1068e24549b4407f82e601fa126c88b11661efc12641e383c6080a413c5b517c91fce0809409077a06923e4c7c90b6216cc63f47c9990e16d4640473f992a32342d78c848e7b2ddc5c147238e0a183a38bc38707162a041d78a6c8e0f2bc41c38d7e8daf289c62f468d96720ecc585467d8cfa2e342d78b808cfb16cc2d88b74873b2c4c1d98afa86db0db41ce459d808200fc01d8f6a8aff15fc6878cd7075a313a2bfc57f185a0ecc657457f87620ebc610457d95fe14361d78b1089df0a8457e44ed83221e3220ec03704c10f7e047808b0add0e765e683ad17750db61d883af176d0d1e95688b30322457c2be865106d90c4e08e82f1073a1072187c38907bd09362268677098a1fcc2bf424b85e607fa00dc2eb0e421d8c48b8915107a23d4956830f062613b4277931b068e092c126801a8a1700bc043821488c3117c2304405880a338a236c70d023a022c11b96d5065d008657787a90f4a142c1cc879b1a8200842ce95af164e2dcc5d88a5328ba1e9c280871b16222eb45ea8ba717422fc444c846c8a171e6c2ce8b8c88db5e945c0431184a64b1212ecce5197a131466b408395962b642628aa280d70d2438d873c80431e943cd806b1a921ea4035879b010616746bd802119b60d24343825305fa0e6456985a3123a04e43be907f0dca0c0a041c79b00d635ec0108cdb0e360bac381859d1ad21d9434382530ed21ea46a4850115a613ac09c850b25de225cb818d7680d70084343825305fa16743cd87690e0e020c6b794e119d20bac12e8d5109d61e9c188932f05a6316c977806b1b050c465d4867509d60bac38381eb06224bbc6c143118c021c8caa7425d8f3634b43cd859d1ade1134343825307323544236889d194e1432041c0210f36020c12e87a719c9097612e81eb0f362a2c38386750c1e235444f8cc50f361674669870709d604e433e425d8f362a2c2ce8cd30e0e263c9978ce5058a0b4c6628675184e13ac09c86930f52140428586b311a22272041c7070c02008417e879b04ba1d9404181eb131e0c446a68ca309d6256444b867d8a161ea42804311a65e0b14343839904a60a6c2ce879b0c661da418886e50efa1ea4aa885a30d1a5462188d32f07aa5212041c71b0692255401083110f36020a188c25d0eca0d2417587070c020bf43cd84eb12b220ec18887a71945097638d834904ba07ac2ce879b0f4e19f212ec59d0f36263c9978d6d058a0b4cbb88c4a804316743cd86d704ba35a46b78ac3071a008233ec9551ad9097636b879b04ba0bac33e8d7b06921c6c3cd839915a60e3456982fd1a9204e46ad8de32baa3a5a33ec7070c0209743b2867d09d61ea438b850106921c6cbec47178dae097417582fd0f362b74653838d133d19f636b81f104ba1e6c6a883490e361e9c605425d8f3609742758cc484bb09743cd8cc484bb1b5c3cd83990f52336c0f88ce90e121d9417e86330ed2140433e8ce10e2e32f43428a8b071a1144977859304ba5e94101856d23c91c5e20493e70c2119f633e81f10c021c2438b88bb0e7e233446a87c9113e4eaa36bc79b15f1008645d88d710860084669459d8f4a0e642ce87a714ba0bf43cd86d704a61a1c48e877d0dca508ca4283d5265e4b140f583352cfe209c5698ad915ba2a2c1a4871b12a9209e5b981391f7a41c483382a316211b5e3d287a714ba1e6c4138ab11a9235345f08d51071a1b5c1a48cc4904f1e943d4879b1a820e642ce87a714ba0bf457c882704b2508c48e86e50efa196c3398d611835209e17e8827257258446b08ad315b228dc33e96b0904f209c6178ad31526) (ReplayFast.packedGroup 6 0x38ca1c9cab315960e4c55d4ab3956a0e4c5594fd781ea03a47fb4fcba4e2454c0d891be9d9b3f2c766904b036240d2766cfcb03763b327e5d08b232206b489e4fc782e6059c8704fc190b650ac1c14d61867a35827a7c26704d63d3a7dec4511272122a7dac9af18e13ece1bb83c49423235c5084fa3901a31c27d0c16d20fd35be17a83a9188635ba35ac69114ba54b435a4f9b8cea19e45784f9387162bda7c5ce911d1e0652125c24b04093c3e7de8f0f03663f527c2c02f03ca242a5f3c85b28560dfa508c45117ce284424a4f71820250227b6d5ff2a1d3d464ec959e865302840d2832903413c8e686838919253c6678c91c09e1b499c2328f9a992b2ba41c58b4081cf32540734f019eaa3c04796864d1ea13a5e74b81af035a3c6a6c1cd8320623c348854d839b063c340d78f229b07360c8234ed5802a4e7c673842b1da93dae05089af2c12068a1b9c0a106e606827b4c1bb21411076239841d08213d9e06389cd1ebd3d960f282149ebf1a2413f8670808b01149554c9581ea32527aec0552a46027c4e64ca79fae329c8a34f4da06e06fc7a64ca7854e448235cc6b9194d3d5e1848c4c9e4348e479080eb20153c8679092389e8706c40d6908c9e8306bc7d2457580f601dc2ba4ed1819a0a44b604821a2fa431c7f2916d230e0a8c4104287850e5b5a710c7a50b5518beaf482968bff38842ff45b7ac3a37ba2d0c5b70b423b4491742ad895e0ab43174f3982924c1401692d10655086610c96ae835756ac0d584ba9e4f46d485081b91f491246228868509213c8687b9253241e402c73ac1690c9939ce7398e751f3206bc89e4e75836239d278cd0ad03723eaa743cf0722f936367438d8c9d37013c87a4d959b2a3c8481b40459d3601140d78f189e4306e47a64f15a28242340d98f9a9e272b941638afc9e1b06b40dc8f469af335e47de4f079f0606e48384edf8cae199c245432b8cae199c249424b865e092c1954ed3a36a49a40de8fa498ef19a463b4ed1854e47e2767c5870b4d273637b86f513993b360da910e9d970bd41974ec980f601dc2b7464d867e1932761c91d22793afe1e587949d3b1e8474e4c97809e325a75ec2f306613ab66278ce30f893a763ce856c9c434f1c81a81af1e4d309e71096a8920b062c1b045fb920a17ec6138f3920413a6e02290249d2f3cfc0dc90269d0f5bfc7cd81b9211932d61c48cb49cf3023ca7b4dd78b8a169a6cac1ad035e3ca26c8d3b71b2e375c6c881ad1b2939d60de8f4a9ce746447b081b7221d39b679b81b9203d0306060930a9cc35b0413f92ed019916de2db85a09c8b577418a4e43a0da06d48944e1583723e8a704c0c7019201c26f4c173261d378e01793e08537195c334829a9b773d740db910a9b5309e414486709b4f195c33482989b4347047d581bd24e5367e03880cc9b3b421c0d691389b37470493981bb2159364e32d94549b1f1954bda4c719b1e31c48254d8fae3e06f40dd8f2698e331c47b04d8da32641340df8f629aff46d46bf914a99af47048aa81ad2159059666b81649b171dacba0428da09a3d8c0d9911084f709ec1464d8383663d726bfc1ad214135ee34484909af306e47874bf18cea1bfcab08bf09aef274425c4d6f85f200e226dc28f09b50bee17d86fa9ad305b40b990828ebf1d7c81c903f060a4102185cd690616421c18491e29ad30c2c183830520b135860b9935a8617476483d830b248d353601e804100763c8268ad3e1026a345235bc6b71a99325e0298c969ab708ac113905082cb059480a8169207d007e115801e9aab087c10d8c4e9a031fac90d87eb1a013546028804f21751ade07a86b69a9b1adc07c80f11eb9352601e803f00763c526a3c43b277535166a2924f21d60cfc9044d459a8a437c19d90d29a8b0cf41a091fc9a7b0cf41a0916496b300f40209096898f08ac11191648987131c2618b58939b04c44e64ce1809e3382673c04101ee339a671c04f19c51ae607a86b89a5b0cec85d4ca7994e1ae23a9c0f50ea5335e0b68cd69a57059c9c981cc9a1f089c115915a994f03e465347eb844e08ac68791de812b025498587eb10120b1caed4d29a46a10ac91b4d019a1e3402690c1e30406345630486fa9a1f0cd46274d0184524742673c431273d32ce1148309196521ae43587d92759338e029805121a13386028804d1f8108be02c822f0121337e66f90cb061643723afc75f060e0c248ae4cdf860e0c2486645f9976e17e20b2c16f02da059485f4cdb83f60d5c19546b78d6e03bc07b8f7e8d6f3d4c079917881cf1adc7ed80e71ea503b666d8cdf01e603b47804cdf9eba039c7f04cdb81de03dc0748f0c99af05cc0b3901699a7015407d80908d734c3497e8ff08d6f03bc0748f068c831ae432086b6999741841538fb4998f1a441b58a5d1b15250e4a184e4998b037c0874abd82d22af265ec22b1965323e0b68c8e996705bcb698354995f51c41654ca781d63f82651c02f03fd079e0f392cf0665327e94b85d32535325e0268fc6992b03ac0788f0099230d6c3d84c8f82e205948624ac382ce05d480e487785420a947d947c9820e13922f8c53502c1103608d85f088171a0469043938b6616bc561400d82da10341c987e9001a21dc205473f8f921cfa646c17f0ae932261e283ec990f10f425a4c858082504a640c3af0762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36861188f6495b71a743d587a70eda2a2463881212f7e1b046d04a89952a2a2456d4f9d82421b0cbdf4c31a4f649e42e9919c982b4e2c5a8473b8e2a562439d46138eda164427186630c261ffa534ca69182a30c266dccdb175d3db6a8080a1279d3c2eb0888bd18e13c165ba8a428f771a443dd4e6da96e285a72bc45b0b2d13867e384e1218d381e93691910b9e49c22e6d26d2322174c93444e389c6381c2e785d12521138e8dc91bf0b9a46d226fc4e309be0242722c5d31f49381e94a85d32531184e3098d929af30484bdf4d758eda4d5a0fcc1f90e19346e7d388bd229d34668df81bd1f9604a47d44cf18d7a186a523ca471a192f3635e8bcc96e72ec45a98b3f032e2dca56ec68326892a2e5458adc95fb2c0c57e819715fd336ea1c8b5094d72e2c5a88a6b1679317662e93911a3512ee97580d1134e029425d4c1b98362ea266ace6d218d306e5488c1b150d31de6bc8fe495132a2456f4a47948e35d25f7cbef187330e415082a51e0930e668c8f0a97df21dc0d982a385460a841528fcc85473f4c151911a90ef21dc83282a31f75267e61c899f19e12ef6184826917792a2e5458ab0952f33541a48c9295172a5c0cb8a8a979b1b0c33840cf820e033a561c449088a1b3a55acab522fa03c47b04ab581ea03bc7c14ab3830a110252cc01508563b72140c65f0cae18241408cbb0d9d291e1428cd49437005402080671c22013c0b4811b2f01283e02a805b096d259e1d88b0a91c71a04bcb47558f561d522f2c2a50bc921e601797e08eab02dc3d28baa8e170bac4b344a18b622e1a1b9c01507f63abc72a8ee91b6e38d43aa8e1683e71c2c2bb40b787c202da06ad18922de0cec8cf40b78d5a0dcc05b87790cbe0f2c06a87b12aee169206ac3dd06e61ba437b83cb0d5a02dc3bc80d5141e12843708605246607cc1f18e552db235a475786f50c1214443ce85a50b565c6c63d92c71dfa1f9c05088790222359c4ce833101f650249758d01053e098c471804f1c0e38342e8847691c7000400a80410f721f0c3f788372bfa0b2c70044a1a466233c63d85aa81ab0f8c05b877906e6283cb6c86ad11c61ba406a844523361bd42d5971b08c6150c2508a1a8a1b14341d98afe94373a5472a8db71bf2374c50d948a948b109446b4a3f9726523468f4a1b900e20243ec938f1fb50dce1b980b70d5a1de43f8cbef0f611d3e8db81ad2299035e47e80d70fe9127e08d95fc86e702dc3bc85ab0b4a1154395874f09ea1db424f8565256217043f883fd06e65b940d08411014e547425d449f816e1de42d58a0f2e3616943b6847d0e9e1cac27a87f12e820ff43db849f1349283e05b877913674ac42d240b7a56626cc05b4a07949e294c51e8285147502de05b8bef07c61ab43d883a3073252f40d28cd7149e291451c8a411436294c51e870105da13ac348871528d126ce05b86ad276102de3ac8ef925661d642b3872b016e1e7401587a507c61d3c3ae851114a226cc5038cd7014255ac4f08a4a940f3becb6a49b39fc2294207bc6f71365001e0798006817b03dc05e41dd8ba607722fcc16d0bf10a760b7829c940710bc5e6450d875a1432500c679141d240e1148902856702a415949ef82063db24cece450175211632f8c768f930e8466d466b82da2b0a296c6eb133913de02a8a0288b3116427b431d80a20c72240c24f108904fe01e813e88e31bfc500441981de10620d3c76d13dd02de05b85671a823be205bc0b707c61d3c95987a50e56069c291965914a2292c2ff9523040337d45598e50834f4acc2b380b7034e087c25084a50f3a0f8c1e58d410eba1cac39a85430de213e40ca9523040252a42ff42019436120205bcab50ace35041f183cb0f4a1cac2b286ad040202dc08387c91cae11c2240d241238643ec92b927d01ea3582238c48108e2041c528852d0ede0e5c68796b3093e4c7c7e0452d88e20ca466b42018ace14b4335820102b502de95985671a8252443ae872b0a2202dc52c83e30f3a159c6a08f19147d02de2b28a07016d286e5228a530b62291a05bc5110eba159c6a08463079602dc50d4ab58ace350495987a50aca1ab425184991f3a041c3e484811cae2ad43b78d0e9caf3a9ca5e4ab587c6343c0d28a51156a395a7cec3e30ace35043ae872b0a223e747f0ca591e313e763d28a509f1706bc6d843738df60ff41b94a4b8fe2069251fca53148a291c2d88a3f14a629045228a4b0d221c749994d0fad82343a753c3a1126d3a6e029804d2011384e0298e9a8cd7198433584be94b31cd40c29659297a051c17e81111f1606547098ea702d2054c11596f106a9281e0c28147006a10441958a070cb219ac2494a5794c629641428a569a831d647ce47e1854a036a3efcb930bb6350206dc0eb01b61f8416540b79f5643f480890ad24b249fc3ef80b694373e0c86d90711fea286c47e40bb8cce02ea3f8c76f28e91f7e3f887f5271e1f7c7edd78f058e4eb27afc33d0676435268cc2a31ee9343e7af92d097f711440384aef8d565edc44448cb9196183a413c82715de2fea674c759291d316e6879159045245c2159c2b325e926de4db8c5b1a320eb46744c5b936e316a70ace152139359e14592d9010e07fa666d67f2dc64bac2288b8e95970a146664abb8c0e1814333865f1acd1866b71861925d52ad66fa8ab3835a) (ReplayFast.packedGroup 6 0x54547d1420f841e28da12fc19f07da0b6416b93fd28ba218cbaa868b00e258440c69338841f51ac52941e981da004c06784e30b9a0b741f68c310b1e1db4107832905ae1aac17f8fa303d2048444492a304bd0bfead682ff17ca0cbc196812127f607fa194cc152b060db216ec0cf0eda03b43d884e30b1a0ddc0768013019e138c2c6858f0eda0f1435587b114a207a444492a304be04b4662425f935e5efc24a868a83d3548c053945918e104065438a91075e2b62067c0ed019e1ec41f6845b00264d1c08085910df213f4a9887470ae606349fe961103420cb4086c02f1975040606783ed01da004c086849d0b1a16b416296b30982040452881e9041e19044728911176615c46a58b2e841f1f2c5d641e98a8a497a080c19f033a218cace81010d15043624e84a30b1a16b43d883ed021a0b14260876d0ae60b9c5c09755046a521c19681451f46293435a8a5283b319e453240cf87aa033a080c03908f2114a067c0ed08b6004c06787b1077a04042c886f909fa54c40d0802f19760cb41074101802603b426083ab0b5a2eac7cd8d10819f03b43d88735268e116c00983c51f66067c0808995065a4884067960b1c0e12f4a8a81d9010a04a4a048a511a3220840de85cf1f4d033e0098fb302020cb491083c5132a0de40cf80ed0f624d1c3b6858d094a128c64f80cf01ce54540b1825e82030f141bc819f1f6603b43d8934708b6004c16e960b0b2212f4a989611088e55340c681e90a6608cc421821b0202187425f42dd878a0de40ce819f1f661ec41d584c10eda16342518989093a033c33994872c2231c456b8cc715bd083eb088fb514a101266758cb50f920ec4604401381da0ca400984e30b1e30c43d883ed05a60b7416f876d087201243448d7b091609e422192ef273901263d8874d0eda1d041fe858d2812163ca838c5d033e50b4ace820f0072012425c89c7084656e221cc3ed05a65d54a428c5d1861004e07683290f620fb43b6801308aa1a2421c85912a6228ac223939d092609e4977443981da0ca41f6801308aa1db421c47c9996a317a21cc689268e128c26893272f7e2764090818c80271ec41f682d305be098c3b68a331a064e0c50b845b293610e4a9897552a2a1644a428c71094609dca43887b2d3a004a194c0ed06521f24271876d232a16343d88fb319891f2607683290f620f54271858d0f9258443b68e4505260c6c6624e4581da0ca43d884e30b1a1f24090876d06ee26ba3e4c0ed06521ec4271858d0eda1f241bbc377198b319c64fc74d0e821bea3e4d3470652138cb728ed30caa03b43d8858d0b1e0f543b6818d1c8a0f146628c9f1d960cbc3e480a72eaa271c25c4e45adca19543d896e3135e541c25c80891c893b4e076832909c6163c1ea876d1da6067497989bd0d46541ca5b8c669da73b4c79ac299049e0f12769d6e50f625b8c4d79507014200cc04480871d964f843da84b91c8b5b2c1fe874d18cd27dea268ad6865339141ea80ed0f621a2422a89f70b1a13f4a9889bd088e041c1948f6b2b6e1a8ca9e49f78eda391434484550b22128c4fb9195078939160768d03146654546388a509a232ecc02fc05f2645340e083950699fb03b43d846a181121a8252eca5d0f09317660a8c5c85ff4e9c17f47cb96720ebc5a642ff8ec62bdc7228c6d1a06344467e871f1a9613a42a381f1122e1f2c17f91da9c8b0e1c5924d81898a2c0268dc63518cd30eea668c3b04d639147b04c9f8526319c3a0820e98773e9c1358c9e937f30ec4df94cb290126fe4df85d31e9d327ea65917a98cf327c8e0420f8e9a08e41074c498d0a10442494c4196e616b452e84df1232245c46888bf0c822ea46248b388d6b3e6c35a4c3f9f1a3cd419f8f76987730ec7c0826d239930ee13582671edd03a661d80f501d23fca61dd17b01d63f8a432d22d23d62194133925c96cb49ec2e7919c802747b492f90ef241a004c84949eb873a289c6334865a1da482c92e9091002647aa420c5b316ca1c3c5be464d8c9a153c2a38c408c9b30fc2a68c3a89bf1a543c5425fa47e496490a90110c9a43f2076c4df2692210426f825f269217344e9818f117a36046388ed31e165964b8a951505fa51744b484e1010a1b140319409086a174c670916d10ca03b47b090c7230e0cfcae846c59a3606f48dc425f89aa137c4e9819d0eda1b1412f845b17991b1626f89d313d612949a4869d0f5612740ea8d811e160aac4b486c72fae1cca0eac259077a075226fc6c509be210235fc6bf2b3d137e7e384df0d8a1a04bb684551fc220347e64fe189be1b1422a82e11f993f6e0dd90a49f9b1a0424596e515135afc47146c58d8a3f1c5448adb9d9a283473946c589be138c3b6858f0d8a565445e8ada95131e9c3d58a888d8b137c7e688bd1fb631c4b8a81210eda1a74bdf86c519113f6e1e2969d18613f3626f87ab09c61e9c1708d810d06163c3b6869d10ea5b94bdf812118e25b8c25c96e90c3e3e7638883fc9b031e9c52844df89aa36021acc35906ae137a6c0cf9d0eda116c34e859709fa360436181a69b031bac37c84dd09b23604236809106b23f326c0c7a702963b345284a819b022a027e9c43f08720fe27cec7ab09ba541c34e876d1f3a31c45034fcd878a5642230c32d2a761be4230859693e719c4b6089f29f8f1a7422d868313a9)) (q (ReplayFast.packedGroup 6 0x2569708359192101c60388e0680df004c00f822f09c62f84703806f00e303b4271812107a20f543f984e1156a04344e1867d034654148df900f015e2f340de8095149901be037959114665452037d2e119220d5c26c84dd2601007e009822f003e31c4076839321f646fc94c90ab02ce4c2c40388090fde1f9447e854700dd007e11784e31c0e004c681847b020e007c03880c0803f138c70383d107aa1fcc00f80718cfa040200fc10d072601c487d91bf253242ac92b8fd70a9e155400f422f802617220fcc6ad0f61076680585d31fc905f67ed91b882270fb40c689d88183033c2718e0709aa13440be87b107ce1cd4270818d012208bc3a3821f24b247047af835310961f9406085cf2156044c87d417d89aa07e41f6410da47a48ec2e7917c81db3ea47d385cf1ec1030692a90a5022643e2041c0ef018101c691e929924ae42ac94583070a0e32f2009c013010601c495c8adb002601c44e982fe80e3020c00980ed0eda05f43d8810d1d9a39cc506845525761b8c37c86eb09f60c94ba196d50ec211b438680852d7e328c038410d81da05f43d885cd0106004c4e98ad704ee324423095ad04ee04743b68e57027a1be43759531256e5b54b5f808503b204345fd41d983b22ae45578aa10a8e285213bca9514fe0e1c532417d8106004c076876d08b6165c2ca86e30dd6294476696d5010a28cc251817d1ce507e612f87b082fb0ffc96840838026020c95286e31cad020e00980ed01063b340be8c912ba905f6076801301063b340be87b103f2115495d8689091613ecb5f953083f3004c04180ed1d9a39cc3d8827708c20c6c72b86eb09fa07e4a98427782960534019802d024a022c0428597019a4f84b91417d8eda116c2cb85950dc61bacb6a8a330d12128c4ea408381da020c3d882fb0106138c2d680ed0f62173400989d30eda395c37c858b09fa54c41478d7b02fa118495b81eb028e2b5cadc8d270d4609dc1f683ab17661a443c5805f123213149d48a990e462a72147d53109fa138c2c586eb0df2274c09e85ad0b9a07e40be86892d7e122a0fcc76d08c24adc0fc827d051e051c4f495b882fb27dc540869102fa0eac1f682d3182905f63c5891911a25524550408381da13045218a4d14a62dd452040138026020c0be82d9069a138c1e8858f05ba067c0ce848d2b3a4b8401c841518e10b761a683e70f4a138c2c796e505b90d36b59971518e10b660be80830f4a004c07692a50d0e0ac4371971507ce184c638858f01420b64b928d9f18ce110cacc42d9ae2a31c468187a509a256646cd417d86ee06740cf808300420d343d2801301da0f9c1e8848d2b3a56144e780392c1616b40be85cd082a0b5c4df82d914c62f5c6be8a5a882b1db4a9188bd0d0a4bfc2458665277105f60ce819f07a2567401c960b091a4b8427d89cf2b0a0f9c0be80210f4a128c252849d2642243c1fc8a37082a4bfc6d0946b10c90dde17f808286d302341b0434d8026020c95286e506060bfe3d28a068107004c07680830f620bee3ad8c66855b228c1494083802603b404196b3055a294212fc4d704bd0ab66388c9125c1020e009845b01060ab42c886f906050ab60ce819f08b61634251849d264e10541fc803907a25672041c0ed0026020c3d8835b25c231c40838d0304bf13441ae4101a37e06ec855408380260f440418cfc819f2d9493e408386b61db4041820f0a36029c47481a081071db45b2927d0b1a23a43a2875105f60682009c0ed00261e9406784e30b1e097c17f83ed101a0b5c041819f033a567424680391e16138c08093fd0d561bb468d82ad17d904061078c308107004c067825f01da0bfc1f687a50202020a16bc6852ed904067d19515011a2874633408381da004c3d280cf04be0bfc1f682c51862138c2e685ad2dca04041b4979908260b5c5698ab1010624d455142d78d220b5c48c8a8511a20d321b4c11d147a1c5c52b8a8a86532f0c54842ff89c6163c3d283ab07aa0bfc1de96e506d20b7619482dd2f310da627185ad0b9a306c5458a570d224c8c48c8915255a0da4bcc88bd18750da608e8a3d143e26ac38342ff87aa53341d587a50eda0f14010837905fe0ca434292ef1a350ca62e6818f117a30ec5eb86c485ff28dc52682c715e22f5c4588a6285bb0474b088f0b18e252fc044812885b330ec530425f819e138c2c7801301da4a9415886e504be0fb4a4282df05a630c4b0896e52d3a31c40508d9f2d7e319a12fc6870f4a2e3c1e292f30d46346a067c0cf00261e941f68e85058a03b422d84c104be0b64010819f033a567401c84fb2c163f4c2d684a3093a4e0cbcc86df03d2189c7d186b514990b663d281e91f46281a16bc8ed1a962ada12fc0cf00261e941f68e85058a03b422d84c10eda4a9434382b105a61b7c37186e503d21644a4284a3093a19c4313827918e228f45f58c40819f03b422d8013019e097cb5980210756116c26082d90b2207a43718c710efa19cc16b85b314850b66b5980210756116c26085ad0946277c33981e918e20b5e02f8a4c84bf4a9434386e325e60f542518612819f03b422d8013019e5acc1d584c10f4a07a46388c1b15163e6c420805e83d35454b0883691465033e95286870dc60f5430984a3140a0f12009c0cf05ba30c41f684e30b1e03b43d8801303d24d1c12f8b81041e) (q (ReplayFast.packedGroup 6 0xc1483b4a1f943e0c1c1828fb0943f3f3c0da8fb6943b3fec87184d12401285eae482fb054a3faa50ad2a30a7d281689c908703663e524fbc1b5207923a64748dbb036206f47a348e99f2a44e40d788e893db57540a694bd2b965d0a451c8a32b6d277e11c81fc92b30c2c4ac459585721654127972b2905165615c81032e1e50ac2ca49d989a2480a4e7c9cf036206ec81849cfa21606d482346c59826318c5d48c79177e327235ac6c50d690406080927090972e4ca468c3c8f9331c43e48c7707c2212a4e4cacf17250a9e903925f054e40024dfd12f20ea06b48c04159829a052ca5e81588abb10d42ae49ab9d824d946074959a1120c248f240cb820a032ca8c49358366422a494c18127f1247e8348f7b036644921e7c689079d23f60c5856e91d346d43bc918c8087010c8c048c98d3e5e72450c2531191227613b80b917ad21ee2a9889c90cb0c842a38ac08e8f42948dc81b91f4d13f6b08814b09fa4aea23ec47d1b050bb61c482ec80d71c0c035434787160d1a391c7231a0d16063a38d0885db13c417681910b011c96432872518d921961c6838917a5093648c8915049a246a425c2a51d0d16062c095e09087034464c80d2908345f489681af1f0520868c3972f20fd1fee83f918703723e3a3f9c6e52efd1f8eb6381b1037a3cf23e5cf79224606bc8b847c98bfe0dc42b54745983e30446508c4689771a7497593c509751c7e38f87448d4b1a94282478b99520e34603475199060e345f4474d8d4a0afa16fc2df276519e644b975284e719e4163824504e51d1e1428cce8e8b1c543908cc88e831c5439b472587120e2c5e247239596359238bcc65050a3292386c29707511c1e84788a1140116063b3858089b33a5c26c46d19c2a46ba362c6c5036206d482646c5a06e06ec88846b5a2823d0c8c9467d830a351a339c72505de23d2331d1b51e82452a30ec61d1c9d189e7138e4e8c3b3e2c7184613ac8639022cac02f262a0afa2c5c5ff0ef217ea2b9c39f2549152e3d2971a8a8b394c6fb81b91b69143e5bd963689f72c444ac8f59035a3c7a271c59f2c19136681f8f550366440a26bc877037230e2268c0eb1ce9037698a80dc88f73c34935407d80fa498223cd137210a06cc7c8407d80fa4502236c4390b2d01f6926922b21d247a403e840c88c33e1c83a81b3225d114e2298ed101a5114e2448d0e887f0e0c1d444398eda196c33184552dd9108e3358c8f2091106e01e943712510c8e01d822b04d60c8a20ac11d2fb50ffe00a83fb18f50f6e4f685968793461c825830922c10c36186854f1ab90c361868d4e872700f401d8f1c86ef08dc0fe43598dee41ac199430b8ebe174c185427784ee0d621aeccfb0a9a33ca1accd1d0a9e34921abcafd16190d4e3b48d931b1e0a0c50280aa869b093cae3432381f20c8c262932c86971b8437487608333045449483650fc61fec0cc40998132143a192c9c90835044e0898b24864703e411590fe86370ae4ad98059034d03fe25980fe85f70a8411195c881e7197433286ce804735447ac80232186460c8cc916905f600ec079938c85f745a4112918284ef15342a38d2282272bdc1c38b5081eb004c07a873d0b923bd207ac01301ea1b8432b877d172903d60099367002a0fec08980f51dbe5acc19540f59d6e09249b386f70dc21bd437486570efa181430497b105f603d472795ed0f5639b43b0835b04ed0bee6388f0b2e2a54541e4832c81eb03d47764113a6ce00541fd86e10cae1df437486690dee0bec76f832b0816032426888cf2b7a1ec41ae92b702261d841ea95e905290bee9b386f70dc21ba432b877d1eda0bec3d892b706b6572ca8a42fb9eda19a432b954103f6197c3d58d5705c2340ca8386cf011233ba16cc6a114450ab61298d56851f0ef41699423055a0fb2009c01305b20a3a16ec6ff0d2223b46d68919068a2344aa183ec85b31e945b442b195922fe41c58d0c851f004c5ca422f9e462b220f4cb8107d907661918a10830f0f9c196410d8696312a076cbf915920e34649401f99262fe41c38d0c8027004c00f822f01da1e9433e8fcb253203d607a854f0a8e2ada076c22f09c6007c3d38013030e03b40ec810d072607a4638410d89c6381c3d387a5251646fc94c81bd03d204320ecc4e3087e4cc42084187845e138c703801f0f4e1e9400995d317c219f4080928b25320436855850701eb03d455640cf82d6033a07ac54d154903be26d8095820e02544d340e985620f6a067c177217d01c6074917b1fc646148628e7522d5007e009801f00e208bc07783d507ce033c703867d2b463f2c8a9925721560d941838a3d1d6628e2077c01f045e004c03895730cfa3f2cad18e07021a454c8df90ab24ae03d408a830725bd03060ec900c80e3007c0098071045e0f541f380cf0cfa3f2c87d9257067a28ea037ce5100de3b9204ad42b0c3501c600f8013045e381c03880cf0cfa3f2c0869153237e43ec5298365030e28f41d9958d146d01c6117801f00260f44086867d1f9646fc94c90fb24ae290c48f80f50a9608ac21b406f8ba63bba00fd3470026007c1178e0709c62f84037846300e2033c04a95910f6203b406081bd0cfa46fa060c4e10e6a0e4c87d91bf25323bdc92b80ef067a35840418d2b045208941318517253a47d4909928f088e1d043688be52b41) (ReplayFast.packedGroup 6 0x3b342d18451171e0a0c3d38769078a0fb463d80ca95fb01bc3cd87a72b62318c3a4814b029a52f41d28035005a023404280cd08a2326c9528afd18ce52fa64dc7690e920a0c0a5802d029a02140669195034a1dc456b83c50fe20d5c5b983b307630ec45944c998d56500a647d4050d6931ee3518c118c6a1ad2544cba916722eb41428b4c84bb11dc6c0825c8fe3451c8cf81b124c101be0d285a500de304473985ff15b60f74ad897010d7b304c19e8b3c80df2a2403787f087932a3431384d72d6a314c231861b1afe080429a8519159e2da2100c3c91596174c5b4406f8b4a2a241f083dd07520a2c629827f0796069434e806f2d6a135c3138201151a548c5bd852b094e12649f58b692da20822037c69d04fe56c4631814b029a52f4016808d0116021433d8b690d7a0334677845100de2dea544c5a5034a3b343a4814b029a021463d802d019a00d41708a89081531ee2e387b096b30694392809518f52cde0d28905123a2d6241dc6331866143459b8b2910762cc2641c0cb0b4d31ee2e68ec298f306942d380cb145759c472a46e78d3a238c43a85a710863b3233dc50f0d3a238c06980cd0d0621d4017802d014657cc24e867b0dce14fa1dac2a505420ed21b4c36902da05d48544369a37a05c482641cb847e0da431f41c983960724bc049bf945626fa636c2532855319e24e853e92ff05a44bf4a859e8a40bc0dc91088f072a143c14c65843608740458a92851b36541464c638dc61bc437586f52e852ae677f80991e5528f648f8ab9147a06cc7988f0909a23dca62fcc5f06123fa486784d1238d317e80d8fbb09a2419262ccc59036e06fc8134c599e3606d479f4c4d9e9a06d40db8f28988331040de81b11e55310679681b7215d00fe020803f23dd2ade311953e8e9305340a580850e9124167908905156d30fe2f29196987b41fc8c381bb2495306685581bf1f511f261ee83e918e11796925922720023e6411585e489af135c0b98fa089af461c0b7904a876b135c7ec400f84560d8c3e48cd518ee4bdc19e800f07692fce84c925124ea47bc7ab90f2920b533406085d321f2484426892548d7b1b1c77d86bc83df07bc4828237183108c611882568d7b1af4af9861b17e52d665ac91348e2f012438b4c3b8d7a025260dd38128564dfa60cc6832e75304e8638f37035e42e2608c3d7079639ca604cc1118123d52608c1b1037a3cfa607d185226606b483e4ab9a032418c7dc84d120d128ae51581bb2e25010e8b390c11572010a604c1b72205291e4cf8431036206ec8164a27948e2e4a34dcbeb01e621d448592f90d36077a4dbc76f09b656da024c9b7144e012254bca971725289e1a48a26980f05dc0b7908897f703ac07c8ffc978705bc5e14bed9efe44a40d791788c5b45dc7a9917522e245ec85e910122c600ec19d8225019e18b25f5d41700c63e125f4c5d3036244aa26dd5e909b52f96b1e8a091bd6136a46dc8e30b4d10fe1e5843e8e2f361446d8b4b07121c5a216c5d3086210b49414bd78ede5e2a481ce8b0ba23a4a426c067002a0b3c9968833086221346a28def1d42240c732466b8d5a46c49968e3d1c762f32211c66b084508868ab9163044245625e9c2a527ed2f16a5e858b0bf61d543d84bc382d240625dfcf5107d92ede8a881ad21512e06b0892a89487290c81d4b7b84fe0a4433849aba116492ca4989aa94d316845344619a2aa06d48564495892a5b3430c9706926b3e6449a913c96cb492c83f81b522692d6685c8fd5225a134488f4b118e2a1c7466e45199fca46bc8d3851901d621c257ec6df0e564a943d84adfa5462fea56dd145233a06bc7cf4ad9a29e3e9c0d791b895af0534045808d0c7a56ec64d47ffa54a4f843ff4ad3986208266bf8e9b01820a941048acf8ba642940d6914e8413412c8dc8209007a5b9a565d0a524aa47cc7ab90f8958310d4216928c92ff0cf44bf400399aa10b419e80028fff1ffca5f4ab989a23f7255bcfe522da431c8c384d122f90f2686383c9230e412c626919c95630284b6892d0955f464c8c4830720992a8e6708b590f8e1fd40a98fc921b20c748694423991e108c0b590149147228c1f6972517cd259e4b38aa325252ab61ee972517ce04a412996da950b2a1479281af20652a160dc81ad1e91290e5218f17035e408a521c1b9035a3cea4fbc9f72201273e4e78a84933f267c8d984332345267e21a84312349132e2658967886a2ab22fcc5f9176e2aba36bccb112ce33921d6c03d007e414a067c175019d0e2e8c78a4322750db61b6838b071a1b5a12ec99f0afe09742628d17075a3162557d18502de05cc8244aad88624a22552caa300c910be217843325012a8e21992868abb10d426593870ab9295e52b9224943b28749214aa1809e01347e24a9da31644dc0d69084952b44ec7cb81b321112a1e543904102e2463a548c4350862498a545c051009a3faa543c17502da4222542cd9d2319228e1f69725114604a21a0cc3f035e450c88e8341216d008e0118d3d1a5a42fa540d019216606cc79842dfaa0e0b7c45e4a5ba67e39024ecd24721ca488c4ec8ffc9147228ca424a57a492439c7ff84d12409290e0d78f96947b42cc7e884d1223128ae81381b1207d204e1c480631026351460c4a1f860e34c2409c81300c60a8c0da88769027287c152881320aa)))) (q (q (ReplayFast.packedGroup 6 0x11e73e8e111b9e13447524017834a011c2e4879b0f3e1e443c9801707c6512c9a583eb0092584c06d80fd03ea0a4c1a68de301c5036e0d2801707c60fa402480470b921e6c3cf879307d6584c058934b2896036c0fac7250c7e3c5206dd44b034a098c0fa91971e1e121c152822b01b507d61e785a68093005c02383e30b921e7c3cd81032cc6075cb9880488293314c4878acb24f5005e02385c91d3a005c1f080470b921e6c0d281490b4a39ca0a4c01707c2011c2e487910f3631fc0d281f502924bac169967e83eb3b340f98c828293005c08283e1008e17243c987910f3e1e6c63f81a5039e4b44a1582af005a0b9c0a49731058631e4af88b58839f05ec3028635145505ee144810518fe5bb42288da8802f011c2e48e9d002d01be6ef8e3b035a387a00bc017008e17243cf81a500de56c4146973102bd01fe21a85d312ca01fa037c0470b921e6c3c9806f07ba005c0d285a52e021af456d40ff8c6a0a3200bc0470b921e6c03783a904c60f743cf8c7f034a09fc14880172dc659fc25284af2a464bbc14f801503e618d468080412b6258bcafd806701fe572406794d71c9903fe31a8e94802f011c2e4879b00de0ea41ee87930f221e7c0d281cf01fe005c0f9958102f507ce2d28626802f01bc1ee80470b921e6c3cf87910f260ea40e780ff0bf20a44145827f04c631fc0d280170c0a4bbc5bd8193094e1264b5a8a8d18a61f84104891d1fa9005e2e4879f0c6a17243cd83a9039e0a2c1ee87930f22005c043824102f6182410e417b852231fc73040ff87520a4413f8c7f0b9203fc30292ef16f65bb42538085152614ba07fc6352b620ea4145801718ca090200bcd550752086c13f8c7f01ae127424c8b7b002a019c76e8ef31c2e3a546e994af002d035e0d286b9166e169ca8c8ef31c2e374c71a8ea91d8e033c24d406f808e17243c983ed0f1e1e7c3cd81a500de035c2d28ecc81af17249ff8183006a0d840478087047e0c94a0c406f80de0694608406fabaa0fb2023c5c700de011c45380fd0216040c03a81890a521494293852107d20f5c1f5934b28960f8c0d2831503ea2e5c06b87b103e624a44ed941b19d201f206bc6ad0f4e169439285e524bd011e2e3804681970d34ad040a98b420d5a024c1a50b4a1864939404780de0fa41eb83eb2696512c1f180490f4e011c054817b133614dc29a84a901fa2bbc18a80cb01ae03fa0facd8f1b2612e207fd5b10ed2056c10d8035006654943b8969b01d2103c4d5836d232d032e18a876909221dc457940b198b21182054c06f07d60f5c1f480490f4e011c9a5944b07c602a405880fd03ae060406580d78c7e5242065c1a50c7a168c074824b00f902c603780490f4e4d2c1f583d707d2011ca2583e3034a584c31f949101ad02a6023944b07c60694b0980a927be129425180770d0a11443b495f30ce20694065933d01fe3d940f280b113c1032e0d2940303ea032a054c6850ed20f8c10b8731267a1a8cba78a4501fe4bbc0f280a913c1085e1ff96130d0a1da49a5944b0c7a035c07e84ab06a62eec03ecc4d00f9035e64c821b01970d5c5f7891f1efa332c50f89ea808f1da49a5944b07c61444b318ccd0206266c0eb8077008e52c451980cd05061a1c2dc802f005a028cb6089e9042e0a54256863d034a035c06589d881af2a2412e923121e249dc84a900701f2130c06b40cb9c8635144098b12808f040c4cd83e30d0a1144023877d0dbe1b8c29f849d2f85011e34283e3199a08ec2428a450c6a34044b381031336040c0eb81632cc6512c0d2859504363384544835701960b1c02340cb95120d5c6538047059221dc01e81b5142e2872024c06f07d20f5c1f187b101960694b0985a516ca24d4bc391970e4a232402440ff884a30ba065c7b10d3a01bc1f483d707d60f8c081899b01961b0c36395f309aa19ec37896ec8197040c4cd96630d3a512c0d285a516ca03fc7ae8c1b019652c49f588752bd2557a07fcdf51c6606d475c40cb88a22914325821b082e1c5c153835680df069403780cb0b16575407f412396c62d045958c95243903fe0d2806f0196162cad8879b0f4e1da428880ff07960f841d287790eee1dcc4209701045652f40a5814d15ae00d40198111011a022c04281fd08221f7c4a1859d18621adc4b3897f182503fe0d2806f0196162c63195b10f361e9c3b485ad1ce61dd43b88bc5029605342d18ad7005a048c042845111ae14fc38986e9056a03fc16283d516e62a24470891911a20ec42608640876306945b9888906ae1fc428683b0856b14fc37487690b5a0fb4630841f01c60ad425548d78ed212745ec8530883f0eaca4884510972130420f474196c62d7c327cb41050a2caa20fc3c5171e2a247cd805f164e2cfc5d38bb117422be41a4864e819701bc3d380cb07ba0694aea8ecd0b4608ec6668741083e1094647474191ae3042065c06f0f361e9c57e80cb07960f841d2877915a602dc5d48b6d16422eb45a68741170d2b4e0d288212d6a08ac66687690bf2319c29a8ad30946189c04a4ad3ad6a2b4c5b44c67834a2084b5a822b18ce57cc251809498cf0804ad08b3684032da461882011afd032e57e806f034a3b342d1823b0196114476687750f4e1da463383ed020a50ac9778c1098cf33343cd87a7078a22242128c10819701bc3cd81a515fa) (ReplayFast.packedGroup 6 0x26ac93f85a113d60e2457f40e3802e0064008812501d2038c065934b01fa512c31f85870f620b5c2e087df1f56227493681bf214903f6b6888a681c7161c07140e9802e161c2c796e5003200449a5856918921ec2071d44b07c603a43d8401980224d2c09280170eda006407181031336075c7ae807701fa043c2c287a7024652c4a15876d0c9628b42954123802e006407180110206075c03b810f0b0a049407e876d13363d749a581c70b5a17043258a2d2b2a1f7c18685d706ae2dcc46086990e3e54ba087c76d26ce10e42cb869d27d61a04bb489d5285503f6081944b07c603f440d82110d06028e01780a32d2d03f63b693670d3a13549f540e38f4e00643568011024a005c06580b101c61c9448f83930456043c50280f9024603f44cd88a717862a5421a8137053e4fdc0278a80826f04dc56a8e22826f1a743b680ab0d823c52091c725123e281407c80b104560e4c3568123026e01346038a95086a2f4c1eb8478826f1c9449a934b026d048e7dc8f0903663f42087c0e30196006409287250d8e3c52071c0cb0022512c14983cd1aad00663d380e3135e009c008812b002e163ca25876d07c6542400c827d15b9006600b858f0eda0044071812b135e009ca25812507c65424aca95231046058c081899b0142161c1eb810f00321a0c34d8a688033098c08188a70d5a006455083ad17f6107c9969269086a49b2087c01101c6135448640e390f2005c2c396e500224d2ca25812501c6032c3d38725249607f40878123081e479c84592271f32499493484651779048e340976c821f004406580e3002e161c3d38725094a049435683d7187d038e00b85870b1e0044a25876d0d062774aca958f07c626f4abc83d70151032e1f18011824a005c3b6845b0022161c10b8c7101961ec41d280e305ae1ddc1e5810f0d4618d478c410f8ad63c9c3fd8e87021e1814ae69654821f19c4121847717061abc262812281c7005c0088587024a085c63880cb0f620e9425284a30796038cae688ab1ca9038e3d88c710ee61ddc22d876d2f7e18a433883fd0066098415c8f190c4218d2065c125002e00442c3821718e2083410b80170022161c09280cb0d8e3c62065c0170022161c092821718e21a0c34e88750796032c07186690c5d038e13186ad0b0e3a1c3fd822b0d6e1a7479386832f0e31c4b72845b0b821db4bdf86291aea09ec0938d4902ca038c044810f0582103c2578b69085a384c99640e382ca1ab41678833102a038c4c0842f2dfa4cb42188bf2842f005c00885872dca17044d78027042e04a4b5988bd01120b0407a83a90d0a10449af4217802e004413f89af004e161c2e0831b042d09fe4d780270b0e1704236827f02520b043d383a9002509fe236869d08b61db45bd827e88db161c00a83fb0816541c68196e3011228b418a427f935e009c2c385c1042f15b407a4011824a09fc008858b0f610046092827f0bf6005c008820d8f4e0ea2008c69d09b236442fd845b0b821db413d95951aea0954128801101b31b1c14640119a92098c34e86ad008a08ac2fd86b71b0621d416783cb106620bc41c881f0fb2225400884af01c60b043c1843510fa133c54285d3042e3d6a008c4fb0456192c55b8a4317de0cec1068757002203647d78f0303723ec218dc3a50f6109fe13f8017024a11b424d83a90ef25ad422d83a90ef20f2c97584ab063607d2255c6ab03eb0d5c0fa82c71511126e3b68ecd0f621dd42cf963701a200bc01680a313d23042236c27f002e116c3d883a5171e322213fc0170eda1a7413f84d509ba4fac3d386f508d909fe34e801708b604943d3827f0eda3b349b38b7b075109fe34e87a70d5a005c22d85c1024a1db413f92eb07521c9435c864b137e0d044e7822b0936118c24288e32a9a15b41d685f915224e142998a8a8937184cbb286c10d6909fe34e801708b617043b6868310ea126c1f6827f16f60b5430396e90c9639bcb3f449b8d3a21d422d876d09b60f2caaf91f6860b1d7c4df8959061606c418291148923597c50a40cb8d061a7c5e080cb090111b608387db26ce11b2243c6bb09b50d061a089f7036206ec812442d885a267a230cc5b0456356c11381ad222510be027804d00163eb47df94c51f850d068b99069035a4492192c5d32ed641ba092d6112c2610bc00b83250ef204940a54325885e1e9c1a083252b620fb4739814b029a52f43ba8035006602340458163146608ec20788e9086a3cd40fe859d2e6234041e2829f0fbe174c8bf8461009e310486044618d6e57247a79192885f0d0400b814b0b5604960928e56883f08ac11391d2879f338c35b80cf07620f3c0ee89c1085e4cb21e7c4c723424cb21d8c6b717da0774316438b81e6187c3254341802e0d041b6c59f09f90d06b0883252c2652f41a083a90476005c1a9c5c1121d0d060a580350f620c941a08c032d7e284a1a0c325002e584c0a6808b13ba5e4c6444325802e0abc16482b485ab18143b6845b29590b263a483a52572052cba2814c858716844828b08856b336c5b942af824226ba153c08b02990a4634182d5049e5f7206dc0db169d097605b8e9c84970424b3042418682461211dc38b18de06f40d88f4884373df462f8bef15f5085e0d990448413393471681af1b5d07d65738af915ca0a1457a40db83222e22024c1032fed)) (q (ReplayFast.packedGroup 6 0x416612913081b30f8c00185ff00220e644d983e300060364076c6c1051903662e4845b0d3a0f741f1800309b20f8402283cb09f6004462183970d5a1dbc63980d902be249c045808502c61e0c10a80ab01da290c07383b5067630742a68f8881b300442e4845b0d3a31cc1f1800307c201141ee84d904560f2c27d8c43072e1ab40b2856d0f0603b406c86b70d9e360c4ef94170ba610d46a48a431aa20a849fb40ed808a08ac356828d0d8e277c6c18d49086a1adc4b293a4817f2b0c64640afac56365c72081bf1bb1003e057858f0345000e00780030dee19a4008837b07325c6c1f1961100935734727400f800600442ac8011077a000c37086e90dea1dbc1b893cf1a42181400a83fb001e0efc2c380490c6a31d42e493c10c66182410e8041031e16b460083d1024a39544a28919122a0004b15817311a2200409995b12b2e220c67095f31d5e1f14b3c80be8093284c076400f80220dc41eb800e800701242c3801102461e6c082944b2696000c087863f0b92524499884110042071c9e085ad0eea218c092891b0f7e04dcbc184c10bb22da209bc5870b45049626f8c2d0d19043e9a58587266203b42088a12820b01242c3956b2782000c008810502461e6c2e4877510c6043a091d71b0091043ebd286352c22363205fc63512ce07040e2810f1f360174935900308f602fa087c9d903ba295a082c7a72e3503f63b783790a5503b63d38ece8093000c02480fd07d600441eb944b269618fc07684af2b1e12cc12c93fd05761bb4a0e92a681db00441eb944b01da09649fe82b90e9a4a9a076d44b002203b4188820500420fa469983d7232e16b4346939b073a30b448b88bf026e0e3457883012b162f22076c01107ae1ec4076958f014e4ff42e28e4a81db512c00883d72b3a34cc3d88791021e07f43c783e9080604148cb8137289203b410a85a102f6049409184c50972171c50889a90cde274417c837a824b063c09285c50b8e13fa0bdc5a101da51249a581c70b5a127409184c50b8e129c0ec8751181a219461a4137a496489c8458f992002479ca498269054a2ed2092c0ed28964d2c0e385ad098212a424e85d90a7e171446288c30ea222fc45995e10e89043ea428135052504163d883d726965bdc7ef40fd80920fac07e80492896000c008879f021e00ac082869f03aa09649fe84af05761bb443192a70d825072091d0a1037e3e92082d58f00221e7c1f4959d0f4e0ab4356944b1a660412087c0110006012407e879f07d256743d382ad0d5a512c69984a503aa041661f878b042a465c2d0839d071a2ee207ec3d70093000c007d61118e1000e1f1961100220e64b8d800f000600441cc876f0f620f841ee878f0f2203f40248f9d295101267938e870ff608ac00883710ad61ec41ba8c77057e0a9402485f9009a1d1c21a886b1ec2174c58440fd9d0e00441b8856b0f620dd42528c77057e0a94024884b0e8e5bdc326404984ba2c2a007c00300220e64074400380220dc41ba83990ede5844b8d856b00920f841ee879f1d0e2ad43fd84d70b9208ac28880e31e4e003ca5484af024e000c368400f80220e64b8d83e1156a584474383dd0d5a0dc400796b7024e14d456080fc8093584400883992e36012207ec7fb045615ac356801103aa31dc007804d054a5aac42585f90e8e2f4c2e988d281c712645e640498b1e3c6435d86c117ad003e2b587fb02ca003a00bd6b508c20802008c0170022038c024824b01fa52f408787490209043e07e801101c6092c024801705c2043c16487b10b861e440e7410f8022005c0718049049603f4a5e810586a608ea07ed61101c503a62e287b081c700441f580170b8a005c008804901c603a407e8ecd020a4d34b6b4105802e004402480e301d209e414482d510be1ad207ececd0eda0b84b6b859f0d021c9430986be81d3004400b804901c60414b72858f0b0e16344d7880d2a0e009c09380e90b861e440bd860510be366a074c2e10eda1ec414192a51b521b7c2518e092cbe124407a40e38bf6161c638404987c2004600880e3009257540718011002e1db4074972501fa034ca1583dd1d9a4ae439286132a321e4415a40fd802e1714008972501d2038c00b876d07ba3b3407e87b125721dd414180cd2dda00bcadf87b481fb005c074801107ba3b342c283d101c61e9c3ed86b50eda048cb3f86b9139e07bc34186ad1d9a0d04131810f2e4a1aec11f848719de2fac1b0826f2d824fac0b18ce12b522f9407e8a4706ae4cb407782208247093c34195652b29043e046808f06c103f6a6980f9153a2a1c5488a8b142e0bec11391c481df0a8c0d6887681d3005c2e2801107ba005c2c380e90396366a074c0e300225c9409483d107ba0b7c0508879002e161c2c7876d0f4e13546cf83fb002a548caca823103de29a492f85cd08ed038e00895d507ba0fa43e493dd0bf5004600b85c50021032e10a82c281471e4c1f64019885610cc76b4011802e0044a2580e3019603a495c8019020652c406686870145006609280e3019600646268f148033004400c934b289618fa074c0190f61038e00c80112696512c00b96e50b0e21e4071812b121a032c07487ff0f6103a600b876d01c60044095944b135e009c06595092a46040c453890d10f2161c2c7801926960494ae984a3232a03bc1eb863f04ae) (q (ReplayFast.packedGroup 6 0x210a00bc013000600443b7952300520efc62183e30f3e0f743c883e12642005cad88033010e021410a815f1e2223dc66b40338022000c009802907c61e7c1ee879107c200cc00b95b1077e0e5c3b7952325a250ac7e0802d08e65aac0b081e30791005e3b79523077e4c841cb80951886005c0438215006a52f4161403590422e0c12e82c2802f1dbc1df8397012a3f040f1874910422e0c12e801680670f8400880030ede548c01483bf0f224c841cb809507ba1e7c1f180131886210c06980d11042021c042802d042a056c1618b83016e0b02014c011072e004c001876f2a460f8c3d883dd07960f8461d802b00521a049af869d180614ac2288d0f0886275c04385c9148a18ea014c02b1886075406980d1010e021401680a507b608540ad85c905861494325401380060284008876f0026512c081890d025631b41cb8029006a161c47c95192ad60be4019931c806b0e5c95283d70fe500ce9f083d3121500a60088003002604ac1cb890d0d12040c636882300ee028401483bf286604b422b879125f500a63d880110006004c0818c6d2ffe2432009c003031e00443b7952301660d8c2d6807d07321e6c01087a7005222f440681292d662ac434286b9010e01d43509611040a004c2c388f90ee21214504956b0b92044417c81270a62259c43197a50a22108c64b88a32e4a55e40928d550f8e0eac48c8917122a22b43fa8829117e200401a806b006600f40a9803b219100f60e181c504e6072466f8afa80673e6c019803b007a017a035cba916721b14185806a806b2e4ca468c4b02aa502c69d401380fa00441cc8003005222f4094808500ea02243428ab12d661e6c3be80130dbe1b8c9af8411254600d49f4402980fa1e9c00880210f360e64001876f2a460d8c13182530d0e00a43f6858711f21dc49e093312ad62f842e4811105f2049c8d6853110c65e9428894850606059410e863507560f5462782950d724f84047841112ce03640198aa3007600f62e9926e80670594557904d23260e4401e8ead10c100a603e80110f4e1e6c1cc800301424a94372948507aa00a409393470b82068a014c6870022094c14a8029254a1b8c36f800301421dbc05880fd019200cc0098adf0a7d00ce05094572d3600dc019965f001e367a07ed6112a0e1a846cd40d99726523408640b19a06128c30d407d800600443b7952300fa1ec41df8791016220340949321010e0214b92937b07da0364b7b876f117a0dd4a8c81292a46203499096b305820b0a06cc2150b8a3152058c39728660b7c096800f264d01f6001801100fa02c445e880d02525c9407e83ec8163000c008876f04a602c4767869d2a3102c600880030d060b8403e88a300221dbc00182530162548c0ea898f00c60b84131807d07a20364b5b81272b6217c408485cd02fa072c2e98f68839717e435c81ca82132a5c61e40d987a200443b7800304a602c43cf868302f6548c0ea898f00c60b84084852701b1072e8d581ca8213000c008876f131e0b8412980b10d3a04220e5d04b22da3f948be803d063904263418875131200cc4c983fc81b324145ca40b199e2340a03ec01100061dbc1ba83970a5622f201dc1bb2146174c854400380761bdc00180110cd255c201dc0b1000600443b7803b10b6310c06c934b289607f40e5935106fa511c08486e50dda0be4494943b0c7e01f20e5c3e301b3000c008803b10b602c43b780d926a217ec1be86e50dda0be49fc93ff03d10366001801101621dbc1cc87b10f1e03640e594a10dca5d0a0e5c003002200ec1cc80d907ba0f8462181cb0f9602c400883990f620f7406c95b1000600ec621885b297a2eac0e59701029a022c10a8f13024609020e5d5b1029a022c10a8157967a04de09b833d06763cbc85881af217504de09b833f1eea45a40d7911a8247243c2e185a481b302c400883990f621dfc3c883dd07c2000c01d8c4310b60d8c2ff84d9008a13ec1158b8302ae09743c185f900860a7c12c94a1279a048c1dc81cf10ce35344dc847d0b55010e0218a43067613ba021d417051900ee1eb801101620efc1de83ab00061dbc2d683cb2a2e17ec73995b1297a08ec3d883d507a21dd40108311039607641018b8301b23e6c02f8435098a174c62d804301f200ec25980ab0d42464c88881b71ec5010e3f196ba8077033c0218f0118823d3c01d8c21111a53e20ecc2a70429042608482e6839f17fc241868a8247244c28285a681631e7c05840d996662e4c1a48b1c8163004400180d92a2e1dbc15693510f4e048ca2583d7288e0fac10a81fd06fa0dfc37286ed05f2197433289292ee602c4a1d821b147a1e2c1ce838d15ed048e06c80030bf60044be980d900061e9c1e8812303973024be241b382d205dc862417ba6aa17220abc95112920d244b94137a1863ccc0d790b4821f043c38d87211761043e59d8715167d036606c95b107ba0f841e5801107320f8c3568003021e144495885a5108252f4b80822b15b613846098ab5067a055c3fb8837026e0b32087c0d9000600441e5876f021e19741c186e50dda5d0a09bcbaf167a0d241d98b26821f1724008800301b2116c34e876f0ce2043c63983e1073204dc60185aa826f172422d86c7026e12bc0bd87112e8505ee1c58732826f2604042814c82472ebc59e83491649043e4eb80771451) (ReplayFast.packedGroup 6 0x1e4415f96f7010a021c160815d019500f663f817a8077000c1d1803b0b4a000c1d180e9000600ec1d18033007a1bcc3b68c7f0b4e0f741f08a1311c60cc4a519221267900f63cf8003072a00ec9ee8017074600f495880ed02f500f629585a68077005c0018395074600cc08e85ff13860f2c2b583dd07c23a1c01d87b10f221e3c1fe81a1014e02b463b82a506ad00ee2ff87fb007606942c789c32dca000c08e82fd0f3e2f3435b802b007a029c0d082f507fa0cc42e0817b0e66195436084af244218aa01ec6ad1d0e15ac9bf8c77054a15f4058403b957a5adc2fc403590da34a4b5440178cca19b432e8003072a0e8c019811d006a30dc97580952856021401d8319055e005c00986fb0f1e021c044866f00060e8c3d880f30c76187c46a40178cda005c01e878f2da900f633786650cda51e42e440178cde19b400b8596807700d401d80330cca19b401e8043008a1e7c04a942b00060e8c0918b690d4201c402f91bc808b00ccb68942a808700f401d8033006a000c1e586650cda1974bb28485285601d40438089012a4bac61b96c10cde0e541d183dd0f6203cc02183310df20bcc6b7863b04c20fe431182b8808719bc332866d0cba27cc91082b8807b00cc00183a30cda199432e80352d8250acbb2803b012a19bc2458395186e00f402196d10f3e01d4043808925d60f743c7804505e635bc13083f30f010116332866d012a35fc32e942b00ea5b0408e86fb066207844f08b69121e2b3c8dc40438cca197433696c10cde0e541e383c113e6036201ec65d0cca19b404a866f2eca122ca15807501124bacb608003023a12e49dc82f50a6217240d3841c807700cc01a942b010e1994336865d012a4bac61b96c100060e5408e8879034209841fe866f0cca0f2c15c94030c4a235201ac3e100060e5401a803b01de0314336965906320c7c1d18033023a0bf43cf878f032a1bec0099701108208ac0528043056600f409b834f10a2304c56d804f081a2ccc59d894d0f8615548a740438cda596401d8003023a1bec009884100860ae409b8f131671010e3368003023a1bec00993090cde197402c81e50086096c01c83f707ea5b542498a331111010e3368003023a4c2428e8f6480771994336865d1af100d61f08003072a00cc06280d527ba03bc27d877f05fa011407b83dd09b200d41598a4305420cec59c825d0bf23bc44248867077500d60018395018a03549ee80f70f1e19b408e80352a4a17c40ad808d007500d60738003072a00cc1d180c501aa4f7407780f707ba136402284fb05fa010c14f803504ba048c3c1403ba83203fa01ac4d9045600d401d404389f603f4789804303ca04da07ecb390a722d3207bc79f018903be3c980c481b33af413040d58cca1974001811d0bfe1e3c6c540c580060e541d182b4817f04dc47840b184560b343e7834e814b05cc0d9406b8a5202fa01ec4a50d6d00ee26c822b02ca4b9c19e93d9157206bc0dc9012806b213c41a82cc80670e8400140178dd65b52009c5830b4900463b692e28007004400180130c12181437b8669002e0e041bd960f0066080c09581292d660224043863b07a22ac4b4489c929a200ec72a4033802619a437b8011002e0dec1c0865f0cce195c00182831eda1e4c1ea87b1136e238a014c01507f622f4b598ede802f00441cc8013002a0fec33486f70006004400b8029077e0e0c05088bd02525accaaa8edf033a1692014c0170026197c33486f70cae1814001801118021ec421f81292d660224bb14017872e0042009c00300661d240088003002600a400b803301621e9c01a87750d6a1dbc31a86a101a631b497740359d9a0f5c95f40338022004c01480172976094c1c083d500664cbc0a6808b026900ce00880290026094c1c0801729760f5c1ea932f026a08e435a4029802e0e6400840178066004c0018011002e0efc42d8be7006a558a00bc0330026004400180170f621d24a5e95b10ede094c341838102f61bb437c853f00b603da00bc7b1007a005c0018029091200cc00980112a2e1dbc35f80a500d602c608183d717cd02961e88377155901ae00b8029007a000c019801300221dbc24486bf08fe2da4471954d00d64b44b688305164900f63d8801104a6005c001802908ea00f203ec38d164901ae35d86c12d8100f63b78adc8067000c00883970e92004c0088033077e310c0018017072e206c3bf876f2a460d8c1f183dd07c21e443cf93211bae121423a8453010e08543508d0117562e5412e803d06d2017c06a806a80e346cc8a481ad213d01ae02f91a9233e3f9c0cd8869076d017e2e98bb6807b1d3c8514033800600441cb874900221dbc3d880290a5600440018017005211d423f87b10ede548c63680850066005c001802908fe0f7400980110796310c23a87b10ede548c0ea83e101e6505c1f18c6d010a2cf46a28baf0c96351c2d28b692562243c607807106920c940778afa8067057c29a864a805316ac00bc0170026000c008802900660efc5f38035811201d404280c502065c945df40338052005c009800300221dbca9187b10a56143c34e84d50816114463689d70972564c04382e50b92109445786e68053005c0098003002200cc1df83d5005100ce42d9562805300440098017000658dc4e9876f0f621a749f5810702061b9c76686c11142))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba437a80d501ce02fc0248eed119e14f46f98ef51c9e384428385cf0a2a34ba05fc0bf015e1ba437080d501ce03b43bc87ad0b4a50d4077c6690dee195c30286cb25a61b1c12395cf146208e4062870c81db02fc3d6801507f6199c32b848f1c4102fe07380d50f5a1cd437486f50dee1bbc30286070dc2038c4678ee70a7a108cb1396e927b61d8405d8089199a59fc97596e308c603b40779467056e02d405f40ed8cbe195c1f840e781aa1eb437486f50dee1b8467a87f90c4d035607680e701aa0124313879d0dd21b843b0810700520a0c3d687ab01df19a4648960507ba0f9cb6d40ed81aa012431388cf0c0a039caf9849d2bf6129401482630846019c00a8eed08661eb402092d30d961b1c12395cf043e08cc3e1883712aa03a632f8669057a3a3c2e28249078a168416540e781aa0124313801507f602843338d9f1df21eaca5c40d58f5a035407180af0fa63642071c7db0506206a06ac7ad0a961eb405487790b4a170406a40d99b7a36fc0d68db881ab181430380d506965ba42fc80150b6e10c40548d91062a59fc9759425053e098c145806f01f2118406bc01500820b2cae4883300a6002c40a8e9f1cc653146f640d587ba02a2067c17702ea38fa065ce5b1d01031633386090c0e067c25e40bf809e02fa060ce4d02d637f205fc067002a0fec757804128b63b84a678aa4809f01440278dfe816336bc0de8eb4815b019c7008e8d1d123a2c28b855c8153184cb218e19036a3762052c28301a5026699f8a5b1b2e06dc70c409580f601d42724071804e01dc0a3406b87b2265411b82f107a20c0cace81fe80bf14041ae400f87c6003a023c65f0cae01aa01fc0491a6a189a01ec07b00f233ba019c6050c12087425285b8802f005c71f81691bf9005e0b381731c05003e00183a3002e1ec41ee803f001e0e5401985c3034a00f201fc3e1007d011659c86050c12087407e8a66807f00fc00b8003072a0e841d1800f002a0fec333865705fa0f2c1ee87b10b8e17140d2856d03e60c9c023884525d6123c0c98044808f069430286351aaa011c9758372808f1824302821d0c6a197c33486ef166e169c06b83fe807f129400b8003072a0e8c007865f0cd2181430483cb057e08743d885c507ba0694535403b8ba65a340d78daa802f005c00183950746003c2e081a5007600f6b2c81f280770f8400783cb0f3e000c1d180170b820e540d283dd0742197c32b838505fa00ec14086cf1cde289c01e92eb0b4a011201ec605133a20ea01dc65f0cd2181430484a509aa0afc0c9821d008e3a3a00bc00f07ba000c00b8033ab460e8437b860906625af40ff401787c2003c1e5879f0006019c2e486ad072a0e841d1801500820fec32f86690cae1814304860705fa0f7400b936700660a043678ddb2dd215b46e3831525d6082406783b108660f3c05f94f28067129440d82bf00be041410e8156802f003c1ee8003072a0e8432f86f70cae1814303801705021b3c19896e91ab20c5200bc00f0796000c1ca93dd0cbe19a43028609094a0afc10e80a88027042c4cd849d114e14fa007c3e30066000c1d18017007600f4007876d0b4a000c1d1876b0f620f841e586610cb20c7c63f88e309aa102ca44898315664bac29a8425057e5f2c161400f807a000c01d8319002e0e8c08e800f00261bec3c7852b0f61003e1f083cb007a003c001803b064e0c7c00b83a30066596429587b10f221e3c0ca807125d6025423982bf0d723ef462984e1058600fc5ca9359299a30c40608967009a0a943e291550fba5a7a038c0032cb20bf4022403d801e000c01d8327063e0e8c01983cb07c200f43b5876d0f62169c3568e511c663a446298ec5013206bc6e894a71b6500f600183a30b5600f202fd37f18b900f61f083cb001e000c01d8327063e005c019803d0f221e3c0ca82fd2cb2011497580d301a2269c15f850b05850116420970115b6017c609403d87c20f2c007800300760c9c18c831f002e0e8c019811d05fa1ec401e8c530089017e0b4840d221e3d2c88b826902a1011635696590b921a7429891ad01c6011497589392ec901162708e1310825c0456d8ab50cc601145608963274900f6019803b141a00f2022cc130cc62b6420685d3221d00f622d800f000600ec18f970107c221041ca813d07461ec41938017023a2f342cb86eb0a5a13d4b6a803d011a1b0420891c1007e198c03f8ad8801f00ec0018395063204740d289c30b1a1bec3c789c30006047401d8319072a06942c686fb2cb20484007887927ba356418f801707460114563852707960f843d88bcd26fe0874161404580060e8c3d883e11386000c1ca803b0242005c08e8319034a163437d9659001e5b949ee8d59063e0f2c5e6937f0c9619f4a8a808d084e189416140438a0e21c201dc043007603143b58017008a1e44a8c40458006010c06283a31bad010e1f080c50ed600ec01980430f3e118c975801700060e5408e80452d6a0f2c1ee8791104211cc04a82bf045635fc02f84d7151a2da407e825d07922b3c18b85310a31017e1e58017006600ec97580c500061dac02280430f3e1e4404a84730f1e0f741ca8fbd082a0afc54680fd04ba335c0c682d902910116062876b0076000c1ca811d135e1e3c1fe4043818a00cc01d92eb002e0a1c06980d1134e00bc01683cb07ba) (ReplayFast.packedGroup 6 0x3b6a089c0cb0092008c39a80152c4a5a340ad800d0a0e3a8ca749511053903ce07680cf0f5a008c00a804101e624c49cf40ed81da060c47980ed2bea19a437b8657023e054c1ee83810536253c0898eb682a703b40a98155020e060c49b41558cd2361cafa8154823f054c07695f502ae0f7414d875b1d7619a437b83810f4a044e1ad8112821b00540208eb51c4604346d18e5f1d0639c4219826900a2047a0abc211005a0d6c9ff415381da5c540ab815282bf3b7c0aed5ef0289055e3ad86690dee0f741c087a52c62055a0adce670ba639920abc7ad1d760d6c11741558cae58e20a9c75b1ca903b6076875b1df103c60008e3b01e2365a076c7a50f5a03b401185ab1282097a09ecdf10cbe19a472a82bb182a369420c8e2481e7008c39a80f3002903b607695ef01da00541fd8edf0f5a008c0a240ed8f5a04f43d280ed2e363b9a076c35b0f4a0f740118933028a5c6c2d283ff018a1f9c117811101d904f61f3813c82a3005449596811c550526b498d96828b005454d8aa8827b012432f86690dee03e43ad87a529be0f741e8879d2c5a0e0415d8633027a3054619413dac52035a09bcdbf1b96174c6e641358c1253aa07cc0011c9203e471d401980320052096ce4d1bfa280c72341259cee536c73d4121802a0fec72095571b46203c711410d9c8205d475a40fb9cbe268473840f39c9a3764b0c8e1881db008c39a80151d6a22a46f240e9802a390475a8de52c36388a06bc03f00461cd400a80410f8e4e7c4568e4d0052157a065c0cb1cb6089c72e40c19bba0302067c0cf1b123932058c053009a3722024c015086210cc770403f908e5a0a014c01507f6531a011c03f0052008c3d686f70c121d741f58049065a02c46d380bfa89607fa058c0230eba1bdc01f8049065e00a43d696628093008c0148759007e1eb433486f7114e1e941eb941106f61c9475d403f87c600a60118029007e0124b6c8098809300fc01480b100461eb407196d901e500fe01187ad0eaa00a40c280b1088a15ba019c7591df100a60588029015e02a43f68eb71c9e06ec6f940298cce1bd405f80290b22008c3d687550cbe189c07d8ef48053008c3d6875512aa008c3d680b1088a1d5405f88fd0dee0124083862727c60cc401482631d9200fc25280150c0a181c6af8ed9085615bc0bf95fb00ce058c020875907963404019940101d102fe3d280bf01ae15146c880230f5a1d5432f80ed01f7510469c873c81db008c3ae80bf01ae364405886f701da0cc4aad86050c0e008c3d687551abe197c3338669097e3dc41d083cb24420aea076c6050c0e008c3d687551abe197c3338657097e01547b880c507520f841e5834d0901035e05f8d9100461eb43aa80ec817f1eb407180b180461eb406b80b10eaa5b6407980230f5a02c43aa80d72db202640c2814d0aca1bdc304875d065a21cc04381ff050603242d540b18046035c05880fb017e026207dc02301ae02c400a83fb0cce195c24787ad0282187405fc883133902c6011875d01ae568c00b86050c0e357cafd8067030a00541fd80bf1d5e1eb439a80410dee182405882fd2db24b3449b83a1065a4c4c0738e590f86214472a83552cb5039e7418e1f036238ea06bc01507f602fc75780230f5a1cd402086e90dea19a432b80d701ce1d5496385650ace02bc05488cf00ce2674b3f80fb25d6334c14f82d104c6087c97c96db009e08dc00b89452b9237ec98840e781ae2aec01140d780461eb400a83fb0dee1d7407380d70eaa02a4197810d1dbe3db4014410dae3633344ce40e7802a0fec3338657015e01246c8848f0211035e01187ad002a0fec33380d70142039c06b87ad01db161c2e487972e35035e2db80a900461d74aee801507f602fc75786f7133a59fc07d92eb013e509414f92d904c601bc19880f90fd6035c6b48e5481cf4b346cf40bf8eb2008a058d4bd004501fe1458cba8047008c07380ec804702fc32f86050c12181c011807f0242220c058834b0176091c223807900722044b2c95f2816302fc058807f80fe008c3d686f50c3a02643bc806880ff008c05f865f0cce01fc44195c12b7903fe11c80fe82171bdc30482830f4632ecadd80ff865a0512011c0ff069602fc0118121028e1eacadd41098ef23b3a07fc0bf004602c61ad92e0808b02c4726403b80e256f2011c0bf2cb2039c1a580bf00fe026463e861d0ef216b43d687350cd21bdc32b86050f3a1eac1f083cb0c66376c737829707061a540228f9b00461304af986b126522972011c01704122e5459e803b004501fe073834b017e01fcb2c8e4f01fa31f470540fd80ce005430286071dda38c47348ea51c2210cc114856302361fd450d94db0a225ba476c407f81ce0d2c05f86f70c1201fc1418779015b32ec196874880ff181407387ab069603f437b80bf0f3a03fc19682390c7210a43048cbb04c64c4c1f694b92b76288c334838101ee1eb439a96590b56019c00b95fb08c6376c1e2829f00fe04140568e3b17d23a2a082c01500825724263822b2cb501fe00a80411c823ad474c8eb100fe3a0a07fc6e90dde1b844f640fd81ce0d2c3d595bb297202fc75386e10dd21eac05f86ef13d903de23f846e81e7382c72740e7817e0d6caea40bf817e039c076c0d50695039e1f480be81ab1eb4302934b289632da05fc7ad002a)) (q (ReplayFast.packedGroup 6 0x52f40c28147005a17ac96683df11f6050410583fe80870f84021406580c24d72021c01f008617a43aa806507be020204bc28b1035019600f80430bd21d543bc8445007619a437b865706621eacb268297087e0ea43e98ec9018a1692021c3e1008501860b6806480871e74030865f008619a41e58081045a0aec011820f1d8d020637486f50dde182437094c91a2901863ce8061003e17ac3aa94151575018637b803b0cd20cc43bc843f003e17ac3aa806080cb05cc6f040618cd2195c14b865f0cce1bbc76485ab28a23d9a021c759003d00ee3ae801f804600541fd87ad01da0d2c00f804300c20194123803b02bd019637b808b01fd00ee021801f01da0d2c030810b00750186021801f01da0d2c3d68023002a0fec333865700c25454038808b2b7a091c247815c80c3010c076834b003e0184123808b2a2901863bc8043003e00ee3d6801507f6199c32b803b1dd5010e00f80ed06961eb400a83fb0cd21bdc32b806100860cbcaf480652bde091ca7184470d96021cb6d894280cb03b4021834b0dee0cbcaf49689004619a432b80650982538c36580f7052a00541fd860514ee29e45398a7b14aa1c146a989e51f361a3c13488ca80cb007c0308ee70b0e1eb43fc404380c2007c07680cf06961eb400a83fb0cae181403295ef048e538c2238087043e39b44a18463119e019caf981ed1db23bb40218df280cb1de4b8d85ab0b4a3b9c23f80ee80c303b41a587ad00461bdc030832f2bd25a2453a4061803e03b43d6802300c20d2c011801507f6195c032824729c6111c043894301865aca032c023002a0fec76f814480c31de4564402980024e7a00fc0230f5a03b41a5801f0052091c119823929c6018400a83fb0cae021c2238943011624dc076834b0052091c11c801f00461cd400a8eed1d4a39a46f98507196501861318ea51c6203f47348e7d2cb2076c6f94029803e1eb4011801507f6057a00fc0ed0696008c33486f70cae00a40328381003e091c36580f7046608e414c810d01da1bdc1a5824704720cb436594e30982008c30295b1065257cc7cd83ed0f3a0eac6638632803f19a437b8065070200a4076834b004600541fd86670cae1824056823d087a007ca688061091e052404b8cbb065a0f5461980811c923864a94846506ca31a2040c01507f6199c32b848f2d1a056c040836504da08a4b008bce812f052400a804904c603a47268e491c32391cb40809707de1f443eb886f0a8e5bca074c263029200040a8938f1012033c0e640d7816221546e3406181da0d2c37086e9015a1b2403280290dee1bbc3049313065a27b200fc0ad0cd21bdc032838101da033c1a587ad0c12018406b8cbb065a1e9400f812081af1eb401180c280c30b1401186f70c124c4c5628a8f065a29d40308a5f01870a0c56440ad809219a437b8065005203b4067834b0046195c30480d729a202b414c814919760cb406580811c9238fca948e372ade38ec4c3832281030124b4680812b6203a2056c06501da1bdc014834b0c1202b406b80ed00ca03e401480cf06961eb401186690cae0a54af4823905fa030c064c0f3019238fc1158e3a81935a3411c95e90506181430486072cb201c42d580e9018e032408d8039039a050c40392cf138e1fbc09240f3844a088c74040c384c603e402480ed019e0d2c0118735002a010400e8e3f1c760d54657884f053e1f1ca6180511c7100760248015008210dc074801d02f2027c06189c701624d7206bc7ad00461e94564406580461eb407680290ef2019426094e315921bd4b2c80690b4a57cc2e2863314823c14526406587c21de43d6801507f6199c32b8eeb0dee03b433480290ef2019421f82fd069631f406580f90092033c0118735002a010497580d7026e01343e3884f01e6012400a8041009a4d7206bc6f701da19a4014877900ca10fc17e834b18fa032c07c8049019e1eb40118735002a010449887c7109e035c079c3551c7d035e498804901ad01961d0804901f200a4076834b18fa032c03280f31c92393400a80412b6237f4446888f0dc21ba43bc87ad0dde16ac4f684630d5a1332079d5b10092008c00a8041086e03a670685d31c1d019601483a1002a010407680cf0f5a008c49887c7115a18141a587350c0e56c406b8e4d025a019428896e881af0054020939e805303b4067834b0f5a008c00a83fb0cd21bdc32b860501e60cbcaf496890052091ca7186cb01ee087c736829508c6047c52a8a7714e6249470d840708322792014c0d701da0d2c37b832f2bd25a2433483810f5a008c39a81150f4a0f540748c3329a204ec70c802906ca31aa09dc00102a90456076834b0dee0cbcaf49689019e1eb4011873504c60a0c64981151bb200a471f8cb31c6d0456024801500820004b12968d02b6045409d87e90fca205c09f82292d1504fe62b87c081af0124076834b0dee0cbcaf496890f5a03e4065813f02ae272c06b413f9c9a376470c8029027d055e07c802302ab589498b968c81d319a437b8381003e03a2079c0ed069619a432b877901e6091c36580f704720a5c0aa413f938a04fa0aac0ed06961bdc51881538cd21bdc21f40f38ef21eb400a83fb0cce195c0798eea8227141c00640f381da1de43d6834b0c1216ac23183e100fe008c076811f00020124065811301e5047e37b83310052) (q (ReplayFast.packedGroup 6 0x5c45580a901ca0144a68803f0c0a1824b628089087a0f44619802d1976581413182fd071e04ec70c402d8cbe19a432b8609052a242c975802d1aed00360068779001616ac2d2971b00e6038c1f18073093a00642318017001e0054020865f0cd21bdc01f80f107ba0f2c1c180830102087c1168dc705761f049c7808b0f3e083c6f38da52e123892045c0170dd25eac3d840838cd21bdc32b80c280e7005c00780e507c658ca006c00b0c1a161c3bc85ab07c6118c00b800f01ca22ac024801501f201441ee94e50196047cb46813b02b6003418485071d450146b128dd8801717bc005403baa2a1662005c5eb001500a609a832e803f0054020802880171ea42f9801f2cb2002a011d06b030d001e00a8ee9000e36da005c5df003e008c1ff800b0cce1bd43048607015e00fc2d4859909ee049c01c80931c3a39547748efd017a374a00fc0230bbe00ec00f85df07fe1ba437a86f70dc233d42d4403b8bbe008c1ff800b0cce1bd405785a90b32031401d8e1d00a241ac019c3e70065014605780c1002a3aec72a8ee91b6e3a541358465010500ee1ff86f71b4e3db41f3832e804700ec2ef83510bbe00ec0058049002e005402086e90dea19a437b86ef0cae181430486e100ce030429e80510046217c98983e7065a58d4027810d0f721fbc0a6814b011a04449ed89011caa57f470b4023801600ecade85df00a219a432b82952bea008c70e8e551c6a385c4c68ea8804719a432b829500e607ecafa82630bbe030403395bd0092197c07380232e0e57c4b3f804f053e0412039c6090215014697580ba8077002c37486f50dee1824370803b119e02a42ef8cf50b52118c028931300df0ccc1f38065ad1229fa028c8cf0092005437b80f900ca0cbc70e8d0100a1019607c88cf00920054a6f8e1d016a01467798e551bf2044c71a403b807e002c02480170cd21bdc32b86050c12019c01d806510be4c4c406833304c60f9cb44963501f6014453f40658dea1ba4005803b0bbe14f4050803f0b96197c33386f70dde181430486e11c3a0194197806f27c2023c0a7406f802a1bdc19786e11a02019c02086e90cd21bbc302890b01124f6c75d8e551bf257ec0dd8ed480cb002c01d85df01421bdc0258333026a0f44a4281a50cbe1ba4370859b2dc606aa025c0170cd2581402540519caa06ec6fc404bae4a242a01dc6f50dee04c404d85df017500ce37b8333002e5a245378a7314da065c53e401f910602ea005c00b07fe177c33386f50b52166400f84f70175007e1f086f50dd214f432f86670cd21bdc37786050c121b841e580bb096a4f6c044808f04325022005c00b2b7a0f842ef8351015a0f742ef802308c61bd4374853d0182032c07c80490b960054020865f0dee1bbc30286070dc24fb4b7493db011e57c402787b928b638d43f78e491c1a3b84a67849e80170f842ef85cb0dd21bd437b86e107ba007c4678cf50b52118c70e800b26e64bac13180cb007e59fc14f8033023e1d4c74a403381f200541fd85b700de132c44982ca8017233c304800b0102359c0458830801703e433486f70662032c21f82630066013400580d91b8a36e46e083671b7900ce01f8049002a010403987c5112a202c01981d3023d00ce00a83fb099616da00fc01f0066166c2ef80bb25d60e5c0d240338bbe008eb7180ba803f177c37a86e9002e197c33486f70dc233d409889cd0b520f2c70e87a10f5e026c0638383057e07d474a4017802e00ec0c4801f0bee4f7a00fc03b006600ec00b85ed002a0fec33386570f4a007c40e85aa803f007c01d80170f561d642f6875d031200541fd86670cae154437b832f002e008c30480f71a265a2201dc03b0696035400b40438e7e209c1c38cfe80770fa400b401f87c6005e01d8023003e1d640218059021a016c52c804b00ae395400a804100ce005c9ae4043803e00cc00f80fd00ca00ec0288043020d043675482251cfd041e0c286f70c1252f41969313046a41ac4d8828301ff0ffc2d540fd8f4a00ec028955b00865a2437b8331004629fa032c01f0ac217d42f18aba80a303f400a83fb00a23b7c1958107003e010c37b803b00ca0cbc0c2844510e60cb2032c60900ca03fc101810bac9e4f8207fc051002a0fec07e832b00ca007c0c28edf020e010c32b86e90cd21bbc14a8f3880cb01447278051003e00ec3ac8d010086000407f806480a3010c00f86f700a200ec085832f0bd211140c2856f2db21e942f489b28217007ca5e803b0c12010c334865701fa014423f829904065a2400f87591a0203c4032c023002a043453b840714e501463d2801f0076014437b80430eb217ac19796592db20bf439a86f500d25774afd810b1cb23a52028c0f9003e00541fd803b0eb23abc6808115066a52f4086801507f6007c3ac8eaf008603e40118e551d52594c0288064822b00541fd803b003e1d646808eaf0cae010c07c80fd0cd20a5408a9689021904563a483fe821700541fd8eaf01f20104085410d80461cd400a8041124a042e7548de91ca903fe75b8ea5060e37ca07ec01f0eb23be43d281a880cb0054020806481ef29c453d8a75098a3ba2079d32d01df099c1358d9881db05b40b38dd4815b182414580ac81d3014c76e4043808600cc00f40c386621c32056c3270405010e00f80430ac21d52021c043003e) (ReplayFast.packedGroup 6 0xd400e800d001601240198053050641ac1ac881b00cf0f9cb448a551d7639ac1368db680cb0cbcaad80648067002c00680350092007400b801507f61814029828320d60d6401983ff1caa0f9cb44806114ea29f453b8a7914e22884b0095750452001a019c28320d6012433486f7101a0e0401940538016003401a805307ce556a029c0490dee01ba024c0170dee182400180af26260cca01ac3e1001900760068013802e50fa006c00d001600d40c093df001a004c141800b003a1de401a80490cae005c32f86090d9e0fa41ff80530006080c5ff80f680a7004c141800b0ef200d41f486f70c1202fc19640498302040c49b40358026002c006801d006a1e9c141881b01e2127400b87fd0ef216b400a80410f3618cc02480511d2a3aec7798ea91b6e3b7471a8e5910fa1f4443f4051893a005c3fe86e90dea161c08c85c88093005c00a8605068a57d472a8e951d7603bc57889bb1cd636dc30581bd0e76298a01ac00b001a004c00e87790506005c01a966b030a5b64b2c8089126e3a5472c8372806b3954016c02d2ce256f4b3d402d802a3a547748ef32c6239640ba893119cd00760098019802e5922009c00d0016004c0c093df003a00640068013001600fc1f483d70cbe19a4a2595f105761814304821d2cba3aa200ec00d0026002c00b88ab2cc603fa00cc3e30027003400580170cbe195c009856d2cd616942e18ac30f61004e009800d0016005c32f86570c120074024802d019e1ab4367849d0032014440d80f100a6080c0ff922105fa087cac8879f006a5c6c33486f707020f1201acdc7002a01041fd829f27ee59647408dfb0069014e00a8041019603a474a80f31d75014632b865f0d9e1ab400a804107f6199c334860504c6369c14a82112b7a11fc04f80b10522014c0288e3b1b7e03ac33540538c0a087c0ef80b480a3000400a80412bf21f147418e811c3e370c4058c5080930074009800d0cd2195cafa82951caa012440d8e951d7603bc5328ebb2cf23952024c00b002e197c33486f70cae1b3c3d8879306f63aecb1882b0807f002cade8050803b004c006800b002e005402086f70c1222ac02480f9007e033c029801d19760cb406595b11bb629fc027935d2a51007606780f9002e181431a800b1b4e557cade82391592032400b86050c7610f413180f9009218d4356801500820074b288e3a80a7005c30286350d5a005402086f70c12000c1968cbb0472098c31d9509087a039c0338053265a08acb2d8e3e80cf38a4723403f802e22ac005803f01fd01461ff8ece807f19a400b800d2bea004c30296c5087a195c14a88ab25d60c52009c00d0016005c32f8657002600fc561966a807f002c0068013002e003c32f8657007e1b3c24e801907ba033c028881b2e3603c40678019002a010433486f7087e0c9c07480cb26ba3952028c3dd0cae197c36786ad002a01041fd86670cd2098c1d095b11a02019cafd866b265a5b3c700403f801600340098017001e22ac01f879f079619a437b8383008f005c503403f801600541fd86670cae0424ade848e8027005c007801507f6181431a8e951caa39641ee8ea902e6004c757849d14b1004e0008015008224849ae400d801a002c00982830f4e005c30286350052022a009c779001b003401f800b002e1ba432f86f50cae011c5618fdf00a2004c3674051802e512c6774047808e003401f800b002e181431a808b0052369c08188a6808f0f8c01f40298dee18240148202807f0034aee805114b200fc00580170cbe1bdc32b8609011a0cbc0168d010d9e011cafd809304064f846d38e7908fe17042d3408d8016003401f80512bba296400b865f0cae062c2ad808d1586011ca6f962d012604d4b02823705c5024e0338017002a010437b833300063954076935c811b57742ad8a59002e005402086050f621e4c04581352c0a08dc13181e71bf23a5472a8ec71cfe05b400082fa8117005c33486f70cae0ccc14a80031d2a3aec73594c104ce2952039c3bf27b9014601f800d0016005c37b8605089233bcb628a310472000c032403f80165c6c005800d007e0f74aee8a59002e003c374865f0dea1bdc37786570dc2014403986cf008e025c25289da80e7005c3d8808104ba37e474a8e551d5238d410f893b02de214a028c00b002e003c006865f0cd21bdc32b8331087e0a5c02880e30d9d014637b8331002e1ec412e95d714f500fe0058017001a1124a2b8cee805b028c3d8400d801a002c00b86f70c1200b401f805105060fa40394051807e00b4006800b002e00541fd86670dee195c2d585a52e36513c2bc83e913320cbc4e6800301260f5c75d8df91d8e3aa40cc8e34807f00b4006800b002e1bdc304803f05060144039c32f0006080cb448a7314fa14047794051807e0a0c016800d0016005c00a86f7026a0ccc0018ebb1de653546fc403f805a003400580170cbe19a437b86570c125c6c054803f07da0cbc3c987b114fe1b3cb4480e30532080a01fc00b001a00b4b8d86690dee0e042d58463007e197c32b86050c120f4402886cf0f3e127407186330032156c14c81352b4a04f2028c0170f62048c779402d801a002c00b86050c6a00b43d380170dee0fa4197800300a100b600b86050c6a1e9c00b88ab001a002c37b85ab2e360ffc054802d065e0146af48064805b)))) (q (q (ReplayFast.packedGroup 6 0xb846e7809d1be63a3c0268171265a08ac1f48ea4800f00040038009002e515c77c80172a41001e0038001002e00541fd800b11563b7a005c0171156002400b80012bde28fc00a8ee308ca36c4005803f0149002e00480171726523469f40098f5e005c3028635000f3be4000c0070012000403b807503ad0026000807700f6005c003857700120a0c0008007002601d401292d1001a002a004c001000e0024009c017007a016c02b86e90dea4b1c2ba890100762862004c0130002009400482110019004e4a08000801b001c0008017001e02642c393c08017045c00b803d00b6015c2f340098002015403640078cbe000402a866700b6177c25f400180320fac00e801300520064004800d0dd21bdc00f828320d6001c1f3881b019e0cb477e815903da381406b8a59021a3954000801500821f14405935d03a2173c02240078032007c141906b003a004c0148009001a002c37b8ee70046033c19687491caa381408680171726523475d8db7037a001a011c3e70031007e00c800d0016005c374865f003e1b3401a401f803a00a400c800d00163b9c023879f18020f5416d82e1056215fc755401d87c20062009c01300330074141802d0016182405f80230dee19a4016801d001600341418009030200641eb837b0f3618cc1f4801f0dd23bf475d832d02b2010a016c01d0ef20a0c016881b00520064006800b006600eeb488e5480673a5472a8db717ea3aea016c029003200240058e55004600b2014c009001a002c00b86e90dea15b4b35843b2cb2150a00cc0190039008e3bc801c803f002400686670dea00ea00ec0090016008c0c093df003e0024011801d001a002c32f86670dea1bdc32b860907fe1b3c2d38599289634cc01481ff00a20fa419640298742369a011c01d01e20024006800b002e005402086e90dea19a437b86ef0cae181430486e1003e008c14c80292bea07fc910808f043e59ac06796590a7a013c9ed8efd14b2144c3dc835f132e3b72014c01d0cd2195c0118299003e0024006800b0dd2197c37b8e551d7600a43ca83bf07a20ac419694bd2d2100a600e86690cae0a6474a8ebb01de0034004800b002e197c3d886cf0ffa5a445fc4023802e002400586570cbe007c00680510d9e1ff472a96911729007e011801d8016002437b86e10dea003437495bd19ea1692004c00907d6002400e801f050600cc02480291d2a3aec07786f7050600a419983e92d122b8a024c019003d00ce14186f70c1204ac1f4832f0406006474a8ebb1cd637e471a8267036a012a00fc01d001219a432b801f053200cc0148e951d7603bc37b8029066619a4025872507ae0dea019c01f0047005c45583ff0091007e004800d0016005c374865f0cae007c01186cf15061ec2011c009003a003400b86690dee195c302863507d20cbcaf48032803b0f8c004c00d001200740298023015e0184141906b06b2019a030c01d004602bc00486f700ca0f9c0044053802e197c33386cb190e55ea00ec0090c124c4c01180130dee0ccc00b801507f6014c406881b01524ebc1f39689124a0072029c00b001a002414182e1008f005c374865f006b50f43d8402387c2002633486570046011c01a8299015e03c40148e551d2a3aec0778af101de00547358df91b6e5304113800902da2e3420387d48097530452a403580461bdc023804b065e014c0148283066a003400580170cbe195c00f86cf0f62220401a40538046011c72a86690cae0a54006800b10363a5477e8ebb1dd239ac6fc82670ba206ec52f404b808e008c006800b0dd2197c32b804b00525814141801f0d9e32441e887948097011c01186f71caa0ccc000804b01523aec6fc8e3529824c5a025c0a10095011e005800d0ef2014430480530f3e01a41018395008e1824029806904060e5401183cb010208b4334865f05760034005877900a21e7c32b86cf003e0182034c02300a60f2c040822d0cd2197c15d800d00161de4028879f0cae1b3c00f8017072e281c030c633182a4ed2029c7790cae197c011800b001a0144367801f0cd21bdc14b83dd0662020c21f80c511b5014600b86e90cbe3afc3d84023802e22ac302863500460ffc3d38049801616aa011c017115600343028023047218ec21e96268047008c00b86050c6a0034334865700670a5425d40238ef2005c455800b01fe1de401f86f7004600cc09483dd0662054a01fc01729f900ce01183dd0796005c30286350f3e1de41318397006500d6b3f80ba8067032c00b86050c6a1ab4455800d0016005402086f500d2233c0b28ddb0fbe013c42689031c75008e304807e803f002c071401d9d7639547548e6b1bf238d400080610452106a006c00d07d600d400e800d0dee007c0118033050641ac40d83e7065a3aec7358bff03ee36da019c023001a007c019800b006a007401f804920d6005c3fe849d01ae0124b3782fd019e296400a804107aa0b4c72a8ea91d8e540c000810d184d008e00f800d002e00cc00580350cd21bdc3048003007e0cb4989809900460dec9ee402380e6014200fc033006a0074006800b002a0fec7578023007e041c0678e551c0a0434b149631003d012637b832d17fe29fa01fc3e70019008e01a800d0016005c37b8003007e0a0c011403f8016005c0018033006a003437b8609007e026498981868067) (q (ReplayFast.packedGroup 6 0x10451a83a70d0e2fdc52987a70f4a29345278a0728ba094c524820f11dd004e2ef85ef0be617ac009404197ee294c3d387a5149a293c503945d146e083c16395391491005e3e68016800300040204067800201ca030c0010151016e0008080802700040094031800200c200fc001003d016600080f480af00040304055800212c2005c001001500e600089f8805700044fa40278002278a012c00113a5003e0008636800b00e4000c05500b6000425b897d0f3625f403b892300ea032c0eb80050002009401585c90ef2161c2cf8071019a17ea002c005000202d2002c005001e009c3cb897c804f00043fc802a801f00142e0874a800b000400285c7141d001605d807700ea016c02c807900f6015c4ba96dd125e255c4a9800f07560ef4682894712322374847800512d5003e007897500ee01e403a807b2dba24bc4ab89531246016c013806712d62f8c4a3961527fa000c4d240678176016c02c807900f6001631f8004801f02ec491800f011202dc4b7400180ee01d406581d712fa02ec06580950d0a000403a84510ed2248c0138025015a128c2e081a300e2031405e80670bfd02b64be80bb019602543428001127a009c012808912de02dcbf680ad0ef90006065807700ea02ec4be8027004a02540eb80010b3e02b60d180bc800302ec03a807b12fa02fc4af896f00ee01e405696dd124602646a5891711360004246894b0642257205fc95f017625bc03b807900ea01ec05696dd124602646a58915116625f404a868508a2075c3b48027004a06844ab80bd2bc62584bae92b92576128c03380be815b030405689608183016c02a882a815b25f40608799017602b2060c0251246009c2bc81a312fa01dc03a85bf03ae1e5c00780c880af02ec4b740018176032c03a807b018e130403b805b00aa015c03c896f2782026441596dd000203044ae853b16ea257a000c0bb0196031c9e08027004a06841bc809509460004342897c81971ea44be40c787ae031a05ec923004a084405e40c9828e0312063c0710796031649185fb1d9a11fcb1b40c38f3a000a060c07700f615dc3a5856e80a3014419740bf9246160c03885fe817b01c42c540bb8f4e25f205ac5bd141d02c633a82dc81231c5436e40859c5e2eaa022c0450f5e02c2022d49108924cf411987310d465d3c022846b02fe024404284b701be25e2042c04508d605fca4880850e621a8cba78449267a08cc04884dd291d02163ac9490808b52446a0852309f21bc499e87310d465d3c04280b5096a274410984b50cb6011425b40b5a78652443639731292102c6a48933d04661584a4740ab88a202aa020c11d05ea0102057c68904a2010a056c05500b6283c5c8809481571a2402140738bc201ca054c3bd0d4a4ff2052c5b1116e24644b8857a814708ac35940a191da027e48c809d91a2552204dd33d29220bcca0b409996d21e945ca406580ca1decb8d40978526363c1a64093832213b431886d50db622e48af86510c925f7a047c3af0e4218c445c915f0ca2192442e836e810304744f889e707560202046c5eb0eba1102045c02116a5022602b93ca80cb161c03287270e561722041c98b0625013e395804e8103063c3c6407f8e2a1ef46824013802617f203ec4eb0b6221ea039c5dd002501b6390869900d901be60f8c2b188d01b61d98d6a805b00b45d4406b8f4a2bd2009c7a9002501a65a88baf16e2065c59e4031adca00c2008c19116a10006000801080cf000468740658002292a030c00110c5014e000859280a300040ca404f80021eda026c0012329012e00088de8093000415540478002548a022c0010155010e00086708083000437d401394a21e840094035968e2e22009c0130b362e2c3d68bb319b61eb45d980350026166c6b887af0082246448b891511ba22fca138ba5175e2dc45d588190c2e1c04ba38339167901061b19427174a2ebc5b8860309d601049c48b25136a2cf2020c787167900fe5c48b4716cd00be0178ba8806b004c3d68034807b23fc39c40358bbe166c3d78bb317162ebc5b8871f16fe00d45d584eb0a921c043dd85530cf246ea01dcb45050a2cba01bc07d15ed00c6018803708be18da009c7af002500d65bf85b5171500ce59883b3160d00be2c08d6c805b33045688cf880471a3c30a401380461eb400985df2cb216a401684f5170214f43988baf167a2e941428be3271100b63d6801302662ebc5b88b7f29de227c48492d4805322445a1401394a22eac00980238f422eca009c5df0f5a336c01185a928ba007c0c78013167a2c945d78b7116c22bdc1a48139071a02e4402870a8047336c0118b3d164a2ebc4968b0e803b034cb6b80870039004e1de945d072e0b7c0094023872a01aa00fc9f9079627ea00ed6e301a2034c15c802f01b9006e5a783af1675006622d92c905ee125a00bc4d3092900562a78d7c80270e5c147400d8e12006a005c2f113f90026a3486470c89001e1cb8bc68003000477c80090016001c01f88a6801700040058ef9002a0fec0008edf002e22aa005c0011df200040048007007e002cb308df2801700040058db1002e0054006846511563b8a006c0011dda0054283800b1b6200fc00380170dd21bd468f8a9904ee06fc75b800f133614f2005c0170c0a18d4356801500023bb42198007008252c4b7189ef04c6) (ReplayFast.packedGroup 6 0x2cac5ad8b17116255a41d58b0101062ba200acb5d000625b45908b8317362db409c84090a0242ac84090a700c2426a002c01500461e9c1d1945d023a5e64002836312da00c4003868d293e2d7448b8b6d000e1e9c9fa4005800e00c400a8023023a0e8cbcc945d000a2c045aa85010e020242002c01500461e9404c8041023a0e8cbcc945d05e200c43bf8007098a19dc04980a10b5a00e44b4819d03d6018c01688e711ca221c41289111a0a0eac983959d091a50b4ab18027263a090c337805500b6012405c800508d209c461c83fb08b22c12016d5490061005600380310f4a2da4016851f00521404017803300d60054a058cec80d700c402fc7a70f4a1dfc5444033805a00bc00387a500621e9c28f802916d21dfc4b6803316960f9448388d12a921d02019c0310f4a2da4016802f0b665ae45a2402f800e1e9401887a70a3e00a45b48285005e2cac0188007050a5ddc59a402f800e514c018402d800e00c43d28b690f4e01043bf8769005e00cc5b3802d0b62256c126891516aa01340398347168500ce003803107461e945b48501007e1c0438a85b100ba13ac4d682e90aa60d1419788972e7d00be01887a516d21e9c1d18041000e00cc280802f00be01bc64083b31959017e1d587150efe16c403e807b038e2cd405886d6805f1c0438a802f09d601f4318878d113e5d4a017c77f005e22c43914033800e00c43d28b690f4e0e8c38a877f16ce00b4019895b0102246457f8cab19ee237434b867511621ef45a5809b00bd00ce4668c29076632aa018c79b0065008628f836d08aa167c00387a50f52140400197ed09c630142c883e30ada04bc4d78746800f001c020401b8b620932003c00700422f6c3d287a717521ea45c9879b16be043c04f9324800f1e940038b2317b6006ca2e939a80432f6c3d2800716461ea45c9851f00462e245a780711675001e3d287a917261e6c17e8003000e008c06d81a526f200c2003c7a90f4a0bf400187a717522e4c3cd808707320084bf68b9d16be2dbc13a84c500d61a1c00382532736043c03a89192649021e3d287a70f3602540c78ba9169e2ec41c48087167502563d487a505fa000c3d38ba917261e6c2718b6f16be2ec45a492b116f9024e2d9854d1af9023e1c6949680b72be457283b315c100c602d915307121de489f4001809200c40004005814e3dc40478005191612d2047c0a71ee21084002408d80261ec2045c7a1013102263b38672810f0ebc2024083874a5fc2005c39b001502062d8809280e316c4047406183160232022c0452ad901763b28c0a80b72d3c3d28b50804f1b8c37c86eb004e0df42c484fe802300445c540538d5a28ca01ec6750f7900ce045836317661e945b9402b88a2014a011c7a9007a00cc33a802100562d9c3d28b690b62008c66188e112324ea4468805b0dfe183cbba805c80b700ac3d28b6e804700840158b670f4a2da401e803300b61a145b784630b6219d430086910ec61c5451286ff281624fc48c89151b5a15342ab855507f64ea446e88d11166028c30786b100ba1304264967d00460184225844f091e321497589ff148a282a030c6530af6099427989911909016e5b48b55089a015e04e80a480672dac015c7a500561ea4a39402b807a00843b4802b0066015c02d82591636172c2808715170a2fc4bbb81f115da2d5c35580aa80b700f40408b8480af172c28087010e2a1a443b184eb01122894605940b122e1b643978b1e806700ac010803d0d221d8c1cc87a50f364de45918a2f00661e1448c891511a222cc02b84eb181651f444c82e9031e508c1c08c2304a628045e540578f4a2e22019c7a50056008401e872119a2008438e87210f4a172c1cc803319ba015c3428060806700841cc87a50e424e6c38f8b112ab21e32015c02107321e94178803300561c4c390871f00b63342015c03328ba008401e87a50f364de46168919105a4e6c041878d031e5c4403887a507320084a2e80332736020c3c6818f2a2e5c44178945f07a20cb465d83810cca32fc01e879b26f230b448b88a5023a00ac315841725962df2041c7a5171200cea2e8021007a00cc48b871517f900ce38a932512b600ca038caf5161a2e8c59d405796d216c42758691164628bc44c8cb908ce336201ec7a50f522da403886850f520e6401087a50f4e2ea402b8b6d012a153c3808715007a311434c95670f0900f62a787010e2a13ac01e40718f520e64ad780870b46020c3d287a70042025404b80210f4e02541cc85a3010e56bc04182030f4a4afcab197d32662104c0388003183249c204bcc4b0b460eac1eb809700063f2cb088100812f2aac55f8789153d021e1cc95af0d0e094c3d485a30ae634dc37295412efe5a6c1ea808726c5020601080330101025604484a11ac502262d88098810322c43d4850116cd00f62a9803c80f71c04390876318160cdc4d64079821e00fc59d8b2d16261cdc5944077962a0a14589404384aa1174021407588124ea44458611258211a2039cbd117920a145ef4045884a0112038cacd14f629845558885153d01060208a50808f0ef4a2e82d30a36011c04b404197ee294c0398a37008228e43d28a4f147624b4038407380e62fdc17f407380e628d41cf8259077a0b4c9628ccd0a3501ce0208a390f4a293c5249569147501c63d38a4c8083))) (q (ReplayFast.packedGroup 6 0xc41b1805b00a200242d68055001602642d9806109ea011401f8003006a04741788071009e2f540034003802a002402880050062002c04c85b300c216b402d800305d6009c27a8045007e016c028872b00320d0c0084015801201440028031001602642d980610b5a010400f818f00aa016c1c28397072a0f84b0880b7005e00d41758139002a200c41f808f0382305c13485cf20dd00561ca8035072e00bc9d488bb0051002e2d6801680130104028869100b61c843c28917107a002c0048385072a00d400a80550e160d2400d401580b60e541cb802f122a200448b883d11360f8404c803505d60e140c7804100aa584419081390e16305c04781c100c20d24059826909ea001c83980471e0d0026028869100b61c843c28917107a24640208015005e004ca2e9423006a00dc174800900a90056028869100b61c843c2891911ba0014018876f04a600e434492ef0029006e3d68006802b017c02d8697007d002e48b889b1232010400f805500164d44012809900265c4401a83210b820182009c05f11a22804017400b80aa245c41e804100b60e141cb8395005e00d41758009982e07c40144005800a002c00f85ad0b760264028800900b6027c2b8400b8012014402c844d0016015c04c400b80b20144004869100ea0014231800b28ba0ef49a8885b003a0e14020802f0172004a005c05100b6017c1d987212f2a24644168005001216f401182a9005e0e5c129951707025e9417486ed0df20d0c01f400580820024028818f000a0164231805b001651741de8039006e007401780b900260264037801a802700d402d80130f5a3e6400383dd06923e3a005c05100b2016c390805f07665e5448a88b32dde0152002c0090cee014402d8721033a067c01680050072017c1d997951232237400a803505e2002c014869700fe01da00ac05100b6017c1d987212f2a24644688009002a1eb4aa48098802b014402d83b30e425e5448b88bf1942001a002c041005e02e423188bd005a0674004867706c6014402d872100060054003800500665174038807307665e541228919105209c40f586fc8067010402d8035006e0d247c393ff0f910056020802f0172118c45e802d0012000c3d68099098a00cc020876f1f4a3e64029803725664f7c00a402d808200242318385072e0e541ba802f117a02e403687ad0132131433f805f005a012a036c03500b6000c0038349004e004c1ee8f8e801301541b1805100b61c843b180290012019404c803b000e2884280803f2d72018427493f30a12225c1758911006a1e1c038400980aa00a4382836300a20164004806500dd0026275805100b61c84036800900e20bac01a4077807e1ca400340758802018201dc7ab0075019e340803a80cb1ebc01d402d8d5a00b201cc76f0071011e033806480330be42e089a52546006200bc59b002d00e61cb8046804b0094033803880a3000c028404392324ea445d88eb005e01340184011a846017a007c4e909d60184b5c80588007000c46e879f0076020c02f805b001e00444d1879d077e01a2008c05b0f42026400188d10f3e00ec041805f0d261e742e285c7000e0164030871b0a9a1d9427880290cea11c435982e905de01dc03c8048801f00fc84780808007022c001879f007601f4262803110b201ec020804908a21a9c041805f0ed601d405786890086016c46c818f00221714007407b8106017c0248aa700b5000e45b804100f61a9c2e583bf00065bdcbd5818f00c2578402c400380f61e543ce8eb30005008e103933d004501f6042808700fa01642d78d0b00c1021e2e588c70baa1e74003850100a9020e3d0808310ae0182041c08300b2021403d83c32f5502163ce80688107021403d947b0106030c02040858092020c01a80990f3a001c38c870305da0102041c0990082517402495e3116a22fc3ce80070f6600a2040c79d000d0086300802080fb171403e40058d5a001203ec54100f7016c3cf86ed00f20efc396872700f61aa412c977d28ba0f8415d82070076001c01f80350c2e5034650407b8e5a1c9c01d8007007e00bc383805e80f30efca424005800a023201bc005006d0046002801080ef00140424075800a3e4a034c00500d101ce0028e2e80e300149c4406f800a4dba035c00512f5018e002897680c300145bf405f800a2c3a02dc005167901660028b8a80ab00145b84051800a2eca024c00516a100fe0028ba4807700145d54035800a2c92019c0050b5500c60028b60805f001457b402d800a1a2a014c005173d009e00281f880475c14002c7a90009006e00d8570804313a43828088802b0bc400a8058800f001c5d740158e861d74028400580460054002800700621dfc3d2864f0132010400180270082001c01880770e061c543d2802116520bac014813900ba2ddc01f8d73007500860188007050a0104018877f0f4a001c014802100f1008e01880150046017a013c7a71511008e0038031002a176c38a87a50d22131433b80290a022614a8f8d4316921c3c0168034802b001c01880230f4a0014020809906c60e6400197ed007258443d38015004e024c0178b19165a2dac496956917ba2c0c57583ab010500be33b84c50e2a1404a8f898516f200b6b5c8b98804f00c400387a5000a0d8c01180410732000cbf680392c221e9c00a8b550a02) (q (ReplayFast.packedGroup 3 0x23d4b4c836b00c2139c02c84c10e561db495885c10d5606ac0708000800b014402d8721000601a401d8049075e4c9448b82ef0ec62f8c01f80290c021c1400788f48007015402d80050062000c0048917117e00ec00380510e4201949b680988013019c02887870056017a001c00500621dbc02d805100061eb40038009006a002c3c3805f009a00bcab480288017140c01a400980061eb4003836300a2016c39082f100e20e541d99795007a00a2001c00300b2014402d87210132002401a82eb00aa1c2402e400980a2016c001806f0ae2246446e800500621dbc1b1945d00e2004c12986890d2e4bbc01f4003800a) (ReplayFast.packedGroup 2 0x28805b0e42000c034803b00920ebc9928915255a000401a95270f5a0264035806300aa190c02c876d00820c3c1c4813900be1b4c021800c80030154014800500be0474028805b0e42000c034803b00920ebc992891911a2245448b82ef0ec6180433a87050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37396 : (runProg 6 (evenMask 217) (s37396,get4 s37396 0) p37396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h78 h79 h91 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37396 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z6997 u46 46),(R u1 Z4 1)⟩,⟨(R Z914 u114 114),(R Z4557 u106 106),Z7588,(R Z914 u114 114)⟩,⟨Z1720,Z5186,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6186,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z166 68),Z3647,Z7125,(R u68 Z166 68)⟩,⟨Z1113,(R Z4798 u78 78),Z7797,Z1113⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨(R u117 Z2782 117),Z6450,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3859,Z7295,(R u68 Z367 68)⟩,⟨Z1290,(R (R Z4925 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2138,Z5552,Z2138,Z2138⟩,⟨(R u57 Z2949 57),Z6716,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4120 u15 15) u79 79),Z7434,(R u68 Z583 68)⟩,⟨Z1498,(R (R Z5028 u15 15) u79 79),Z1498,Z1498⟩,⟨(R Z2320 u46 46),Z5865,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3230,Z6824,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,Z7053,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4658,Z7645,(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),(R Z5215 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2648,Z6250,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z206 65),Z3716,(R Z7159 u46 46),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z4847 u62 62) u78 78),Z1134,Z1134⟩,⟨(R u103 Z2010 103),(R Z5413 u62 62),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2843 117),Z6510,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z7330 u52 52),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z4948 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2216,(R (R Z5666 u106 106) u114 114),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z6740,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4194 u91 91),Z7461,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2388,Z5986,Z2388,Z2388⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6861 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3569,Z7072,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R Z7685 u52 52),Z1018⟩,⟨(R u68 Z1859 68),Z5282,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6310,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z254,Z3758,Z7192,Z254⟩,⟨Z1180,(R (R Z4881 u62 62) u78 78),Z1180,Z1180⟩,⟨Z2030,(R (R Z5469 u91 91) u106 106),Z2030,Z2030⟩,⟨(R u128 Z2896 128),Z6581,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z466,(R (R Z4044 u62 62) u78 78),(R Z7360 u52 52),Z466⟩,⟨Z1358,(R (R Z4967 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2240,(R Z5773 u106 106),Z2240,Z2240⟩,⟨(R u128 Z3083 128),Z6769,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4266,(R (R Z7484 u46 46) u52 52),(R Z675 u46 46)⟩,⟨(R u96 Z1588 96),Z5080,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2438 103),Z6046,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,Z6904,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3601,Z7095,(R u4 Z145 4)⟩,⟨Z1070,(R Z4764 u78 78),(R Z7739 u52 52),Z1070⟩,⟨(R u117 Z1917 117),(R (R Z5317 u91 91) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6370,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3806,(R Z7244 u46 46),(R u103 Z323 103)⟩,⟨(R u96 Z1223 96),(R (R Z4904 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2071,(R Z5502 u91 91),Z2071,Z2071⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4092 u15 15) u79 79),(R Z7407 u46 46),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),(R (R (R Z5000 u15 15) u62 62) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,(R Z5817 u114 114),Z2274,Z2274⟩,⟨Z3102,(R Z6789 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4362 u62 62) u91 91),Z7523,(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5156 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2484,Z6126,Z2484,Z2484⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R Z7018 u46 46),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4566 u106 106) u114 114),Z7599,Z922⟩,⟨Z1729,(R Z5193 u91 91),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6202,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3674,Z7132,(R u68 Z170 68)⟩,⟨Z1118,(R (R (R Z4811 u62 62) u78 78) u91 91),(R Z7810 u52 52),Z1118⟩,⟨Z1970,Z5393,Z1970,Z1970⟩,⟨(R u117 Z2789 117),Z6466,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3863,Z7300,(R u68 Z377 68)⟩,⟨Z1302,(R (R Z4930 u15 15) u79 79),Z1302,Z1302⟩,⟨(R Z2157 u46 46),Z5562,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z6721,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4130 u91 91),(R Z7442 u52 52),(R u68 Z590 68)⟩,⟨Z1506,(R (R Z5033 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2328,Z5923,Z2328,Z2328⟩,⟨(R Z3234 u64 64),Z6830,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z7058,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4686 u62 62) u114 114),Z7649,(R u4 Z984 4)⟩,⟨Z1818,(R Z5225 u106 106),Z1818,Z1818⟩,⟨Z2661,Z6266,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z213 65),Z3726,(R Z7165 u52 52),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z4861 u78 78) u106 106),Z1151,Z1151⟩,⟨(R u103 Z2016 103),(R Z5417 u62 62),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2847 117),(R Z6526 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3994 u78 78),Z7337,(R u65 Z427 65)⟩,⟨Z1334,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1334,Z1334⟩,⟨Z2222,(R Z5697 u114 114),Z2222,Z2222⟩,⟨(R u121 Z3027 121),(R Z6746 u52 52),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4208,(R Z7466 u52 52),(R Z650 u78 78)⟩,⟨(R Z1551 u78 78),(R (R Z5051 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6002,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6878 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,Z7077,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z7692,(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z5290 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6326,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,Z3762,(R Z7200 u52 52),Z270⟩,⟨Z1192,(R (R Z4887 u62 62) u78 78),Z1192,Z1192⟩,⟨Z2050,(R Z5478 u91 91),Z2050,Z2050⟩,⟨(R u128 Z2903 128),Z6602,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4059 u15 15) u79 79),Z7383,(R Z490 u106 106)⟩,⟨Z1398,(R (R Z4972 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2245,(R (R Z5778 u106 106) u114 114),Z2245,Z2245⟩,⟨Z3087,Z6774,Z3087,Z3087⟩⟩,⟨⟨Z771,Z4286,Z7501,Z771⟩,⟨(R u96 Z1635 96),(R (R Z5092 u91 91) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2450 u79 79),Z6074,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3610,Z7108,(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4782 u62 62) u78 78),(R Z7755 u46 46),Z1088⟩,⟨(R Z1946 u46 46),Z5328,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6386 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3828,(R Z7255 u52 52),(R u4 Z339 4)⟩,⟨Z1235,(R (R Z4909 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5507 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R Z6666 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7414,(R u4 Z554 4)⟩,⟨Z1469,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨Z2285,(R Z5827 u114 114),Z2285,Z2285⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6797,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,(R Z4398 u114 114),(R Z7529 u52 52),Z859⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5163 u62 62),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2491,Z6138,Z2491,Z2491⟩,⟨Z3417,Z6950,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R (R Z7032 u46 46) u52 52),(R u1 Z13 1)⟩,⟨Z941,(R (R Z4582 u62 62) u106 106),(R Z7623 u46 46),Z941⟩,⟨(R (R Z1762 u106 106) u114 114),Z5200,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2585,(R Z6218 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3692,Z7140,(R u68 Z174 68)⟩,⟨Z1122,(R Z4822 u78 78),(R Z7833 u46 46),Z1122⟩,⟨Z1974,Z5399,Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R Z6480 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,Z3880,(R Z7305 u52 52),Z387⟩,⟨Z1312,(R (R Z4936 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2189,(R (R Z5575 u62 62) u114 114),Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u114 114),Z6732,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z609,(R Z4151 u106 106),(R Z7449 u46 46),Z609⟩,⟨(R (R Z1522 u32 32) u62 62),(R (R Z5038 u15 15) u79 79),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2342,Z5958,Z2342,Z2342⟩,⟨(R u128 Z3245 128),Z6839,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7062,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4722 u62 62),(R Z7658 u52 52),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5233 u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,(R Z6278 u46 46),Z2697,Z2697⟩⟩,⟨⟨Z225,Z3733,Z7175,Z225⟩,⟨Z1165,(R (R Z4867 u78 78) u106 106),Z1165,Z1165⟩,⟨(R u103 Z2022 103),(R Z5427 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6546,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4023 u78 78),Z7344,Z436⟩,⟨Z1338,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1338,Z1338⟩,⟨Z2226,(R (R Z5759 u62 62) u106 106),Z2226,Z2226⟩,⟨(R u121 Z3039 121),Z6754,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z655,Z4242,(R Z7472 u52 52),Z655⟩,⟨Z1568,(R (R Z5055 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2404,(R Z6014 u46 46),Z2404,Z2404⟩,⟨(R u128 Z3311 128),Z6887,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3586,Z7084,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79),(R Z7708 u46 46),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5302 u114 114),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),(R Z6336 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3778,Z7220,(R Z279 u78 78)⟩,⟨Z1209,(R (R (R Z4892 u62 62) u78 78) u114 114),Z1209,Z1209⟩,⟨(R u103 Z2057 103),(R Z5485 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2918 57),Z6618,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7390 u52 52),(R Z514 u15 15)⟩,⟨Z1418,(R (R (R Z4977 u15 15) u62 62) u79 79),Z1418,Z1418⟩,⟨Z2256,(R Z5787 u106 106),Z2256,Z2256⟩,⟨(R u128 Z3091 128),Z6780,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4302,(R Z7510 u52 52),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5105 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2463,(R Z6088 u46 46),Z2463,Z2463⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3632,(R Z7114 u46 46),(R u4 Z157 4)⟩,⟨Z1099,(R Z4787 u78 78),(R Z7763 u46 46),Z1099⟩,⟨Z1954,(R Z5353 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6410,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R Z7263 u52 52),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5531,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6678,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4110 u15 15) u79 79),Z7423,(R u4 Z561 4)⟩,⟨Z1476,(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),Z1476,Z1476⟩,⟨(R Z2291 u106 106),(R Z5837 u62 62),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 Z3196 128),(R Z6802 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z882,(R Z4414 u62 62),(R Z7544 u52 52),Z882⟩,⟨(R u1 Z1668 1),(R Z5170 u62 62),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2495,Z6150,Z2495,Z2495⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,Z7043,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),Z4596,(R Z7639 u46 46),(R Z967 u91 91)⟩,⟨(R Z1787 u39 39),(R Z5208 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,Z6234,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3708,(R Z7148 u46 46),(R u1 Z186 1)⟩,⟨Z1126,(R (R Z4839 u78 78) u106 106),(R Z7843 u46 46),Z1126⟩,⟨(R u103 Z2005 103),(R (R Z5406 u62 62) u114 114),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2821 53),Z6494,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3884,Z7322,(R u1 Z396 1)⟩,⟨Z1320,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1320,Z1320⟩,⟨Z2200,Z5585,Z2200,Z2200⟩,⟨(R u57 Z3002 57),Z6736,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z624,Z4178,Z7455,Z624⟩,⟨(R u96 Z1530 96),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2347,Z5974,Z2347,Z2347⟩,⟨(R u128 Z3293 128),(R Z6844 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7068,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z7674 u46 46),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5257,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2715 u114 114),Z6298,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z248,Z3739,(R Z7184 u46 46),Z248⟩,⟨Z1176,(R (R Z4874 u62 62) u78 78),Z1176,Z1176⟩,⟨(R u103 Z2026 103),(R Z5451 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6556 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z459,(R Z4034 u78 78),Z7356,Z459⟩,⟨Z1343,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1343,Z1343⟩,⟨Z2236,(R (R Z5766 u62 62) u106 106),Z2236,Z2236⟩,⟨(R (R Z3073 u52 52) u64 64),Z6764,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z663,Z4251,(R Z7479 u46 46),Z663⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5071 u62 62),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2428,Z6030,Z2428,Z2428⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,Z7089,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4754 u78 78),(R (R Z7728 u46 46) u52 52),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5309,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2739 117),Z6350,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3784,Z7232,(R Z304 u39 39)⟩,⟨(R u96 Z1216 96),(R Z4900 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2062 103),(R (R Z5496 u91 91) u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2927 57),(R Z6638 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,(R (R Z4076 u15 15) u79 79),Z7399,Z523⟩,⟨(R u96 Z1432 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2264,(R Z5806 u114 114),Z2264,Z2264⟩,⟨(R u128 Z3095 128),Z6784,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z811,(R (R Z4330 u91 91) u106 106),Z7516,Z811⟩,⟨(R u96 Z1643 96),(R Z5149 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6110,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3382,Z6933,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3641,Z7120,(R u68 Z162 68)⟩,⟨Z1105,(R Z4794 u78 78),(R Z7783 u46 46),Z1105⟩,⟨Z1962,(R Z5378 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z6426,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R Z7283 u46 46),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z5547 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R Z6694 u46 46) u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4114 u15 15) u62 62) u79 79),Z7428,(R u68 Z574 68)⟩,⟨Z1487,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1487,Z1487⟩,⟨Z2295,(R Z5859 u114 114),Z2295,Z2295⟩,⟨(R u128 Z3200 128),Z6818,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z895,(R Z4490 u114 114),(R Z7574 u46 46),Z895⟩,⟨Z1706,(R Z5176 u62 62),Z1706,Z1706⟩,⟨(R u128 Z2499 128),(R Z6162 u52 52),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3430,(R Z6980 u52 52),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z6999 u52 52),(R u1 Z5 1)⟩,⟨(R Z915 u114 114),(R Z4558 u106 106),Z7591,(R Z915 u114 114)⟩,⟨Z1723,(R Z5188 u62 62),Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6190,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3651,(R Z7126 u52 52),(R u68 Z167 68)⟩,⟨Z1114,(R (R Z4799 u78 78) u91 91),Z7798,Z1114⟩,⟨Z1967,(R Z5388 u62 62),Z1967,Z1967⟩,⟨(R u117 Z2783 117),Z6454,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,Z7296,(R u68 Z371 68)⟩,⟨Z1291,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨Z2140,(R Z5557 u62 62),Z2140,Z2140⟩,⟨(R u57 Z2950 57),Z6717,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4122,Z7435,(R u68 Z586 68)⟩,⟨Z1499,(R (R Z5029 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2322,Z5867,Z2322,Z2322⟩,⟨Z3231,(R Z6825 u46 46),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,Z7055,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4660,Z7646,(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),(R Z5219 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2649,Z6254,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3718,(R Z7161 u52 52),(R u65 Z207 65)⟩,⟨Z1135,(R Z4848 u78 78),Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z5414,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6514,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7332,(R u65 Z421 65)⟩,⟨Z1329,(R (R Z4949 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2219,(R Z5669 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z6742,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4195 u91 91),Z7462,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5990,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 Z3301 128),(R Z6865 u46 46),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,Z7073,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R (R Z4742 u15 15) u78 78) u79 79),Z7688,Z1023⟩,⟨(R u68 Z1860 68),(R Z5283 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),Z6314,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z257,Z3759,Z7193,Z257⟩,⟨Z1181,(R Z4882 u78 78),Z1181,Z1181⟩,⟨Z2042,(R (R Z5470 u91 91) u106 106),Z2042,Z2042⟩,⟨(R u128 Z2899 128),Z6582,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z469,(R Z4046 u78 78),Z7365,Z469⟩,⟨Z1367,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1367,Z1367⟩,⟨Z2241,(R (R Z5775 u106 106) u114 114),Z2241,Z2241⟩,⟨(R u128 Z3084 128),Z6770,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4274 u106 106),(R Z7486 u52 52),(R Z676 u46 46)⟩,⟨Z1594,Z5084,Z1594,Z1594⟩,⟨Z2439,Z6054,Z2439,Z2439⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3602,Z7097,(R u4 Z147 4)⟩,⟨Z1076,(R Z4765 u78 78),Z7743,Z1076⟩,⟨Z1924,(R Z5323 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6374,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3823,Z7248,(R Z328 u79 79)⟩,⟨Z1224,(R (R Z4905 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2072,(R (R Z5504 u62 62) u91 91),Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z6658 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R (R Z4093 u15 15) u79 79),Z7411,Z546⟩,⟨Z1447,(R (R Z5001 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2275,Z5819,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6791 u52 52),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4366 u91 91),Z7525,(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5157,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2486 128),Z6129,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3412,Z6941,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R Z7023 u46 46),(R u1 Z10 1)⟩,⟨Z935,(R Z4571 u106 106),Z7600,Z935⟩,⟨Z1734,Z5194,Z1734,Z1734⟩,⟨Z2580,Z6206,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z171 68),Z3675,(R Z7133 u46 46),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z4812 u78 78) u91 91),(R Z7812 u46 46),Z1119⟩,⟨Z1971,(R Z5395 u62 62),Z1971,Z1971⟩,⟨(R Z2805 u114 114),Z6470,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3866,Z7301,(R u68 Z378 68)⟩,⟨Z1305,(R (R Z4933 u15 15) u79 79),Z1305,Z1305⟩,⟨(R Z2159 u46 46),(R Z5564 u62 62),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2973 121),Z6722,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4134,Z7444,(R u68 Z592 68)⟩,⟨Z1508,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1508,Z1508⟩,⟨Z2332,Z5934,Z2332,Z2332⟩,⟨(R Z3235 u64 64),Z6831,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7059,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4690 u114 114),(R Z7650 u52 52),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5227,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,Z6270,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z214 65),Z3727,(R Z7167 u46 46),(R u65 Z214 65)⟩,⟨Z1158,(R (R Z4864 u78 78) u106 106),Z1158,Z1158⟩,⟨(R u103 Z2018 103),(R (R Z5421 u91 91) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6534,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3995 u78 78),Z7338,(R u65 Z428 65)⟩,⟨Z1335,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨Z2223,Z5704,Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z6748,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4214 u106 106),Z7468,(R Z651 u79 79)⟩,⟨Z1553,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1553,Z1553⟩,⟨(R (R Z2400 u78 78) u106 106),Z6006,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z6879 u46 46) u52 52),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7078 u46 46),Z88⟩,⟨(R u53 Z1041 53),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z7693 u46 46),(R u53 Z1041 53)⟩,⟨Z1871,Z5291,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6329,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3763,Z7204,(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),(R Z4888 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u39 39),(R (R Z5479 u62 62) u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2904,Z6606,Z2904,Z2904⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4060 u15 15) u79 79),(R Z7384 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1403,(R (R Z4974 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2247,(R (R Z5784 u62 62) u106 106),Z2247,Z2247⟩,⟨Z3088,(R Z6775 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z773,Z4287,Z7502,Z773⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5099 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2454,Z6078,Z2454,Z2454⟩,⟨Z3359,Z6917,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3611,Z7109,(R u4 Z154 4)⟩,⟨Z1090,(R Z4783 u78 78),(R Z7757 u52 52),Z1090⟩,⟨(R Z1948 u46 46),(R Z5330 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R Z6394 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3829,Z7259,(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R Z5508 u62 62) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z6673 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4104 u15 15) u79 79),Z7418,(R u4 Z555 4)⟩,⟨Z1470,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1470,Z1470⟩,⟨Z2287,(R Z5833 u62 62),Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6798,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4406,Z7534,Z864⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5164,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2492 128),Z6140,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3418,Z6961,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7037,(R u1 Z14 1)⟩,⟨Z956,(R (R Z4584 u62 62) u106 106),(R Z7627 u46 46),Z956⟩,⟨(R (R Z1763 u106 106) u114 114),Z5204,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2613,(R Z6220 u46 46),Z2613,Z2613⟩⟩,⟨⟨Z175,Z3694,(R Z7141 u46 46),Z175⟩,⟨Z1123,(R Z4823 u78 78),(R Z7835 u52 52),Z1123⟩,⟨Z1975,(R Z5401 u62 62),Z1975,Z1975⟩,⟨(R u53 Z2810 53),Z6482,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,Z7309,(R u1 Z389 1)⟩,⟨Z1313,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1313,Z1313⟩,⟨Z2194,(R Z5579 u62 62),Z2194,Z2194⟩,⟨Z2999,Z6733,Z2999,Z2999⟩⟩,⟨⟨(R Z621 u15 15),Z4158,(R Z7451 u52 52),(R Z621 u15 15)⟩,⟨(R (R Z1526 u32 32) u62 62),(R (R Z5039 u15 15) u79 79),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨(R u128 Z3247 128),Z6840,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7063,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4726,Z7662,(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z5234,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,(R Z6280 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z228,Z3735,Z7178,Z228⟩,⟨Z1167,(R Z4868 u78 78),Z1167,Z1167⟩,⟨(R u103 Z2023 103),(R Z5428 u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6549,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z440,(R Z4024 u78 78),Z7348,Z440⟩,⟨Z1339,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1339,Z1339⟩,⟨Z2232,(R Z5761 u106 106),Z2232,Z2232⟩,⟨(R Z3050 u91 91),Z6755,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z657,(R Z4246 u62 62),Z7474,Z657⟩,⟨Z1571,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1571,Z1571⟩,⟨Z2407,(R Z6016 u46 46),Z2407,Z2407⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7085,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z7719 u46 46),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5303,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6338,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3780,Z7221,(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4893 u78 78) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2058 103),(R Z5487 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2920 57),(R Z6622 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7392 u46 46),(R Z515 u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z4978 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2258,(R (R Z5788 u62 62) u106 106),Z2258,Z2258⟩,⟨Z3092,Z6781,Z3092,Z3092⟩⟩,⟨⟨(R Z784 u32 32),(R Z4306 u62 62),Z7512,(R Z784 u32 32)⟩,⟨(R u96 Z1640 96),(R Z5113 u62 62),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,(R Z6094 u52 52),Z2472,Z2472⟩,⟨Z3376,Z6923,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,Z7115,(R u4 Z158 4)⟩,⟨Z1100,(R (R Z4789 u78 78) u106 106),(R (R Z7764 u46 46) u52 52),Z1100⟩,⟨Z1957,(R Z5374 u106 106),Z1957,Z1957⟩,⟨Z2753,Z6414,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R Z7268 u46 46),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),(R Z5542 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z6682 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4111 u15 15) u79 79),Z7424,(R u4 Z563 4)⟩,⟨Z1479,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1479,Z1479⟩,⟨(R Z2292 u106 106),(R Z5848 u62 62),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3197 128),Z6808,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z885,(R Z4415 u62 62),(R Z7557 u46 46),Z885⟩,⟨(R u65 Z1689 65),Z5171,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2496 128),(R Z6154 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3425,Z6977,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7044,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4626 u114 114),(R Z7641 u52 52),(R Z968 u91 91)⟩,⟨Z1789,(R (R Z5212 u91 91) u106 106),Z1789,Z1789⟩,⟨Z2645,Z6238,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z192 1),Z3710,Z7149,(R u1 Z192 1)⟩,⟨Z1127,(R Z4842 u78 78),(R (R Z7844 u46 46) u52 52),Z1127⟩,⟨(R u103 Z2007 103),(R Z5407 u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2833 117),Z6498,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,Z7323,(R u1 Z398 1)⟩,⟨Z1322,(R (R Z4944 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2207,(R Z5586 u62 62),Z2207,Z2207⟩,⟨(R u57 Z3003 57),Z6737,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4182 u62 62),Z7456,(R Z625 u15 15)⟩,⟨Z1531,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1531,Z1531⟩,⟨Z2376,Z5978,Z2376,Z2376⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6846 u52 52),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,Z7069,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z7678 u46 46),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z5268 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u114 114),Z6302,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z249,Z3741,Z7189,Z249⟩,⟨Z1177,(R Z4875 u78 78),Z1177,Z1177⟩,⟨(R u103 Z2027 103),(R (R Z5452 u62 62) u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2890 128),(R Z6562 u52 52),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z461,(R Z4035 u78 78),Z7357,Z461⟩,⟨Z1346,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1346,Z1346⟩,⟨Z2237,(R (R Z5768 u106 106) u114 114),Z2237,Z2237⟩,⟨(R (R Z3074 u52 52) u64 64),Z6766,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z664,Z4252,Z7480,Z664⟩,⟨(R (R Z1578 u15 15) u32 32),Z5072,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u103 Z2429 103),Z6034,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3331,Z6892,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,Z7090,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4756 u78 78),Z7733,(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5311,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2740 117),Z6354,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3787,(R Z7234 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1217 96),(R (R Z4901 u62 62) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2065 103),(R (R Z5498 u91 91) u114 114),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2928 57),Z6642,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7400,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1433 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2266,(R Z5812 u62 62),Z2266,Z2266⟩,⟨(R u128 Z3096 128),Z6786,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4346 u91 91) u114 114),Z7517,(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),(R Z5150 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6114,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3642,Z7122,(R u68 Z163 68)⟩,⟨Z1107,(R Z4795 u78 78),(R Z7787 u46 46),Z1107⟩,⟨Z1963,(R Z5379 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6430,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R Z7287 u46 46),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R (R Z4921 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2126 121),(R Z5548 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R (R Z6696 u46 46) u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4115 u15 15) u62 62) u79 79),Z7429,(R u68 Z577 68)⟩,⟨Z1495,(R (R Z5025 u15 15) u79 79),Z1495,Z1495⟩,⟨(R Z2316 u46 46),(R Z5861 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3203,Z6819,Z3203,Z3203⟩⟩,⟨⟨Z901,Z4502,(R Z7576 u52 52),Z901⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u128 Z2500 128),Z6170,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3441,Z6992,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z7005 u46 46),(R u1 Z7 1)⟩,⟨(R Z916 u114 114),(R Z4559 u106 106),Z7592,(R Z916 u114 114)⟩,⟨Z1724,Z5189,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6194,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z168 68),Z3671,Z7128,(R u68 Z168 68)⟩,⟨Z1115,(R (R Z4801 u78 78) u91 91),(R Z7804 u46 46),Z1115⟩,⟨Z1968,Z5389,Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z6456,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,Z7297,(R u68 Z372 68)⟩,⟨Z1299,(R (R Z4928 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2145,Z5559,Z2145,Z2145⟩,⟨(R u57 Z2954 57),Z6718,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4126,Z7439,(R u68 Z587 68)⟩,⟨Z1500,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1500,Z1500⟩,⟨Z2323,(R Z5868 u62 62),Z2323,Z2323⟩,⟨(R Z3232 u64 64),(R Z6827 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3528,Z7056,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4678 u114 114),Z7647,(R u4 Z978 4)⟩,⟨(R u103 Z1808 103),(R (R Z5220 u62 62) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2659,Z6258,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z208 65),Z3719,(R Z7163 u46 46),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z4859 u78 78) u106 106),Z1137,Z1137⟩,⟨(R u103 Z2012 103),(R Z5415 u62 62),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2845 117),(R Z6518 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3987 u78 78),Z7333,(R u65 Z422 65)⟩,⟨Z1330,(R (R (R Z4950 u15 15) u62 62) u79 79),Z1330,Z1330⟩,⟨Z2220,Z5677,Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z6743,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4198,Z7463,(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),(R (R (R Z5049 u15 15) u62 62) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5994,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z6870 u46 46),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,Z7075,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4743 u15 15) u78 78) u79 79),Z7689,(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5288,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6318,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z258,Z3760,Z7197,Z258⟩,⟨Z1182,(R (R Z4883 u78 78) u114 114),Z1182,Z1182⟩,⟨Z2044,(R (R Z5472 u91 91) u106 106),Z2044,Z2044⟩,⟨(R u128 Z2900 128),(R Z6588 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4048 u78 78),(R Z7366 u46 46),(R Z487 u78 78)⟩,⟨Z1394,(R (R Z4970 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2242,(R (R Z5776 u106 106) u114 114),Z2242,Z2242⟩,⟨(R u128 Z3085 128),Z6772,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4275 u106 106),Z7491,(R Z677 u46 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5086 u62 62),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2441 103),Z6058,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3353,Z6907,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3603,Z7098,(R u4 Z151 4)⟩,⟨Z1077,(R (R Z4766 u62 62) u78 78),(R Z7744 u46 46),Z1077⟩,⟨Z1937,(R (R Z5325 u62 62) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z6378,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3826,Z7251,Z334⟩,⟨(R u96 Z1228 96),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,(R Z5505 u91 91),Z2082,Z2082⟩,⟨(R u121 Z2934 121),(R Z6660 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4095 u15 15) u79 79),Z7412,(R u4 Z548 4)⟩,⟨Z1450,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1450,Z1450⟩,⟨Z2276,(R Z5825 u114 114),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6794,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4368 u91 91),Z7526,(R u65 Z849 65)⟩,⟨(R u96 Z1649 96),Z5158,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,Z6130,Z2489,Z2489⟩,⟨Z3413,(R Z6942 u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R Z7027 u46 46),(R u1 Z11 1)⟩,⟨Z938,(R Z4574 u106 106),(R Z7601 u46 46),Z938⟩,⟨Z1736,Z5196,Z1736,Z1736⟩,⟨(R Z2581 u52 52),Z6210,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u68 Z172 68),Z3690,(R Z7135 u52 52),(R u68 Z172 68)⟩,⟨Z1120,(R Z4814 u78 78),(R Z7823 u46 46),Z1120⟩,⟨Z1972,Z5396,Z1972,Z1972⟩,⟨Z2806,Z6474,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z3868,Z7302,(R u68 Z379 68)⟩,⟨Z1310,(R (R Z4934 u15 15) u79 79),Z1310,Z1310⟩,⟨(R Z2161 u46 46),(R Z5570 u62 62),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2976 121),Z6725,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z595,Z4142,Z7447,Z595⟩,⟨Z1517,(R (R Z5035 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2334,(R Z5947 u52 52),Z2334,Z2334⟩,⟨Z3237,Z6834,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7060,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4708,Z7655,(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5228,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,Z6274,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z218 65),Z3729,(R (R Z7168 u46 46) u52 52),(R u65 Z218 65)⟩,⟨Z1161,(R (R Z4865 u78 78) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2020 103),(R Z5423 u91 91),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2859,Z6538,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4010 u78 78) u106 106),(R Z7339 u46 46),(R u65 Z430 65)⟩,⟨Z1336,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1336,Z1336⟩,⟨Z2224,Z5706,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6749,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z653,(R Z4230 u114 114),Z7469,Z653⟩,⟨Z1564,(R (R Z5053 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2401,Z6009,Z2401,Z2401⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6884,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3583,(R Z7080 u52 52),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z7695 u52 52),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5294,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6330,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3775,Z7205,(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z4890 u78 78) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2053 u39 39),(R (R Z5482 u91 91) u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2905 128),Z6610,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7386 u52 52),(R (R Z492 u78 78) u106 106)⟩,⟨Z1404,(R (R Z4975 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2248,(R Z5785 u106 106),Z2248,Z2248⟩,⟨(R u128 Z3089 128),(R Z6777 u52 52),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4290 u114 114),Z7507,(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),(R Z5101 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,Z6082,Z2459,Z2459⟩,⟨Z3372,Z6919,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7112,(R u4 Z155 4)⟩,⟨Z1093,(R (R Z4784 u78 78) u91 91),(R Z7759 u46 46),Z1093⟩,⟨(R Z1949 u46 46),(R Z5338 u62 62),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),Z6402,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3830,Z7260,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z4913 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z5526 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),(R Z6674 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4106 u15 15) u79 79),(R Z7419 u46 46),(R u4 Z557 4)⟩,⟨Z1472,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1472,Z1472⟩,⟨(R Z2289 u106 106),Z5834,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6800,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z877,Z4410,(R Z7535 u46 46),Z877⟩,⟨(R u96 Z1653 96),Z5165,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2493,Z6142,Z2493,Z2493⟩,⟨Z3420,(R Z6967 u46 46),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7038,(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z4586 u106 106),(R (R Z7628 u46 46) u52 52),(R Z964 u91 91)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5206 u62 62),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2634 u52 52),Z6222,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R Z7143 u52 52),(R u1 Z176 1)⟩,⟨Z1124,(R (R Z4824 u62 62) u78 78),(R Z7837 u46 46),Z1124⟩,⟨Z1976,Z5402,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z6486 u52 52),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,Z7315,(R u1 Z392 1)⟩,⟨Z1316,(R (R Z4938 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2196,(R Z5582 u62 62),Z2196,Z2196⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4166 u114 114),Z7453,(R Z622 u15 15)⟩,⟨(R u96 Z1527 96),(R (R (R Z5040 u15 15) u62 62) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨Z3263,Z6842,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R Z7064 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z7665 u52 52),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5248 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u114 114),(R Z6286 u52 52),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z242,Z3737,Z7179,Z242⟩,⟨Z1169,(R Z4869 u78 78),Z1169,Z1169⟩,⟨(R u103 Z2024 103),(R (R Z5429 u62 62) u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2883 u64 64),Z6550,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z446,(R (R Z4026 u78 78) u114 114),(R Z7349 u46 46),Z446⟩,⟨Z1340,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1340,Z1340⟩,⟨Z2233,(R (R Z5762 u106 106) u114 114),Z2233,Z2233⟩,⟨Z3052,Z6759,Z3052,Z3052⟩⟩,⟨⟨Z658,(R Z4247 u62 62),(R Z7475 u46 46),Z658⟩,⟨(R (R Z1574 u15 15) u32 32),Z5057,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2413,Z6018,Z2413,Z2413⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,Z7086,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4752 u78 78),(R Z7723 u46 46),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z5305 u62 62),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z6342 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3782,(R Z7223 u46 46),Z281⟩,⟨Z1212,(R Z4895 u78 78),Z1212,Z1212⟩,⟨(R u103 Z2059 103),(R (R Z5492 u62 62) u91 91),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2921 57),Z6630,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R (R Z4066 u15 15) u79 79),(R (R Z7393 u46 46) u52 52),Z517⟩,⟨(R Z1420 u32 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,(R Z5796 u114 114),Z2259,Z2259⟩,⟨Z3093,Z6782,Z3093,Z3093⟩⟩,⟨⟨(R u96 Z804 96),Z4310,Z7513,(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5137,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6102,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3378,(R Z6928 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3635,Z7118,(R u68 Z160 68)⟩,⟨Z1101,(R Z4792 u78 78),(R Z7772 u46 46),Z1101⟩,⟨Z1959,(R Z5375 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2754 53),Z6418,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R Z7274 u46 46),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z4918 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z5544 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6690 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4112 u15 15) u79 79),Z7425,(R u4 Z564 4)⟩,⟨Z1481,(R (R Z5021 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2293,(R Z5852 u62 62),Z2293,Z2293⟩,⟨(R u128 Z3198 128),Z6809,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z887,Z4418,(R Z7561 u46 46),Z887⟩,⟨(R u65 Z1694 65),(R Z5172 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2497 128),(R Z6156 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3427,(R Z6978 u46 46),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7048,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4628 u114 114),Z7643,(R Z969 u91 91)⟩,⟨(R Z1790 u39 39),(R Z5213 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2646,Z6242,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z193 1),Z3712,(R Z7154 u46 46),(R u1 Z193 1)⟩,⟨Z1128,(R (R Z4843 u78 78) u114 114),(R (R Z7849 u46 46) u52 52),Z1128⟩,⟨(R u103 Z2008 103),Z5408,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6502,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3886,Z7327,(R u1 Z404 1)⟩,⟨Z1325,(R (R Z4945 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2210,(R Z5663 u106 106),Z2210,Z2210⟩,⟨(R u57 Z3010 57),Z6738,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z644,Z4186,(R Z7457 u46 46),Z644⟩,⟨Z1533,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1533,Z1533⟩,⟨Z2377,Z5982,Z2377,Z2377⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6848,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7070,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z7682 u46 46),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R Z5270 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,Z6304,Z2717,Z2717⟩⟩,⟨⟨Z250,Z3754,Z7190,Z250⟩,⟨Z1178,(R Z4876 u78 78),Z1178,Z1178⟩,⟨(R u103 Z2028 103),(R Z5453 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2893 128),Z6570,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z462,(R Z4038 u78 78),(R Z7358 u46 46),Z462⟩,⟨Z1347,(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),Z1347,Z1347⟩,⟨Z2238,(R Z5770 u106 106),Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z6767,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z666,(R Z4254 u91 91),(R Z7481 u52 52),Z666⟩,⟨(R u96 Z1581 96),Z5076,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2432 103),Z6038,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3333,(R Z6897 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3596,(R Z7091 u46 46),(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),(R Z4759 u78 78),Z7736,(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5312 u62 62),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2741 117),Z6358,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,Z3789,Z7238,Z310⟩,⟨(R u96 Z1219 96),(R Z4902 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2066 103),(R Z5500 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2929 57),(R Z6646 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7401,(R Z543 u91 91)⟩,⟨(R u96 Z1438 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,(R Z5814 u62 62),Z2267,Z2267⟩,⟨(R u128 Z3097 128),Z6787,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4354 u91 91),(R Z7518 u46 46),(R u1 Z819 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5151 u106 106) u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2481,Z6118,Z2481,Z2481⟩,⟨Z3385,Z6936,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3644,Z7123,(R u68 Z164 68)⟩,⟨Z1108,(R Z4796 u78 78),(R Z7791 u46 46),Z1108⟩,⟨Z1964,(R (R Z5380 u62 62) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2760 53),(R Z6434 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R (R Z7288 u46 46) u52 52),(R u68 Z365 68)⟩,⟨Z1288,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R (R Z5549 u62 62) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z6702 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4116 u15 15) u62 62) u79 79),(R Z7430 u46 46),(R u68 Z580 68)⟩,⟨Z1496,(R (R Z5026 u15 15) u79 79),Z1496,Z1496⟩,⟨(R Z2318 u46 46),(R (R Z5862 u62 62) u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,Z6820,Z3209,Z3209⟩⟩,⟨⟨Z911,(R Z4506 u62 62),Z7582,Z911⟩,⟨Z1713,(R Z5182 u114 114),Z1713,Z1713⟩,⟨Z2502,Z6174,Z2502,Z2502⟩,⟨Z3443,Z6995,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R Z7007 u52 52),(R u1 Z8 1)⟩,⟨Z917,(R Z4562 u106 106),(R Z7593 u46 46),Z917⟩,⟨Z1726,(R Z5192 u62 62),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6198,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z169 68),Z3672,Z7131,(R u68 Z169 68)⟩,⟨Z1116,(R (R Z4809 u78 78) u91 91),(R Z7806 u52 52),Z1116⟩,⟨Z1969,Z5390,Z1969,Z1969⟩,⟨(R u117 Z2788 117),Z6462,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3862,Z7298,(R u68 Z373 68)⟩,⟨Z1300,(R (R Z4929 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2151,(R Z5560 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6719,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4127,(R Z7440 u46 46),(R u68 Z589 68)⟩,⟨Z1505,(R (R Z5032 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2325,(R Z5872 u62 62),Z2325,Z2325⟩,⟨(R Z3233 u64 64),Z6829,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z7057,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4682 u114 114),(R Z7648 u46 46),(R u4 Z982 4)⟩,⟨Z1815,(R Z5221 u91 91),Z1815,Z1815⟩,⟨Z2660,Z6262,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z212 65),Z3725,Z7164,(R u65 Z212 65)⟩,⟨Z1146,(R (R Z4860 u78 78) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2014 103),Z5416,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6520 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3990 u78 78) u91 91),Z7334,(R u65 Z424 65)⟩,⟨Z1331,(R (R Z4951 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2221,(R (R Z5696 u62 62) u114 114),Z2221,Z2221⟩,⟨(R u121 Z3026 121),(R Z6744 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4199,(R Z7464 u46 46),(R (R Z649 u78 78) u79 79)⟩,⟨Z1544,(R (R Z5050 u15 15) u79 79),Z1544,Z1544⟩,⟨(R Z2398 u78 78),Z5998,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6874 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,Z7076,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4744 u15 15) u78 78) u79 79),Z7691,(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z5289,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2727 53),Z6322,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z264,Z3761,(R Z7198 u46 46),Z264⟩,⟨Z1186,(R Z4885 u78 78),Z1186,Z1186⟩,⟨Z2047,(R Z5476 u91 91),Z2047,Z2047⟩,⟨(R u128 Z2902 128),(R Z6594 u52 52),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4056 u15 15) u79 79),(R Z7368 u52 52),(R (R Z488 u78 78) u106 106)⟩,⟨Z1396,(R (R Z4971 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2243,(R (R (R Z5777 u62 62) u106 106) u114 114),Z2243,Z2243⟩,⟨Z3086,Z6773,Z3086,Z3086⟩⟩,⟨⟨Z758,Z4282,Z7492,Z758⟩,⟨(R u96 Z1633 96),Z5087,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u103 Z2444 103),Z6070,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3606,(R Z7103 u46 46),(R u4 Z152 4)⟩,⟨Z1087,(R Z4767 u78 78),(R Z7746 u52 52),Z1087⟩,⟨(R Z1945 u46 46),(R Z5326 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),Z6382,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3827,Z7252,(R u4 Z335 4)⟩,⟨Z1231,(R (R Z4907 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2083,(R (R Z5506 u62 62) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6662,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4096 u15 15) u79 79),Z7413,(R u4 Z551 4)⟩,⟨Z1459,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1459,Z1459⟩,⟨Z2278,(R (R Z5826 u62 62) u114 114),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6795,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4382 u106 106),(R Z7527 u46 46),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5162,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2490 128),Z6134,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3415,(R Z6944 u52 52),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R Z7031 u46 46),(R u1 Z12 1)⟩,⟨Z940,(R Z4578 u106 106),(R Z7619 u46 46),Z940⟩,⟨(R Z1760 u106 106),(R Z5198 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2582 u52 52),Z6214,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3691,Z7137,(R u68 Z173 68)⟩,⟨Z1121,(R Z4819 u78 78),(R Z7827 u46 46),Z1121⟩,⟨Z1973,(R Z5397 u114 114),Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R Z6478 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,Z3875,(R Z7303 u46 46),Z384⟩,⟨Z1311,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1311,Z1311⟩,⟨(R Z2162 u46 46),Z5571,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2979 121),(R Z6727 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R Z4150 u106 106),Z7448,Z599⟩,⟨(R Z1521 u32 32),(R (R (R Z5036 u15 15) u79 79) u114 114),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨(R u128 Z3243 128),(R Z6835 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,Z7061,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4718,(R Z7656 u46 46),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5232,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z6277 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z219 65),Z3732,Z7173,(R u65 Z219 65)⟩,⟨Z1163,(R (R (R Z4866 u62 62) u78 78) u106 106),Z1163,Z1163⟩,⟨(R u103 Z2021 103),(R Z5424 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2869,Z6542,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R Z4016 u78 78),Z7343,(R u65 Z431 65)⟩,⟨Z1337,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1337,Z1337⟩,⟨Z2225,(R Z5754 u106 106),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6751,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z654,Z4238,(R Z7470 u46 46),Z654⟩,⟨Z1566,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1566,Z1566⟩,⟨Z2402,Z6010,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6886,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,Z7083,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4748 u15 15) u78 78) u79 79),Z7699,(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z5297,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),(R Z6334 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z3776,Z7206,Z277⟩,⟨(R Z1208 u32 32),(R (R Z4891 u78 78) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2055 u39 39),(R Z5484 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2908,(R Z6614 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z493,(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7388 u46 46),Z493⟩,⟨(R Z1415 u32 32),(R (R Z4976 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2254,(R (R Z5786 u62 62) u106 106),Z2254,Z2254⟩,⟨(R u128 Z3090 128),Z6779,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4298,(R Z7508 u46 46),(R Z780 u15 15)⟩,⟨(R u96 Z1638 96),Z5103,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2461,(R Z6086 u46 46),Z2461,Z2461⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7113,(R u4 Z156 4)⟩,⟨Z1098,(R Z4785 u78 78),(R Z7761 u52 52),Z1098⟩,⟨(R Z1950 u46 46),Z5339,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2751 117),Z6406,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3832,(R Z7261 u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R (R Z4914 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),(R Z5530 u62 62),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),(R Z6676 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4108 u15 15) u79 79),(R Z7421 u52 52),(R u4 Z560 4)⟩,⟨Z1473,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z5836,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6801,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z879,(R Z4413 u62 62),(R Z7542 u46 46),Z879⟩,⟨(R u1 Z1663 1),Z5168,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2494 128),Z6146,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3422,Z6972,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,Z7042,(R u1 Z16 1)⟩,⟨Z966,Z4593,Z7633,Z966⟩,⟨Z1765,Z5207,Z1765,Z1765⟩,⟨(R Z2635 u52 52),(R Z6226 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3707,Z7146,(R u1 Z180 1)⟩,⟨Z1125,(R Z4825 u78 78),(R (R Z7838 u46 46) u52 52),Z1125⟩,⟨(R u103 Z2004 103),(R Z5405 u114 114),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2819 53),Z6493,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R Z7316 u46 46),(R u1 Z395 1)⟩,⟨Z1319,(R (R Z4940 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2198,Z5583,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z6735,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4174,Z7454,(R Z623 u15 15)⟩,⟨(R u96 Z1528 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2346,Z5970,Z2346,Z2346⟩,⟨(R u128 Z3291 128),Z6843,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R Z7066 u52 52),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z7671 u52 52),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R Z5256 u62 62),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u114 114),Z6294,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z243,Z3738,Z7183,Z243⟩,⟨Z1172,(R Z4873 u78 78),Z1172,Z1172⟩,⟨(R u103 Z2025 103),(R Z5430 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6554 u46 46),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z453,(R Z4031 u78 78),Z7353,Z453⟩,⟨Z1342,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1342,Z1342⟩,⟨Z2234,(R Z5764 u106 106),Z2234,Z2234⟩,⟨Z3062,(R Z6760 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z660,Z4250,(R Z7477 u52 52),Z660⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5058 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6022 u52 52),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3321,Z6890,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,Z7087,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4753 u78 78) u91 91),(R Z7727 u46 46),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z5308 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z6344 u52 52),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3783,Z7228,(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),(R (R Z4899 u62 62) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2060 103),(R Z5493 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4068 u15 15) u79 79),Z7398,(R Z518 u15 15)⟩,⟨(R u96 Z1431 96),(R (R Z4994 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2261,(R (R Z5805 u62 62) u114 114),Z2261,Z2261⟩,⟨Z3094,Z6783,Z3094,Z3094⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4322 u91 91),Z7514,(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5148 u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6106,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3380,(R Z6930 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3637,Z7119,(R u68 Z161 68)⟩,⟨Z1103,(R (R Z4793 u78 78) u114 114),(R Z7780 u52 52),Z1103⟩,⟨Z1961,(R (R Z5376 u106 106) u114 114),Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z6422,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R Z7279 u46 46),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4919 u15 15) u62 62) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z5545 u106 106) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6692 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4113 u15 15) u62 62) u79 79),Z7427,(R u4 Z566 4)⟩,⟨Z1485,(R (R Z5022 u15 15) u79 79),Z1485,Z1485⟩,⟨(R Z2294 u106 106),(R Z5856 u114 114),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 Z3199 128),Z6813,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z888,(R Z4474 u106 106),Z7568,Z888⟩,⟨(R u65 Z1700 65),Z5174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6158,Z2498,Z2498⟩,⟨Z3428,Z6979,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7049 u46 46),(R u65 Z21 65)⟩,⟨Z970,Z4638,Z7644,Z970⟩,⟨(R u103 Z1796 103),(R Z5214 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,Z6246,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z202 65),Z3713,Z7158,(R u65 Z202 65)⟩,⟨Z1129,(R Z4845 u78 78),Z1129,Z1129⟩,⟨(R u103 Z2009 103),Z5411,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2836 117),Z6506,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z7328 u46 46),(R u65 Z415 65)⟩,⟨Z1326,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1326,Z1326⟩,⟨Z2212,(R Z5665 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3011 57),Z6739,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z645,Z4190,(R Z7459 u52 52),Z645⟩,⟨Z1535,(R (R (R (R Z5045 u15 15) u62 62) u79 79) u114 114),Z1535,Z1535⟩,⟨Z2382,Z5985,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6852 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,Z7071,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R (R Z7683 u46 46) u52 52),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5274 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2718 u114 114),Z6306,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z251,Z3756,Z7191,Z251⟩,⟨Z1179,(R Z4879 u78 78),Z1179,Z1179⟩,⟨(R u103 Z2029 103),(R (R Z5466 u91 91) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 Z2894 128),Z6578,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z464,(R (R Z4042 u62 62) u78 78),Z7359,Z464⟩,⟨Z1349,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1349,Z1349⟩,⟨Z2239,(R (R Z5772 u62 62) u106 106),Z2239,Z2239⟩,⟨(R Z3076 u52 52),Z6768,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z669,Z4258,(R Z7483 u46 46),Z669⟩,⟨(R u96 Z1583 96),(R Z5078 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2435 103),Z6042,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3337,Z6903,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3599,(R Z7093 u52 52),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z4761 u78 78),(R Z7737 u46 46),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R Z5313 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6362,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3792,Z7242,(R u103 Z317 103)⟩,⟨(R u96 Z1222 96),(R (R Z4903 u62 62) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2068,(R (R Z5501 u62 62) u91 91),Z2068,Z2068⟩,⟨(R u121 Z2930 121),Z6653,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4088 u15 15) u79 79),Z7402,(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2268,(R Z5816 u62 62),Z2268,Z2268⟩,⟨Z3098,Z6788,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),(R Z4358 u91 91),(R Z7520 u52 52),(R u65 Z840 65)⟩,⟨(R u96 Z1646 96),(R Z5154 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2483 128),Z6122,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3386,Z6937,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3645,(R Z7124 u46 46),(R u68 Z165 68)⟩,⟨Z1110,(R (R Z4797 u62 62) u78 78),(R (R Z7792 u46 46) u52 52),Z1110⟩,⟨Z1965,Z5382,Z1965,Z1965⟩,⟨(R u53 Z2763 53),(R Z6442 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,Z7294,(R u68 Z366 68)⟩,⟨Z1289,(R (R Z4923 u15 15) u79 79),Z1289,Z1289⟩,⟨(R Z2131 u106 106),Z5551,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2948 57),Z6714,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4118 u15 15) u79 79),(R Z7432 u52 52),(R u68 Z581 68)⟩,⟨Z1497,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1497,Z1497⟩,⟨(R Z2319 u46 46),(R Z5864 u62 62),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩,⟨⟨(R Z913 u114 114),(R Z4555 u106 106),(R Z7586 u52 52),(R Z913 u114 114)⟩,⟨Z1715,Z5183,Z1715,Z1715⟩,⟨Z2507,Z6182,Z2507,Z2507⟩,⟨Z3445,Z6996,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37396 ok37396)
