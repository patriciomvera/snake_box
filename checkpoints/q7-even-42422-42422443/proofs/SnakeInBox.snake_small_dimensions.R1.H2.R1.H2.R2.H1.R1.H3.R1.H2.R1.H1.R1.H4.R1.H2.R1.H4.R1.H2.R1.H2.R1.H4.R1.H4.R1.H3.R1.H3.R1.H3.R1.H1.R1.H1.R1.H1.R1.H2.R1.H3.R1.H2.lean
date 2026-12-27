import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32597 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 8486322024707362447494) (lf 9372080991117006307372) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624729795) (lf 124804099981326) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8117243013746342936596) (lf 1859683) (lf 1859683))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 9371981916323250487348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 846777891659677752) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 6936768487716607623190) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83418980840614172431630340) (lf 11543814188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 136353267253326) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 8117243009348296425484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 990879885126402080) (lf 811059) (lf 811059))) (node (node (lf 6375612439) (lf 1008919575154917454) (lf 6375612439) (lf 6375612439)) (node (lf 1116994424628740264) (lf 9298185947122674466894) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605901) (lf 7305586271203111387150) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072827) (lf 972878680890736696) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 138550143057966) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 1044959918052671508) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 738671709057744916) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 139650191573046) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1044959920737026108) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 855766397941694486) (lf 8389501029) (lf 8389501029))) (node (node (lf 7896026202252887867526) (lf 1144013270325116980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 6936723446222775697420) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 7969840206738331500580) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805772432) (lf 1144031962157006934) (lf 10805772432) (lf 10805772432)) (node (lf 12819325107) (lf 1144040757645852756) (lf 12819325107) (lf 12819325107)) (node (lf 139103322218701) (lf 7305649321597894688782) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089087) (lf 8117540273311982485564) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 100067638165556) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1022408385615937568) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999206) (lf 7969840197942238478356) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 12482936890) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 124809065988176) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6789149504627947126816) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 14630469637) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 139653278580836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 7231979437793722482700) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523817079) (lf 7231979452087373643814) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 8043591158634331406380) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9372063005305799114848) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 8117396132835138928654) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162371) (lf 972885277557784644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3490125) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 9371864822732938641460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1022421580024102948) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 990873288190951444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 113263388508236) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 7969633027961332547596) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 846764697184600096) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214764557) (lf 17046683653) (lf 2214764557) (lf 2214764557)) (node (lf 1515577) (lf 9371927886321861476428) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185298) (lf 5903624714399380570126) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8120901689) (lf 7010609525898806263864) (lf 8120901689) (lf 8120901689))) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 1022421578413490188) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 8117450176030667472910) (lf 53332689952801) (lf 53332689952801)) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8264961095818015064110) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 6936696429023057936404) (lf 1892579) (lf 1892579))) (node (node (lf 13624254603) (lf 3227993) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 9150422830154240180278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458688525) (lf 1022425979412856888) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941707) (lf 7010591492808599076886) (lf 1941707) (lf 1941707))) (node (node (lf 98966046916740) (lf 1135001673023848492) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025196665124454420) (lf 14630469716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 6936696424625011425292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 990879885260718112) (lf 2007267) (lf 2007267))) (node (node (lf 4228046863) (lf 1117005966212005966) (lf 4228046863) (lf 4228046863)) (node (lf 1116994424494424216) (lf 1008923970718318676) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057749) (lf 6493974567954688507918) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 7969849227131725791292) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 8043708253324154880046) (lf 15637881001) (lf 15637881001)) (node (lf 118211393167559) (lf 1022413882503069718) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 6789194534027151147028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3359079) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 9371873831031705026614) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1022435875420307518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389500973) (lf 882787996645490710) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 927841587856785462) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 126458467762266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 6936804511016068513804) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566549) (lf 990882084283973668) (lf 8389566549) (lf 8389566549))) (node (node (lf 123156108083344) (lf 1144037459580928096) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 9298140915524447191126) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 6936723447322287325198) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523604031) (lf 8117450202418946539582) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 113261777895476) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1022421579755667488) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 7231979442191768993812) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227708629008) (lf 125356808634426) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130855776895118) (lf 124809066037336) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523735119) (lf 7010555469509138186272) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 15033491552) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957911) (lf 138555109113976) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 855760901323079692) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 91265773994022) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 8264961094718503436332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 9372081021903331885156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087631) (lf 846754800640425998) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 8560280149878373056580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3457359) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 963869282075836468) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996939) (lf 1044959919126413348) (lf 5167996939) (lf 5167996939)) (node (lf 909421) (lf 6936696430122569564182) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 123158993305676) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 6789068428839538032652) (lf 6107619411) (lf 6107619411)) (node (lf 130857723297968) (lf 855771895499833376) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6241394701) (lf 927853682350473292) (lf 6241394701) (lf 6241394701)) (node (lf 11511025036863824265240) (lf 9372081008709192351820) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853203) (lf 7231790287708884205582) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 8117414170323392626744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628540203047) (lf 963864884029325356) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866551) (lf 1022435872064864268) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321697) (lf 972855590743834638) (lf 6510321697) (lf 6510321697)) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 112161863598126) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 1022420479438716948) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 7969714097152671875092) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 3391835) (lf 1400971) (lf 1400971)) (node (lf 34637904994319) (lf 12214501430) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162573) (lf 1022438074040942648) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958091) (lf 7231970436092025864214) (lf 1958091) (lf 1958091))) (node (node (lf 5838659603) (lf 12080021509) (lf 5838659603) (lf 5838659603)) (node (lf 101716973740181) (lf 16643981396) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 8117288045344570212364) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 7010555471708161441828) (lf 2056403) (lf 2056403))) (node (node (lf 1288063580436086798) (lf 1144027563976278094) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 11585104751533025091634) (lf 1144031961552699476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389402717) (lf 7231844330904412749838) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 7969876248729490063420) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 172037) (lf 3424567) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 981880382318870574) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 1022424877619511318) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 7231952420594004721684) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5301985295) (lf 3359083) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 9150566945342316298294) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1022425980218163268) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 1044917583902130198) (lf 1941709) (lf 1941709))) (node (node (lf 2214797333) (lf 13690830853) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 828739303558807564) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 6936804525309719674918) (lf 7852433461) (lf 7852433461))) (node (node (lf 2885984291) (lf 1135033558995271782) (lf 2885984291) (lf 2885984291)) (node (lf 4094124077) (lf 9371981935014948159574) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701915) (lf 6936768483318561112078) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114808510) (lf 972881979022901310) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 598021) (lf 3227973) (lf 598021) (lf 598021)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 124805307826208) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 855765299369590804) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288604689) (lf 3539321) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 139650460008506) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 5460875833932270125068) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089199) (lf 7231952427191074488352) (lf 2089199) (lf 2089199))) (node (node (lf 14698373267) (lf 16643981317) (lf 14698373267) (lf 14698373267)) (node (lf 105015642841255) (lf 9298086866831360507980) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570696) (lf 882782499087351820) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 8117396151526836600880) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517413531813) (lf 11543412780) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7305766415188206534670) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 990900775981645894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3244369) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 8265105214304626065460) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 1022421580158320678) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 8117288050842128351254) (lf 892971) (lf 892971))) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (node (lf 12282388627) (lf 138552156323916) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 8117234002149041668108) (lf 14698569923) (lf 14698569923)) (node (lf 15839592624) (lf 8560145022098342395936) (lf 15839592624) (lf 15839592624))) (node (node (lf 6241624085) (lf 1008918473160097799) (lf 6241624085) (lf 6241624085)) (node (lf 101717107974313) (lf 8043744299713359953998) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 666610816484802574) (lf 1810525) (lf 1810525)) (node (lf 136905574121656) (lf 8117423177522647384120) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 127005875314855) (lf 8265105209906579554348) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196298414) (lf 1044959917515800588) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510223393) (lf 990869989656068110) (lf 6510223393) (lf 6510223393)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 123156980039726) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 124804502519828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 6936714443421567451156) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3020038157) (lf 3539291) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943849737030778894) (lf 125356540198966) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 1044959920468590648) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056395) (lf 8117414151631694954518) (lf 2056395) (lf 2056395))) (node (node (lf 118209782161559) (lf 1008905281503756340) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859493557) (lf 123159664394326) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 7010501415318493364236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 7231952429390097743908) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 139646903238740) (lf 1318945) (lf 1318945)) (node (lf 12819341499) (lf 1135030259721961556) (lf 12819341499) (lf 12819341499)) (node (lf 8389369933) (lf 720654012013346830) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 7969885255928744820796) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1220741) (lf 3211577) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 9371927869829187059758) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 1022438071759241238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 828743701605318676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927820697673220230) (lf 3539307) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781442908838841073806) (lf 9298194941127789690934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 1044959921273897028) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 6936714450018637217824) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 1089620) (lf 5972959257) (lf 5972959257)) (node (lf 34638307680295) (lf 139653010145376) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 7969840193544191967244) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 828753597209968678) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 1144052852273938439) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 9371954915616207143002) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338135) (lf 6936804512115580141582) (lf 6510338135) (lf 6510338135)) (node (lf 8523849825) (lf 990896377935134782) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 598041) (lf 3342663) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 138550545711156) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1044959918857977888) (lf 15638012103) (lf 15638012103)) (node (lf 16712016101) (lf 7969885233938512265236) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715087) (lf 3391869) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 9150548933142830039098) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 6789041407241773760524) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 7231970441589584003104) (lf 16040911055) (lf 16040911055))) (node (node (lf 14631256210) (lf 16912449541) (lf 14631256210) (lf 14631256210)) (node (lf 855785096552530070) (lf 1117004865827668044) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1117015867454455960) (lf 8117540246923703418892) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147449) (lf 855780692532379696) (lf 8121147449) (lf 8121147449))) (node (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341807) (lf 1022408384273760268) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 855762000834707470) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 990910671586295896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646745) (lf 3424597) (lf 1646745) (lf 1646745)) (node (lf 130304812916909) (lf 9298167918430513791028) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1022435873809694758) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 738672808569372694) (lf 909355) (lf 909355))) (node (node (lf 1728659) (lf 139647037456389) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 119860592590926) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 6936651388628737638412) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 882793494203629600) (lf 974947) (lf 974947))) (node (node (lf 1279072875734794252) (lf 963883578881130574) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 136901614297241) (lf 8265123242996786741326) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321755) (lf 6789077437138304417806) (lf 6510321755) (lf 6510321755)) (node (lf 1024123) (lf 882806688343162936) (lf 1024123) (lf 1024123))) (node (node (lf 127005875364007) (lf 9371927868729675431980) (lf 127005875364007) (lf 127005875364007)) (node (lf 4765294659) (lf 1022424877082640398) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 6789077440436839301140) (lf 123709823844512) (lf 123709823844512)) (lf 3408159))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 98967723868206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 1022399588717477908) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 675621314274443284) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9372062981116543303732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 1022420481854636088) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 7010555464011580047382) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 918828887084204039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 138552290541646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 675616916227932172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 679987) (lf 87967239110688) (lf 679987) (lf 679987))) (node (node (lf 4228128783) (lf 1008919575289135182) (lf 4228128783) (lf 4228128783)) (node (lf 1116994424628740248) (lf 9372062995410194464846) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6241869901) (lf 8117243010447808053262) (lf 6241869901) (lf 6241869901)) (node (lf 2089211) (lf 990893079400251448) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 139649654702126) (lf 15637749925) (lf 15637749925)) (node (lf 56630687883331) (lf 1022405086409916438) (lf 56630687883331) (lf 56630687883331)) (node (lf 134706081079461) (lf 6789149498030877360148) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 774698310208405636) (lf 3424613) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9298077847537477845046) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 1022424880303865918) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 8117423158830949711894) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870386017198214) (lf 1144013269854748679) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702859460773) (lf 139652339056726) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 846766896207855652) (lf 8121131093) (lf 8121131093))) (node (node (lf 123156108083344) (lf 1008926172224684122) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819325099) (lf 1144050653250650196) (lf 12819325099) (lf 12819325099)) (node (lf 1135030266232520908) (lf 738668410522861582) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523800687) (lf 972880879913992252) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 9150404814656219037748) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1022413883174158368) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 8117414150532183326740) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 117660227125306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 15234482256) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 6936723457217891975200) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 14630821978) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 136354877866086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 855760900383555596) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 8117423167627042734118) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894275619) (lf 9297969755648862617644) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 9372081019704308629600) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 828740403070435342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 107758448410692) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3539277) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 8265069185507607035956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1022424878559035428) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 6125039690877872898070) (lf 16712016073) (lf 16712016073))) (node (node (lf 792721505079378060) (lf 3539325) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959840787) (lf 13690896460) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 8117206980551277395980) (lf 6107603027) (lf 6107603027)) (node (lf 16040927409) (lf 8560136014899087638560) (lf 16040927409) (lf 16040927409))) (node (node (lf 4093911061) (lf 17046741118) (lf 4093911061) (lf 4093911061)) (node (lf 66524279136309) (lf 8412724216084984234060) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844770185290) (lf 6789068429939049660430) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 66527500640313) (lf 7231970454783723536440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628003282983) (lf 8265060173910305767468) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523341879) (lf 1022424876948422668) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 882783598598979598) (lf 6510338081) (lf 6510338081)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 9297978763947629002798) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 828743701940862996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 7010483405318030360596) (lf 1859779) (lf 1859779))) (node (node (lf 1171595) (lf 3277145) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 9297996782744185028662) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 124806918438968) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 8117396137233185439766) (lf 1941675) (lf 1941675))) (node (node (lf 98966248267908) (lf 1144008872278605868) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025198314593222676) (lf 15033172052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6936723459416915230756) (lf 2007251) (lf 2007251))) (node (node (lf 6375530511) (lf 1117005966346223694) (lf 6375530511) (lf 6375530511)) (node (lf 1531963) (lf 1026938369496236116) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 6789122473134578204686) (lf 6510321749) (lf 6510321749)) (node (lf 8389566525) (lf 8117423179721670639676) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8265069182209072152622) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 1022418280549646358) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 6936768486617095995412) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105904783) (lf 8265105215404137693238) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472097464460) (lf 104460249186366) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315497005) (lf 891795195900248086) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 1144014369970962486) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 136354072559706) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761685827734) (lf 7010591487311040937996) (lf 118761685827734) (lf 118761685827734)) (node (lf 8389566517) (lf 6936768496512700645414) (lf 8389566517) (lf 8389566517))) (node (node (lf 123156108083344) (lf 1135032459349426276) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064504365) (lf 9371927891819419615318) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553499295948) (lf 7969741115451901263886) (lf 138553499295948) (lf 138553499295948)) (node (lf 115457101795695841518534718) (lf 882809986878046270) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 12080283700) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1130507970812559392) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 855765298430066708) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3408249) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (node (lf 130855776862350) (lf 1044959922616074328) (lf 130855776862350) (lf 130855776862350)) (node (lf 8523735087) (lf 792721501656055840) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 15301640197) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 139654620758136) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043033) (lf 8560145011103226118156) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 990883183795601446) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 102266124582956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150198964) (lf 9372081023002843512934) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523604059) (lf 7969840194643703595022) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 990900775847329862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3490127) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 1026919677798547508) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107553867) (lf 1022413883576811558) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 7010483406417541988374) (lf 893027) (lf 893027))) (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (node (lf 12148170899) (lf 125358016593996) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 6936642381429482881036) (lf 14698602707) (lf 14698602707)) (node (lf 130857723297968) (lf 7969849211738563002400) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6241624097) (lf 112159246417996) (lf 6241624097) (lf 6241624097)) (node (lf 94300641405253634983526424) (lf 963883575726997582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853195) (lf 666610815545278478) (lf 14832853195) (lf 14832853195)) (node (lf 136905641107641) (lf 846777891324133432) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88858040197222780681601030) (lf 1116987273641623596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866543) (lf 1022438071088152588) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288977) (lf 990869989521752078) (lf 6510288977) (lf 6510288977)) (lf 3293463)))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 113261375242286) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 1022421578950361108) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 8117288049742616723476) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1663115) (lf 3440987) (lf 1663115) (lf 1663115)) (node (lf 34637770711055) (lf 117659958689846) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 990893081346408504) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958059) (lf 7305757412386998288406) (lf 1958059) (lf 1958059))) (node (node (lf 5838921751) (lf 12080685108) (lf 5838921751) (lf 5838921751)) (node (lf 103915996995749) (lf 16912449620) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 720652912501719052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 7969786163542802956324) (lf 2056371) (lf 2056371))) (node (node (lf 1288081172622131214) (lf 1144027564110495822) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 11585104751533025091626) (lf 1008926169741606996) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 68725718556749) (lf 720654011073822734) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664395965) (lf 8117450201319434911804) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 303109) (lf 3473719) (lf 303109) (lf 303109)) (node (lf 3020251147) (lf 8265105211006091182126) (lf 3020251147) (lf 3020251147)) (node (lf 127008023109831) (lf 1022425977131155478) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 828743700665794580) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 9371954895824997842998) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232238784583) (lf 124807723745348) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941677) (lf 6125057710773940551712) (lf 1941677) (lf 1941677))) (node (node (lf 3825410069) (lf 13691297868) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 126458870415456) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 7010609501709550452748) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 7010591501604692099110) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 1144040758115811430) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 9372062999808240975958) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338139) (lf 7010555459613533536270) (lf 6510338139) (lf 6510338139)) (node (lf 140204511707326) (lf 104459913527358) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 204817) (lf 3342661) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 125356405981236) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 1022435873407041568) (lf 7047159881) (lf 7047159881)) (node (lf 16712016103) (lf 8560145015501272629268) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 9150512904345811009594) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292552) (lf 5903597691702104670220) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958095) (lf 7969822190140798730272) (lf 1958095) (lf 1958095))) (node (node (lf 14698373259) (lf 16644087928) (lf 14698373259) (lf 14698373259)) (node (lf 100617327796375) (lf 963882476215369804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 891789698342109196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 828759094768107568) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692598437) (lf 117659287601196) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 1022399588180606988) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 855761999895183374) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 990910671452045392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3293521) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 9298122882434240004148) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1022424878693253158) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 720658410059857942) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3244417) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 139651667968076) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 666609716973174796) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 7305793446681575456800) (lf 974965) (lf 974965))) (node (node (lf 6241624077) (lf 1008918475777507404) (lf 6241624077) (lf 6241624077)) (node (lf 101717107974297) (lf 8265105228598277226574) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555817045) (lf 8559955861018387841038) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905573990584) (lf 855785090578890808) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 100617059360931) (lf 9150548925446248644652) (lf 100617059360931) (lf 100617059360931)) (node (lf 139650796044470) (lf 1022399588314824718) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709890961569) (lf 8560280120191559106574) (lf 123709890961569) (lf 123709890961569)) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 125356003328046) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 1022435872601735188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 7010501419716539875348) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5167521805) (lf 3318163) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155307) (lf 126456051843126) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849541) (lf 1022424880169648188) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 846759199626461206) (lf 1663147) (lf 1663147))) (node (node (lf 118209782145171) (lf 1026919680013271092) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 125358687682646) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 7969732107153134878732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1126034062429536434) (lf 7010609514903689986084) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 270361) (lf 1008923973201428566) (lf 270361) (lf 270361)) (node (lf 103916399648939) (lf 1144037459110920276) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 6125057700878335901710) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054572732) (lf 891816086621175868) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1351813) (lf 3227961) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 9371954891426951331886) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 124804636852246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 7010609506107596963860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 9372062982216054931510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 124807857963078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 7010501426313609642016) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 1106004) (lf 5973155865) (lf 5973155865)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 8117414146134136815628) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549813) (lf 7010609516003201613862) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 8389107765) (lf 9371972930014716657754) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701903) (lf 7010591488410552565774) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523817057) (lf 8560280146579838173246) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 598057) (lf 3375437) (lf 598057) (lf 598057)) (node (lf 59926403915789) (lf 139650057355316) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270277) (lf 1022408385884373028) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 891794096388620308) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 9298122885732774887482) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 6936615359831718608908) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911023) (lf 846764696245076000) (lf 16040911023) (lf 16040911023))) (node (node (lf 14631256202) (lf 16912523388) (lf 14631256202) (lf 14631256202)) (node (lf 828762948696850582) (lf 1135019264605585484) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 972854491634925580) (lf 1794139) (lf 1794139)) (node (lf 66528440164409) (lf 891809489551409200) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8412526037914533249156) (lf 126455380754476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 1022413881831981068) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338137) (lf 7305793436785970806798) (lf 6510338137) (lf 6510338137)) (node (lf 3244301) (lf 1044956066809102428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646761) (lf 3473749) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 9371954894725486215220) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1022424879364341808) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 6936723451720333836310) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 139646903238663) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 123159127523406) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 7010438364923710062604) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 891800692518862880) (lf 974931) (lf 974931))) (node (node (lf 10478164998020239884300) (lf 963883579015348302) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 136901614280873) (lf 9298140911126400680014) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398294605) (lf 6936651389728249266190) (lf 51133398294605) (lf 51133398294605)) (node (lf 1040507) (lf 8560172056890246201400) (lf 1040507) (lf 1040507))) (node (node (lf 6715398561535624495238) (lf 9371954890327439704108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277955) (lf 1022425976594284558) (lf 13356277955) (lf 13356277955)) (node (lf 15101296800) (lf 6936651393026784149524) (lf 15101296800) (lf 15101296800)) (lf 3490079))))) (node (node (node (node (node (lf 286731) (lf 3309861) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 1022405086275698708) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 6051252713483388846100) (lf 843875) (lf 843875))) (node (node (lf 1155211) (lf 3490135) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 9372080995515052818484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458688581) (lf 855785090914435128) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 792716004097916950) (lf 1941731) (lf 1941731))) (node (node (lf 83572884127876) (lf 1008900883457245228) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 139651802185806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 6051252709085342334988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 8117540257918819696672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375612431) (lf 1026933973664432206) (lf 6375612431) (lf 6375612431)) (node (lf 9150418326558640242840) (lf 9372081009808703979598) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 675618015739559950) (lf 8389369947) (lf 8389369947)) (node (lf 2056411) (lf 7231979464182001549372) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 9298077843139431333934) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1022407285433204758) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 6936723450620822208532) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918813498284261508) (lf 3457381) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458762415) (lf 9150512902146787754038) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097464516) (lf 124807321092158) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693613) (lf 855766398881218582) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 12214902838) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6936804533563976614036) (lf 123159932829786) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118761685926086) (lf 7969786150348663422988) (lf 118761685926086) (lf 118761685926086)) (node (lf 8121131061) (lf 8117423166527531106340) (lf 8121131061) (lf 8121131061))) (node (node (lf 15033704600) (lf 1026943869269082208) (lf 15033704600) (lf 15033704600)) (node (lf 12550824107) (lf 1144052852273938516) (lf 12550824107) (lf 12550824107)) (node (lf 123160135155916) (lf 8560027918612425900046) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523800639) (lf 990895278423507004) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 102266661453876) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1022418281220735008) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 846758100114833428) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130855776895174) (lf 127558583386192) (lf 130855776895174) (lf 130855776895174)) (node (lf 7449927759) (lf 7010510433512864399392) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 15033171973) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091763) (lf 138553901154406) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930391) (lf 7969849200743446724620) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 855775194974240806) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 9371756731943835041836) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 9298194966416557129828) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376087639) (lf 7010609502809062080526) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 972885277960503364) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3408207) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 8412643138097551884340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996995) (lf 124805576261668) (lf 5167996995) (lf 5167996995)) (node (lf 16712016041) (lf 6493974572352735019030) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 639588119208902668) (lf 5704933443) (lf 5704933443)) (node (lf 15906709681) (lf 7231979448788838760480) (lf 15906709681) (lf 15906709681))) (node (node (lf 6241394709) (lf 17046683655) (lf 6241394709) (lf 6241394709)) (node (lf 66524279136297) (lf 9371954907919625748556) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191374922) (lf 6936642382528994508814) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643491687329514818043960) (lf 846777890384609336) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 56628540153895) (lf 927836086876094508) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523341871) (lf 1022425976460066828) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 8117459183229922230286) (lf 6510321753) (lf 6510321753)) (lf 3326229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 1022418280415428628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 7231844334202947633172) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3342681) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 112162400469046) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1022435875017654328) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 828744801116946454) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 11678031918) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 15301640276) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 7231844329804901122060) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 7010510435711887654948) (lf 2007219) (lf 2007219))) (node (node (lf 6375858199) (lf 1135020364721520718) (lf 6375858199) (lf 6375858199)) (node (lf 34638710399027) (lf 1035945568885194836) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725987057741) (lf 6936696425724523053070) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389500989) (lf 855787289602146364) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 9298086850338686091310) (lf 3154485291) (lf 3154485291)) (node (lf 118211393151171) (lf 1022420479572934678) (lf 118211393151171) (lf 118211393151171)) (node (lf 65427989127207) (lf 6936804515414115024916) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 9298122883533751631926) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 124807321206846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941733) (lf 82469680971798) (lf 1941733) (lf 1941733))) (node (node (lf 3825410071) (lf 12482723845) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 138553095848026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211594469526) (lf 7231952416195958210572) (lf 118211594469526) (lf 118211594469526)) (node (lf 7852564565) (lf 7231916401692590342182) (lf 7852564565) (lf 7852564565))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 1335331) (lf 1335331)) (node (lf 4094124085) (lf 8412724221582542372950) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 747675609777618958) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114808558) (lf 891817185193279550) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 117659824472116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 1022424878290599968) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 7969849205141493235732) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (node (lf 1071970524325265550) (lf 120952923603036) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 6936804522011184791584) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 15301910628) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091735) (lf 139654889193596) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 7969876222341210996748) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800631) (lf 6936804530807277813808) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150198956) (lf 124807858315334) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 8117414147233648443406) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 108857960038470) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3178833) (lf 1384581) (lf 1384581)) (node (lf 103915460059301) (lf 1116991671688134708) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 1022418281623388198) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 7231844335302459260950) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 126457528238156) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 7010429357724455305228) (lf 14430134467) (lf 14430134467)) (node (lf 15973843120) (lf 8117423164328507850784) (lf 15973843120) (lf 15973843120))) (node (node (lf 4093812749) (lf 963882479369502796) (lf 4093812749) (lf 4093812749)) (node (lf 11511308765289750265880) (lf 981897974504915022) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698569931) (lf 7969660050658608447502) (lf 14698569931) (lf 14698569931)) (node (lf 136904835801273) (lf 7231979461982978293816) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811084653856798556166) (lf 1135001672419541036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 1130524462145044492) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 78071634460686) (lf 53332287299617) (lf 53332287299617)) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 11677630510) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 720657310548230164) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 119858981978166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 1130524465097834552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 846759198686937110) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 12080701492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 17046683732) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 8560009903114404757516) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 792723700679311396) (lf 1859795) (lf 1859795))) (node (node (lf 1288081174635479062) (lf 123154228576340) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 11585104750433446281258) (lf 1135026961187029076) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241820749) (lf 7969714093854136991758) (lf 6241820749) (lf 6241820749)) (node (lf 139104127525053) (lf 882808887366418492) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 565253) (lf 3506487) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 9298122879135705120814) (lf 3959808043) (lf 3959808043)) (node (lf 7896134315035445444742) (lf 124804636737558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 7969822183543728963604) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3457387) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 9150611981338590085174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 1022435875822960708) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 6493992592248802672672) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 13825515598) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 136354475212896) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 7231970430594467725324) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 7231952430489609371686) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 8389107771) (lf 9372081014206750490710) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 7969786151448175050766) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204511707326) (lf 8117540274411494113342) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 335889) (lf 3162439) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 126455917625396) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 1022438072430329888) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 8117450179329202356244) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9298086856935755857978) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 6051171644292049518604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958063) (lf 828750298675085344) (lf 1958063) (lf 1958063))) (node (node (lf 12483444874) (lf 16643981319) (lf 12483444874) (lf 12483444874)) (node (lf 105015642742935) (lf 981896874993287244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 990868890010124300) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 7969840213335401267248) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 119858310889516) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341815) (lf 1022405085738827788) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 7969849201842958352398) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 118753564754000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3342673) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 8412697181293080428596) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 1022425978204897318) (lf 13893198019) (lf 13893198019)) (node (lf 1007727) (lf 6936714444521079078934) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 1105925) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 13825114190) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 8559955859918876213260) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958563) (lf 882793493264105504) (lf 958563) (lf 958563))) (node (node (lf 1279072875734892564) (lf 1026932871938015239) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 136901614297269) (lf 9298122896727891165262) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817037) (lf 5903633721598635327502) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121530463204868280) (lf 7969876246530466807864) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005338427555) (lf 9298122878036193493036) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650796044462) (lf 1022405085873045518) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101296856) (lf 5903633724897170210836) (lf 15101296856) (lf 15101296856)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 126455514972206) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 1022438071625023508) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644037) (lf 7231862348601457147924) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5167751181) (lf 3514795) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510351) (lf 136351656640566) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849485) (lf 124807186874428) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 8560136009401529499670) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 819738705199775878) (lf 1135006071070359604) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025317) (lf 126458199326806) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 8117306059743079727116) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7231970443788607258660) (lf 2007157) (lf 2007157))) (node (node (lf 270353) (lf 1135024762902249558) (lf 270353) (lf 270353)) (node (lf 12685107379) (lf 1117018059967332436) (lf 12685107379) (lf 12685107379)) (node (lf 139103322218715) (lf 6936714440123032567822) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548160517701820) (lf 972880879511273532) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1613957) (lf 3277113) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 9371981913024715604014) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 137998776385558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7231970434992514236436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 112162668904506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 1022435875957178438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 738678306127511584) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 14362001413) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 846753702068322316) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16443547829) (lf 7231970444888118886438) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013887651) (lf 783720898799976492) (lf 12013887651) (lf 12013887651)) (node (lf 8389107757) (lf 9372081016405773746266) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 828740402130911246) (lf 6510338127) (lf 6510338127)) (node (lf 8389599329) (lf 891820483728162884) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 8043699249423435006004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 1022418281489170468) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 81370169344020) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 9371909862027747311674) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 7010402336126691033100) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718415) (lf 7969840204539308245024) (lf 17114718415) (lf 17114718415))) (node (node (lf 119859250872458) (lf 16912449543) (lf 119859250872458) (lf 119859250872458)) (node (lf 855785096552431766) (lf 9150548943038434689100) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398278219) (lf 990868890144440332) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121032793) (lf 96763332132912) (lf 8121032793) (lf 8121032793))) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341883) (lf 1022418279878557708) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 882783597659455502) (lf 53332690018337) (lf 53332690018337)) (lf 3326221))) (node (node (node (lf 7379454317793767374980) (lf 3490133) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 9150611980239078457396) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 124806381568048) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 8117315072439892623382) (lf 811051) (lf 811051))) (node (node (lf 5704458261) (lf 810742499852582956) (lf 5704458261) (lf 5704458261)) (node (lf 33538930286613) (lf 125358150811726) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 7231799293808627335180) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 891800693458386976) (lf 974899) (lf 974899))) (node (node (lf 2214780943) (lf 981897977390645326) (lf 2214780943) (lf 2214780943)) (node (lf 136901614280857) (lf 9371927887421373104206) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605909) (lf 7010438366023221690382) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007707) (lf 990893079265935416) (lf 1007707) (lf 1007707))) (node (node (lf 8486285992611741450374) (lf 9298194935630231552044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 124804099866638) (lf 13624713411) (lf 13624713411)) (node (lf 15101264032) (lf 7010438369321756573716) (lf 15101264032) (lf 15101264032)) (lf 3522847))))) (node (node (node (node (node (lf 548875) (lf 3326245) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 7600878309163263246382) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 6789122476433113088020) (lf 1876195) (lf 1876195))) (node (node (lf 11476770955) (lf 3178841) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 102266795671606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1022424879901212728) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 6936804516513626652694) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 1026915281966759980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 14362001492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726246480931749908) (lf 6789122472035066576908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 972865486751203360) (lf 2056437) (lf 2056437))) (node (node (lf 6375858209) (lf 1035941172919189582) (lf 6375858209) (lf 6375858209)) (node (lf 1116994424628641944) (lf 981902372551442516) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555767885) (lf 6051252710184853962766) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056379) (lf 855787288662622268) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 7896134300734210031662) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1022408384944848918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 7010510426915794632724) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046280383705464964) (lf 3506533) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 9298086854736732602422) (lf 131403519221903) (lf 131403519221903)) (node (lf 990904631520952460) (lf 972881979761164350) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501005) (lf 7305793441184017317910) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 125358956118106) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118761685926038) (lf 792710506539778060) (lf 118761685926038) (lf 118761685926038)) (node (lf 8389566565) (lf 855774095462613028) (lf 8389566565) (lf 8389566565))) (node (node (lf 15033704592) (lf 1026943869403299936) (lf 15033704592) (lf 15033704592)) (node (lf 9224227824150620029098) (lf 8265123247394833252438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 6789149494732342476814) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523735135) (lf 7969876249829001691198) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1171591) (lf 3473723) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1022420480244023328) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 8560136008302017871892) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227842846736) (lf 123157785346106) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071970524325265550) (lf 1022438076188426328) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 6936768493214165762080) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 15033475168) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 8117423153333391573004) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 891803991993270310) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916332548268) (lf 9372063007504822370404) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451407) (lf 7305757407988951777294) (lf 69825364451407) (lf 69825364451407)) (node (lf 3449251) (lf 990899676470018116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646727) (lf 3440975) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 9371873829932193398836) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 1022435873675477028) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 6789122477532624715798) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 119860458373196) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 5903624713299868942348) (lf 5704933395) (lf 5704933395)) (node (lf 15973843176) (lf 7305766425083811184672) (lf 15973843176) (lf 15973843176))) (node (node (lf 4093911053) (lf 17046757502) (lf 4093911053) (lf 4093911053)) (node (lf 66524279136281) (lf 9298194953222417596492) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844703002698) (lf 7010429358823966933006) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905641238745) (lf 7969840217733447778360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 56628003266595) (lf 7896134299634698403884) (lf 56628003266595) (lf 56628003266595)) (node (lf 105015911309487) (lf 124803965648908) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321745) (lf 891790797853736974) (lf 6510321745) (lf 6510321745)) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 9150422825756193669166) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 828743703551475732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 720657309608706068) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 113261912113206) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140365) (lf 990893079735795768) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 7010609507207108591638) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 1135002772669693998) (lf 5838675991) (lf 5838675991)) (node (lf 101716973740197) (lf 15435874388) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 720652911562194956) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 7231871364596804927524) (lf 2056419) (lf 2056419))) (node (node (lf 6375858191) (lf 1135020364855738446) (lf 6375858191) (lf 6375858191)) (node (lf 94905178124558541550665770) (lf 1117010363385823316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 7010483402019495477262) (lf 6510321741) (lf 6510321741)) (node (lf 8389369917) (lf 882808886426894396) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 106501) (lf 3408183) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 9371873826633658515502) (lf 3020251171) (lf 3020251171)) (node (lf 127007486173379) (lf 1130506870629826582) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 7010591491709087449108) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3154239499) (lf 3457383) (lf 3154239499) (lf 3154239499)) (node (lf 131404458746023) (lf 9371909859828724056118) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097415308) (lf 1044959920871243838) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2072813) (lf 990874387702579222) (lf 2072813) (lf 2072813))) (node (node (lf 5972893719) (lf 12483338298) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 139652607492186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 8117396131735627300876) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 792724800190939174) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 9371954913417183887446) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034767) (lf 6789194530728616263694) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204511707326) (lf 891817186132803646) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598023) (lf 3547567) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 1022425977802244128) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 8117423157731438084116) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 138550948364346) (lf 11879702697) (lf 11879702697)) (node (lf 44535523156041) (lf 124809334472796) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958119) (lf 7010591498306157215776) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 15436128358) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 927853679062138956) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 8117450174931155845132) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 7010591507102250238000) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229436579) (lf 113261241024556) (lf 125906229436579) (lf 125906229436579)) (node (lf 138551150149804) (lf 1022395190134030348) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376054863) (lf 846754801579950094) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 972886377472131142) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3211601) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 1144013269855010868) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 1022420480646676518) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 720658409120333846) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 136353133035596) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (node (lf 15973810352) (lf 855771896439357472) (lf 15973810352) (lf 15973810352))) (node (node (lf 6241296397) (lf 1008918475643289676) (lf 6241296397) (lf 6241296397)) (node (lf 11511308765289616048152) (lf 1144027563506171982) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820241098) (lf 8117234003248553295886) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905574121688) (lf 855785089639366712) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88859811120682653817520134) (lf 1144008871808499756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015844192430) (lf 124803965763596) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510288929) (lf 972855591146553358) (lf 6510288929) (lf 6510288929)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 119858445107246) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 1022425976996937748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 8560009907512451268628) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5167489035) (lf 3490139) (lf 5167489035) (lf 5167489035)) (node (lf 91277957943850287122169870) (lf 123157516910646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 124806918553656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 7969840199041750106134) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 927840488210939956) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 119861129461846) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 6936714439023520940044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 6936804524210208047140) (lf 1859763) (lf 1859763))) (node (node (lf 1288081174635479054) (lf 123154362794068) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 11585104751532957909034) (lf 1144034160575987796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369941) (lf 8117288046444081840142) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 8560172059089269456956) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1155205) (lf 3178809) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 9371909855430677545006) (lf 3959775267) (lf 3959775267)) (node (lf 8486430125394151096454) (lf 1022435872735952918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 8117396136133673811988) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783705509597364358) (lf 3506539) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 9150620988537844842550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 124807723860036) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 6789140497428692369440) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 688133) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 846753701128798220) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 8117396146029278461990) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013838499) (lf 1144052852743716988) (lf 12013838499) (lf 12013838499)) (node (lf 4094074925) (lf 9298167939321234718810) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701911) (lf 792711606051405838) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849849) (lf 972881979425620030) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 598033) (lf 3227975) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 136351522422836) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 124805307940896) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 882786897133862932) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 9371873833230728282170) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396576851988690042896) (lf 6493893502061884063756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718439) (lf 7010609512704666730528) (lf 17114718439) (lf 17114718439))) (node (node (lf 14630928522) (lf 16644104312) (lf 14630928522) (lf 14630928522)) (node (lf 855785096552530086) (lf 1026932871938080844) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117012018962432152) (lf 76972122832908) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147481) (lf 846773493277622320) (lf 8121147481) (lf 8121147481))) (node (node (lf 6641602578041397330052) (lf 123156845821996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 1022407284762116108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338141) (lf 8117423154432903200782) (lf 6510338141) (lf 6510338141)) (node (lf 3326217) (lf 120952588042320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3375445) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 9371927873127721943092) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 124805710479398) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 7010501420816051503126) (lf 909387) (lf 909387))) (node (node (lf 1466515) (lf 1089543) (lf 1466515) (lf 1466515)) (node (lf 6863008549520194945170) (lf 117661569302606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 5903633720499123699724) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 8117450185926272122912) (lf 958547) (lf 958547))) (node (node (lf 1279072875734892556) (lf 1144026464464650316) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 136901614297257) (lf 9371909873022863589454) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 6493929531958414721038) (lf 68725987057755) (lf 68725987057755)) (node (lf 136904768684216) (lf 8117450199120411656248) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 127005875298467) (lf 9371909854331165917228) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796011694) (lf 1022413881966198798) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709823844512) (lf 6124994653782087483412) (lf 123709823844512) (lf 123709823844512)) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 136351119769646) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 124804502634516) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 8117306064141126238228) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 138550679928886) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 990895278759051324) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 7305766419586253045782) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 1144013269854748677) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 136353804124246) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 738667311011233804) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 846766895268331556) (lf 8389599349) (lf 8389599349))) (node (node (lf 794657) (lf 1144031962022789206) (lf 794657) (lf 794657)) (node (lf 12685107371) (lf 1144039658134208596) (lf 12685107371) (lf 12685107371)) (node (lf 139103053766861) (lf 7010501416418004992014) (lf 139103053766861) (lf 139103053766861)) (node (lf 9335178535360133824700) (lf 103360401899580) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 122887) (lf 3309881) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 6863008549512073887796) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 1022407286104293408) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 846758099175309332) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 927837190347636870) (lf 3359091) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 113262180548666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 124807858077766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 6494001599448057430048) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780631) (lf 14362386518) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 138553766936676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 8560136003903971360780) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1135043461982748852) (lf 846767995719483430) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 9371972933313251541088) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523620447) (lf 7969822180245194080270) (lf 8523620447) (lf 8523620447)) (node (lf 1729451534465302624) (lf 891820484667686980) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 8412634130898297126964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 1022420480512458788) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 972858889681436692) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9298276008120105762874) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 639588118269378572) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 8117414157129253093408) (lf 17114718383) (lf 17114718383))) (node (node (lf 119859250872458) (lf 16912539772) (lf 119859250872458) (lf 119859250872458)) (node (lf 855784546461073558) (lf 9298140910026889052236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961290) (lf 5534689832924518449166) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032761) (lf 990888681353740336) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228309039) (lf 1022420478901846028) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 7969876223440722624526) (lf 6510338129) (lf 6510338129)) (lf 3162383))) (node (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9371972909123995729972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 1130524464560963632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 747680007824130070) (lf 614443) (lf 614443))) (node (node (lf 5704687637) (lf 11543085061) (lf 5704687637) (lf 5704687637)) (node (lf 31339638464533) (lf 126457662455886) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 675616915288408076) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 972865486348484640) (lf 811091) (lf 811091))) (node (node (lf 4228128791) (lf 981897977524863054) (lf 4228128791) (lf 4228128791)) (node (lf 833265998702641304) (lf 9371954909019137376334) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241869909) (lf 7231799294908138962958) (lf 6241869909) (lf 6241869909)) (node (lf 1007675) (lf 101161378644024) (lf 1007675) (lf 1007675))) (node (node (lf 8486322021408760414342) (lf 9372062976718496792620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 1022438071222370318) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 675621313334919188) (lf 123709823844512) (lf 123709823844512)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p32597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f4413514985da0f9c8a3c3cf074d451601b803b059a08ec141514384be228c4668812a2831a4c3765015a02a1c126d2c03900760b946d2481791ce205a6d2c375065536860e28c5e9b37366c6d2862f1b4144fe16683ce9b0f1b5412283e7057d3416034806d05ad33566828037007633540658d869a0b00dc01d8d04a27b00dc01d86e90d260a0a682c0c50186341289dc6cf0c8144e630387350cb2189289bc7b9128d44d645e88a4a2671e0c3c382a307e944c61ee83e3150d44be3618630a25b1e143c381588fa323243e8805ca257136c87fd0ff00b9440e02e9103038d44a645188cd11b9449e14f81fca24b44348858772a247221c3f3c8d30fcd44862a7807ca217052c885433b8d8a1d4486d88ab0676230646d88c10e0924a625a8928a23f447c2d685af0b622dda88fd11f16fe17045d7511f8b86171c5b9511d96f217345d345b5975616d45be4b718b6e16ec5b8511b96722c942e18b18a233050c08e5117858e0db441dc83b103d445621c84cc9063233441851138e5e444646688c30e091f7e46987de91ab2b3c1eb8a9e90df1d3c28b90790c611f6643788d50fb1443e06d84c8a21b0534885c0e100f9442632c86e6a20f198c373510596821ee4598510390021f3a3e9c54100ba1f4c44550ffa1fe1f42880c4dd1113222487fc8c910e143f616a807c8fc71f8c401c8c9100543ee4d689af00f9225e0a7807c82b71d2c2e184e90ac2225c44e884911de0e4c33c87aa82b3056c00f8158a1f32cfc35489d8a1ef08c41d98392a1eb0b34879c6d5057543c61c990eb0acd43be1af835701e2050408f50ed85ea0bcc84650eb9096213c44c43438ea60d0a440c8cd110140863bf8583204143a6427884aa1cf22f445750758efe0f5c83a4fe78efe3f9a872c4330c7d438e80388d6a1b31e1c86c50e1a10a1a7286fc1f90571437606d80b88687044c1a150db884a18c286cc3a70e1a1e6286bc6af0f31400e2c786ab013a400a86ac2250711434e04e840b0931434623684a4a19f117403e50cd8fa6017241dc8c9107520fe44d883ea19713a428c50c98c76199a3e5c7cb1021431e35886e6a18b1b5437650c3916a1a02860c6d10f5942fe3598477214542f62128de691b313c401547c58f8a236285dc6b3095542e6122869ca16f1e1c1f586df0f6942d6473888ea16701d403c81a2a16310cc0d350af8da61b9a3d9c6d10f6542b60588d98a1571b4c82150a982263a922aac0f1024915462a880790aa9429e11382d6a14b1acc1e750a38da61a72850c47908ea00aa84fc433098942763028634a137182436c84330c89426623690828f5f0fb43d75097843a085c31350958c1218340fe48b18f9622c4340509384320a7c16b505b8d663bcc82d82808f931f2444b509191b62242847c09302a211ec015508d88e611bc0155005a00a2242845c02702ad4226049840501f200aa843c3c30d7a0a02842c60b0c1a00aa42fc8bd10bd3fe62d08ff8a1071afc821508189c615ec2af507f8c0e1ce435a8626a0fb181c35c9042915b2334456507b846a0a521c1c3830d0141e645788bd110541de3408895117a22d283ac2df071d41ce11a82df072d41c634686830e72189a837c14f071141b644788e711ad41ae45e881aa0d307ec36d81fea0cf012c0fd86db204d22ee1b6805d107a1f4e45d87d2a0cb0fec21b50638076085c0d981da865f0d341bf4325864a1c34197506181c206aa077c04b04320a7c0fd40a3806e09dc05140ed81de03b438d505f85ce0e9a82ec06320b70b340fe50598daa02ac05186b10112091c34e505785ca0d6282ac0390e6e042a829c7190a4941462f584daa09f00e40a3807ca09b18ec22c9034a097182431e869ca09306cc0ec5047809a100423684349df7012c11d823d03f93bce10c821705011106779844308823bd2779cefb08923bca822cc4f08863142821c787047e1a72820c6d9207f11b434e4eb3841208347595035809640d281ec04b043601f281dc3ef0dbe0fca081c0eb028e040a81cc23b0d7e40de238869ca06b07fc0148438a067052c0d05031809a116403e502f870e0dfc39b832ca05b40a405286bf050140ae06e81a0a05300dc051480191aa2002812c04b2049409e10b90268353052c0d45027809606cc0ff502583fe004c03e485591a621523fcc84311b61fe2811c3d90162065a810c3950e06159280fc1c5076e1f1a80ec7810d6a1ce43cc501b8ef61d341f187aaa033405c3c888d70f96210445f838f0cfa1c1280bc66b0ce21c141c7901591862334422501381d204227f8c7851fe140463bd83dd1fee3fbc3d547c78b2a102c396809d0c06185c45187c710262174807cfeb0cfe1262806c0710aa5402e43086810f9222da804c4e10a62145a803c8e7108140163e288e8a007134423184969fd71aac7f548b38c061cbc35288b2a0030b9c1964fff8c06161c351840b0a120bfc30b4ffd8c0e18927fdc1c10582097a7fcc6bb0f393fde3bd83dd076208c41c94ff588b61dba7f9c78509d63fc623b856e9fdf23a47f6c8db10853fae04e82629fd30b741c748b3838a185a1c1c8db11650e061c1807707013f9e16f83949fcb1df4271857d0abd3f8e1fd84550e6a10627f0c8e711c93f7e3e488ee9fbb02740bb41a78c121b6c0fc8644834b069403881a6897716d423184250975) (ReplayFast.packedGroup 6 0x1ecc4b18cd520e915b616f914512020ecc118803d2272253439386a10ef20f446a0455d9b4a249401e9139129a1c9c35086d50ef242dc6ce89630752456c3c888d711ce223c1cc83e3048a0b9c39b88150d3a1c6c2ae856d128520568aa91568abb1a7438d846109be159202fc015228a1b544ad8779007a44e4395894d12021a841dc81c500be24bc16e82310aba239c42083948abb180c44f88110c2a097c32382c10dd1017e00a805f216e258a02fc2f9002a45144ad8901077200f489c894d038a017c1e7803b1e361ea4791405f80d60be4036912d002a00f489c894d228a24040e2881506fe2494034801100be00ec037811d0aba182462e8c25204a0cdc62d455d802a44b44ad82f9007a44e44a691451202071440a801100d6017c08e806d06fe24941dc8069007601bc2ae9025079e3c5c73a83371e1520561229145229118d645e88148abb1b543298641053e122210ac037007a12ba00ac95b0ef200f489c80390076085438486090e2e00542ae894d121a24bc4a7863512261a843938da5065a0cac49283a906c20f4c16f81e90ea21e4419f883111b9157600a821512b600f489c912d0e561de44a6890d125e1a841d786350f22235c47388411b360f441ed855c8c6b1a5401b803d0ae212b4499859312710a662358fe4802b017c0368215212a18240348037007624344a78015122636946ce83bf124a0b5c48081e918d62f6412a8c5a802b0854304894f121a017c036909500d600e401d82f9002a24941bf81e918da302417f8c5a802b017c0368215212a01a48968015229e12144b1890d07ca455a00ac95b007a44e44a682150c121a5c01b803b225a456400a421592b600f489c803900be004c01d806d225a085445a87a105322534486892f1226180c365823507b636940fd892507e2352c3a682df129e07a47a08f0d0c2218cc45588af11b622f4421883320ea0cfc1d4836106490a6645a8779007a44e4034805f002601b44a6890d1226180c35087270d9636946ce81fb124a0ea41df8d4b0e9a0f8416b8901129e08b48ad81e90f22237c46b88bd11ce206c45788e5053218d431987ab0972191c49a86d30dd1367601c803b0e6e400210ac05f002601b410a81fb1a96367447b44cb8da6132a6cec06b05f201b41bf805f002607ec01c803b121a24944a783e103d236747998e2705fe3c326cec7a107ed366e11a8fe89a97194c89d4d41871e335642088e711ae456c3c84215a29a085247bd12d116b43044b1481384d21a721e4c6532279085601e9139042a253214ac48903c20b0414a421592b60be4034806d225a085416b8489002a0f2401c8037007624041dc81c51d72345c0b08e18802b01a403682d70d42180c39582f905da12144b1890107720714486894f0d9608b43a4801507a2451c34986e90c8e185444f88a311ce233445488130c660a3412f4015921a01b402f801303fa1a84034800f007600547888f0d051e367c05d862d8da61bb200ac94f0e92243411686cb00da017c00981fd0c0601a4007803b016e00543238615113e228c47388cd1152204c319825f051e0e646ce4015929e017c00a803b00de1ba43698935086e02c46cd44898ca61b3c374448587d21eca10ac95b225a121424482150c5a24341ed892e8c5b1a84301872b0ef200dc01e890d125e1b2c1d7823505ba0e3c420884711ce22f444f88d7116a18b430b4215a25a1574896895b090a1224350860306621cac3bc8069005a003c02f875507a223dc486892f075e08d416e80b7071e335442088e7113e208c30b861506060c242268133042a22ea244c037007608fc14383990aba24341f284888abb1ecc4b14489807200dc01d8e1a890b256c35086030e561de401b803d225a15743d98963121a1b2c6a5892f075e08d416e83db071e210442388e7117a235c45a87910d0215c423084ad126612242428d409a971a843bc803700be004c01d806d05da08fc1d382830752352c32986e303fa410c8ad835708c21e443b488d70e36239c26f856d111e15944a14d4b921a0f946a54e5389d2170c2b04869917a21a26a5c039006e230c3088e531a96058477848c3807200dc01e8e491dca05846a0455d8aba194c4a7855d0c8e0f444ad86a10c061cac3bc8037007a2434363915f125e0ebc11a82dd11860e3a8afc90d0d8e191c1e886a10c061de40348037001e017c01d823f07d20a0c1438963016e1b8c1d4874922b61e4446f88d7117a239c45788e5225e1eac20f85d3099624d28adc037007a15c42cc84af126515762ae894f227b1b3c373455d87a2256c35086030e561de401b803d0aba456c497890d075e08d416e838f0d8e230e420884711ce22f444f88d7116a184c316c7910d0215c42428461095a24ca2aed13d05820f444ad86a10c061cac3bc912d22b624bc48683af046a0b741c786c71082211c42288e7117a233446b881b116a230c3c882950d0215c431684610e0a137c2ae856f1285457628e871aa2b700dc01d823f22b30e641435157807200dc243cc1317c2058462444838d461cbc301877f046a0b741c78841108e239c45e889f116a184c340848709062f9a8aac069007200ec17390330655369639b8da4a2a71dfc11a83d3071d45462f99060a29f0bb48198356a29b01ac03481a09c37386c75d81611a31452e18188a5914a)) (q (ReplayFast.packedGroup 6 0xc9a8cac8e9212222828c9d06d0f2146463548790a31f1cdc194518d8e723ff28c5c6bb0f2d462604580b8a30f03c40aa51858be61dda8c1c46d0989460636f87ac9fbb067c7ee517f8c26140443e88a6a2fb16943cb517b8d76167c3cb44bb89a212ea8bbc23522ed45e623b859d0add45de1da879121c60e4a8bac6bb0f3145ce35d879ca2e313a42c084670abd45be2cd856ea2db1a443d6516b843e077a8b1c7330ee14586271912f88d6157a893c501224321e4449511581e20472885c7cf10420b2287bc4eb0add43c62058612a1df1a843c850db846a0e5a861c6dd0f59219e43388810a2d427e06d80bca10308b444d507387f610e2088c1371175043e087811120bb1f043e148a188ce228219dc6050675416e36c909ea0b301148b150518efe43c280cc77920313ffe3978ffea05b011c8b050218c0e44527a0c0171e8135061788d4090df1814437501788ce4082420c84121dd056e3bf815a9ca701dc82e4d9b8096416a473c03720b1236e01b902c8cdb19b480b46258c0e1892469c74f21b5233622790508f8f1aac3e344bb8d8a12ea319c6050c6523263bd9120890b1e0c24247af8f061eba463c77f1b352316302912e917f012c89348bd844a442a45cc77b1ca522a63bf90f6865f050419748a387a641ca450c77d21010e4e3bf83928c27180c30946318c0a18c20e4c0330391072e01981ca838f00cc0e3440f806a103a206c0350819027e017809e822b010408a410180620402059c03f016507b602181ec83df010c0f741eb808607aa213c045084d1fc646d87f0913b236c45047d791ce1f5a42bc8e7115120b6473882c8fef239c3fb400d91920032428c8c910a12036464880c909f232442b482b909e20aa3fec84f0ff91fd642787f4910b2274442487d913a21f2430c89d10c11fee44e87fa8fe722743f9489b917a430a412c8cd104921e6466887890a72334451484d909a214a446c84d111921d6426887490b3213442c482191362082407c89b101d201644d88048f83234c3e0480991a62022382c8c70e0922de46287048faf22fc382468191721a023eac8b70d0101763eb805c8f9f1f5402e47cd8f9e01723e1c7cd00b900363e1800ca2d3102c351872d0932025414381c10c2d212e425884f11e21eaa8b3c5cb07ba0e44381877b072619fc37e86790f5623a4448c8db1122159a1c7c77f071d0e5e3bf839687231dfc1c843958efe0e523c8c7790f211eae3bd87aa8ac71df42b145678efa159a2afc77d0abd15863be85608acb1df42b246158c06185230bc6030c2d407e355901e880301342005159808e45627edc6b31fb52d7e3058b5ea233012488c50dd808e437289dc60922754596358862c842b1ac410a50f5847643d286bc78121ad43063c190c0a0cf085c8335069809641a2051c0df0145425e3039096a0cb01348325087847e421a2aac0490aa93fe63c08ff8a0bf1e1c82f5049842e4122081c0390205413610e904c83f7012c0fd41fd809607f20ffc04b03fd080e02582028873013421c443d809a10f221bc04d086d10d602684348877013421d47b18f061ec23d6c7830f591ed63c187b48403012c10041d9807607622b7c7850add1e6e3c0879a815300dc05440a5806e02920dfc60d037d101e3058406821300e408441058072041205dc047017502fe02380be8c8b182432250138072404a08fc049023d04860248120824b012409241238092048a05ec047017902de02380b68173011c05c40a7806e029a055c0370155041e01c8106823b012408e410b8072042a313c6070c4d190e30486428c831824320463f8c1218fa0ebc03b03ad077e01d81de83b700ec0ed41dd8076077220bc03d082d105601e8414883700f420d4419807a106220ec03d08390e9e3c383a68c53181c314479f8f021e7a3cec7810f391e663c087988f2f1e043cb51498ef2452289cc6ad227145163599144a12b012c84a4fe3807a3f8a3e0c7c10019458e221912aa2c302dc046915f811e1a72201c4390c16100c38d4fdf8d2e092c124871b1e5713b4277802a90d73cac7a683371d0118ce3618632897b1dec36484bd0f563f7c4354401880210da8adc7090edd456604780b8a2af09141f382baa2ab011c02582b89a9718240fc8d4a96eb174c2e88b74a29f1cd432c876ea29b1a940e2825ea2931df43bd8bbca1cb1b4c304865321c93cce7999147809a14aa890c6c70e921eaa88ac60d0d2e076c141502588c6134425e4fdb85aa18b21bbc37906ed3ca67ed8f290c223f1a7fac37902320d6a312c7351fea18927f4c5271fcb1c2c3b94f41804611e488a4f338a56149c20184369e23351c72781611dd93c360a681aa96bf115c22d840696b71534890481b90362d6c2bf8b5e9e17050c0a087729cb71c343b78771029e0dfa70dc6d308da13226cfc54b0a553506420802501e207f41af437786ee01f266acb45084a2c82472c8e502ca05a467948e59cc205846ae48b58cca0ddc3b848af9a16382c0b78eec911f39746b884b51cb5210e6ec8fb3096a3eba420c04900960d7a419c0170032055a40dc5950b062e5240ac19f166d1f2e30286c70ea207a431947b3826622ea2b6c7cb10811576385851f0ee5017e3048d4a802b256c3bc803d227244b400a914500be253448989010d421c9c6d289250aba24bc11883b30ada) (ReplayFast.packedGroup 6 0x18640e387e30165013e028843f008e022c8678ee908863b9c1fd92ad0832198404f400980a210fc025821d00fa4ae446140038006001677884511dd1000e958807304aa014402d843f001201fc00180051dd2110c77383fb0832183c0e487ff10021f9c41c804f02bf03ac082404f887e4af477583fb255a025402c805b1c1622bc0b68ed7009e4b0404fc43f07f6105495e8eeb00a2312462585570ab214742cd871b073a03dc0af404fa57a3bac0288059087e0be417f8ecf0eda0e142ab83310a16148408a8e6a80170d2438d4009801210fc9628418801301cc12a805700b6183c30e92c70902027c3ed87dd100621d40e481ad0012002c0d78ec5009e1754774861909a5013e95e8eeb00a210fc6248c4b009e154c735851f06a54b1e21f8415258b0fec961cee708863ba21a9c5590c9e1c6c1a981fea5831d543b6836f1d9d013e95e8eeb00a2016402d843f0aa6156428587550eda193c0278ecf03fe20dc198836ca57f188420c405180a23bac95ec44f1dd1201604280a4837b02440ab405180b610fc0a1814f029239ac7678e0b037a20147748443089211447738ee51de241cc217863b0c563b1419b84190c1e188475d82ff035e072c0f788090ffd013e02c8051009e1f9c3e08115035e0cc40ff8ec4a5770fec839864f083141963db87bb166d20160de8ee90fd710fc22184491dce472477241bd887e06f4774844308923b9c77283fb082906f677487eb08da4ae4772806300d610fc6248c4b088611447738ef10a3a0fec95686b10e361b4c70d869d011a06f407b802a8fd74ae4772850b028639ac0a48e0b01ce053c767805900b610fc774844308a23b9c77883fb20ca106431d860f0c423b1475d8337035e0bfc08a81cb100a1faa95cc4491dd14ade3de8b4ca56b2c0457d87bb16094ace04080b2a5633ba42248ee4a55f14840c58e6a8c3310fc2588c491896110c2288ee71de241941fd86371dde12dc6c792af017e023c046869d0c321062957cc4b1892110c773844f1dd610fc1fd84350a3a11447789065255a1c6c31b863b009a00f404580f70056090c86e82b6a55b187420c52ab8106035c05c52a98e2e0d6a953c21f03b54a9611081d8a19f00f48674e2b89d6149a70ece2b1c3209546754a6d8e5a1cbc3908a6c89b300c401a80331c39134e269805709b144ce06d82a3226640b2951c34d02454a867958526a39b1cac8e6529f8e32149a14bc235052d41ce22a9072a53b06bc0e3529b84e6076294cc3ad076e272a811c03d006e12a23fcc3d9046a408c3fc8392a4cf1e1c93352978292042a94ac53101fe1384282529381ba02aa948c13f02454a3e06c80bca51b1b640fb8644a5171b6434e5289810a055a943c1c11fd54a160458156a5070f9436587aaa50303fc182527f85da0d6293ec3bd23231ca48c8527b8d4648fa93cc4670931448e07f85068a7b448c29e5277a16a1fba93ac0f909ea008c0ab52738c064202938c6bd07861e62937c1f906bd49b606784dd0fb31f6404f526b81e2047a6a0cd4103fa00840ab518f86ea463a934c3e90f69499e176871aa4cb17ac24a51d78a5e475a929c73724a5498e2048628a4c31b64219863ea4bf07143978614a4bb0b6c888525b8cfe0e5a92cc6032221463e172918e8f5f1cec3cc46df8dbe1eba92bc7330ee5495617781fca4a70dd43b952518ce21e42927c23b0509493611d82baa4971cf438d524981e20d62923c23b0d3949162ad85a6a4870714181524189c6158291fc40b0c2d48f60ea832ca4770b9c7ef905ea47311ac36684bea46f1cdc3b95235873a1c6a8cbd0a10d3921ce39e919690432084439523388da416a918c67b0abd488e39586a9244548be041802aa3831cac8e0522d8d92406a28cc1130a661462915c113084a146a914c13d0239489e0ea8626a44b1d3444987c9222223bc339901aa4470ee43c847518c0a1d4488850818d9a4202910c0b10d9a0a5a90fc07b00ee156290ec2d9074d486e05886cd2049486634d8284a42f0b7c1c852158286048a909c7fd1131484606e84a8a41f086c10050e182a605441d190e0a41b052c1c342c990760b22905c2e7065148267708eef240f0e640ac5205827e04728dfc4e1237d480e0ea86b90c5148060388558a3ff1adc20c51fd84620e4a8fdc6e10d3947e62708500a3ef0e641f951f5847e0e9a8f9c2e70e3547c687f84d6a3df08fc82f51ed810e40a28f5c14b00f945be238916ea3d3160c2b151e78b3617ea8f2c8e123c71fcc0bb51e18e36477e1ff84148daf1b5c3d651dd8e624442427c84f10e1476e20586a3112a476689a8612a3af191c3b74fdd8aea3f728eac41f0c7d474e3e48560a3a303fc0ba51cf836e075a8e6c0ff0776141c8e5c79110fa23828e4c3fb086922164428704a31716848c551c7a1d6459a8e2c4eb0852150c29251c3a0661dda8e0c3bb0f2146fe29985168cbf1ad439c87968c4b197c31251bd8d6e104c7fe518d8d6a46328cdc40b233546ee04580b6a3731ccc8b1845f0ee546de0788141023946d60138436a367053c2ac51b1844a0dfa448c46b09d2224445551af8a2e46b64408892a35720843e751a9828e041a8d3c245074d46961ee884b22cd468e3248764a343022c05f519f8f9e2084163519d8c9243c635190f0a33715ec89388a0a33316842fd519783aa))) (q (q (ReplayFast.packedGroup 6 0x2cc45288b33158e2ba49a98a18a69f322c643848d17b9120e3038609166229445998ac716722ba450c86c307b6120a9a5c6bd044e46aa5c6c6070c122e343248b8a993332643ae875f1919332e48a8755078a1a3430386090d7a4d2c9929327035601e403b86670dcd326664c876119954d2e48a87550d7a4d549a4c68d0c0e182437386ed05a6408622f8666922b0f1435e9021269e4d849a49365122a117c9aa4915878a1af49a7934b26c24d2481083c30c0e4d6448a894d26ce167c499893908164db29adc67f0ac924561e28709269e1af4810936126924d949b58773252e4dc448a936314964d6c99a53718c0e183411181daa6b7058434686070c1a199437681db04ee4d6c17f8bdc922b0f14384934f0d7a40849b0934926ca4dac3b99297122a4d8e9b18c049ca7448428249158e124d2c9a786bd078a40849b0934926ca4dac3b9852f0c8e15c430380ff14a61cb448a8f0b0a9629342708e53148e45fe351840b22fd394e1e2860914aa1d3c1e18a450efe1c5c300860d0e1245ec52785ad0ac2224c44091110a2e0b7c2128a4114920d6c7299164922b03fc48a936f8cca01f29b6d35d18994dae3b69354a6af313427e8c52a6ab4d549ab53658d7a4d929b4c0ff081630529b3c011001e05729b2c68d0dcd4d8e2f88c18a6c31a3435e935f85aa1bb29aec5f119654d6e2f88c64a6b3181c3058418a6af31442f58c52a6934c949a453558bde17c466053538d8e120a9a7d34f20414d4616982290dd14d3e9908b4b034a067c2df8c56a69b4cf450f534b8e121af43cb532b80724caa9a3cc6918420bfc64c532580d201ac0d55021966a4084992533fa6662fac0b08c1ca66705940b48bd0a6634cc40a580690355408681082770d7a46ae34686ec858746ac16150218d7a1a3488383c50d7a40844a49332a043251c03982d520414cce9a39333267e251c34b87170c12183435e934d26864d3c0fe934aa69f458c99f93330e2e08749a5c35726954d0e0a7807d044a4d0a9a6c9470c121834384915b0ee608a41bb81fd269718245998a19152e0f6c0f48c70a6931c249988f0d0ee54d1e99f83c50d7a0b3434686970c0e0a0c9a2d063056d4d0e1108282a68317442e98b72a67f1af43d083c30d1a0fd499ec2cd0dd94cee11081daa6731eac4748fed072144763d0911f22394cde07f8b0aa66b311461f82ff18094cce1e18ac6999332fc664851318754cc699381a8a65f0b34374532d84520dfa995c0eb26530214842532780e6038406e9020a64b4c8459c53238e121e5a990c68d0f594c7e44c90e907214c762358562a6371ce43cf46dd8dba1ed2913c73d244d432622c90c88a7b0dfc1c483310eaa14f408a484f889e17642598427109e135298cc6830d160aea98bc1430a424c5622b8556a1930874864531387f61062988c47709914c3e291871aa61b086c0ff530b8c761dba984c1b303ad4c1e06f9028a60b0bcc12483a6a60718a41118ffca6031afc14352ff9a7a3c8c12a8f56a5fb037c25452fb8d62037425552f99b3239cc0c48eeea5ef03648dd52f58ba616fc51552f381c23c32938c73324e14bc632986e6a5df1abc378c3c10f5d1bbe37886830ddd234e30288d2a5db1ccc86b52eb83123632974c13f023d4b9e0a08122a5cb01c408e52e389d61492970c1cd25714b7e2198524a083182482052dd88ee131296dc21f05ad4b6617683a6a27b193489e52d78eba140296ad1df082a0fec29252d3a26a2252968c499259f218445352cd8446077a965c45d08394b2616d87d6a35346a43b952c78c9e1dd2962c78325870b9438d52c184620e3a95ec1b303f54ae61739001064e051c08252b186ea415a913c6b9244d48ee3c3923aa55f199400a807ca07f1d9c38d4117804a007c08b92a09de303b44014ee7887210d4823928a82430484625c0f501e61c6a4f9c08301ae40a405292ab016e072623686e1039127ae06c81a0909b050c290811e820313f4073810090731a0c34884a8895f12bc34484a68947128c24e869c9007051408247eb8832105435b903e8fcf20240f5828b016d1f9601780cf0f851f8e345869b09551f760a580d9219d1f6e35686668c6f1cf4314440d89fa0fe42064619808a0104755443188b210ea1c2c6830d2212aa1a9c3530a6e14d44f4435393d614c44f941c98d7e491a0d6c84d0fc9027e172835680ff1b6c0fc864080a31a2434d8280800b1af439d879e800710fc774844308923b9c77283fb082a000c76480051dd2036c6c784431dce4af47758eef00a24abc3f540519dde000c76480051dd2112477280db1b1e114477884431dce4af4775846d099218dc9579072800b4ac40018ec900a200f4774844308a23b9c77882272061000e96180031a164af4775807f0a423bbc735809f087e01440018d0b000a00dc8188ee908923b941fd865d083102ce87388b680ff01fc83992b080ff001495e8eeb00a210fc03f855725764ac203fc0031a16001421f8051257a3bac01b8521086202cc818865100fd02ce7358eef013f035c0c58d8e80ff10649584003800a000c75d843f25723b9496292be809f06dc0ed40098c3e076a001c0031c1601440af4003800a000c12a809500a203ec457816d1dae002476281af25723b94461804f1b1e0204147807f20624b0a03fc05700b608a47678ee905fe) (ReplayFast.packedGroup 6 0x3a542278e9708a23a74956804d007a30bc61683850fc6129c3f584730a3a1c6c9ee814901da041c9efc2e900554f7674c887599f205bc6fd44d390ea134a95fc3fb1d2a114495f8e9ca7b705846fd937b1d2e113c74a53d98da611b4358869ca7af054401551f38f0e47ca9eac6b108da386c9e9c26527a3036c81651f98b2647e29e7c46309294f36399918a8abb14ac2ae8524a7974f2c5bb85c917554f2e2e785c516f90af60a281a0856b0af434982b4a7931ccc39d8a56a6371ad498d53c78b9e02c46c28def0a26379a9e2c3e50162359a8ffd1ff0955129e25384ab0d6e4c4a9e1d0851fc60fec38d82f300554f0617691a68ff71fec0cb53bf81b246223fdc7fb11dd4ef60a2815ea7771c341ac53b9875a0e429dbc0dd176f02148144b998af22e625c9cb930b2e2eda7e7cdef1faa12d47e753b58d9e18fa5ccc5850afe2e629d9c141069a04729d8d0cd111614fa823c4cb20e64e3482386d909914ebe20a938d07fa13123f5d1c907f61faa9d6c6b70c4d4eae03b807303414ea60d781eaa74f00d422490cca6ff053c9bf53a58be605342ac428988be4e8a13fc27f0d160a229c9c0f727254e8e0a684d6a7431acc376539f804a07ec178871a8c7318e436a81fca73b1884333539b829e0e1a9ccc45d08314e5e22c8438a72b053c3b6845f0aad4e4e07c871aa7230374052538f81ba40a2925c2e524954e361fd845508294e2e34484cca713196435686e8a70f312c08f538588ae10d29c1c08301ae02929c0c3450e354dfe1148388a6fb021446d537b81d64d5a008c011003201f217bc1b705ed4de6007801700f9415682a8104863b03b4082430f863a0c3c38d5377820e415682a80eca6eb127c20a53738452199a9b6c6d90c814dae18b8102a6d3021c044869ca57f117495f5309842e4c229afc6b326bd2d560a1926a8fb3035c81444d7806e037403e40818892032424680810fb2135a002c3c50009206e1ff841a89831ab485742a79036165c2c2859916a90a7626084c30d39099614e82a70d39097612e867104c94d9e22c863b08014d9630f9062907f1f3c41f8368a6c703c488c535782920412806c07520194d4e0fe8021016d4d4611482210c4d4d3e18f8102a6931cec39c81da800f1af438480070f314d1e140828701be029244ec89d11554d0e0459084a6630dd49a953278092012c9545325958e0f5c54b529d980e31746418301181949b60628bfc992f325c65c8449198946ae180929ca207035c87fc083016d4116641816717b9332e01d8037050d317e303860d254d031e06a80c717f9304609e80e90209301e62f8c1105f6301a62fc2fd05fe317a0e8c07703a2042a64cc0350066318a64bc451089a32ca62cc1af2205313e06580d317cd2f7e01880351829120e2418bdf02c23042241c1630905245600b80610149136638a85250d1a1a542628c0518a2313c629935709b2315a241c16717a1001e0038915029e0f1424186970e121af48c58c5918ce322c1c4806500da20149a14c598d1a1db4373491598b22452645c07300e20e22633c07900f60e2262cc6bd078a322c819800689b312cc2878b6a800f120c38486bd09b2001c2f98796800f001c26c8483078a1c248c58c6d192e181c305841b196a306c3848773182e316417f8c9926e2319a64bcc6d0e121dcc3b08c58991b04fc0d04c8b80d24c9a644cc1309fa328a636c145021530861c8884f82ea1fcc424400789b2120c2ea868d0c0e182c38486bd0f2e462c2f9841b192e1dcc64686e7190e112c645868d0c0e182412786ed04ee089c5ee934f0cce033c9368459000e3224287884e89b3120c2ea83c50c0e1824306860b0e121af426c8c452316106c643803526ca4dc462e91ab04ee089c1668c2117ba07f4645934f0ee6032c636844909ba4a5c021820710e2303409887d09843321c01a86070c12183413b8227059a2f7433381fd2692322c9a780cb087e31b464684dd0086081c09c90fe911b030c8664541911a150226ccc2109b2120c1e2870923161dc45eb875f18b3181c305841b167a295c57793691621308626c8483078a181c305870918b2462c20d8cb917ae308460b934704fa05845f84c179496294c2058a4697af03ac08444d999960f14241868d0c0e182435e935909b2199c11386ec89b31c243b99371252e136430586090a8a10e42ea868d0dda09dc5eb8c0517a230646038c17183e04dc065820f096641625ebd045187e05845eb504582661a3434a84c5041e0bfc8228be517ce2fbc2598a48a08b05846288c4f189a315c822848d019e011425991f09997117c48ac5fd09070f1430386090d7a24543aa8ccb09064cc49a89325188a31649b1866708be1d846295363878a01dc08584830d7a0f1448a8ccb26624d449928c5926e24cd4528536188861f32992c7550c0e18243069325264e06ac03c8077028a076c333934714a14d4666589150c0e1824599864916614cc624186bd078a4cc448a875526c24d4462c53618c0e1824114866700f20e229a8c7550d1a1d749a8906f18a54d4e303860d26754d2e80388228907120c6658915078a1a3430386090d7a2cc4599864926962fc413b86e8a6970584610929702063262241cccb122a1d541e183c507521a3434a86070c121af4323934b0cce11743768277059a12a424187b507a2)) (q (ReplayFast.packedGroup 6 0x2482a66c6e10991532e231889aa9931b3444d54c78ea64062322c04b009a1912a62c69b0505530e2be9202a98301ec0fe520389c6480aa5fc73d23e552f60d9835aa97706cc0fe4851806200d4283440f90e2214420754878c0a521aa5cc0ed021152de43e8828848f091c121802aa96b4e4c0aa54b38d4a184aa58d2cf294952be28094ad90fa1c12a55d44521d60e4aa54c4eb0e35529e36288b0a94b15ec93c54a385e200aaa50c6e108ee1a72a4fc08502b9527620c84aea93707e41ab549983f20d6a76cced902c238f2a4bc01f020952563fa8174a9271b842625491891a3ddaa47d39302b95236a22927702f14f8e9f19444a9172114a44c5650cf64442a15cbd71c6d493627194812889419e11d942b249a419c14054878e9e4442a42c5330a09520e115889aa9031dfc4498899222243a433e8396a8ff116c20a54458af65112448c89111a5480e235856487fb181c35c920307fa51e2a3bc63728ee189aa3ec023004e0552a3dc1851b6551e6901922728ef117420a547588da12aa91ec73d247940de3589036a4bb1d1c92e5473830a3b3aa38cc8b2065098604e86ab04c151be03b807105ad51b62318498814f037c0534d3b9c8634ec0b08edea8d74884a269091103151a6355889aa8cf089416b4e6d9b22062c73654659b1a39a40c58ee0a8c703c49d9546182da05bc76f545f9b2e39c40c58f08a8bb516474d945b830a35eaa2cc18102fa373aa2bd3ed1daa399c0c58d8aa7db4fb474681851af15156a28816d28a737d470a818b1ac151466898cd3031633daa27c14702bd47be1df91eea89b138c2e4846b0acd512e2e488a0a89301cc03883868bef155c2fb4e4d89fe3932a23c085095150ee396840b28765116271944299eb058c0b38cf4a887119c2b25441a6d20292a1fc16302ce33a2a1ed347010a0a1aa1dd2d30c2d0ff61fe869ca873037c05554378d061a44252543587fa106aa19c225070d50c622d8418a7830f9c9e05423a606508c20a508b8046422aa17c0751e2301e40d048af9e2222bc0b2816919d9086e10d81fc992703840d04c8f9926323c3eb542d8db607d40df92cd0c8150ae1429383056950a62718564a49b0a149c1924c91b31e1c38d939302a6236284bc2b721ba0afa838d09703fd414e82991190a5918e635a8739260600f4303871b272642241ff869d09ea50a41ab93090c7241c2a14c7390d6a4d440eb838920e2046431c835ea84f155c0a1814f06b9508e981807b08ba508aa12d09703f9508e0eb8626a8430e1c19553038c524c0c0eb509da1ce4272a0fc2ed09d6054c278884103e600aaa0ec7410e962e3a80bc6b10da611b470d84c50fb24c4c254468188ce1a0444d90e9112a405a952c2e7283a03ac80092a50651507617392b903b201dc110810506514ff60fc93fd06be0d5c013941b8282047aa0cc24520bd505e074811ea82b11c435890e0a8270b0437754118d421c9c30a540f88fa00aaa06c1f7037d502e278847b0add420e2389082a8131ac4238916f0e2a1a72a03c6d309915016359823f050120463518603038a08b41db88b110223faa934d2690d264faaa01c6490f95500611f92d8852b0a5402f53ff84761acc34e53fd834e01fc22c8434a1571acc23b90aa8ff71b2c2e980b10ff61eaa9fdc4eb22dd4a9e35f9301254e0a129fcc021004a055a9fbc09d076e345a9fac0850151436635e823f21b14ee616e93b8a5830b741d592c086071cbc4238845226a209430a875f060535066a08200821f010408752af8cc64aba870c78721c122462e488908a331d4c28c52258ef648927efc7871fbd100e0268402a27b1adc89e51f98e5247e29cfd095273d045e0358116a34b172c8d2519b8e5a466a9f7c2df27dd492e303924a8c73087431c51ab840e46aa3eec2290fb91036222840c820304bc08052bb88ba4aea90dc5bd24354fce22d8556919b0354466539d84464e7273ac4591ce900261118008813f0dd404f48d38d8a234a9f8c6ad22794ace06192b2a4fb165c93e529b843e4a6a951c141254548b62e9922c8c671d2431948c58e92231245fc219117d228e3bf88a2a74b035c9d247d981061f6295ec21725794c4e22a9312a4071cf490151c988aa4722833c1b320cd412601d9048a7df08c41eb838ea7db05f40c08dc2a7d70fa496c53df85d64f7a9f4c1611c59493e166924ea37b196c8de53e7878a1eba9f2d38d0c7d4f8e8758394a7c340143d5455988be156244bc225112d4f7610f81d6a7b7051c9ed53ad882a4eb420c539d88ba4e729edd34f06394e9604192ab0dc202da9bac6e123754afe020812f0fa14ab603d80750daa0b5a8afc7350c4d3a7612382b122bd39d631d8436985f1b4c37588078d1213223f5c5450a551f8e35986ea8ca3037c5db451d81b646ea0e5c1cb1d22112474a44d3803a10620e5c1cb1d26110c74a44a78d061a4c14044a18126024434e41cba71a0fec21f8e95089e3a5c2288e9d255a30bc61681cb0a3a37ea0e5c43f2626183c25384a109020fec74a844f1d2e114474e92ad257e39d4026805b0fc639a40a68289212e4d4433086511cf63a1c2ac8437035e0bfc2ea84b10396134c40347e3887e0fec253937502ca3a62253c43f1d2a33e42539313089e3a5c21f84511d3a1f8c9ed8e688fc719649d2451d82920c72253c3fb087e) (q (ReplayFast.packedGroup 6 0x22e459c476387da2b1ca64875b8782417c34586f08c730fb456394c92a0a275c4a48947128a15fc271875b14a203fc1db923b0c722cc435281c5203e2ba43b1952915f6541480b47638e462254449913510f2209430a830b8a0a1d8c1854639a992251c4a483ed158e1d6ca8282ed128a156c3c087550e723f7c9fc8638a4770fb4ab5475b8e760f0491d47458d4a1f523a1d1110f9219ec2b243ed87da2514271877d14a203fc2bf83ad2ab61d6c3a18745289a15945998b1915f6118482d46dda89a1b7457d43ed87da183ca64873b128a156ca3583d10d5e1e649f383a92a5a275c118839310921f24a26901715f551ae4a284e329921ec459c87410e761abc3cc93e70752275c11883dd0b96469433b905087db53244a283ed16621d04172950313ae0ec4a7691a487db2ce43d883d107da51ac50c55038c0e1e041e29502aa7b02149c853c5a1862bea8b4c1c524be22941844945928a52dc592953d0e821deca648ac70d5e4f1400390ab078653c457d8a191456174c94188ed2a862ba42ca846322d1550ea6483c322e54f16a6486af1292251c307878113ae55fc52880ff203e2ba4238859f2a8653a457d815302a22f5c1cc90852a3a28648d093c4a9d31b4ca749313094955fe37894c8aa87167c3ce55278d76549a99cc6c907ba174c99c553da9921c8c357953d27ce294407f83ad2afa2ba42ca840b2a8628641ed88c7108e211489a887921e21d74284557d88e2167c8bd95758e1615baa9ed4c90d5e0e2c307872313ae55d41d88231078e1ceca8a879715d215c4205809d2a7a520c58c84e10a66140443d957ba26a18d487882612aef191ca09553d8c161a3420d953caaeb275c11883b129921c8caba8a5101fe0b740e283092a8e208aabac9d70c1e0b9439d879b0b3e2ba4205809d0f8e0704193832d06e60414013801f083602a469a4e19838a0edc70c556b967212145634945aad60ea4a648723164a2cc43038739128a2b1c1e183c12ae6275c5288b1901fe1384299917b0cbe2ba42b8809d0a0a21fe43f92638fea05e24a2d4c90e721abc1d4838b21822ce4aba8571128a29441e380ff24c6550c50c526385ba1c8c1ed88c7108a21e4412830506121d840e092630a11251630394c921822ce4aba859f15d215c43a0894507521c8ca4183c51632275c2999576aaf350941ad55778d56027411884e11fee174442388451092404442f863510f222043f986770d92125c7f582610a0a145c0bb80d5041a04c482c55758cbe5322ab9c4eb24cd55c62508154aad755ac59851958b9646549415005a00a1582ab7d1111126157aab6c5052242157a96bc40b25ae43c2ab5d01d299153b636586c3143253b459955698e761e6aab3c6af0f395596824835caac7401c44f546b846a1b4435790c315f651acab0c2c10dd95326a648b36aabf06146e246cd8d9a118c458555d87d22b1aa64c7b7296f430459c475988d653223abc4e30e460b74aad80ff0eae1d6428294b70609556e27180ff0e460b741d6875b0aca19fc33d9015072955662d58ff2aaaf1a4c14255558d5a3ff2aa9c6b30505503ea05940f0add07ce0f99096aaa31924319554f8d660a12aa6c64924bd1d6e16e8723112622643e48879104a43a42828305072a1d6c33e8704aa9711c487b5549a16a4902aa3d0070729551606c80b8aa871af4aa0c6d52679528e17794a2a0cf0b34833553f8e761af41e28798aa7b2f8ca9dd4390dd954e63d8903ba0761eb2a9bc6af0f2d54d687188a8aa670c4c38d4a7b96ca2efc80f8a7aa9071e142759482aa6300ec01c832ca9071cec961523f86c2102c391885310f248fc87881c10ec60c9407d8508a82f04f4a0b53e59d923a0c0be8db285c71b3c171516990be44d430186a3290645a2171c64d27ca3ff2170c2e305c21f043ff81c6aa5f1a8c20586af0f021b54166924704761184028828503820254968923eaa5b1cec8be552ba5961b9a8b9c59f22e554a62e39160aa4f167c3cf5525a12248c2a86c77f1fda5432a91c57f02b553a6a74947494571b2c51555218f0a1b5481c551fa00a44ba5bcd51f0ba6172c5bc551f977217245bf4a2b8d9228aaa8ec6d521714ffe36a93feaa37116429554a784320b5a9eac60508d6529a388d3d522c9091e293852b0e221c5427784ed009a091aa8cc15302a24212a8bc6bb0de1545639d917aaa274b2441155118d620e8c1cc93d90e121e629a5d34b2771543e1cf869caa1b536c460550b8c9a1baa123c2470d3951d63589474aa13375c751817d1dd9541e23684a8aa0b0f0ca005503a47a4f6c439548f8942523aa80c3c323e94fae11f93eaa5931d1c96454f98ae653e2923c6bd000e491aa7fc45b0839402e80593cea9fb1ce435a8628a9f700f401d8628a9f316bc8b0519b89c6466a8d9cc67236553de92e8892a9eb0b6c647548589c25212a79d09703e6423aa78c2450daa0b348aa91450f0a0f9c15b815302a207cc842908f27fd3fee39e8ffaa9df078489d54ed8c9a01fa7fdc6ad0dd63fec31354eb8daa0fdaa74c7d9098d539e9b480a8a9cb235ca71d0b5288953860398666a98f0b7c39494c6a9bf4f7c38d54dd89c2521aa6dc67d0e020e3aa63c4e1298d53662a28e2aa9af304495854d58e6e0dd43ba5249a492055aa69c57d248150a62be9428a9a3102c9e754cf81fe) (ReplayFast.packedGroup 6 0x25744ac87230e8e0b7c41788ab1196297c59f840b046e191c3af864904730cfca778b44846f1a8c23187470efe184c3b2889f114e0d9c1b288b110c208e411b849509321f0426787e48cdb1b2439187b720ca0f5c3a382df0efe19b4a86882f115623a43d585cd16424fec578859514be2cfc3018827081622de45b875d23b1297e3c28607244e51e4326847b168a4ffc8028a208cf70ea4532873b078a19ec96b87230e8e297c357918b0c5a1e5c160857107ae0b7ca4489d5249a2732a44c2df0efe4fbc2b6884510922b9c3e484e329114b5e532873b0d5e1e5c2ce8a5e8cf729941e2873b0752297c35787230e8e1e5c8c5859d0d5e4b5c9f7884710921f24a5586c90cf62b9c3d7856d2ab618141608b27194e2ca2a55cae1288a2be2532ca5f0d5e1e041d483d705be50540038a650da618b4166826927b21a7423b944b2956211490b54ab904a476aa25ca4f1406291c11a93e294cb2994357872307ae1d1ca25934ba696476aa25ca4f0cf62922532c59d2816197c3aa833107020f5c16f8a6527f6106c1c88847108a44d441291db0e46294c5238c170b2a43c43af8f7694cb197c1eb92170e460f5c3a382df0efe2114874882511e2512c8ed8a64a897476c526541587160f1a9e2c4330a594b5e4ea867b139d478e2e68b1694eb0714352830294bf1eec1714a5d8da6431a4e0c6c90b8e1eaa33ec7230e8e20948ed83d705be1dfc33e911109c6270453a955b14b919f6301867d14ea52ac52f4a6589c24444301867323c6299292ec6c923c717343d551db8e460b7ca6d456d846215b491d50e188ee1474a034c8f84760ae244ed1e3109120b69c182b88adb15b4130427584ce09d434e40b38c0a02cc3e548278c06102ca5744118d6e4234208802a8a3302c42e98dd88823104425243ed87da0b8c54b43eb8b2e45da171c51907a21c8c17194c9191e0fac50c889d07520f04528836305b603fc18288271046439c416900524b9227664793c5113a2c94a64901d1662180c39185c921c22ba48cd944b0eba476a44ed4c9203a2cc41718519191e0fac44e525d8dae2cca870c4e30efa0b8ca6487230d761bc42bf8a5129ee480a647d4c905c61d1c1f687230eaa2ce43bd90e1164a138c35786f114a20e041b182db24ba0ea42bf80ff060a208c9648c8f0c0618142d28b31227a2cca92ed4c905c62ce435786f114a2438459284e30ef61e1c28c8723203a1e7459885710c064b2492e889f10ee224c96b952915d2544457d50e185c614641cc90e129914cf611f82d6a1c31abc1718949128e14641f6872307ee1b54a0a8ae9267a2944a818b3121c24c6aa81c5952a5e407c4eb533d8d5e1cec3cd90e187ee1b542b590e0913b45cc50c86d715d2227459942e385c60fb4a9c42e3958e14641f68b3907e2550caa483a9267a2c9427182e2a67b540c59887390d6a45ec57486d5267a48ec11888470c6a558413055038e461abc36a950315d2556c99ed33d13ad556e91d82312af6211aaa4d5430efe1d1c39186af2a921e643ce95030e7615c4592955b14a155265748595203a2cc420586af0daa54aca97876313ae54ec04e8d34aa87419459c54e98c12199aa40c46d29d11b762bf94810db9491e3709246aa171824a54550388e2167ca76d5750f2d536e1b1948b81fe0eb4182489da80622744a254858da61c4296bc72325ad18e616f877d0c721b76a4586dca1c7438c1c75477aac62512871d0e30f21329e3678ca6a8d7552446b54698e4652129adc2e7065a03ac95c52df81fe3982943c42d080d48ee1d893eea46315fcaad4a7b94f627ea8d6c02502a919ee1eb82df0b8e19ea8cec09d01fe33b284ec8dd11ae444485a92309107427444150cba7060a0a802c7472009212e4258396a00b07a43e5875f067d32b62cb83b5298d329e356950a8dbb4d6c1cb451987da2a5c28c87b107c62ce228cc6dd0a321d6c1f68a970eaa29441c0836301fe2f5c71748858226171486591ad0ac11ebe3bf82310ea3118ca3442e38d5e0fb454b82df0efe1d1c391875116661ebc42291110c062cc439c913d05c51ebe3b183ed152e0f5c16f877f0e8e1c8ca6d93ef0fae275c41187ae8ea31d8c1f68a9705be1dfc3a387230c0a1d443eb8845104622123b1c3a9075a1d8a442d3ef13ae1ebe9f38cac8cf7138c36487ab11d24244a869529075215c43ce4519958e0fb454b87b116720f5c16f86dd0f021d1c391867b164a14642e885d316322bec2758ff308ee167ca3e888515d22ccc35786d30f5e211c42291350c6a20944a28b310c0e407434e822b07520fb454b8723194e32b652883632501329e39c8ae927ce51dc94389d6928b1c8c8ce47afa42e4ee41d487638f5e294228ccac70efe0fb454b87550ec6154428c8b188ec71c8c1f68a970e8e2b1c3d88b390cf62c941eb82df0dba1e0427586af0ec62bec23b88850da632b4599869d0d8608ac80d8fef072d221621992df26c614b23b1c6c9267240441d689d727ce294233dc5cb07aa0b7c3bf84e30c72159c33f867b202a0e5a36ecb370f621edc59c451985be14cc27087470e460f5428c8ca7110918e61ea82df2901096e128825b11350fb64a2857f07da138c563863907a20f9caae8a1916721b2c2e58741200a1eaa31cc9450afe138c3918639163214cc3b18a5101fe141443b90b50dba))))) (q (q (q (ReplayFast.packedGroup 6 0x544a926c3bb247f1a9c91f8790a48f1ef459c523f91ba20949408b14a4770cc42c28599165e2bcc9fd8b230aaa044c743521785c602cc58a52018d6655022d7c5790b5e4c728edc58324f1432e36a823b059a432a416c6d504760b344168284a197432c15c51d98d621bb28cbc467113545b6352954ca2a71df49ea514b8f0e547281cc785207143c60b09460a1b31e14a5050378f0a40da08bc063022d435e3a5925ca0cf1e14a85500b8c0e52fa802c72d24f53f9e35895069a8f1cb48784b8b85de5032472c6a524bd23461e190d88fbb011c3ee482b808e132a29ec12f0a791d0e02693c28c731a9492f81c522950ff635886e885c7430417183b501661d0c2cb86390e462bcc353879111be237446b9135104a401c8ed875114b6288c1fe89e104623f9a3b2c8e51e1238540b78d1285c7351c17147638b3a2e2c8b694ec85c71d0c39180b30e8e1d8c17185370b162d345799005116e296c07f91db105220ac43e88d10a121d94204840b0c8e46345a0500581661d0c1718af307160cc4a9f89e1013a0fcc0d283d5033e4fd46854763816618e43a19005169a1654357859d0cbe502c3cb841b0e761d8c2058b40a00b1d0c0598af28ec71d5419888b707023dda31cc6390166430459746398e8e1c8c31c90c10ec52e2e34187ac904f29545a2953f13b51d8e413874301661d1c16f8b2f169a2bcc5c58a5b2a7e1d8c4f048278e8602cc3a382df0efe0ea45978b4d15e6138c2bd901d104e2d0245bc36314b5209e3918603104e102c35188b68e871d0c1ea934a9ddb12ac257838508de4e648634b8b8efe48c23a1cd470e8602cc52d47439a8e2e2c17187bd0e852e2e6a38b8b01663bb45978597076a4fec1ea94c716453bb639187470c73138c2be863897172e2c6a3c38b066254e23a1c0b30e862d34a8a8b2e8e870b8c2b984e30e4602cc3a382df0efe2d3439d953f0d761e644f083a904623f9c422874310912e2e5c580b3169932162bf8b2c97171cec8c54b578b122bc253ac5970b2a2bc2532c6b529f5297e036803b007201ac1c3832487fb1b5457987850e461acc166823b07fa2d0487886470dd5232e20587ae914711dc82d482f80ea48023e0c46320151ebe26893ce8f4f0b7c1ea83908ec708c49f1475786c6280a31cc3d50c711d4616f9152871f3fb411a838e8dbb08f40fd43fb87f6105a2b3cfed2122159a33ec6b30daa4cba33dc6c90ea119b636991968acf496c2b346298d4e532a2b6c6030d460fc63bf86cb046a226a181c30302e605ac68543039dda059c6a342398f02491a059c3030f6e02cc59683d70e8e0b7c589877f0e46138c36e40b387e21edc18187bb166e02cc1eb87a107160cc41f9823908e2166c9fd92fb16424a440d08113028a3a3c75181711bf90fc63db83030f762cdc3d0838b06620fcc8f3823986061edc059833107e21acc8338a2111461edc1818af11626165439180b307ae1d1c16f8847108a44d487388251062476c52c8a5f167e1a8c8788945247e191c11c43f18f6e0c0c57889df162608c41d8923b108e18d47f581c1108a209442f856d05821aac04e87b706061c8c2ca91db2ab6296459f86ad0e7a18a4316840928da2c0a182c9c10b8e547a181c0b307ae1d1c16f83030f761abc3b18ff90d5e1e743cc859d0e760c141d68a4a860b1abc3cc873b0e3a0eb4523924d149d0c0e05983030e76435a181c7bb06060b8c58543038d5e0c14059875506620e0480e83d70f420b7c1c58ff90cda292c4e88ae3161a0d8c1c886a306063d840e083f1047650f2336c0b30d5e1e742ce8ff9060a1e6438e85710eaa0cc41c0901d07ae1e8416f877f071619b41b18f6107e21d5c4ea8b272a5e2b9a336c9bf14a6291ca97944a860b02cc3cc871d0f3a40743dd82df27de0c145288a4b1ff216743364305908a20941b18a75060a03fc586466da7de2114127867c892308ec36a82cd056d0d9e87488f110921f2427485c30f5619dc2b342378daa0ae2059c23701661edc58942698d5e18b211bc0b30f7608dc38e953704d20d962ce8b0a846f1eec059823704d32c2c3c080b307520f5c3d087470eaa0b7c3bf838b06620d9417c836307020d9c00386bd16120e4487488f113822bd431682cd04d209dc1f88a1527b234ac6428f6f0d9608d457184910d010d9e17c941486cb0d9435e93e714950d961d486af1612274452593ef0e7621248c587970f922b8c2b8846706ca1bfc2b2436584621dfc23386ab0d021e9c2b143418b06510a11bc7bb01660ea43a382df046e1af4585859d0f2e1c2c8bc933915e908de1a084df0dfe08dc34487950add08de3dd80b313a22c2c2ce91790cbe1e5c57a873b046e292a1a0c7bb01660ea43a382df0efe274458593ef0b3a211432f91110c062c3211bc6c901660ea41eb874705be4fbc53a884721d21ebc4788b5724ba4fec5c540b38cf60ea439187b707ae1d1c16f877f046e2cb4271950d11d2270458183410d6618b485782cd0c8e548c510924d164202cc578923316890d0633d838b079908de33d83a90f6e41943aa838b0f0a0f341e586b3046e2c0c36984770c5a42bc26282d304d21164a0483fd29d21a7211bc7b720ca0f5c3a382df0d9219b426f86ff09ce1384272916f16422bc42ca8365105e08dc297876106820434293436587ae3fb490b423795e2) (ReplayFast.packedGroup 6 0x119410882e087071a8c365877b0c06118c3668383113e20646a39577244141d6271840b0af6141a253c6b3094e1bb23e0c4d10f81220e08681e11106146a80ac77b05be405483a438d8ef6224c3e4911111c223bc3c8838d0f5549368b78b2aa47f15f4a6187c911c20ed43c843eb87b20faa91dc7370e762d2291cc7371695485e2c98d4722521e428fdcfed0f8a49441c951a3aa6a49f28a9d0170b51320639b873d19022cf2884c6d5206d42ee1f393c1063241ee386949aa08349bc98b81a6a01f1b9434e4ffd912a21a491c4c8199021cf486087b716813fee216852c9ca70b0483d4c858d62452a45cc5c327c222e2640c73b0e7a2cfa62cc3e31511303e2cb8c8498171964377425184a212624b2c6d110592586450889510be119c20586a324ca466a467c8a125a64012460c5b3248122de045918691571314452c4570871215e0458154905b1ab488447d7a9f203fc2718e528f970b6c39888c08e8f081c62c466b84e24c22315c0db27a21b4c05e462798960472300c6af092f1ccc3cb430784ee1942117c0230042508a0eacd47081652c2006c6d5218d001690b8ad1001a2d3458a81d5092e001445b8a5b05b608bc8b98af2845f1c8c35780ff09021e6439c81531682407c4f0823f268e070418388a52009001658a8497001a2d3490b8ad103aa00142ce8b390a6e1ceca938af30b2a0b9c3a3935b038208bc391840b200a229c89a887d119e140428484e101f62c8c194906706c2468c5a34005962a1ceca938af30b2a4c6c0028b4127ea4a944f0840b0052027420d8d4e892f07540068b4d092e55a424b8b15165e15fc3aa8331070222dc52d80ff2855125e0ea8b15001a2d3490b8ad1092e03ec07f8a5b05ce1cec19681c1203a2d0430090050c551806335889e892f2cbc0ea800d169a485c56886010c4e2c5459784e30afe19ac39188770a0e545c24b4627962a138c2bf877d03aa1c8c0068b4d242e2b443aa8331070222dc52d82db076e278435e823f0c4e4b244118877060e14140e08537210e0a1c59c80df0b422012313cbd71815180658a8b2f09c61df40ea8723001a2d3490b8ad10eaa0cc430088770c4e19ac1c08a5b19024b22335d0b5165e2c54a8b8637a88a2bca313c1d5001a2d3490b8ad106c222dc173873b064e0704313862baa2e2bca313c87b226a2c54802822e8c032c54271857f03aa1c8c0068b4d0a0a141c29b8b390b42125e579840b045d075658a8723001a2d3490b8ad10f0e1d1c3aa833107520f041c088b714b60b6c07f92811046125c597877d0afe138c3eb81d50c02302c3c994b8892f0ea458a921715a200345a683c114b61c8c45b82db250220a43f980ff0786278424b8af30b2a02740bc4497801a2d342cf83a9162a485c56883c114b61c8c45b82db2502208c07f83310eaa0e045eb942b1816303c2c592c9167213849fd8b2284c30f04ab4425d83d22d1a119c09d13c108be80e8b4083ab1d1c3aa8331070222dca7a8a5a81cb09148fd400d8e3e485c568866b11562bcc3538599001a2d1c07289e1077a1e4446f913510be18d40ea822f1682351c58a422f813a1ab439e864d045d075604e864703aa2d04356873d045f3ff431384090382403a0eac647013a075430884990cfe504c13041d5813a504c12e40e58d9e182457985990d4e259c4b183bf0d6608fc821943d038207540e68b41211e2cbca1d8b14801b22ac335921715a20cc4315800d13c20efc359823f287a07040ea9027168220b432494111446227c42b9402801b22ac57985990d4e491c2ea921715a219ac38f896712c625944b08747077a1e4446f913510be18d48738ffb160a1b4c3e58a23001a41045a0400d848a02743c386070d5a1cf48a584610932125c20484490c6e3ff40e081cf0c8e09747f5866d01aa19e4119822f01ca136c318887107f200327fdc71f11562bcc3538599077a1e4446f913520822d043568ffaa083251458a4ffb91562bcc2cc83bd013a19ac58a871f0d4e1e4446f885f08c6126420487790c0a420451188d7216a485c568896712c6102c9018b41165e181c31b914b039e423a648c4e90b8244ba455cc910e3e1d5490b8ad10cd622ac92347cb845a500c3e58b410c8e3fea455c9e1077a1aa435890410da61b543678b0514462d1c11690bb0ca21bbc32387cb11561f1493e8b14a1770e1485d859b0f222cbc8a988d6a08327841de86a90d621e1c19890c70dda4104168923b0d2a11c423688e7165e2c1485d879111ae42d49018b14a4771ac437690c7044e0b9c8a587090c1a182430381d90cce01e422e943309520caca4b9306a083089c32389e1077a1aa4358877914460b5c06f90bb0f22237c89a90e720821f2c34d8b4725fa193420494b3168142ee2b88585095611c459750418c8e1ac487387cb168e1824820864d0d3a2c145a0846124e53246358866b242e2b4419891ef19221bb416683f699230cc490b8ad129d647ba335d2470cd6165c58a466ba42e2b443c4923b079e296c1dd82db116e0cc43aa83810e3e1d1c335923f15e519ae3c383310cd62cbc2cd8471192242ec9ff89f307ee09dc5118dc11ee20a447a8466b85b62c541dd87792502138c41188250fae237433591c0a477296c1dd82db116e0cc43aa83810e3e1de4640924724763da49268af30b362c54597928109c6)) (q (ReplayFast.packedGroup 6 0xfb42e88fec970f0f6c1f08a86919701442e588ca93fb0c64768495d83c2394a465c8cb0e762cb240cc73b16411e96297917e88d343842349406897f172c2e88b86885b1b4c262426384c6033412f42518a6e0fb2028c8cb00a21cec56782510da6232c83d87090e0e10b49ec91652132092c122930710323f9a216c1c919021cec578840b08c210b459644619142466c44a875d226a351a216c73b15e21b4c39e870908ee42ac9fa84c513be4c4c23042518392232c83d874119021cec58186c904a223b43d5901b25060f4454f8a2123de42ec25f89df14ea2d1457886a5013a102c4a2846325a10946465873b160641ec3bd8c810c0644d42168a21097e2bc4351840b1a8e4014323867d13be29d412844bf8daa091446581c90e762c0c364907b0e821c3438486b1206e452c5968473097e1f2447787ab20360f4454f91a70632492225fcc0f22c110b646581c90e762c0c36487a520f60fb43a0877b19021c2494188eb11d22204848842d15e225744ef944d165a3fb49fd84bf210525765788741250623ac44083e520d61dec30186a5045a1d649108b2d05823fb49fd91d9097f46fc3678cd4885b44d40e48c810c061cec24086a3128a351c80286470382496c2164461813a3542216c86908c602c484084bf22ee27f21c1c6cf218d01fe21684c480a307243db81c901661cec54f873b039241ec028838311020e2c3a087a108c20fd44ae81a7083e46fc03f8b21165a42c48d286c9160501fe0e4874120f61cec3d283ed00a20e0c44087a1071611841fa895d034e107c8df8853190201fc3238d471fdb2bc49fd8b2092bb1e841c5846107ea1cec0e4907b00a20e0c429874119021c245a286d50d8625148d28af1165a476414d90368adb1c2c292446183921e9483d83ed00a20e0c456885308c215b44ae81c919021cec3868b45128a554457881e127f621024aec1c90e821cec8d28b2c8adb07243a0873b07ba118483d80510706214c2b683dd0f5623a47f68a21046a0e4a2b6cc810e7641040fc86a50922277a230c1c920f601441c1885307ba19a436186cb0e762d148208a2087070f743a0884511d61eac33c839285c311dca03405183921edc39d80510762277a028c73b11960f744ae895907520e2c0e487a520f60fb43a087a119021cf417c871d23aa15b4578840b00a228841fa823505c246541c18b21165a2c0c8e2841d1f55014620586a30d661c2438393ff059a08ec2308051050a070404a92d1200915b6385861507ba288411a856d22de2cb28eac70b0e1215c46078a7502d654847f88a210ff62c0a8bbc6cf23a941ee39d8b1311971edc0e447a58f76072691d81c90f72430491c4655a59e232a314c3d907250e3693e82990f8e237c42f92c8853349f493d88de83931cdc86081c916950a5e2e4925083931cdc926829703922cd414c873d0e6e405c5804299990248ec35087790c061cdc38e838d21ae2c444ee8b1f27f62cac23585c71382494414c874d0e920ecc44a8a9d16862b3484090bb143d0e3691d862924ba16141c646298e1645ba1c6c3d10f4a171c23586c9190248ec35087790c061cdc38e870d1622138ca949251112a0e341d4889b159a08ac1d341c9852e493439b926503920f448f78acd07b6287c30ac6d5059a47620e4c73703922c043648b1112a6255c3588c8124761a843bc86030e3a1c2438390d7163e4fec595857d08d6171c4e0952924a21d343a4889507522a745a1913511361b3c115869d0dda1b9c9af847305a6191c32a861500fa055c0e0837301d60c920e4c737190248ec350871d0e121c1c36981c9213249bc50f8acd07b645da14bc73716224934314889511be0a5a458c159100a08fc14248178b5217d214bd23b24fa1cdc4ee86b32a821cdc4ee86b319022bbc205923b0d421de4301871d0e12287c36592730da642bc31686470582184c44f8817052e118423b88b1165608d483d8acca4e71cdc50f89dd0d663204577840b0e7a2c041f285d3016223245a186cf2a5646846f142978d96410c2648acd015a0f6c14b4629a4e649e489a8c811a8e191c80281c10816217c91d86a10ef2180c39b86ef25ae2c04364846304a218a424c89dd0456025435982cd050e287c1df83f115994b5e39b91351902351c32390050816217c91d86a10e3a42bc35989dd259249ea128c85f08c6094433d52c98cfe0942946c0df100949ee1de957aa243102c35091db29ca1e440b69445224241d293cc73715dd49ce91d873724e5493647688e924ca1f14640923b0d421cdc38e924d24de1e42939c5970b322d62937c597162149363e291352476320439b83a90f1e49345888aef200a49f41da81c113ba2b34359823f2879493639b8b110f8a424491d87370e161c24383927d076a2774566823f27b22c04a94924ca4cb1cdc59a411ba78a10cc82d928d023642826a7c09d1a9d496e11f925aa0f71acc82184612851410664087370e3a1c3403f86470c2641ec8208319063e3e2492fc4fd1c75497639b8b2aa4b71acc1df943ca4a30a642be91928f83102c35185870f81364625b8d90903311b436986b10e7a1c243839313098e4f448b2456d8b9615fc92088990f9243a447783970dfa4a0a234d1bb00e6119633386ee85c31b2c3bd86030e9613842e89283202223b447591350ada44448028d4708d2) (ReplayFast.packedGroup 6 0x17242b146f58dfe1bd437c8701203118a611a86288eff182430386668e8b180c3bf82310e891f5623587d499fb088c0ec4c81a6d2028a5e5d1e524452f0612a8e76937311bc64248c19b8a3b5c0be8e8e90f742d47f085630ac219dc37d87aa90e71cc407f83088f83166435391c08f7b0efc173923d289e21ca3d2c08500551d663c294a88e8f0f742e987aa8e7b15fc96f473b84a22f042988bb28e6f014401d8039065516d688f85b4800b0014550470780a201b401d803900d65082267c051064e4f6c19643eb9c8213fc7c8431f8c061f0218cc58b1181072636890c681fb430c57a4051a1821d1c38e81c919020fac267859306321ef41f680fd063e01443858b051fe22cbc2fa84e30f490fae07e81c9099e1ef41f68c810d420c64028873d0e3a2bcc383873715a21cec1f589e08e7701440e484cf0e3a1cf464083190f7a0fb407e8af30e0e1cdc39d824f07991cde1d486b10d420efca4089e124fa2c1446f8297226a2cbc30984090eb91c1e39e805115e603f43588eed0e6e1d6402884cf19021a8438e870715a20fae1f58861a402288a383c4cf00a2072439e8af30b2e03f43588eed0e121c1c4f9800515420c6439b93c11372288c58280b11be6218434886cf0dc612949ce940490c3420c59785c91be11d6632886b123b21bbc34886cf094a0c8e5db845d29c103f63ac805115e603f42678c810d420c64028871d0646485a07ec4cf10c21d6464086a10632014438e870915e6485c1de89e1215603f458248618eb21cec2d447598392133c3de83ed0b3626e40288861165e320426786a106321c742b89203112a44d430984092822070444c87fd039201443de83ed0b3626e45e58cfd052e0ea48d085c90d621de430187090e0e258c51183bd01621d644f0822b23de4c0425383d110f6128c371819701d6058c6b94cfd848a2c140028b2f052e2a841d483e725b12f2e3508b05165e48fc56849fd8162480c2e48ffc8d8f116421b46318d8e18c24dcc6d30e121c1c38846558d46351c2c3865491971acc927487b90664fe40ab908d288d1d76358856d88e2166c252446984d64c1a1c1c4e322fd0c8e1da8ad086330e0c26780510392320438e8319064611a458a840b09c616043ae850110f6217c89043238c922d1a18ccc81039219240288b470ada1d1c18c8051165d0c661c184690d9e191c3858323063215bc34486e686470c8c430c05116090c8e323913b08ee501c85786ef0d6613da14cc22d05310c660e4875d0ebe133c18c832290bb09644f0474780a22c521c1c647070632040e4864900a22d1a2b6c4cf00a2491c0e444f781b60a84a5344cf8e7601445a643198ae212040e4873d0a5e53fc18c875f099d0c6664081c90c92191c205848100a21cec27b8bcb0dde1b3c37386b3140250e404e8d3506321d7c69644f788c6320420586a30e3a1e4446f88dd10be21e44fe8498899f17cc64081c90c92191c205848100a21cec2678bcb0dde1b3c37386b3140250e49bd809d1a1a058c67744cf8be632042b8846308161a8c267885d093253440b6816709ed133e640840b09021c7443c850913fa058c6868ef51df24e0c6c843239902072432486470ae2118c20586a309021c74191879111be237442f8879093227f48fc88ca864715c42318c8108161a8c24083230932217443c91f911963f046a693831bbe12dc7e243238ae2320420586a309021cf438e816d02ce142443d885f29a213dc989841b083a009c03c81051cb212cc72f40fd839215c42318c8108161a8c38e8d47242e229c430887d093203f40b694690a121d842978c810d46351c453886129a2133c231840b0932033c01780510e7a434c191816d02ce13dc989856d164513de384870709ee4f6c9de8ed089ef12c47068e57096e4efc6b443239902102c35180510e7a1cdc39d871d242e26e45da856d26260c8c8648f7b06323e5a191c2f909ee0c641918f350e8e3c6227bc2f90e161c243838f631e7a0c3c3a38f1c863f1c7464081c908161a8c6a388a710c2118c24c887d09021cf43858cfd259613dc3b0831f1eee141c18c816d1f2513de38e8c811a8e229c43e840b0d46014439d850902da485c5a6431f83921d8427b8f77063e395267ecfc9286a106c20e8b5f0be927f62c98c810d421c740e489fd10a623743c8840b0eba05b428449fd9902102c0e4871d1a8e191c3af875d0a1227f47ba831902da3e424fecc81081633f42f980fb02da05844fe8ed899fb1c2c2b78c0f8d121a4437348cb80a21cf43859313286a106c20e8b5f0ada4ed45d848198b7a2df229ccf07251e37ba234c0510dae2bca028c1c90f6e014207ec53901fa1422028ccfd181e072483d80510ba617444658c810e761c24383846910324ffc5678e5313be51dc7fb481988ee2c0a234c0510ba61cec5818819039241ec02885bf07da232c39e873708ee228c8e28468903301442e888189fdb3b6469a4cfd80a2174439d8b211fda232c39d870919fa42ac4ef4cfd8e7a0144465870b039241ec2df83ed22de3fb48e2841d1fe211dc6408c0f08161cdca03908108ee1b4c262916f02a6093c05485fd262e42ec0c0809d19f942ee04e8d0ca103072483d80510b7e0fb438589eb0be6410609f85269fdb01442e9873b1605394e5818b2111462d12607c1c90e760144465907b0b7e))) (q (q (ReplayFast.packedGroup 6 0x1c5c303860d0e120c9c1948a2304ba33f484288ca84bb03a419d805d0851080e304860d01d20a2c101825d07ee31c23dfcc83188a058c822932b1819114e2268453196918e6304860d2619184e28993b08a8310dc658450d97c62fa427e8bd080bb01748f2433b800a2d2a19ccad1076a2d320f2c72d0c25017690b85d51b421db43aa860901d2183411481ff0c8e0174074868d0d2a1c5430386090092011c02688f9125626bc4da84c70a52264c4d08425179a32ec63a8bfb197a30cc22781e50192143495f833b11e61c9c3df405da4723684331876d0c1203a4306822903fe1a3402e8c790672051c82790fd1ec64d7c06f8c5b18de21745ec43398c0e182c604939923f231ca02ed23d247e181c306923914460b3467e89b30c1203a411481ff0d1a1a5c15f805d1b4248ec32383610e122c545508b4112c6278419e83390e5a3cf41be8f0b14b6309460183010c7101760218da1242e17543b687550c0e182c6098c61195232940188135040e113c3ee8c4901a64e6402e8c890a811f766d0876d195248e433182290e121f748928c89133126ce30482291b42288c91d92390cc6485c3b6868d0d2a1c543428709054617f4264814b224a135c3638991219e26cc8118977239a1494212899ea47f48e46d086630452413c1688a22a47b03a491e425d84ba2a8291ed23d03d22a8291ec609168d48ee346868505a21bb290bd217167148a60a080112765485e6d0876d26aa48e407081a8a3fb2b441e98aa0a3d308a43849125247147760748aa09b431824303822901d2199c03c838681d34794346868501d21bb20eac8e52ac64b02074c1d50cc6191c3038b4101d2001c4f086a512c6259c3068709116a076434287990752477452d8da11e7a0ddc91451dd8e121c5c1ba832b182247728eac0df23834de4814514388be1926113877e8a67181c30691a483ab48e48f28607168203a400389e10d4a182432486850e12089c333807908be1e5c299918b03a914ce59c845da0c24d52074c68d0d2a181c34291e901d247945a08b4d0d421c9c29983a92286117458a921715e612a418386eca28714cc1d48b4d0c0e2d04350896312ce479407491e90d1a1a141ba83791e7a296c3768da185820b5416889e114460714472822d228514ce4b18b4d12ce181c5a091e501d214cc998837506f23cf452d923905aa3682299d1e501d208a430486070cce116434686952382181c30491e501d208a4333845f08b22d2c38a85330a4a2c8a299c609168e109465e8533162947062628b04a10b259c995445d8c0e1824114845d0ccd184e350921681d348ec38b835901d21c248fe832b0c26421499391c1079a4cac8ea523b81d21c5c384923b23f9488610e81fca3fb258c0748613210a4c9c34b868507960f3c14191c101e24ca28e0c71707320d62842c7170c0e1c241938b4124422d32309c0e923ba184c3848717064e404c94e8a5a8c27477484280e923d20ea491e827723fa0efc8098a5b266a4ccc34a86070d0a2d045a686a10e4e470446f91350c2610242548af3242e2c528fed23d01d247f291ed1dd01d21c5c38483cf247730441955085a472477408fc13f192503a6346868501d2317c9b886e881d3070401d932723d21c5c303860d0e1248ec194923923ba087c09e80e903b243f484282cd212a0d5c1fa81530116047c5a68b412822227c85a8b2f160a161437fc46b0dfd48ee8df92398d1a1a1437652299e164772910c6970d0a0a0452d8da19b42278287ec6070c1a00ec10f90fd03b1480e304860b0a4210e28fec717059a0b4c13b909523aa0d5a6d0c3b91b4147e627e8b148c932d1c3248b4aa3d3191c8f2c68d0d0a1b9a8eec7170c1218341ac88bf2551475634b868505060b341fa51cd997632c42468be483ab2bcc2ce8b15013a075459751c5838a2782363c6090c161b1a8dfc6070c1a09c48d2c21f03b14656346869707ea27ac15c51778be606928b0c0f12685455e29084c488531c243b8411f8d1a1a5403c811f0852131a1f6c3ed16693f4e54180ff17453c1678285f10bde3f4a782cf050bd63c0288bcb15217703fc52d508d950629fc3248a80a1032a1407f8ba497371b548ab43ed87da2e6a83dc7bb20b941968329543166941968328b490f722d2a832d065256d41761f68b0a9ffb0384a334b958b222e642c58b949fa30fb459a4fc98f722cb27e2cb130f722c2a7e0c5ef1c093e5e07f87d70bde05d27c9c02903ee10da403c683100d3dee3db8952932b1eec1f689949eef162c3eb4f7588ba4eba7b1c31706fd3cf6331936e9e6b1a0c9c54ed99fae37c425a8fd09da313ac0e1463f8da60134023846d098d139e22b84c489cb194c31f41c380920134296409b8b3612ba04bc0ff0f8223843f98179012e026c0ba88dd10f2237c89a87290d4e102c90b9005239a1424108845303861394273813920b9353e2058d4e927742143c280510e3613c4970802a8ff70f943fd4939927224ec03e4e77814a02ac35993689ca703a4914479f8d7a1e7a44ec3b1013a22747294e598426445a729c3b123f937ce7c98e4309fa3e825c5c46723d119065c5861f0c81377e0b08d328acf1ee459a43678b8613a41b38567072e23a46c8c6790f5535ce3a585d10f5535a602887850d2a11f4a6f4d4d8e921eaa696c57f24811c0627191dc8dff) (ReplayFast.packedGroup 6 0x18e41a7834b186207b4651405981f600c4639804303de048c618812900b20b043e68cb3019e2f8c38b86070c1a035406480d318f62fe4626822525361d6c0a5902e858310fc30386090c9632ca0f6c18d196d048e0f787e10282111c6518533058231ec2a081ed17c6048c5fc82a3016e007c08e41ed8fc2111c6518533058231ec363843f00de15040a081ef286601246398043101600c4303860d2536318c0d7820703da3cf465c862f1962115c65a8cb3026a0dac3e641238fc2111c6518533058231ec363843f028207bca198c73008600c406181230a9232d409a836e8d8f150411292288a831824305807501b6037c5fc8cb317c64acc25884b50a810b06639804300621a3434b86090c160b0410486c705721dd43e18075016a036421b8c4d196632c409893608f8705040f786970d1a0b0436382b9023a007c05c81230eea31cc104804300621f0c65a81350f9a113c65947c38d1a1a548ab477581aa32ca363c447194607bc34687ad07ed192e2278c97196a1db49b94533888e328c0f7932105160fda229c0d5058d111e1e8853286df01643e6436b81a6033c626902b17c507be34681ef069a080e1018ca280b3181c30682070412318c63d91bf253601645f141ef86621fa4618812901ce045465b850b0c12182c2888515196a229465841eb989a047e0a58c9280b305b464d400181c2000419b8c8d186100063ee80e103c2047c00081a118c60d8438b8709029a051409f8775182a0cac95482ff148500061138709000201e40358063224a1dfa000c3610d1a1a54000836b008e01349938cb317f2131c4948cb080030d840f5811f18c606bc64c80e100020a2c105868d0d2a116422f8cb3196232d42f5805917c607bc0648bf90106131405d41ef80861f3c9d8912b101e07ba02cc0430fca016440493b1225607be21281ee86d7089c07086850e121dfc3b992af22a21e5a0f5c2270c12182c384843f0efe1dcc0a68cb3088632c49cb854520c1047e070820b06c2078402186070c1a00ec10f929b11f22f8c0a2802f00b222ec21f836f00fa4aa44934059819e32ca000c11f088e1f742298001189a03840a2836a8003111c22987dd00b2082c02186070c1a0db441b883d101207ac00081af219a318c065929b17c5114e093813719263132223c11f06620cdc7298c3086d732cc1b087170c0e1834384836b05f223cc06780c917c62fe494d875b064d01661b081e10c0e182438487dd06de30c4954833700b232e43b88ab50c962ada02cc361023e0dbc61883370fba016402b843f0d1a1a5438486490ee60524659836b08860be465888f3221e1b1a1b7c43f0e120dba08fc3610e1223e43e183371862047c21f836f888e32e43248773240632cc2218cb0823f0d8447c87c30666328c08f8c4d08a6305463182ff02662f7c1058043219a20f43ee836e88a703140658bf917c60a8c04180c1016d111e21f8453088e480c658411f86c223e43e18337023e30c247cc7170e1246fc1948c5e8f873054099820b18c606bc17f81eb101220dc1b4436b8416317c63181af03d6202441b87c3189a23e41b58c1502660da21b5cc5f18c61f0c62688f9041606bc0f58809106e404c618812d0fba0daa47cc2ff1926051460a47c39966034c09b8c63035e3264105804303d6202441b87c3192e23e41b647dd8fba23e63aa864908be1d8465a48f39966082c021836b106e20f440481eb000206bc8668c63192e110c01d821f206232c242ec083260d1f763af8cb88eb7020c0514737994614ce3468203996e1ed43d4805c827b2c9c0e289d481d32cf43dd8b3080bb03a439b813d07a214cc511805d0406477434686970e2e0adc1ea8ad1227e0e9a299d1dd07be04f202ed1dd027a0f7c511813d07a203a434686970c12017481382b7059a14ca02ec0e900ba1cde42e89991365017602e87170e120cac09e83d10d1a1a5c15f83d3808e26ba101d1dd027a0f4402e80e90d1a1a5c38b86070c1a1c24003875b15a20f4c3ee873712ce0cec511877110ba33f415b82bf0656036c10147dd8c1a001c30381dd0fba04f23adc60d000e181c09e83d10eb607743eec70923ba0174074833b0fba1dc43238c5d18d20ccc42e8c5a84071c243b8877302923cf209ec0e9154203a419d8203144623e4479813d12ce1a14166923b0e1201743b88773237e1c5c957814906560f3a4ccc6090c1a08640ff48f991f22f3407489b507e626625e6c0e911f226d44cc8399027924ae4958c6a936b191c4d9c68d0d0a1ba24d7c0390c1a182c04580eb005526861cc83ca93331a3434b82b710ba32ba4c9c2df0462438a495c337185123e61018a2291e723cc003820300ba1c5c303860d0e1223e43b891b90ee6199467e832b02924d5c008923b144523e6074833a91e7001c303813d075201740748a5b05b62d0419d89e10e5e1a948b18647222e45a242ec6090c1a097610e81fe827b097409e47dd94b647145a0413d80ba03a438b87090fba30b409e8e53065104f609e8a5a8fbb04f402e8c8301d21c5c30386090c1a1c2419b8c6f03fe409c10e832719421dc4846413d80ba03a4304860d05f204f463781ff204e01dc085929c827b017464182f901d2181c3068337185a03c408e8077027a076c603425d84ba10a40038a5b076e2782214ca5b07762d3212ec20300ba)) (q (ReplayFast.packedGroup 6 0x2ec03e81af127200449bc82a902aa4f041d487291fe615c49fd89330d4e1e4447087f307ce00e4158817502f206640c388c3091a392a158d3fb12660f9c9e080ff07521ca47f985710d4e1e4447087f308ee1b8401b82b1013a05dc0cc8181030e230c67d84fd22ae3512158c91323de2402154c037007a1b7c15482c10ba216fc7e8899b1b4a3fcc48c83d305623f9c4b743d388ee167c14e823912de269480f890485831b7c15484770dc201744d485b9133e3fcc160859f29060a7411c8977124226b480f890a858315c436f89a900ba26dc15889772072242c0aa927d077a55cc0cf88e100a21fcca678174856312042d542a98552174c2df8980855326442de89a8853b1ce4532424780a20b94a98420384761af466541ef8dbe258a0d7c0bb00fa1b7c4a185cb12c502ee36f80bb12cd048e02580470d361a4415f40bb8176048c0d1c5d10ba625ea091c04d009214b427585cb0ba625fa05dc04d1055023604686b1011a186435680bb1d5a010c73f81a3011a1ab48248e790246340c246890312ea09543088e850dca3ac20d1c6b30119048e01f8d8527061ac404640bb9d52023e22a83fa811b00fc6c280431cfe186461e8c3b011a036c04782a9056202d434e93670dd5023e01f8d85011a036c03980431cfe186405d808f040102ee01f8d85011a036c0398075008639fc30c8c3d187602ec14e8f9303fa023e31e808e817700fc6c2808d01b601cc0218e7f0c321a4c0dc81fd011f18ec375408d807e36140218e7f0c3230f461d8123011a130c816408d8176008c010808d011e412ca608436824700fc6c280431cfe186461e8c3b05523a7414e80b8822b00bc01f888c81f7288c06ac3dd1419031e94b80510639020e13591ec80af015c7e184b51f7d015e25c84b71f7901565ca805397322e4a007c055001e015c02980c12065015e060800108121a5434284a51009014e00780c1100a015c02a800f0d1a1c5c303860d0e12014c94d832b010616842f987730f5a0174063929d01a329643db8a56818f09dc1e74083834a0152029c055001e00dc060868d0d2a1c5c38786090e12031c0418053255602dc06881a32166053408b84030989034634686950d0a182430585f3048e13147888438818f031c5fb80c918f9015e02a8639001d015600780d100aa0304303860d18a2032406a8bf518860f4c94d80fb0405014e01b860d0c1610fa007c05300ae033406180cf01821a3434a8bfd18fa011c1608cc30f5a01743d48ca5054602dc84f83f7001e139c44b92a880af1c54293805700a6030c067868d0d2a2ff426280c12311015e02980c3019e0004304860b272e30d45fe8cc1198a330c28883d3183213f439b405397ce03245e7805317ca015c34686850c12182c5f380d517b6045422b84390a8a19243734115800210245f78bd30e2a18243058be90a4e14449cb8bf107a6143439b405780a62f940688bd501821c5402b8f0d0a4d015e38b870f0c121c24859840280a72f4c38a841f035e2f440738bef0a5a048c029818b179d014e28a800107f203445ea805300ae030497b91890962109c0c6885917c21fb4156811517b20cdc0d48bdc824717545e880d117aa000434686950e2a048c2f987ad0ade2fac02e84ff097d048e28a800107f2014c02b80c1081214345f4853b0316221c5e78855024646220d7cbe701920f4c5e740d1989e034406986c70eb6011c1608c9d18ee06bc30686072536319499581ef183106be069860d01a2181c94d8c650d8e0b0463b81af010603043ff836b186a1f0c07d8ca48f870154060833d0fcd0d9e3a682df06cd034606880d318f91e9606d80fa8eeb331c0b28c1a8e6f1c245c6876f171d135622784d5111214ea363c0d324d9080e6248c3f058231040d7808301ae301434b87170e12308c1af833d060e1f9c623832d074e1ffc18091ab076228fa000c2030001192e34686950991141e27085068c73037415e420384064792317c68d0d0a1924376454196e2447202cc059198612d465f4533999214cc2878511186514ce65e8515186d136e09f926a86d70124078836a888f301462a816f17a9080e303860b2731016625b84b91975000602c80010bf6080a000c001277a305202cc20300b231342f98cb700023054346869507a62fe42648447031630c2223c1450e2a182430594170a4a10dc03a81a0887f011c917436f8d0a4c8a101ccb70002305434686950e2a18243058059189a051485981a301b22fe4264818b086e30c4075937b0a4a4ba202cc059196d07ae29d82510a7d01660008c15007206040c28c3117f201248b04001a472016464381330c1218340008be302c207ac626400180b2321c099868d0c1218341b7800118e622fc101436f989a058c1838c9a86d7183430580370f490b0610c82a1212907ae0008c73117e1cda091c4b1084d03ee15191ba80b307ac63d80fb18e600c402180591002048c104836b189a04c465982c106de0a3c5fc828b0fa221c48d084b126ba136a1b7c2c1233d0dae39b814b03d603ec346903301ba2f8c0b68c9b07321eb48ca434f81ba40ca0f6c0d9206507ae0f581ed060e1834303929b18c603ec63980591002326c0f7d1ab049e19420f6c16117c5048e65986070c1a035406480cf18f62fe45f1875b2536217464d8c63049e46aa02cc05901f7) (q (ReplayFast.packedGroup 6 0x1dbc7f2822923d513961ae925506b1031e0a480c689870dd402882ed231e0cac1df904888c30044a8c8758884f022c7a04383875608c416e954711ad0cbe008871321da42e214ec1410c4e01441bf4299869a0cbc0288626845b142437b8502842b004403e8897044e1dc2101c6ad0cb2457a0f4c359117e0d6a037c7290afa464ca14406d8d061a4c143406b8d3612a2034c1830312399202bc7970d7a0f1a01ec2ed06bd00e63979242806f08b40e283b71fd500b602b8ddd1bc612cc6ed4011802223da009c6d325b90046009895b0ef600440358069006e00f4036806f053a24344a686cb0c0600b4480822d0d4a00e449984611fce07a449c8943126a251c235907729f100e614e894d005a24043528011121a08b468286030ef601ac034806d00de09a449c89350d9a227c6a386470ddd00b6035806900da01bca9f8913005a24cc1018947127208544a98389053a2534205872f007200f42ca80ff1caa38c42ce875f0ec20e0c4a142158406251c14e894d005a24cc35186030d5e004448686cb0ef64bb49388497075224bc2ce82350d02250a101c29d129a00b4499953f12261cbc3578011121a01ac034806d00de1eec4a992ed24e20ea41e4892f129e0f6c16e88c7108e2114874913510f220944788939291623242ed8ffe805b0044486806b00d200dc01e806d00de11847f381e91272250c49a802d09c611ac29d92ed24e20ea449783db046a41420f4c5a1042906be18082ff1a5102ce028900081371ccc3cc403b81fe384a009c0130405005636784e48027004c4928f7b1b4a244c01e91390f1200544a686b10d6624cc15489008027026c036801100260cc40fd8789006e00ec01e87b7016606bc4a9875d2272017c00a8933129a253c359840b03d234144808f0f1a46095479640b38022243204dc09b0e9a1e243bd803d0f6e254c4a1891322720054271857d05b6253435984c312022374911409b81661ca43c48011007a1edc4868953125e005489c809b0d6225344808299126502ce3948789016600544a1869f0d6615f42868900816702cc4a9438d85b6130a160c57d0e521a9c8c988a08553102c2c982a88357385472e85ed1cbd02ee7f08822802300448a289008023080c05d829d129a1cb4008842700d601a401c8037007600f41c6893308c24f344a189470ae606ac7f389350d9253e423587c90e8a24bc1608913038a03fc7e087d6871b18e42dd838d124918e605d829d129a004410183a9203e0ec44898d9d125d0e3610180bb053a25340088da5071916ee2dd892f0462080c05d829d129a102c000872d0c06004439984270ef601ac0348039006e00f43a693ef202a211c26f84e109c644d433d893f1286351c45989350c8e244c8bc875922c606ac1868fec8b77080c05d829d129a0044160838da03e244a05dc2030022109c01e895b0e52451489c8015120202ec4a686b11266164c20582a912263694492850d125e36741d4838c8a1b0f5c1d989928553488c89488b2848f1aac86941afa26e256a008c4271ef6254c213874112b60aa4008877b00d601a4036806f048e143449c8933120211840d78943246224ba286d14511f9091e4ad82a9048e0f1448042a992b6004449984611286004428689530b760714213806b00d200e401d806d00de24e407f857f0552387a2ddc5bb12a5118635d8037007a11822ddc9331226109c028918b1329143614e894c88c311c42cf84ac855316844ca401192b60a744a68953228a2404101801108c21434154892488c3102c036806b070e244c01d803d038a3c641b189248023080c036806b00d201bc00885bb12a60a744a68461128516ee31c85950b7518e6213859d0a7516ee2dd861980a254da2ddc29d228a00dc01e85bb11fa353c48d45bb807200f42dd840b01fe39522ddc039006e241c04e80ff19e114ee4ca895285770aec83482b48a1b0b9c38344ff85da42c40fc88408987180c88944bf838a4fda22ac2571e29091e1238a5e887f3adc1808ecc884f46044b143fba63e15821e9c6bf05050b061e08d9c856304dc71a42a985c624ba101c06b00d201b40378938835f0f0c10140bb8d421aa4483409b877e3672016c02d134616ec4be40978e5a45fa016c5b10b8e2602008c1af017601f436f9379002224e4154802d0172026c9fd809712d2174c4bb409b8136174c2e7899e813726442e88978812f055404d85d30562263435387290b2a13ac3c2803927820e741d4879111be238489a87f3012e03fc48b80511b4a492ca858989130a25144c342b18136174c1548595007a167414e898502aa102c1f38de1031e3ea204dc6df00ba07bc1548039007a1b7ca678595013626dc2ce829d1caa102c4d641ef80a20b943ac409b8dbe00e449094cf0f820eec47087f3012f05540ba83e7030a061c6b3402d80224de405d807d035e24e4154802d0dbe1b8423b809b03de13ac7f982b122f205542b8805d11f626dc9e092670e521a9c1d480510f222484a6788e1012e1fcc87d817920fa027448541ef817601f416081ee813702ec03e81af00224de449c82a901361b7c4bb85d1056225b204dc037007a026a160c5d1127d0ac60d784770dc200449bc80bb00fa24e415493fb09d645e40aa83e712660ac43d48039006e0b0420589ab201641f448e919d12110b060d088c28563) (ReplayFast.packedGroup 6 0x156c2ea85a511921ac43cc48c98c1209143c384e30ae21eec2ea855b0f4223242d2830527b24ad2464c5a70f421d343a588c909621b6c30482450cae2a742d2847303f20f9c84b48c9a56a2a748588b1e90df1ee456788ef0f762b3443e847915951e6636d92f08b470fec3dd85d50ab621bc3dc87990b461e641fd87bb126d1e662d888ef0f7621bc30488f5125a1b3c97692ef0d5e1e6438e88c9203a20a42ea8911943e03a452b891113b9232680e87870b6217542ad823f01d2232457784a327f24a9a488c6cb01fe07141db87ab0dfa0c2247ac3fb0f7621bc3dc84e30ae223d4182874d12624f044888a9e92631ee449b8adf1a962a2a47ac8ef07f616c43dd886f0f7215c49208893110217542ad88f50e9a1eac3398931126e168e56f850d0b4524de9768acc92631d34271877b125a4bb435792ef0f321c7438282db14ad24b62ea924491eb1ee42ea88f50b4e24469e092ed153923d647a874b2012107c0d38a8691eb0a2c47a8adf15b6439456a48f591ea4bb450748f5a5da2b6456990b1151121be47785b110fa1ee4437487d8d8635321fdc5b10ae2138c477884907f60ea443e86790d961b0c1cb82dd05be1ee43dd88f510df21bc5a248f58f7623d45a48a9f11ff352c51048f58f761abc976879900a2295a43ec57109c616c4477884907f60ea42ea855b0f561bf43a48741072e436c118887d0b4e1b3c35792ed269a277243ec5a710df4bb45a143fb87f60e4c37e8d908a4b023c40d94ff0a49218e989838490a31abc3734217842e52ea32bc7810d9e1abc34e41f183e2195c89d44798d5e0f220fbc227043244ea08dc6d90c8a426c0fb811b126611e482d411b8db2191408d46178efa465a2c2c46f080d12663e1873109c252b20bcc66f0abd051e4a98951028e05e20e9c545229d051e01780310b0a185c4a5887d028e24c424c926310c5051e30b894b10fa16140a389370e52472c42841478e6a23d401780310d5223fc1018659237a074c377886f04e609c403e814719d51266353849890fb0eec1da83bd122224b43de88fe8c2f1c9c30b88a710fa214449b4617806600d4350861690ff19649134507810a05520bcc95302f20ea41dd83b5077a23d44a08911125a23fc173815302a224ea0bcc953005e00c449b89410e52165c28389310d4e1e4447087f302f1141e49b85970e5200bc01a803127f624f443f850692a725644a893cd005e00c430092ed0b3a0ea449b8931101e2502355c6ab23b521be16a86ee8b9b1acc7ed894f215d160636184250b9a21ba260c65909811266017803508ce160424c48518afa138c42846178e4e185a14cc1410531004600891e8929f004479e493b802224ea4a6c0111ad1046e008811a8cdb00443364411802210424a3c01129452516008940e92870044a0f48d98022236249fc01127bd24e600893d68e8700443a1493580224a82499c0111e5524be0088fde92530044844437780220dda493c01116b5249600891249243004488648bd802222f248ec0112141246e008908e9233004481e402b802200aa03ec01100f9245e36588b8921b4ef448689170732069486083f307ea494c36a85f326be18041e64917921a037407080d9231e11fc48b83f707e6232c1d180b3057241246539026922f463c23f87ac92271ab40ec490d80a240cc0d281a10a9e1dca485c063034111fe36894ea8127024c23f49098e4e43ba483c0110e260bd4179823f0cd92416100920f043a1dda481c5450be924069a4879891fb0eec5e548fb8e5a4482380c77d0e0118e631c92bc91f31c6482948f78d4653422dac5d50b690a5e394829691e719c496448b98e9622e2464c57312c1231e394925091871acc86548418ea621023e1c58b0f851a06048868081cb1e1c07240d587ca03523a3c6c90e8d22fe39690748e0f061c38344ff87ce13fa44bc2072751223630589b8911313b4943488780a2482a442c05123e521c602892c4864f0144193432d80a20cb2194c05106511cfe028873e811b0104046400980a200220a3c14702921dda42ec72d2af5216602892a490ab1ac4776484189d2221241bc77d213920ae35894809047090ca16480f8b065232405c05126b514661f2851890131cc494047ff80a24ae23f6c01108be089c886466b864219aa3f4c6210fcf0ffc9cc47e580a24d923f0c2730ca11f765418fd313fe38645e347d78b7e16f458247d1877a0eec4df47cfa4ce52d207ac35f06ae03d4a0d47c38e624a523bfc5790ac51d6e00881530d2211dca7947458022546239bc96712921eec4ab89490f7218044af47119a223c042468ef68e1f3aac25a8eac8e0f011c02486f7830605fc6c246eb809a011c7818d99096a3bf2366c0b12179179e2f485e71e050e168c184cb274a0e12363c8a125a6351a340c01104924f5a33dca5d22ca1ac423686d30c16182400093970812131c7f392fd21fe0b343ec445d8d62000420492fd0cf618bc03c845f08b919ee0088709044e441c79e91250a964d52324c01114ba459411386d308da386c262871101b6116481887090e2a1dfc2a58f0b0a4d18f652e9165044e1ac4369846d28ea129406f8409000242648a582d68c731b5481386530cfa20b482445bb81e24b948dd453b879a0f3c1ce832b80a20caa286c6b10791142606d91bb017211b413245038022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c470449ad9dc6385c0b68d14934b26944d6445788ae10ea516c16102ca338a1f4c3e924fd283e7438f61067a3cc221fc68929890bee21f8e051c0e0bec7044a0b8d6a4c0a4ffc031006a00bc6774347868e06ea4c9c045132527f622184491d4d26b64d68df5025a381a4f8c17f1ca127267648ecb031a39924e0c08b099126e619a833d1e6d26de19a833d1d8126a64d48d92936b13244d9c4cb08ea10e24d7c3331cc5269609889a4887f10fc17e82ff1d7124f62f1893c856304e415849ad826604c40948e6692c3011c4b040cb819626b406780c919a526b668780c31b25032e06580d3018a337a4d5c403098d26a6737818b1e05269609b812b1bf1268e02380d700f9267e10f82250655266e0c1817d25663a7c25a8ea093332c0c5a28891165926567078dff02fa35aa05ac0b501c5264e01f8d80932306140be8e02931b05f46814989855a0fba4c3c3d106660ad4502498587ae288a4c0c6b121a125fe0a68526903316cc40c497d8d0a1a5425440a784e6029a10cc2a1043207ea4bdc2ed125d23e617a88f88623067c52841038622040a4bcc4e9235e324235cc5450bf9157e3989122865f014430492c284bf08ec30386b90d39070638b832e801b172c2be87b70e520b0400687b903821f2447088ef0f22242443e86691ae6097c5a18b1d1666074c59d425f8f72097c5778ae915ca074c575425f8a1a4fc459e41c18b96534a006c3e50b960b043db800d143e2bbc36a91d912f20b344ee400d801a1ca42e583e50afa51ac3c8890912f500361f285cb058215f427182030cb207044be800d0d52464446f88d70c6a42d42af867f2826097a006c9cd001a26ea4bec3e507c60f4433e80d5140a1bbc138940092f71a7c3c490f92a82286a4bcc57d29a641b48c8497780a254ca137c26f036a075a09cc135027204ec703497581e2506a4b7cc4b25d109362708096803f009400f824c92db4ee47f78d72812f165404b41ff89c21d4c91541bb837607fa4b4c9c9022627c24b1cef50926343a4b0c0db00f9256e47f911a92b31ea468f489d8b1e067c44e49578092012c1ae49538096087403e4319833e0c64a4a8898909f067c427839492a3067c3fc494da52e46a24a5c1b703b925068ba85a48fab05b40b38e148e5b1cb43988a7e88ab4bfc22a825304b2349a22ac4551a3d1b7636e8d0b1dae05b470546dd8faa058c36e493d8be217bc7ea49379a7a39140b08ee092633e5472284fd1f4524b612a8d3891ff16fc2dc85b317551dbea8d876e91eb23d47cf85e31db523d62ef85f11dc1232610787b290df16f42dc8b76906b16fc9a04541a23e1502414cecf1d760bfc705467b881638322dac5b50bde17c47d845b59dd617ac77445418a8216d45dc46498c9219eca42481d8e623dda407cf1b1ec20bfc71d47ef8ad6055a3eacddf1c751f2e04f90490eb50f6e17481d8872701441ba8770846b08d41ed83928f3311ec4a6431d899e014403b8221063a0ca23adc2e506ea0caa37cce4505fe3c8a36ece0b02ce33b236dc16d1a0d1b1e1db867981fe027440744ff8db609141f381f909fe425c04582be8ce741242d190268c9f088c114832a8c733cd43764611a2722d022dbc5b70b622ea22d1c64d2aa915d65368a7d0e622e722b0c23b0db9117633b86732add0f5e5c38a0507ae2832215c6890d2212749b49390882f09141f381230eb50ff62e5856087f7181c39a871a872f023c2d891d2867f1b1c8eb919a852b087c19340ef8f9623a2047c7b9011d03a632787350ee1023e1fd86cf0fde017c3298015067e0a543cc80e90b6228846a581f50c72023c56780ef072d023e1fe938915e22cfc0478678872f0fec3f7805f0ca600543cc80e911de2a7c3a689c1160618f431c842f08562bc410184170aea2cfc7d48f250c223eea19fc7ef0f3216c4477887d0d961eac3a58b450b46005420f8b130ae627f214ac7ef0f3216c4477887d103a1dec414833f0d9608d43d586f90e9a1d2c55c8aad052a439434f87d5154d0cfe414879911de16c419f87ab0e9a2a7a19fc6c90ce61fbc1cb805f03c2194c4148799106a1dec3d1886f08ba282c27482df067e1c141b0871d0ee121be3d187ef00be078432988290f3220d4424867d153e277c16f833f25820d8452c80510ee119e62ba8f28872f20a43cc85b111de21f44248ab90e9a1eac33c839690531fbc3cc85b111de21f441488ff16890fee3cc83fa905316c447788490d961eac37e90da8fdf1e643f7439785be0e5a3ccc0e911de1eec41488490d5e1e5c028860114ae2c4432f8b3d0e3a1e741d480ff27722b341e189dd038a407c1848aef0dfa18f443740e98f32232447a8795079203a42d888ef122321f458748f58f324bb4464c0e910f71eec588486f93822c023f7c5d50f4241923ccc0e90de5145e00a86530a2d1bce3dc8b128a2f107c3b7852f0a2d168e59090e51605117651690e514690fee2d888ef10fa2d12074c5d50ab6169c47785a30ab616c42b883fb10de11742ea85a50f7620a41e183c10de611e489e80e90e5a2442379c3c1075216c4477887d0de62bfc1e18a5d22ca089c16b80db1c3511762ad85d50b4a1e1c12286d50f3218fc9ec846d14ba459422e867a8f331e641d485b10ae221f42ea924507822bfc379c5b110f61fbc271887d060a1bcc7cb8a548f33) (ReplayFast.packedGroup 6 0x118c46f88d71fc248b454b8235158e0bb481f86ee846b0f7437a83f110fa28646a58b32845b00ec59b8b39058213ac1d4852f08e2459457d85d3046a2b1c4428c8514a20f3c50c90830b2e03fc1f286cf166621f447588e910f21f141168909081244e459842358d620f7411a90e911e2122443e8b32846b22a411a89d72a42286201dc589058213ac1d486112ab20c7c3dc88850b0e1e1452c85ab034a031c40a803a863f1ee43bd8acf16062bc460d86c9071e288436a9389167e195418f8647046219f44ef438f89a2118c2df80b1243612f443286fd071d18462c482c10b7e459430887b9058213ac4428785018e069452c8815180d18462df87b907522b3c5818815079a1fe4a908a208b130b041d48b4d0b121ca43d78af32ab218423d7c2c109d616bc4428a5b0f0a45940d280c70fae067c60347998d121a443764611960a1a9c268879111be217c47b86110f5d0b060ac82c10f323f1430085a522ca2c2c3578489161e2bd4606819f0e921b543fd8a148f330564160878707521e6430080c7078216940d2881d164a16fc0cf8e1501fe293a40ed16509c6207435784890c0215c45998afb181a1d2436a830507ca286240ed1650a5e18042b8881d17fa292240ed4f90f92023c1f28c1510391e660ac82c10f323f24592479982b20b041d48c290b6214bc0068799184a1b4c8b28af123364e2459f47998b621b24a7c88950f9221a4477808f245a0f9454f8a2117361b54056902523b22bc2160cb150f0e0ea416086af0c02031c1e085a5034a15c48b28b390f32306453b819f0b7a301e07f8e148f331e645fe8a668f3314bc60942c1965e14bc27182c117861ca42be857316fe459460345738afa1ca427185c9225e231c44986a110f22efc280840922710b062b985b30a5e2d341608729118e1e64350861188121842616c3a91853003459b4c25801a2c0a60dc3dd159d30663168b7c8b5f14bc2d742c196722d345978b050b660b048b28af2982b1b54606481d903a280a609cb2f103a296a606c6af0dd915ce2c48572981320e43764c0796ca1a9c3c888dd10f21404204840b22722efa1bdc37b00f91e66271912729f11d4607f8c168b5f2ce458a858b15a2259c1d483cb079a2d3443f8b411212235c80385af0f0a13ac0f7879915424ffc3a88a228b5f235c85a88dd10f22c545a687291672162c2d38b2f09c653942d7850115e62c14204898098071a844634bfd81fe0c625fdc59724fa24244ec46618e924ce2189d12d0e6a1ab418993510cc12fe635089d897ef00848d6431384061cd489c831323c1134e32c84d3129d09968ac826497eb0f040ac4bd9a64a2ce2237c46f09552b6e0238ada88df11bca4e42a58bbe3c0214dc29b054a1a724c2d45f17b23abc0be8df08d331a1c34c84a887af0f5c8fe898497e311b48ac4beba25a4e4c0ab8155073a1d625f4c0f125112f9e82e8b3497cb251c1ac49078e2e241a07ac71901e9091e2ca824691f715f447d4be3a8ba5192158c131056123e617688f890df16fc4374be18b8e478a2f3c5d70bcd2d6e07b8b5a97bf1db49bf442b8d3210aa32bc6090cad2f76369918297b71514971488988ea22224a1c3e712851d0e3c3874280d34f940348d7702fe36225e0cbc119f52f660c081851b052f4e5e38158903344c455043d996f216fc40c40fba4ce189a06ac0fb01aa0f645684bd19eb251ec76446618e6a19843b84bcfa3be4e342964bcd966a41ec1f64bcb8996192c8ae4bc78f0e48d25d5ccf702de37d22b9c57317792ea6669816f1ac12e1e19a83331cf9258e2db8bbc91573b8478481711c29122e2458fd71aba12347e34239a556440c9c187d908da08e2388c60b0c121a5434688aa8927034c388448b892635442458d568927123c2498fc2856f1a0c34582b681a72e1c4b140c581a603146f64b9d87420fca3d9c0310f652e661ed81de837300840dc88da972b03ac9444995932a3f2a5c9c3cd079609f41954b8f8046106202bc05707952e362598dc6935326a45c6816702c626446684b8da8b2516c49b49a9a8aa51924cac4b91bd525de4ca89a902c225da5c3c48f091634325bbc3b1076a277a4bbccff02fa337a17bc6930d060a0c4bb82f696e30bcc0154b5b810a0e740aa4ab995723ba25abc19f266d15862b092bd05051e6e399879a968b037c10a4b1d84ee50e256fc223239d2b6e06d821495b305fc0c18d7a86270c4c8e74ad582aa03e47f849c1a7f220cc0ab891d13812b4e73881891b2d2ae66a181611c952ade5228a4b14820b8c52b4ab5a816422a035c68b00d512be257802308e647fa4a9c953055a038a556d02703760caa4d6ca6d13592a9e7ab8ec703023a02516ca2d1add2a26342869509490f6e19483db0649164e1cc83cc8b1b24fc19445878b0e2ba45ab8ae28b0f161c59b85931615161e2c3858d1625261e149898693fb110c4fe93a702fa376a4c9c041132501ee03d8a88951701d40388556951301dc2ab48138ad2169a22dc45b07fe4eb213cc27910252a0e707816d1a1d29f60cf8ac694db33d469f81611c8d25de34186930d1a25dc1414a659a0205847004a5f875a0eec567426b84d609ec34e4a438d12486251fc6832aad28d65218a35147e339c0b98e129487290c0b3816302d633c2521cd3b02ca05a46754a3f82e243c46884a359a12)) (q (ReplayFast.packedGroup 6 0x116426543eb87d637ca37ac835175e173c5bf445b88b62b4ca8446f38eee1dcc39a92ca87d70fac27c84fb1c791aa67268fa684a7094c790892d1ea91a9e148828d1b551a6638983588cc3368c73c817d1d79195645581631cc118fe30d81cf2af118f617783fa84b307e41ae425780a24b0a129c2531a4a0964789425384ae094c68d45ef8e521c9c3958a6a8bd31aa45fc45e59f1605a476b45b78e66499a2d6c9d9081627321dcc3b9160e14dc58f4577a5320ec44df454184aa3ae2029d56700a50ef639d8b910a6a14c45d143b98a6a14c4588405382f2014c2a0837d966e0ef44eb405380a60df40a8815302f2502c01583b90a2e150658c8b39166e17441d98fa48a2f2cdc1dd8a5087730bcc49d43b7848644221bec179076e0df459c8b190ba23e921dbc179166e0ece2cb8b0a86fb2cdc1da8ac682f305e4782437b86fa0dea1b3c7d113be0edc52c433996ee272c1de8ace847b08f401541798bae05e20adc785217d014e029815b12b63e920adc3670672056c1d9906522362c645928b39166e2ba44eb917109d21d2c1dc88930f92294444088ef00a2494c28b8a97166621f41e883e1283228621d9c3670672014c0ad914920ca0ecc2a08ccd16322c9459c8b3715d22bec8b884e90e961e2c449830522220f4416c91f487671acc48391f507a21acc58c8b251672245c45c8a190d860b342448b3286cf014c47f8fd90bde3c2219cc05302b6452431e85411fb23c246668fa50bde2bec58c8b2516722cdc648846b0d921d2c274878d0f1622544498305113644441e8822b2439014e029863f0f1e0d9c0bcc5e50bd23c1a0adc179159e056c0bc857706720eca1b3c5b70b5a2ed219ccb2d16420ce483283ad06ce494c52c44d38cc6134a2bbc15b02f215da2d6c5ad12c518fe2f285e91db915de2bc8b2c86cf23541b38a9e82f3056c0bc87b915a105e60bc83b507673e842f78ede82f315dc3dc8b2e82b741941d9817916322c945638b3900a6494c5ec815a82f30ecc0298c9f22922c645928ac716722cdc528911b0e9613a416e872b0e0a20dc3e481790f210ece832863f24a6014c31f914916322c945638b39166e446c54b8bd909d21d2c3c583b305be11744eb87ab10fe23ac92c91048c7f2cdc56383af14a118be7288f7305fe3c9a308cd99031239ca306c6b321450e6e369839b22c916be3ec80a9011213222c4c6991072523a2c3ca651ce115ce5168d9689a3028410a44cd8bc60a92263c6cf08cb0dbc23244bd8d1a1a1431786e6807b0bb401e835888c3053c86a403d829e0e046458c67123200f222dc45b02fe05f46eb445b9d46060c6c143f193e2380a1c7c6d309990dbe22f86ee86a32a3c1b18a48842b1ac4604403b80761c540e182148583265c4d3840b12e5085601d82c1042a001c34687170c0e1a1430687090a961b9c3b68cfd02be0cac23083c6842b0b0401d836f0582152401d93590d1a1a5434287090a96169410a8c0c863f1eb402e42c18582252416085490076152c1d493590d1a181c342831f0dce191c5858b371662079457442c1a1820d4439b85490a960b0401d8745052f0a5c91c435185823b442d5803b0a924d642a5831f8d2a1a143849239042b4bf410a42c18b4e00ec2a4935900021a3430387ad00ba1ee45898b3f08162a24578403b8a96152401d835109d60b04399838f178e0c7a1c7ced104690c7e160873306a200ec35787590f0a0f1c18682eb063e1dc2160c2c10076152c2a4838f06a20fc42758885079d0fc62a4854b00760b041e6838f929208d21a8c2c10a5e05641a88733078218042b885a5071e43045858b79164a294457d873101fe11ac1f8435185822c2c1608949007615242a5823521820b04592852f058230b41a8439ba7a6131a1a8c3a917722f0c2b989fb09c615f43948b7f2322237443c8501081244e45df840b16ca169c4c042c18076152c160878706a21ccc1e086af08b655cc3ac91b105e60bd41cd87710dc61a7423e847b1da200aa22dc2c106a218042d2803b0e661abc1e183c10f0e0c1c9fc8833178e2fac49493dd094212a4371845a86a30b0401d854b0a920d4427588851da2118e11a83ce86a300ec16080550b4e152c2a492f308c60d441e7446385a608d44b0846286a3014456d83511309118e024898487e3138cab6438f8f0e4f6431f839b125d0d463c3854b0a3e03ea160d0c10076152c2a482c10e660d4416982d526f22faa1a8c03b05821ccc357878102b21d641e3830d05d6458c18fc6e32ae10c4e16782d100f90b062a4854b007616bc1e682350f72257a14bc3cd046b0b4c16a807c8077430401d422d8d420a5a01dc03b161608b4160873309d62f1c160822d0d5e1ccc11a803b075243145608af50fae254450a422d80762c2c01d86f3162900ee16084eb0a9200ec357873322f608d41168351110a0f0c18990c514f61dec5158ae915f6286452889d7063e2cc21a8c22d058200ec3578733046a1d6416c848907520d445998ac70cc22bea1a8cb39045b0b0401d873309d62f1c116431f88c62042116c03b0d5e431406a82c1007608b43578733046a1f5c0d2819f1ddd08d63c286d309422faa116c7330eb245ec1f983f506a207bc45a86d5078e4e2402788c2807700ec16084eb0f0a0ea459c8b370e5208b42c38ae92ab21a9c57d87910ba6) (ReplayFast.packedGroup 6 0x30142f988f70d1a1eb402e85450e22000420486950d0a12a424185a903461d142a6854f052d30162fe87090ee6052c34686851809314e18a8282988f062c61c4c45988a15342a7868d0e2a1a143848c4722de20cc5a286ec987705f461d4c478d1a20149af93f48eeb1dd46294c27808601046134c458e121dcc1a785fc98571c24611d37b289e1dca602cc930dd92f36078850684e709cc96d41058032018c082408381be020c73b440d9ac205b466941378d1a1a14373914326aa2f32095c12b188a04b4611412b825604dc61541ad8da21f6a080c101035a1032221c4b508852f5658082e3157d2ea693f83cc90771b8c807444b889e112a163c213058e20ec1b44449889220fa544c00108122a249fa4a438f0e52e251fca3f04fe290c83e81da8ae71e54852448389062f54623816d1809086e10d8358888f4cfc223445b82ca22bc0c181891756116a0b2c57302ca2ea2641cecf066e3b123edc6ef0fb61bb263ec7610276396263dc6ed0dde31e63678666841b084c1068f1698ef18243c2847725153036075850687373f9c236907307351dbe2958c0d0a4e01343b78502881f112420784dc856f0adc8a54c759ca20584777453f889e440429f4c739442288c3dc8a18836706cc0fe4c718daa0c4c3764b3f967e0cea637c5db17cd31ae1cc83c698d3151492b409b8e66026c01d877298cb404c94b8e2a98c709148794c618dde1bb422c86cf086d317e54883e1142931765a48a5906c62a7a61fc7a90675283e61f8a0f1d1e0cdc79d481f9c7e34dc0b08eda901b203440f4c5b957217c42ef8eee98a33f942944c4f82c2356a626c5451fd1312601d8fe898871a2c8a04c418da6201c37648139026149a61ec0df187930fe5078335066639ea61ec08328812e1e31d9220937326e45c38e8a986f38b4694816f1ed130d6730816d1ab905960b4816519a1135624684d4986700c40178ce8967f1d043a68a9c8db72cfca1f86da867b37e4711833d1c5d2fbe5f78e388db71b6c76641b9851a06e2618c3331cfd30660998c18985f348471281611d8530b63c3950e985335440b08e56983f3acc75f82071d69306e0b08dfc983304b46fd487f8d2a21fa603cc0714a1305e7c2880f182d305601589331ff524d6295804d1269303638585268eaf28143ab8a1e932b1af435d93f48563265425984b71bc904e6158813918292fe62278c0c95af2fe47344997932e2b5a60aced3026604dc708444b888a112c7de4c13806200d472b4c0d88963e3a604c041007e35ea603c3ad158d2ff622784491f2126be4d78e668db71b6c7034bf99bf6058467c45419a12150476341b9852236a20d9c1b303712de65bc89e0906f088c0eb4589906e162232ac6551f492fbe76a81611a612a1e5668363150d0d461a88b00822f042c0849297022d14fe227853e97d73e8c2898e9a8107037c04184a28a6b05149bb43538a6a02741a94be58f76295a5eecb05084a2d1a532ca651699110e22191f097872b8c04e89d08aef4a642bb8a44977f05b47d14a5f8da611b43c092ed000e09e48b2451594be29141da8a588a1f143c28a8e96871f011c026838e977313a42718b069747292c588836315212dfe4df80ff13a12b6e56d8a1096f3271c1f089ba96ef38e4698816f1f052d965ac85c70b87170c57b4b5d900a2a2c2fe479f8f3e1c34a804b59a3c62be25a9c6af0da609a485386e6967f34a49f48ecc966f2f5c51a4afd873222ba56dcaf307c22a32569c6d30fb2386c2d74a7b805210e23a9ca4f152a0d8c595438d8ea60e32532ca2107c22a7a516c6b109550ec61d889d4939f2bd452489cf15c2407c57e40578e66015a515c2e5065527ee9cb84ca939701444e549f1924e17f24efc5970b322b8a4e5c37b0ee526ce3db8b2a93572b443db8acc934f07945a0499797062dbc1718aa8931b1edc577497d8f6e2c7a4b9cb0512c71edc5804951944624f63db8a1e92773e6c7cc85111d2524de92980c7231d220e212809e8e9f1ca43958a4a813f1d3c04f8883256124be7f3907317b924b632c877683831b548aa81c08e0323ac47495250e01086e10d835e824711f423d81230055015e02b879a92331cd496340898112129248bc245267923fe2468ce4898f131c37648f798ae307c0b08bee8df31be47b547d5926e1f54689816319e5235606f82732381230e12482f3037d22e668b848d1e3922a67b988a91d4922ae014938491530cdc7a2429385220a4c797489ba632431243fc7850d121a44238944090d3255c5f248658d5e44ca41bc001081225f240ec031005e33aa29bc22103ad14d629a8536835f33ac0d78d168a6f2d4c29b8b5c84031394100431b86360e222edc5db1039097e12f823b2689176e49e85da903b24f478385df1dfd19761118b988cb7197432d807c902306d48d246fd8da6194c4d544c989921bf461744c98da61324617865313650116022803f1bcd1f9632992208fc728fc13f88cb0d661f8c3f290630366329ca1247f9898a4dd426547c585de0d623d7c7730e1a0d6a3c7c12f026a04ec6fc478d85ca0ca23c5c3dd15791dc614d83f48e773d5c6e7828f1e7d1cde146820905851c9e3b4871a8bd728fc3f145db8bd6176c78140a7814e09cc01093dc8a6b14d42988b588e2f26446b847139a26263467247059bb23a940be8eee8dfb))) (q (q (ReplayFast.packedGroup 6 0x2f4a2e1c59b259615a40a983bd080e4c1449c458d8f1216342d4847f23b116362fe912d0dde013c175c3a105d5129e6148c2683ff07fc9e543838c162a3a0ffc5c316b106ee12e81bb0052009427a88e6809f17f42a7854d0a8a1e2402784c10b9a454c009947d0871013e027859b02b1013e2fe85450a9e15340278313046a1e2490a909f09b1013e2fe854f21820fcc896896d18161bbc3b6866518861e242d490c1225a15c41c193a103fe0f2c253804f05d507fea3e876d03fe553c042858c83ff16a4a3e81ff05d715a447341ff8e320bac49f808503fd0e0e96586470f120f3419c85e90cba0f6c3a787910706269c8988c168b874f2c5f085c28707292c560838313a1311614d86ec987b394c9738328923b1ab432d86e680ff247403f802a98770f7462c4c399f6e3eac27e8e5080df1ca416e83af0f2201bc46b867f2a8d30b61f28a10926724cc4424c2b85b64892610d4fd16192fae3a092829767422c9fc94228d8f2c545978af314b61b1c4f04b8385ba03fc61049018786240256ec3c127f22b72480d3f90d7a08fca1e8901116301cc10f88b095bb407442c4aaf8ad624ee84580928a1f24ec2878bea86db044c54f42c984260b241b649978f6e2a745808b1f0226174c2a48d0302c2380a171cb83132e173c5578b9105c62b725c1cbb30b9e2e0a614c5d10ba62bda186c0510ee60c343ac4c279646173c58249a7934e2bca347c6dd0d1e1f52119c23315e50ade6148ef88003000415b40838002020a41dc0011075290e0008a42873700041cd4c1d800230b2602c00122b930060008c3c8a6b000429a4937800224da432c00110c91c9e00087268ee300043b843b780020eda5ffc001221109ae000826a82b700040ad460d8002183212bc00104ad16de00085b697e70004ab8429b80020a6a5e9c00117a52f1e0008bc681f7000407d4bd980024e1a13cc00104f12e4e00094e682430004090496f800225ba18ec001063910ae000842a8533000414c429d80020a72284c0010a11039600080e4971300046424275800209d2005c00100151f3e00087ce83df00040f740c78002031a5b9c00119012d9600093d28eb300043ac44cf8002133a313c0010c4d18ae000862a8cdb00043364a9b800252e254ac00122952a260009572894300042504a1780024f4246cc00111b1280600090d893fb000481b49fb80024ffa4f9c0012155266600093d8910b0004442498780024e4a187c001061d25e6000938092db000482a495380024c3a4a1c001189524ae00089f2920f000477848f780023b9a438c00110e1128e00084a291cf000481f48c98002499a45dc00122652046000902c81db000407647bf8002239a3bac00120851a76000869c8e37000438d474587be2a8201dc03b20f2234a38bc3e514411c06380901a8e2b0f5465647118d161a4c3734709884a3bf2355c18d1ccd0f8650b83e115291a5e04e86aa8d2b2bd450a851916291a3e0c68ad68907120c36e46858212042c01386848d1b11dca49468580f2105233ac9991641192e4aa87d28c172a4c54a8891153518261cc8dce8c0f172c90445d795de27745888b3d013a102c6a845c187ca287a2bccb6917922804542901f1749152619881130aaa39ca299c71728a5140e156835a84cb000406d82648907120c3ea44d9879a0ce45f144d1962203fc52b44cd88ee533225ec355191e0fd2256c00127b5121e10e8aac8907061c0c7840d881a36321f8c3f11c2911762e883e315250c66403831885670acc1fa444798ea35221dec0010ad22f1a1cbc70d0ee50dae1f18a04863f102c016431998ee27ea17bcc4d1891070612281c0859717541de409b98d2026a161c5d709990b0616a84d0853f1acc483426784ce204214bc05b13f907fe34782f683870a7c4a941a983c2261a019c033119104de33a845c82571c2c28140d789e6250a02cc5c112f100ee2e781fe806b15e41cb401187ba25b2007c5790631000691c80110002003c8304001a472004434687ad000204da008c01100021a34342923922861b9a008c5fd2472324c007c00100f212f2003c54500750006000829703490006003937b0002102402c8c97000e0a5c3aa80350e2a1a5c34286090c16004401d81c30a92152c241836b001e14b421b864b2206035c3ec89a305160b2c12782051de64df4613822102561efc161892b1175004600382970d1a1c4400888f7106a0c7a02ec3991725004600382970d1a1eb4008805c80b330ac003868d0f5a017414b8059090623dc01d871110690166003868d0f5a017422f82970e2a1c2400881c30a962d1491c40118e224aac41a8c0118ae0dac61d40078e121dcca2787090ee6001c02c807500c200448ad4059852e06a2003c29700021a5438a80590ade111c3ba836b1512149c0038055183a333c62a8c3909fa17742888b8880b3016424182970002102434686950c0e1a149aa84a90b56169416080070e8a1eb41e3925317b20fcc2434059852e1c54304860b06d6149c02c939722b5016638a836b0a4e4d5400084090d1a1a5426c84c50a664aac5b98059180206045f94297852e4dec6024297988a000420486950e2a1a1414b856f095a111c5b28545092e1c4415393bf199e136c6238bfe96cb17d414bcc450d1a30142a285f30f5a1c4402e88f7052e16745b24297988a) (ReplayFast.packedGroup 6 0x303c0ae8a2d04064edc3778c0f02ba28b406f82d307fd09ce06f827287ff249c2fa43ef80c6019403388d484071bbc607815d145a1ac425285ff0a9e15341f78065003a50c446a820287df1bbc0ae85ff0a9e153411a8c0f145a1ac425280df124e087c8af82d58832008c98341c994ce29dc4638a6e82bb1bbc0ae840f05aa1ddc81985fc82bb15342a785450a5e166c35886e70daa1bbc52e81c90a1a4f340ae83ff03fe0fbc11a865087df2674487898f07de26c21ffc5f3106601120aec5f314ba15142a6859b0d621b9c36a86ef039220e40ae804500ca0074030810508320b5c1018271061d05769bd8a5d039215142cd93cd0d621b9c36a81ff0be615342a786ef061e481c5aa8833088e08d40ae8ba914c90c3e0ff87d482bb15342a785450dde1ac4373859b225a08943b591d510720c3c011802707fe1c6c220837f05da0572220c88502b90c3e9d6841908820c3c07c84f4888314dc1bf802509ea18f2207c6ef0d621b9c36a85fd1ffa46121eac3e307aa2b421fcc94322310fbe25880b1084a427c6f784571bcd03b6076894c87af3c2c5ec43bd87863fe448041378092451a092c1370e0103ce09280f318790c8e8c585a123b21ce442a94370dde1b3c19143938d9e44ec4ae86e887071abc3c0918b1ff216848ec873916e62152120c5d10ba6279a11ec17302d65142103c241047904c686080210bf9032e62182b880b71edc58840218f120114103802100b6032c5aa83bd0b362a2c0988b5d23761f5417084a6826301ec09883bf20de0a5a098c07b15160b5c1e786ef272a0e6482b40cb8f0e480406b93c104ae0f3a02dc0210f0e1e242d48649040e0114545805b017a032c5aa927517c60eec12b80d10851032e2d4807b01960efc837813102860a5e1cc927e8263155c1c1827706dd032e03d8a8b05ae0f3c377836f272a155c0a1920720ad016e3c387890b5219240ff86b1090201ec54583310baa0a2c36a920109fe0f9c9e08b89111a47648638c01114a0f3c9bd8b550262126c22f93950cce0be40659457134a183c14b8977056e016c26e840f10da0fe43ef8efd1aa6266c6f34021808a05642cd8b5528fa0e4c1de802107ea03545ae86dc8043011410381590b362d54a3e8393077a01ec54587890daa480426c802120de15ac0459189085a251ca4c88a4804301ec54582e506520cb40a79395262a2474377801303b2008486e43938f0a01ec3c483cd07961acc9009479098e18ac17083f501aa129c3824369933e0b5a171d31109961b64452413197e246ec8c484ff02610a5e4c980cb13fe20fc1b48441107a0a5c4bb42078bfa0b8c02286d700f62a2c90a87890da21ec4103839307ae42dc16b86b30ad61dd21ebc3ef24020a8c26c43938da21e0c03d86d7040e020c3d8939b242a1e242d486b10c920e0c45d814928ae056490388870ea60d442e487d485c717f4022852f07260b8c1dec785018d0b8e02285fd05c648542978a8b0726166c5ae856b077a46ec170899706750ef69008a950d5a53fc19d87b7163e17442eb42e3a42a14bc54583930b364dec5ae83f3077a48041eb91bb0e0a0b844cb82e2877b0fcc3c483cd0dba1f5422e833a872715c419d89b30f6e2a744208b1e87074fcc2ab883908be431a103c36f035902d605a8b2f0ba22c5a0fbc78706ea07da102c9a124fd07de176805107260ef43ad8bd901d218fa0f8c569110904c645287f8808b17f42a780450ca607dc1c9854507921bbc0f8854d12c2201c36790c70d6604c43458789079e0e0c96c41f7808a017c00a86530bfa15142a6854f07921bbc35981f7062613dc0fd8807115504c6022805f0d9e194c86380150f1217f42d4854507921bbc35984f705c251f49c241218da626d2027c70d06ad011602785fd2182153c2a685450eaa051c896878912da04842d484810d621924638845703fe100c84f815905da011493a83fa808b1e2411a8159008a0ef4231916b0fa24fe47918dcf1f3e39147708f9b019204c42218205040e07f479f4403a25a1bbc33287670eda2f6427283f505d749d446441218bfa153c896804f0a9a15142cd812106260bac17690e1080644e48ef83fa8807115ca7f8153155e49ac2b488c9080e1dac1c18868877b0bb4028837509862f641ad4383846a50e4896896d21821e2425387d5046a164a175c54f0a9a08d418990c10a8a51f445280130f120ce41e683f501aa129c7c64121a25a25b486086ef0cca1d9c3b6894f17b203044d2812109ca0bac1fa41218dde1db419890c10eaa04840ddc3e724fd0486900828b0f321e24a3e83cd067222942168aa7094e39647b540b58b961714591404f8bfa153c2a68789016a0c4c11a804f098243848a9404f8bfa153c2a680b5046a013c09087890b521ac42a2854d27f206ec86392752116194441c8419040622149ee41bba25a1b8c3b384a1130e055a090c5fd0a8a153c2a680b5046a0c4c0279215213e15a43c48885079e1f445f140b5809e17f4860854f0a9a151489687890dde1e6460587670eda253c090896d0b1a06ec36985cd15a610b48b28f7522a602d48268403077a0b9c4a587d1182e283c5bc8adb15222a6480f8a408377153c89686ef12da15143b38121129e1db4332864718161e6486084570b8616a40dd81ff0706182c44387d5141e02841b3460ba4ea)) (q (ReplayFast.packedGroup 6 0x3ee47a5828d1ebd0d7e0c28d6486af1cc4a6e434d8d9635ca1a4c14b06fd0cfe23b82e10da62d94316431f8fc228d2180cef91bc605f475442d18f162bca15cc0d901c21b4c03980750fb610cc31c429d81162f8a135c0070619049639884e30e9a0b6c0924265983a2fca10ac0d70b6d080e2b4815683a74bb43578659229e18948b1800706f2154a0e0c0f1240906e64a9835e832b11645c3863b14f505763b98fe30ab904de3878d84825715442ed408f8d5e2a5201ac035011e1bec38187c90efe19fc33b884a818722844498879119e0c0445f40a191723c7a02ec54500ba1ddc35c814b19261bba035c3f708fe0ae202ec1d32182151401086470ca61994331806b00ba2f6ca6c84eb0142107c21b890301e2008c01485710b3a17f49c8954502aa066409f9205110a232464982ed0e3a1da45cd922106ae268451f80690fa217a43c888df21ce2bb44628af280d32da45b38b51144a1d243fd405d80d60084573806b0042074c331841d00ba194c2a2912d018604ac39986af18d217f425688bd206609a406c86ed00d23ccc36a84ef0a464ecc09b8b4f0b8e30b4421413795c2171c220410186ee046462840c380424304579806b8042198c02e86650ca643042a2912d018604dc63485fd117a09a4080925300d6056448086c680d744b4331805d026e1ccc3008c690a8a17f40348653117a09a4799810d09be1abc37686d5033215c4061806b03a605742e583e514360cfc50a415d88ce159444c87fd0b9606520a0d063191d04de061812b804216a448140fb8bde1e42061c02103a6198c20e805d0cca194c32390c10a8a44b45ed94d909d603c40508437004600a4a0581550ae216742fe8c111266066409f93bf2a7a48140ed80fb19262e6c176876918861f941ab89a12a9e030c095813713b2351c45388530fe62374187817517f603fc4e1413786ce04dc2bc809d03ca23f453f41378ba6273a095c12b026e29bc25f8b9e826f174c57a412b93de174c4f240c388aa030c4f689bd0fa21cea061c36712610286a6c805d0d720b8409f80d9129d01ae2a2802100d61ccc40b406b8042074c331841d00ba199432990c10a8a44b43b985f500d213bc27686b9124a200c09585a901b21abc13486ed1e6610dc08086d5069a01ac05085d315f102865dd8b7d063e2e5a035c06b16fa11045cb406b80d62db428c8a3080d7110461c83e5145101a62a2871b0a4e05041a4862680bb151409b4021804217f4034802100ba057433186650a1a44b4324810080d30084860806b00ba057433186650cb2191c28686b1279a44b4034859b093a127c49594070bfa10ec0ff93f9172a05649db9275152a221401383f703b650141d482d118721a52034c0210be9009e371826a804301ac02e815d0cc6199432c850d0d624f34896854f0ece1db41fc89a3004211c42b6859b27321f9c26992fb0046009c01488e70142037c9bd8b5b02aa097467e81c107b60e841b38a0f00d2290450281b9101d0086035815d0cca198c2a787670a8a4304323850d279a20cc9d18b4522ca17ec010867480d701740ae86630cca196428693cd225a21542cd8203018643042fe82650c92040403581451006324c013939904290406799829d027e04748da855c80d7198c33286590c8e0ffc948912d0c9207fc286843b251e0fdc240806b042a038445e82d7072e05641d383a904e20b447288ea51f6e3eac31781011f5d0b46168839b07de30941f043ef945e0f7c554439b98be2dba168c1ff08822c2462f8b9111222e82132c15d0cb2080c2fe801d00c64e6464982148187430436a91d905a2080c0ae85fd01861dbc09b813f129d030e0ae865910aa185480b82030bfa1b548ec82d10b36017433186650eaa143435893cd090244b42ea843b03fe099464990332522049c0a2830f01860f341e78245155a0e6415f40c39f46143c69e8f9f1b9e030c29f430f87520f6c1b3420382ba196442a859b0a1a44b42a287670be6031c860892f0c160c3a02ed0c1040601740ae86630cca196428686b1225a0fbc4f885fd00e215143b3876d018e0e6c42a8bd90b3631c40ff84e50807481c3ea43ef840601740ae86630cca196428683ef0b3617cc201807d06ee04fc3d78397081e4fe40f4440fa3b2085436a939900524882201c3ef0b3601740ae865901c208541ffd08b27310fbe02e815d0cc61964358846e8407080c03180610341080e025801d009201740ae86590d620fbc101835b10aa4e643b382ed0b3616221f7c15d0eda17f202ec05d0bfa0fbc0258019003a01240ae86590a8a4e54a18835b0eba0bb4a4f43ef80ba17ec0ae805d0cca27c42fe854500e2037c8ec86d10daa14342cd840280bb057433186650a1a4f3489680dd07fe0fbc207892700fa0ddc4e58535027e0e5c1ac87af00ba06ca220c02d111e13f47e7440f87fe0fbc8ec815d0cb2007420785f3273250da207c04d0032005c00d801d00920ffc1f78c4301ba057432c93cd24a6080c99d87690bea166c46d87eb079613d446443ff81ba44b430a87be87df057433186650a1a0fbc492804900360ffc2a2939512ae07a486082ed07e90ffe0ae83ef0dc644b43b98ffd04d610ac2fa43ef82ba1b8c8968767010617d2101c04900961eba0aec6b10dde303c0ae8a2d094a080c033801d08320fbc39a93ac8407) (q (ReplayFast.packedGroup 6 0x50c307855b047e26640d582cd05a6088c1ec81a503920f0c93893f917ae1f5432a83ed211602140ed808300560ffc36780f12a02366c2ed83f723660d6a0e4c55b07b22c5421481c884471e1c0a1823f13322c542bf860f0e5a156c1de8429169a1a843c888d7216a088ca268a6684471a842bf879111c21fcc46e887909c603fc13441ab8c1e156c0d586ef044607420d5c55b03560ef40a18787047e26643588281075212542e48b04892b2c540e4cb4d18062c120d5c787028608fc4cc81a50356421c5eb81c88357156c30781ab03a34fe40ed41ab834a1e1c0a1823f1332156c1ec8b1503a2072493883ed243e296c07f81aa8393156c1ec8b150afe169c0e483a90ca9072658a857f0ab6398439e90810d420722228c0ff001d09a628281750a5e06642fe406f8afa01ba108c55b02b1050e58a8af30816050c31b81c7912621e40d8c4e30afe157a0a1ca6114de050c6a394e3113d050e5308a6f02862254a2241438c8e183c537872d0d4615ec2058467123e248c89a885f200a1254a528211019e11440e3814310021f340d894e310ed071e53786a310be180c30b86c110a223ec54241b189c615ec20588bf026a14020a1c1b111e6071a08cd2ef007b16242c681190b1a162401e941d0b861abc58483bd02862b8c5258b11177227443928b8b185622543e48a91226a217c47786972506102450a86d509fe1b9c9fc8b0f106e45b461041438b420e0c19186d50ada17ea01ec5890b1a00f408cc87b161500f62e185890b1a1abc8608b09077a00f41c08ba302321b5404783832a762b8c2c18143215e3dfc7ba8d31091a3de20a1caaf1f0504665d1838118be0fdc7b9403d8b8616240a1803d0daa023c1c1893a807b0ef42e18589161200f42fd856d06462b8c94985831786357201ec1170b12170c1de85a1023217f49fa84030faa00f43c9851f119104663c086af0b860ef42c48143022e168413486cf0be615b43778521034201e408c8f328a430ef42c4807500e64b54333873905734fe45054269972615e43ea8aaf1839050e17683bd0d5e1e0413481430da619242d785290b8a2d4c50b82b91916132c2fe84030a420d622e2c78127821e4c4c389c08b8716342e58b088b134bb439985890b33017430545898b1a18042d28b0b0f020694324819f25da0ea423c8b09161e2bd430387490ff64fe41f18a150b122a422c6d0c11629162604780670b6d15e6376856da8de324a2b2c23f287a4fe445881da8ac707144e841258b9604922accc351f4914fe6ad8bbf1cbd14d639187250e4229aa294d29718da17f2065c65304ba032a113c6af10ca1bb20a1c6af04d242bc113865f0bea050c810416382a6058a0b2cafd02ca063c3b2452387ba2b32286cc11018e042c084852900f246d227bc17117c513d64c3850689db16740ac44e5a482158c2338ae2850f3bec10b828689bb36542ec8d9889b34f04a7883ce861b1abc9768007061a54b2219c15309e2058a0a1c4330285135ea6b918e881f218c4c04017802e103a1ffc01707fd0de600b83788203005c0804215802e0852103c017040d01fe00b807e89a7005c49944c7802e31c2098c0170261011600b8044898b005c60a44c3802e196a1bdc01706f5014e00b80528627005c1894235802e08d2231c01708c5130600b85cc853f005c14f44b5802e1a0224ec0170fd9116e00b894e88af005c3364411802e10421c7c017128d0a2600b89448347005c4bd40d7802e035a0bec01711b1058e00b8938820b005c26b407d802e0a22033c0171251019600b892080c7005c45e4061802e246a015c0170055013600b807c80930e8c4fe4047808e26dc6414047935e39aa00dc44717de0cd4618401780c2242c00b4019818e0ca200bc8330036005c2b885910b2e16640238b0b12d6006451640478036005c2cc859708e225aa00cc06110fe245403180670b3643dc01085f6802f019400d8047009226142b5838f0346115c0828533093a006400b8155009a011c02481370dd612d40be81630c11115e2df85d31305068e030804d002e166c052810508b6174c0d18bdb08ad116e00c801702aa011c02487130a661f540b0839925f1115e3db898a820f3c1c6278e5e80cb43044b3404b8302363a00dc95f0032006c00b8154803b1b4434e401ba5de018c030806500ce012c419801b122a47042cf83c30f3d006e419804b00c60064083806103421e0400d801d008e0124032806711a2075c22b845b0ad615a42ce859f082a120ca7e839d073e1bbc32b866711ce176c4a4404b80960e64976404b80c6012c024806507121304176835a8983018c03081a108fe1abc3c08061002e20cc1d1839913fa1a74052856b166d0a6e14d83f6896b011c02487050e0e1baa22bc06100ca245c22b82d6893b1ee44c144598daa032a22bc04b008e1b5415f44558a2637ba221cdad096a3d22207c15302a211dc3c286d30d5a1a74124807e87ff03dc5b8815485630ac476c43ef931a2bca1f0c7b71679016e02d8b14873739b40c281811afd08762e985c91779050e36c909b24c2191410e845f0286151c03e84cb098a036c3cc414387364f140a1926121ca15621cdd2610736194c2ac439b8a3e1c2c36c88a31b3e131491986890f5a45f4832437f9b6e12d47ae437980a224fc38d4363949a2a4c1b18b1e86ef) (ReplayFast.packedGroup 6 0x1cc0a58201265a2414486889a80772c8c5828aa1168e00ec58a4201a25a1bbc32983470e4e0d2c44d85691a8107de2b8860103ee2c4c01089de81df1dec3a680ef203507de01085710c0229d20d4c3050a9e07dc0d4805d0dde1d9c3058305156a1bbc329805d272e430400984a683530c1424981a90bf6153c2608481234201745aa854d046a1acc244843b21820c143008021033254f4a0586ef0f32310caa9947f272a15bc10b848b0e320d6c571806907ee165c10f83770562281a0d4c497060a153c0d481f7992617ea0d4c54f08b644b44b6805d0ece0f5c32c8021259619943299395094a124c86083050c0215343cc856f0bf61c640cc953d01b21bf42458b77079a0f3c2c98ae300d207dc10085971e9637c40d48fb8894b0c142a6854f06261bbc22d84c70c0217ec06c85932631124e02e8493092f153c3778c93087d124e3b3860a89031b5433e935f08b510fe2fd8305812e09362ce92ed0e66166204bc0210be601141268305012e2bc2126c0452182017459085d11699025e02e85f3008a43042a6854f0a5e130411a86b318161bbc2448647049a2c8458984e1012e2f142c08b80849b2e945da824d17910c162a780210b524dec2f980450a9a4fd4860912d0faa15a42c98447060a1bbc189846304ae2992182c767178e0f3202ccb4d16422cb4581874b09d2016466a8305083e069c38b438387ea0fcc370949906b60e0c4da441b826217ea1c1c2ad26a50a969768007229e180439986af0f020a9452f9016854b1b4c2d2952b08ee222434e8c1d130e081c1e340a3870645ac95680a281a7034c571957d0c3200f40ac40d38902106ca9e84a501a61af424b85fb17ce163c1528f088837034c35e84a50f3a0f0c240865f28fa106c21f81a5092510fe21f84a50902034c35e865f0f3a0f0ca3e841b092510fe06986bd0f2e1c2c3ce83c302b22fdc9d5942f269217d42b78065087d129606986bd092e0bfc0cf8be685ff06642fd40d38902034c0cc82ff0c324fd459b42ff89024fd417f80d30332129419981870ec91296069819f0c321e042528be70e662a6a252c1990c324a5c2fc42ff8c320f1a069c2ff0b2a163c25284bf161617e417f8481094a12fc32f94ff27ea034a25fc6190cbe4eac0ef81a509024a4c04e85830b2a2c243b18a4b161a2c540e284bf18d6256468c44a585fe16544e842ff85fe197c0d286010d5e12940d0814d0be90bfe17f809d0c322f5c5bf8e1285ff197c24086010d5e02ac68893ab0cbe180435784a50c3231b467881df1a3a06840a5814d1a5e35643b082ff14ad129603a807301c231ea055d439015654ec377807500e631e224ac55102f1031e063925288d74b2c377445380a225e43c64445a4a6031c3e540bd817a1b4c40844199e8a3d641478dd8867f13c4203430d80ba0c3219ec785067d0cde4d98b2c86672bf451a4303a25a2fca01ac5b1006909d629a85748087010c39b425f84ea097a0d4c0ad03510b5689687ce8543022c2844279a03a54fc1ed426f867a09bc71383371bf909be19a83331bed087e4dc821e84db12742fa4111820604440b68d4919ba062c67d425b831a063c6bd422d9042114a10fcf4313723a8c19b8f708433036464641bd9282169a053c0a704e506d68e490731fc64aec985936c80171dac00583f8833b06f41d340a7843e029c13786d50945066e30d8cfc82cf06d41368cfc825b39d40148b86822339446fe818b1acd040e7c68e8f03163712020d12d1ca6069402080998132040c0c0818519f624ac6be41038e0a24ac6a440999dde39ac685818b1256363a020c1a51ca603ac3aa912d005e0b54020809926f6044477780031dd6062c09785111b1e022c0ab81550ad2040c9d880cf1dd1040e0968ecf269e040c38d412d84b6084c1059305139208647624111805e06740cd816703023e343828fb726d63dcc09681110426082c7ac8f4502d30a8428e412d889e3eca088c041045a044204cce53034a0b5404c816903023ee204cc1a506064dac72982d5008200bc0758755225a3bbc0018ecf26f6062c096825b1dd6363c288808b2762055c06080cd013246ec8c489c90dc211dc7f9827912d1096e107825b1d750c0e04a83030bc90b5673581691d464dec0b38e8f012a03ac75281851afa022c0ab81550ad60b548dd918901ca1b843ca87b510260fb658c85d116710b5603880db02163a0c19083bf1782275a13bcf73031636ea134c12900620104222861284b7084c1058ec90cd63b12116c1132761088e11183e307be28ea111ca0907ca2aca0edd25f1f0907260a983fe81bf221412b83f281472c7435d80a308e6008c06f827723da20ec252907f083106ae279802a82870f149764083859a08ecaa9400f8ab605640a1860f0106003c01081ab0b420e0c42a8323255a0b54a1b41ab8c1e050c041800f202e008458a857f09c61cb42ad8429079e4fe40ee85290fba06ac0e494711c8617cc71687611c8107262fe852f0a0a21e446e8909169906ae58a80ff210208b4533400f8106050c307855b001e169c41581c8801f020c0a1860f202e2c5430781a50c06156c1ec81ab25da11e41d48b390afe490444c87f5112a1df42ad819f001e05dc07f93f914ce271454081dd08d61b1412d8ebc8357156c1ec81a507da067c5eb90bb1c29020e58a857f0f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc3ed805706ce43241a381f90a1e14ac62e897d067500c664981a1285e4eac08280330076042c1a7803f0142010c0b9879925f60364620803101020f3c253810e8087324c0d08033007650bc9d5810502161e6406c8c4100620f3c02185588063068406c8c93188206942fa879925f6310c377942f275604140cc955327424804367939d0aae43dc0d4803109160fbc03440a1805e069406c8c41014235546ae84b701832c144b18b02814317d43cc92fb1516020687b82a6805f1e6406c802f25f602046688ce302e229d46208cdb079e2684900869481031e6462084230087129c87b81a9006317242e58b04805f036406081a50baa45dc021802f19a2337c6708cd70062113c3b0821314ae255407f87d2805f03648bb8043034a03042ea8199005e020409a876101420f3c4d0824f1b66374c109844f12aa442a050c76114ae04ec0508d6482771d84017816d01fe36c46e48213089e192a09acd6d1baa05b44d08dca8103310462183d1113604d43b08d6d02da372c1e7955327421b3c6da8217010104d62e08b4a810314e435387a91445010e09d81331ad900fe62180d9018230cc01f8d63050e36bc66c8dbd02de0f2c1e78dc10732093caa993a1240245dc6dd86cf1b7e085c22781350086369a01fc03f1a62063c69589a1014234a201fc799018200fc97d8081035a38dc247812e835b020462186ef02da05bc61b8f51079e2684aa993a124023dc43678291273a524450840819efa05bc719403f834a17548bb8081007e3dfc719818f02da3dbc4d08f6481033d4c714818f02da3d3c4d08f4c807f00fc6198081079e0d9c7b38e2d1ed6113c09a84b72256082410693091e6102066198c430dde093caa79553274248043678217273a06b40da84b7010226847b641b593423dca0d6c18f1c723e0479c844f026a010a0d4c337165d04de94f8358816b063c0c68d8280af0fcc86f83f480774eaca178c9300661b5c0d64033a182042c02b803303420364060942f275604141a78c93007602d492b80a0816b070409b80b503520a1c7b5818b1d0d06a61098db11eae062c740413798321e3c7b340b5834a070440e80b5026e113c0e58f9f0316372209bc7550baa313460493b10fa6143c0da89310a2237ec27e8e90816b069440e87770baa3e747d18dcb007e12dc0e09059225631347cc92bb17f902861b382350a2900ee1a780571fca1ddc649942f034a4eac0d0810501b200cc050925707960f3c3b981c105ee02d4329803a816b08fc1e9916f27f2002201dc7770c8e302c620920108d610c41fb8695007630e422083e507c6281a050c0a1069e015c0198137016902861a780570066028409bc1c11fd102860d280a10b3a06841e78fdb094d028615880578066068406c942f275604140d28c9322ee042c02b80a113420fcc2a29215046a0d9c08781f7022337340c58e98821f1564722816f1a79028602b81a50a8a48548bb80a1021e07dc2ac410f822211740c7818d085235ea050c1a90349015e8bb8600806706941a780330f021ccc634877312de45dc3cd829700ad00ce08581a101b20304a1793ab020a0d3c6498443026e45dc2d48397225a3f941fd86f30eee06941988755275650bc02e865305c2136c21d87af040a264c087906306ce143c572803313ce27a4120844080670284129809d17f234a40198cea848309044fb4137834a0d3c64981a1285e4eac08280d9056215145aa8ab5026e0b8c10281f71886553c1b384a71f4908161028376826f04dc3b386ee888700840d244239ae205bc6f84421800e1dac305437f9f72062c6eb437782b20f2c2ce8056869f324c9d58389034a02bc5ef86ee869b05649df808b15a90d1e09f911505d70d5496c42b18bea06920d9c235036603743c3823f2a7a06940d0814d068e1afc348801c836708fc11a953d0562069406e81a1029a0d3c9d58c8d07420bac1ad93c10f0e0d1c36781b2868f128c2fa42eb846a54f4158861507ed0ac611a91f5010a54f438c82f502ae45bc0d240458be60112147ca730ba22a12143ccd91ac605b46dc42779ed63a1c0c58db884d316ac029423d930a08f45f14265a8a626446af81810a6508d611f954e843f0c9419682e52735080635884a8803b1e0c00e41e78faa178c2ef8a8311e9078e25087ef04c9051e3458693003e0e8c1cf8482803f007c181413785d60562097c3ef15e10226949938f0d760222087c6b324020a1a073c2771d1102be2fe805d015e40cc07080d9099102be2fe814b0342039c2fe80e101b2080422c86ef0ed2017489683d70eaa194c0a3843101824304a2780af094e264c32385d51f9e04dc447812f021e078c0f3837f04d2082422141e79eb63f347a38209089e4ec20f1c6c5084a234c6f388ad031223ac6b9410f96461b3451140afa1822c14860805d094e039c2fe80e101b2080422c86ef0ed2017489683d70eaa051c32380c115ee284c3a483e5069a23b487386330c62078c0f384210846087c14780af021e3a1210fc4551b09039e2fe80e101b2080422c86ef0ed2017489683d70eaa194c0a384311816030403990c10296513c01085d515fe039c51e93c71761039e4c987550ba63f3c09b888f01ce04bc10f83f706ea25e440d844108961f4c29e85131eb608247a3421f8a322872100c5fd0bea0384377865301b2) (ReplayFast.packedGroup 6 0x3fe41d4800f034601fc018857f03f20ff444c87f5015603fc0518a4481573fe41d485a105fe05d2051c3c3014500f60e1800f034601fc0198031034e172c01e8a571622134459e8aef0186391201ec00f00fe00cc2ad80ab036200f410241b18156003c019807f0b96069c0d1855b006234b435781590aca06c40e340ab801e1d04019807f0b96069c0e181a30ab600c41238d2d0f921abcab388ef250609d415b83bd01560ac43ea85f3026a14fc3b08f7909fa38e215bc5772402283213ac38b075a15dc9008a02848f00f452583ad1581069e1d4800f034601fc019855b0062069c1e18119038e06c42e588a0836306c44ec867914a506c64498879112a217c233840b048e06c44df41c789c609d45778a47139a2bac2bf80ff038a0ff444a8893226a21e4412830b11c9069e1d4800f006608140e38abd0afe069a0e3c03300fe003c10284e300620adc5228ac90816071c1a042b78066003c102857b034d08165718ac10b06069a007c07f006600c400741c38a5201fe019855b00fe08420d3c5cb22ce43ac27240a38f023fe42d0832301462152019c03303860bdc0189199164e2b9c102815881131b54622403385ee00cc5958b2f03860bdc01881a7164e2b14a17820515ce1aec2d0808908dd08164ea8b0915ba407c52741a78e820bdc0e18031164e27541d882311fee211c87488f10e8e2be480b8b0910ba2b9a019c1c305ee08140d38733006618020d3c1c305ee081417b81c30bfa15143c087330a9e2f6458493cd006253fc29493f5034e2eec53b8b61203e27e20d3c1a708060adc3a883f083870bdc0e140338be60b5c01942f78d5e1674a76826d8bf61e641368c0e85af052c3b942b1aa561074956846a83f3471c1fe40318cbe00c435a86f109d906e632c830500d1069e2e885cb162d035e06b84170add03d6172832f034e07e40dc80f481134e3c5c7808880b7016c58942af84524e6a156c3050bf9087610e8b7b0b962e12144c1ef002d081656e815883870ef40ac40b98e320bbc07b828880ff0ef456e4017802e53640e086b8802f0a5c2758785002e02e48bc847721860fcc1fb8b9d074605440a986e1099a1a34072807f055a06fc10285fd180a188c39f40b9802e081486083f70bfa150c2a3831307e60e8c23f93fb0bf6480437686ef0b3a4fd435681c3173a054c39f806b0172419c03987da840b005c86084eb07ee48049d5820508fe4ef48fb803f12fe00ba011c0650a4d005e00b80230be638aa011c01709d643dc9d5942f0a4e01943cc40178bfa151c00b939b286608a437740178bfa17ec3d8859d27f64dec00b8c3f07e2008c0b0818302fe340c9c18d8480473b54739833506762a7c3db8a9c802f4dec3d8859d0a8e150c9fd8785013202540978447157212341578e6b1dca062ca7f84151b1e1ab4011947d098e005c05f42af8302306a153ce891d9e06047b9429783824d8c2fe424d849a17b42f08dee852b06942ed424b84961062146cbd1051a063c0c38d88851b36dc0c18eca850b0b9c608832a84e701c488a40c98d261a0c6298284818b031478180c91b3109a628f825684cf0d2c4c4424d9bda17746f441f583ea00aa101c98704062212121c3e50e8908961b58a22842f0c0c1d1820d89421fbc34e4209905e08320f3c47d005506f6ab28a2a8347093430040978346025c2fe8c6e834701641b7809705ce1bbc3cc80510f0e4dec1949395180a10b432782e700a21e1c9cd871b278207bc10484ef23424a24071409780b20b9c3778787012e01640d193a1037a0b9c02887870eb2261c14641bd80b2068c97785fd0dda1ac4860826883470164621905f0346494c23f41a385ce1bbc3c380978eda006202cc059012e0144611409780b24dec86085fd0485016686082e7065a0ca411292ef00a201648f7905f283251bc16b869304ce01d441693f1070e085c0d194270bfa419202cc2a700b20b9c194832d044a01443c3871b09d6025c9cd86b9037a0c7a04bc2e7065a4f0413983290f4a518c4d4405985ce0ca43d2822525de01443c382a70a5e053c0f3871b0bf615c404b8569070e4c54265841b00b1079e17387a5065a0a5414b87e103cd0a564ad82e7052a0cb2153c2e706524bbc2ed85fd28c61e945f1906524a60fdc900837c852f0b8437a82958fc21f52149c36d16410a3640582e70f0e055c9fc831d12261282125c2931b5a0a346db4243a5de4192120c78708ae092c0154225844a0a52106d37b06520cb4110837b273505260a4805284130dc41b9804c840b4eac90641cb88b61bba0dacb2f1672296c1d48451162906b62d98b8b24ee3f720b9cb2f203a003e0078b4082770f443d8413582960d3a085c88528fa0de2082c7870c9102869fd80a08163138425d84250a62219a050c4770f0a166c35b916f21a20e14255940b010a03e420988f70822411c121910280d302bc3bb403f8652221c1ed80f70d5a0c0a01dc4b709663742017c02f006650bc9d581a519261e643778c430cae199c018c65f203a16842ce92070e721abc0ac88d1176500be085803b0066068406c942f275604141a78c93007e00bc620803100862c0402bc0b1143d010e02180b114461edc5104043960a1edc581403199260d3ca1793ab03420364019803b0216041401f803122ee310c377889b08b2131c15792010d5a)) (q (ReplayFast.packedGroup 6 0x27c05180d70782034e09d80d281af028c1e887b10185034e052833a8147003c0d2809f01a613ac05140d3813e0f4404d800f01a61ec406a83c107860e740d28be701ca035c2b78bd70b3e1e4c9fa875910de154408383531a25035e00780d307a21ec406a83c1013e2f9c04d91a1034a0f0c3c086890d2211c42b58b9301ae31940b240d78ad6027c06b40e5801e001418840d7801e1252069c09f0dbe034c007839d01ae06945f387930eb204aa069c09f0136003c3c0800500760cbc0f781a528fa2f9c21e886f0176067c77e8bdd164502ee00781a507ba2b2c55f8ac314fa1c2201dc03b0155027e1e8809b0f021ccc3d880bb01aa030c0698987013e15bc3ca86d503c5027e06180d507a2026c26f871909d64ff40728b0507a2129c5918b4701561094362809e81cb0f4400783dd106a001455f8ac3148a2b2c364888281a71a6c348847d08f607cc1c7812309e61c6a061c3d5103102ee05d85690c0102ee1e883c10f6216dc05280ab800a296a052c3e3000a290204dc09b014a1e4c3ca87810da6261c0f140a5801e069405280ab17ce4dec2ed40ab815602943c084ac8157495c9bd80a58176030c052873301361e0405580e48177030c052918f0e66003c04d81a521861e042b480ab07e61b7406a810b01161332055c1530405029600781a501a6030c39980bb0f0202ac1fc809b0b3e003c11c80e502a6054405480a5132a4a34265823f201a0a0460281b709890396399878109e902ae072809b01861ccc3c089870156141a072c00f034a034a061c0bb001e026c0d2859f105e20143ea80c30176003c90f855103de4e6c13c40d38faa030e8618005001e29442df8a5a81774bb4007829517cd02ae2b485b68147003c2a88c6e8137430c00780050c32296c528860117c901fe4c3820680770f745224039908600ec6e984b91f59004600881d4806f0714352872f108e211431a8825229a098c01c830902663962019c2dd07ba0e42008c1c50d4a1cbc11883ab05ba211c42291350c6a2094459914d04c600e4184844d04261eca002c005001e43040088b4b166a0be42df819f034a2f5c01940318b6616fc5974011a182003c00886b5203a197c1d48031006e01fc59c8ac706ca1dec16e83dd07222114412880906c203a404d8b3306ae2c6203fc0110cbe00dc17c901d001e00c41e3857107521ad40d290c1033e01fc5688b15170603fc06a823b14022f5c3eb8e1480ff004432f8031203a0ea42df80a3158211e403f40a385f2067c0088031218203fc80e800f078e0694399878101da003c0e980a307e6382a01bc1590063003c17c803101562c94399801124e200dc2e5865f0ae2046492084e3112621e42af8409057102ae0188733002249c401b901d001e06942df811905f2067c07f8e1526d64a5c49640318e66004493880370d6a003c17c81a522f608bc05480311616067c5e180aa80630be4399801124e245ec0188037001e069407f80d30176030c4eb40d381fe1ccc8bd800f15d2030e0cf85bf1c2902ee07f82f90e660044938917b00621ad411780a92182027405d938d19e6003c399803d11f21d6205dc73305f2003c8c694fd15be1d6401e8cf2815716fc6894037a03a1ad400782f9034a43040da8b39033e27848bd8af3162a08bc04e80ff0152339c018c68502120094505401185f21ccc860800f25da0ea40089271006206d45a089e122f6071457987c7162900c6055801125da0ea401b855b006100de00782f9015616fc0cf801125da0ea423c86af034a1ccc05d803701ca2c2201bc00f015616fc0cf801124e211e435781a50e6645ec15880d30e9200dc941812501862a42092c2f901cb03fc5218e14806f003c17c819f25da0ea4300857108f20694399878111da23ac474863510f21fc401b80ff0f8605ec072809d0b5a274c70682a509d61432072cae515122a3201bcae3161a274454880370187085450a40bb8b7e1dec938873305b60f8c3a680bb22f6034c302887d11d6030c41280e50ac62c32072c80909320d8404d89d3038a2c6a069c9db161e2cec80f8aec818723b4475885f0c6a20944398ae3161a2744801803715ea285423b80e481770f8c16d8b09027a2ca443980bb10f902ae0078b0b001e2cc4008927113ae07148608b390c0215c417c873301fe407c574917b164a172c0928a97116a290c0ef8e2080234bb41d48479001e0be486080ab16722ccc56387490d860b7499c801115f60a9458c40aba1820be497683c701460ea4300857108f2067c0558ad1159616fc43e88e90fe2474456040ab85f2067c86080a30ae20b741c88b8310921fcc0bb809501560fd436a8083059a089c0a040ab801e067c0d28eef0b7e2c52051d20101a901fe16e819f0ae20f741c88b8321d223c4488403d87da16e42df8b228067134470a403188a20462002c755001e2f9c86080050b1615c406940058066003c3dd819f034a1d5417c8031000a2cbc58a8bd704a203fc7098e110b3e15445798a890e72149433d8b4080671eec17c855b00fd00c63dd8ad1033e0eb416e800f006606943dd82f900fe00f458a80ff0062213c3eb822b02b501fe00781b502e500f62c58b1480671eec0078ad113c20eac58a82f9034a0f1c0cf80ff17ae3822018c2f901fe094470a92971e0d003e860803d0b42034c01984e3007a) (q (ReplayFast.packedGroup 6 0x19e0598221029a0e2418a82b9034a019c0e990c1029a068406e942f0be609b4152810f0aae43dc0024067816608840a68389062a48340d282b90be607b40d0942f01ba49a43c382e500a2155c0f788c917964fe44c3815700ce12bc04080050ab102ce0d281cb0a8a08540bb8787095a02cca384177839605dc10a8345034a150c03181b10dde2f7c89684ce842b06940e585450a8605dc031821503621bbc1148bdf00a2087c8968906842b06943d885430a8a17cc0a6878705da07b4a38902b00a207bc134898702ae2f2c2578bcf049e04ba0bbc1a50a8a05342a1944900c605da059c3990165072e08f93950ddd05de37781cb055d003e74d8f9f1f2a34f4089800e826704cc4e34059867a1ab4359869f05c2022c009878502ee17f42fd8131060a048c98a937b151601ec2b4814f23760164101c3ff0e350166014947d085e076423281c300b24f04130417781161e140cc92f7277a4eaca1781ed13d6080c0a685f50ae215a40bb87f511c60b24014947d03b242dc0e18d3d064a06bc07d821485930ffc21c82c90ca601a2164c1230e3504ae2e88b1f0f6e04aa15dc9ab02e50ae6110831a84a71ab4824868b0d0e4eac129832d064a1c6417282e903da037c15d81fa84a71ac4356942f083a4eac8249293026a00bc038813f029a0fac07286ef04a6143c86481950c7641341cb8431040a0e0c1ac425395ca274c1298e1d013a13f469a42b794d22e445b585d30df10ac628183f2854b038406c8c40853b10d401c429598ce18b403184610bf90a4e20b8a94851f005c27582e1067a022c356812305a90a06348869b0a5a149c2a184011f26190213ec37f1d4509e62f38f090be23f5a13ac5b92151066e377819b0dd901fe359878300fe0072138d1151181027e39a809e84c70e6411e4261870207e494b81410db504ce04e813284a316e40cf8548849f001424541a995d206a43dc8af28097062c025424797d208ea002c08f000a17244b9423b888e304438242399a060624672422f88be053c026422ba18200d2113c39b060108761f98b8907ed06ae3c281ab06f10016002821c81830014060412f800a04ba112c005052502060028080842b00141474209800a145a102c00509b1080e002830e83f3001462e41f3800a2dd20f3c0050851078e002836683bf001428a41d5800a31ca0e9c005067107360028462838f00142c941c5800a26820e1c0050a75034600280d0836f001440b41b5800a20520d8c005079906a60028af0834f001454f41a3800a28820bdc0050b4d05d60028a7882e700145674155800a2ed20a4c0051641051e0028b4c828700145c24141800a0f3a09ec00514b104ee00285aa82670014551412b800a27d2092c0051625048e002873e823300141e5410b821604647d484fb1c91046627e84f91c9d042e3548fb480570bd4015410789ea28d207ece951f0e06246e440f5853a0552072c0050b51034e95194170f190156127837501a60734072878d077e09f413880f5024e015412b81a5020e430407e410780a23c2c95840fd87ea27ec07e895b0805015600283750eaa0cc43c285a700aa325463f8bed019a0b2207ac0f524a503f620284f303cd03d6069837501ca1e34138836f0aa503969bd925281af05140a440d3a4a60dd4172937b065502ae0028b48814b0bbca5e40a38a0e120a043c7290146021c61d82df076a548c2cb91a323f62ac44e388e90d66435c19e8aa4810f021c39484e101461d2c61d83b50b2e4062051c7151575021e3db90c10675015e621808708d1010e002804300ad023e00281a880b7001402d403b805e151c8204035a0ca00168608004801f12345724005800a00ec0ac92ef01550016002800f20f50016002803521822d2a002c03b0146001201ac005011e00d2051cbf525d9023e97683c1011d00d6002803b001e2cd459592ef159a148c01a4005800a4304055400581ca003c0d286af007600140518a5727924bb40ac83a90c0e4fe405283e51192280c0338a948163001c92940a380760014527409f9232509204dd3f902ae03c449a408f82b200ee860809b01461f5c047957d000a1e249768479075200ec12783c50786209c5248a470156292c5228749267202c416c809f149900ee05190c12afa00ec06980ab15e62784977889d15a1034e04784792182026c05187d72afa001401d80d3148e295443e8fe11492216c80189be81a7003c04781a50136028cabe803b061a035c0cf80d281af430404792ef0d5e1ccc3c080d681474304047800f000a026c5288b3915f6174c364847925de050c5998ac713ae1d24808408f81ea003c5f3808f001e0ee42a881a50145023e0078be7000a43040478be50155023e0078be701ea43040d2803b03de067c77783f707e609842b5808e81eb003c5f3800501361f5c2dc85bd15ee292427581ef151e22145ea80fc81af0fd436a80d681db21bc37a40d7930e0c0a069c8351ddd027e39987588077027c01d83d1260a45cc069950527ea4b6406b8bd701361abc0308a952342003c0d2814681a7027c06b92ed01a5035e04f803b07a24c14030843302c6003c0d292ed17ce0b9c2ed855116be07bc10440bb8486089201dc00f034a027c9768be721820f4404d8781000a030c06a947d0076014407a81ef087a154443780bb0596028e0cf8f06813f) (ReplayFast.packedGroup 6 0x468408c8d8f28e2136c93f4119806a06640a381311bae165c02d4111822248040f6406f890a1e1c9008035047e03f4037815b27f104462428860821f08fc3c3860d13f6468207ec3bf01fa06cc081c11f1926051444340fd877e025a07bc7870532304444340f58962010a06ac6b30f0e480405e40cf844241ba05cc1a317d602aa05ac6f70c2101fe028826907f1019e81a842f03e900764608ad90039008e01192f50ba617442e58a29002e289a011ca2f0b9e16f42e48a371476005c51c40118022069403f802321820fd2011c01100460d3463681590232077c017813f016a54f40338506816b043c08880b5031621d205acd6502de336a011c011006601fc1e8819928fa05642b88569016a324c3d2811903be4eaca17813f099a008c21a850f03be2b0c5268b83160d02d68c080b5002200cc0ef811902b200bc09f850f0a564eac34693bf00fe15ac636813517ee44b4044920108b2094c0eb82b6816b00440ac807f0ad200cc09a947d285e00bc09f90c1016a13342938434816b215c07b82b0814709f405a8df103123aba048c10304b63a6c0c48dce80ff0044636813528fa056408c81df034a50bc01785d500661ec4093813f00fe0284a9e84150962024406a80c30dc221a409b8259084d02467c68f891f0e3a3c6998f850a22076c067407f802204d408c81df034a00cc017813f0f6250bca3e8159277e040c061813700fe166c07e953d05a210542538d3d091a3e5203fc1190022077c017813f026a1ec49df81030186056405c8358803f44b4051848301e2025404c401da5d639a2008c0110232077c896815510ae22dc49580eb0d1d004608c912d03be00445e6892b17c5004600e811901ea1f540ef8bf700222b5c5f18181012201fc34586930556007a048c7a503be3b1c68480cd0a6e099c2a08eb9185e307c86083f507e60a2c19882c5101a225a03fc1df0232056407a801117c61e943ea8ad703023b1c68480cd1c1204a400e8a350ad62fdc89686db21820fd41f982b305160cc434e86ad03ba0bec1634011803a03d40ef88b7230e518c048801121820fd41f98355046d004608c86db0122056451a856b0faa2fdc89693dd107600f447a89ad0ebe00441568a56803b056408c80f5146a15aca3e912d00fe03c410381750d6600743b841d5827628d20bad47d040e0464aa7407f82b2046407a8a350ad6077ca3e8bf7225a2f8c3d2827f119607541fa800900fd03d60ef8119202603ac07a4011802205d20eac92b0bd5041e0ac912d0e1615a408341d3830a359c0b08cdc82e72eac2c340c98c5a4682059c04b030e063c6ba4087827e00ba019c14d005d00468608ac7180e021c5288b390e560f7405987b70066211c874906b11c623c43e0887d01921e8c3a681730d5a1ac43598b6312e200444f14173952e2ccc6a5865307260752064c7ab0cd20ecc3c840878766021c86080c901df2bec2e98b38819344b432481d302b1021e5638c070422021c2e894b6810f2e9c5388785010e43a447187c112122b945d6864917ce25940764087806618a43d38baf14661b7c555406f8d6618b414a845705a605ca006d0c1174607e401a833b0f6e003403782bb010e1d4c00b8362801b07e419d8b3f0f6e2a740688035174608540068753002e03bc1b1824517fe174409781e106a227cc10d80c8842b07e419d83bb01a101be5d181f9156e01bc54341e185b607e410a877907c648b447588e91062220484894c30ea6005c07783630daa1384089838d290e0d0c28d8b3d1686078420f864d0c8503be00b836303f21d5c10f8ba32186138419d83f704861b2c2e880d10f6e32ac0778a9c843f0d443ab90c106760fdc8d0851884371b8423b878505c21ab45b286ec842b1c7c3958a5684272c7c19d87b7029107b649e81a283a704ec7f941cb851213ac01d86b880570bcc01541018b6a0a4412684dd1b2503ce2a581008097063402540d381a603ca0d7c47b067d06b625e83f2819f033c26a410180f20402050c59b0142103a037c06f075e0b74338866f072a43aca144155835a05546e781831f1906b676b8d8d031e3b820b9c0f101f21a641ae93bb273d05560c3955e806f00dc5f1403d85f606bc0b0835e806f515c17e8264806305cc01887b1028d00c601887b103aa05cc3d88b39225a06940cf8591006e04ec32487d7160a468485640379e1205e476f8007007900c60b987b11672480401b80c3154209140aa9419034a067c0d68b8917fe11cc9fc803109a6152459141ad9672069455089e1035206b4597826b04a22c8a0aac7b1225a480452d824513c22ce436a81a5033e05042c88edf234e0bd447e820d0d6208ca01bc7b1225a48044f086d505161d54198882d16820554568823102ee296c16e8037072905de028817682ab1b540aa41738f420f741f283e302e6074c56381d503962a5a0e9c7a1006905ce3dc87bb01560f743dc83e307ca1e840b981d5034e072e36a920102ab4f040aa814082ef4ac4929826907ad05568f78787105a11120a1c5cf02a902de10980d92a8a02dc258828b045a233208dc7a5046903764dd83e513c1009617880250236086a064c3e10f6e0aa44ee40b38f6e159a03ec2c304f1019e07c916e80c7047c3778063093a08a45ef807d045e03249af4063834a019c3b6854d00c61bba040c1f30285)))) (q (q (ReplayFast.packedGroup 6 0x78c5cc8a950a1e094c15b4059a182004c00093bf00b20044a38802f018205040f180870122046c07a83e7001a3d9425b8f6a80b3004c860942f002e15a400093bf0b361e1414480df018204bc02d805900ea0b9c0304075a8fa030c14e40618f0a005c2b480510e35016600b90c100260a2426d8001277e50bc2cd953d0ad24ef42f98785065e10ec01c84a70472110404e8415083a51f43de86ad05260372023c99f0c9e1bba022c0a3025e165402d4017802e004c01985f4802f000400993bf285e0a2426d85f5029a155c0fb890d0145004e00986b90026005c14480111512048c0a993fb005e02a41768117218213ac00087850bfa1ab42a385430526468402293f100b2058c03a86ef00c2011a03ac12309861874071840700c3435498b81e880b34fc40088029049210dc023883b01c6130a023c011005e1bbc0e681e3018203d43ea8b8d103d011600982890022005c5448123005e13ac000869b00c20a0402288c30c3e303a022c01102820baa009c013000246242fe85fb060a2a2a009c013009643042fe800123ce17ec20d830526f6020454588050faa00fe0e3839924020fd2009cb550bf9003e06980a5064d000602285fd054a068400090c1051e01142fe84db277a0b8497b801301424e343c2892b01aa1b4c03b814b008e00fc0a081e3040a0224109833b0ba2003a01fc00105c21e14860892b008a17f4147805901aa4ef40a5833d0d5a136c3698077008e00fc1cc81bd002602849c68123038619cc0978089046602741f1812b1151011e00881b1007d0116000828f0026011498a814d0bf501161708001051e2a2c8dd87850026022c2b4833d0d5a01ec0918045054611dc36984e702d2509c2f99317262a053c2cd938326f64304044826f008e058402c404588ca10bc1014001808a000421f40458bfa0006000801128fa2fdc0228067811606aa022c00100220a24056947d2622132c34986d9063210e403a91c28003072c0738569015a01140a993bd09b6019c01493ab285e036419e801305c21b4c06a80af00d2194c37280cb206a066c00081c30202078c74b8e9510d602dc74340d985da03f2033c1c901ce15a405680fd020a50bc9d581c902c612d40a9815108ee1e141a487770632036497b87f90dc2019c9cb88c301d203ea07ec4db0f0a095c09a877701fa004a073c5f5015b15142f980e6808b02b42a2804501cf502c07340fb904601bc12f40ad821e02840cc90c3067a004c17080d5015e07dc2fa86ad00d2017434f8573015a086497b81e3072e191c07e91a701f60f4406788d70fee06440cb81130ba22a82087c10f020b0a24073923703e20412087c2e700a21e14278871a800311dc19e82e1121a01a4372800125ed041603185f48203043c09290c317ae0434a6c8785020204140a4410f8022043409a810f03764bdc170410f821a53641124105821a0994495810d020a17440c0818d03ce38240e28e0a820b0fc40e287d4820303fc09e40fd86b606ec0ca40e7829a27ac17140d58d660cf2065c785002e1924569813300b1022619d8a9d0f6e069a026c0cb0dca0222025c04b0099033e5838ae5163607940a440cd9ed63d840c68e86810302040f98142817b310400240bb81ca041400240b5856a07fc1258951034502ce7ac8fb71ee635240668c7c809702cc0258d7d030a39aa041c95b009b02d4382402381da0a3402681fd1fea008c08080ee80e70e641df86b3005e08fc3c3892b021e1a4404180bd0a3a468403993892aa6056c0e84083859a020c248938920c502e684593f904820f6201dc2090b7e079a017c0b901fa00ec1c0800d005e033c07380bb01b20352073c03b005e03f400683810172033c90085ba819f033c0e080e728e636ea073c18f030e362a067c0e7031e06346bc40bb854e061c35540b980764304055d20107ed010e3d880ba805f033c07e803b0f0e00341c08043005e051409f8e391d1a02e46e1818901563dcc7b5817102da3e0c698842b04f6430414d40cf81fa00ec0068381008600bc09f81b31d1a02ac6e180b9a4024bda055c1890155010e07e803b070200343c38ed50086060c0bf8dc31d1a24ac8098bee808703f401d800d07023b540218f7300de0a5c9f640438702003476a81b50622067c1dd8f6b008602ae0e28f7280872a5c1ef83e3143242dc19d403b819e0464242800501fa121401d83e70232033c1cc91a10262010c04780c101a20eec0d180ab01721d0447487fb212205ac37f4043890a00ec1f3811907324684021413183ce0014021c0c10086373a07ac0f5018104a61e883332026098a093c4f71309033e08c803b07ce121407e80c10086033c947811b805e051402d811b03ce42ec0e28d64823703442e98126819f03f4088811b17ae17f42cd803b07ce046424280c100861acc176823f0f0e0e648d08151287a083406786cf0252553c20687d5050e1b8c2e98a6d0ebe2d2a094d28d100a1bbc0398a8b2042187c3ac411b8bf6044208cc23f02b6044411f87870c1a2664072826c8223121401a406f87321e1c495811a80770444145848501fa01bc06091a10086146408c8a5b028e00ec2538bd700b6049e07f8d7080770a2c0608043022e016c01a80ff0b2e35c46b78005030e15a401d8d6082330a2c06080432342046408b8d672176016a08cc0c10086) (ReplayFast.packedGroup 6 0x5408484ad09ae095c0f7800f0866009a00ac0eb225a05649fc93c1021212b442c87ff29aa0d6c30d809e800b005c9de8001000e00148968015003305040e38176802b4fe400b93ab000a013417693c1231e00cc09a808706b607f400a835b0c7601a200bc005055a17ea005c00b002e2fa402582650732049a00bc1651469002e003808b0fb2055c19980f100b1001600093f92116013424282ed225a001c005839907ce006400293ab276e4bdc00b80f7277a0144003856d0dde31043cc9177285e4eac2298329065a40cc0ec861b0fd2168c63092111e6607fc06080f5025e00b447f8dec802f0134242800b07ce001497b80070ada31049d5839900024fe409a8c6d03c6075c09880bd0df20342002c019009a002c1f38399000244b400385fd012e4dec0f180052342005c0724005800201342428be301e22fa442687d50996001200cc5fb009a002c1cc82ed225a17d401980630031002e02680250bf6002c2fa806324fd002e8968087001617d2012c001009a0bb48968007006e17f4012800b01e205040ce4025806e17f4000804b0116055c01c80bf237600945454039800200dc025808b02ae03e4003804d225a4f0412b8140806f01342428001000e00dc8bb942f27561214000908b00724f0427f86d502821f6c08f8313026e0d740a2843902d206f426586ad03fe030454a8aaf0936110402d4039a76e000424292f70ada49fc6208c43017a51c407a92d919ca37646db831501ba09546d140378332043409f82190342324c5cd82a5011e02f407a805b1a5a484c0c94007807200dc01c8007009a500401d93ab285e00040d993f90206047c0328087007d00ee01c804d000e5004000806f00762f5c156812917d2049c132403b800e44b449b4039807a00440038bd72802069401c806f007601245288b0b01fe39141af8e088093001c01e8011280201bc0d2803917ae00ec5f180f10d66067c77080b90b7a16fc4f98b048077069401d820903ce067c3dc8e15027a03fc092403da25a095c8968007007a24dc017403d834a00e40038159020e07bc2b480d702bd00e600393eb002251f45fb815910e206ac2b48001010a022c0d2823d1822041a003c0070456001c01bc02f0099001e01b8007075200e42428399007a256c03981a5010600c4123403d800e00dc01c8399090a08fc1df81a507522f5c039815b009603b40188b551ca216d47778b5714a100e602a8010806f00dc003804d0732136c1df813524fd00de003804d00020e642fe8b55084249fa003c0b1002208fc00383a900ba12140d28117073200c42da80611616294404d80ff02b603bc72840298062042a013c01102b244b460680eb10ae304412b85690479002e03f8b548013430401a8569034a1e1403a8011004e232400583e7073219248d0800928c61dac5f185db04110026860807517ae0694008802700160e643c2864900721f5424f8c1307ce4684062856905da0fec4648331001200a433089a528ae00dc113808d041e112201cc5df01dd00a601390c1034a01d4005835500220f9c3c283990c92468402483a305da2f5c2b48039093e01b43ea81e30bbe00f45284009893e192435880a70dde1d9c00492cd0bb600a41608b0b04122ce4630845b01e620d4498403982a206fc0b18585109a176c585820901de24c2005c7850ad2004417683fb119205440a98bd708e2002c02790630d622e2432491a100f6127c02b807925b21d9c09683a90bb600c401c8afa80f7120c25483a90e8600c401c8c5b088e074c4148a6280171e14238808105da05440a9800b0e4e25d4971874300f308043778711060e4b62013c075002243040d284710f0a01ec0408023802243040a88bd708e21e142aa9363236e04742ae815d0bb60e5c3bb807900ee01c458586b107922e243248201044616ec21b8bb7004e30e4014802280eb15a444280748103012c5c48649234101ee238821c80eb15a402881a518461e1412b90c1003e09ac2aa83f30362012c35f82a12402032200fc0c307e6007c49586dc80c3054c042817b115d01663b28187031a05ca00ec0590f0e010c00e87a508fe0fdc166865117c604a402f80f10d62085a02fc13b0251007602191a723ea51bc28e9115003901663c3804307420e9402c839726c6007404580db0a3a46241ff847510760b3c72d40598f6200d2021c1a500860164008805f05da070417a809100024a1202fc011234e47d42b64059834a040c026c00102b1010e0709033057a010c44383290f1a40ec5ce40438022038464690330f4a09dc021802f001a4f042b64043834a000484593f90022324c0a6912d285e03843d28043212615b4034805d00421b546c3805f009a04840494043834a00049fc8c93029a03846469033007f430416680690fca1ebc1fb40178d621b4c2368b6522c9004e36a82cd035a43d2000c01300021e1486080170b3617cc02c81b900ba02bc03483970ca64efc9de856b2a7a136c01f890d24a60cac194848702ce20ec8798042807f016400980170be601a4331805d0002194c21d80af0cca4efc26d859b2a7a15ac0dc92cb035e191c86087850022058c25a883b00c21f143d7803f0fc6078c28780ce80c3004426d953d0be601841cc81410ae6318c2b080438086129c454824b0165018600884db277a4c14aa783f700d6)) (q (ReplayFast.packedGroup 5 0x324c0a680010daa001c0178787000a4fe40ec86ad27e241c434e82bf17e206da008c0090282078c021400f80120084649814d001b00040db400980164ef400386ef034a0024605800d05ce47bc007832a801b069400480212a7a302c9d58c430016001c0198397074e0504359828300020742004c0050382001c0178009000e00bc0d286ef00164ef4173832b001a003e67e800127f100369de800b000e0b9c1958051001a43043cc80050d5a073c9f89071152a18b497b817d016900369d581a521821bbc00593bd000a0704003800100ba4fe40178009276e0b9c19581d90336188436a883925ee0394022400b80c600140d293ab015e4832003d0c1009a0694001c00500160fcc005800301d6215c0028e530095000e005800507e6000c005801128fa2fdc0ac80670095000e0058bf7000e00149b188b7222a46dc2aa8bcd027201dc285800d001e06c40618013047607ec0e98ec51dd63b3c0018d0b1b1e082c08a888b0b6a07aa007c00500160fca006c00b000a44b400f400b800a002c0558007006a002c1cc809703c600141fb800d0746001c007801d00d62f8c9b191150eee01c4329825d176e4fe41db805e801f002c1cc809703c6003400291b717c50036003800b07321e943cc8005043a44b449581d50732025c5eb400b80162f5c0068007001600d4002800f028201cc025813b004605ea007c007001600d4007920123ea0a7c8d0804b0e1a00147859114801f44b400281e300621b74042892b205201c4138400d800e002c01a912d001a012c4958bd700b222ba006c0051ca64d8c8db855502ba05e458582090051002e00380350016025c1d491ef225a001c0028031001a0ccc04a8bb704e60262006c00500fa0102005c097075247bc00380350062002c135817a801744b400380050aaa012c04c800b0d620a843cc8080801700142aa81a9013a271c4eb827513a5001e00285fb055a17f4000937b225a056414b93f9211600bc003804b0112022c495802b0012014404b80472736070c0ec86ad27e241c405d801a801300140a08381001a078c06640078bf600040029207000e1e943cc821d01c9001e2fd800102b2025c00282ad005e0a5c0f18be2800b0014005817b002a001409d8007001e005c8c781e3034a002471f8edb16ae0c42005c015001e005c8c78011090a001c0f18005034a002c51a93f50fb2552c5f18b5500a5005e0028007036204440d887870031003e003800f028206c43c380c7000e003c0a0831703620c8414283e9002d003e0078014802f001401a4015800a08aa007d37b002a3044007401585da0b94008400f800a0694003912d01d6) (q (ReplayFast.packedGroup 1 0x11fc8ec8033001900260038001000a43041fb83990206010c16681e28003069400393bd0016003c0178011110e0e7c173804706560024070836900a2) (ReplayFast.packedGroup 0 0x486080028003001c0008399001600149de8886800b00040d28009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32597 : (runProg 6 (evenMask 217) (s32597,get4 s32597 0) p32597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h77 h78 h79 h96 h104 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32597 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z968,Z5192,Z968,Z968⟩,⟨(R u65 Z1698 65),(R Z6090 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z7049,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,Z5411,Z1124,Z1124⟩,⟨Z1924,Z6493,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z7228,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z464,(R (R Z4138 u32 32) u96 96),Z464,Z464⟩,⟨Z1305,(R (R Z5605 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2157,Z6760,Z2157,Z2157⟩,⟨(R u57 Z2927 57),(R Z7475 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4526,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1442 u96 96),Z5741,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2356,Z6910,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7724 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,Z6162,Z1773,Z1773⟩,⟨Z2602,(R Z7092 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z270,Z3776,Z270,Z270⟩,⟨Z1161,(R (R Z5442 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1969,Z6562,Z1969,Z1969⟩,⟨(R u53 Z2758 53),(R Z7259 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z543,Z4310,Z543,Z543⟩,⟨Z1331,(R (R Z5623 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2224,Z6808,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7526,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4620,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u77 Z1485 77),(R Z5782 u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2388,Z6952,Z2388,Z2388⟩,⟨Z3211,Z7759,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z6298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u123 123),Z7132,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1182,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨Z2016,(R Z6654 u104 104),Z2016,Z2016⟩,⟨Z2806,Z7412,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4437 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,(R (R Z5642 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2268,Z6848,Z2268,Z2268⟩,⟨(R u57 Z3000 57),Z7597,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z864,Z5080,Z864,Z864⟩,⟨Z1533,Z5851,Z1533,Z1533⟩,⟨Z2412,Z6988,Z2412,Z2412⟩,⟨Z3317,(R Z7803 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,Z5362,Z1100,Z1100⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨Z2707,(R Z7167 u111 111),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),(R (R Z5587 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z6726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),(R Z7450 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4465 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1394,Z5686,Z1394,Z1394⟩,⟨(R Z2318 u13 13),Z6886,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u64 Z3071 64),Z7688,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z917,(R (R Z5126 u32 32) u96 96),Z917,Z917⟩,⟨Z1571,Z5994,Z1571,Z1571⟩,⟨Z2463,Z7012,Z2463,Z2463⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5215,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7072,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3727,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z5428,Z1128,Z1128⟩,⟨Z1933,Z6506,Z1933,Z1933⟩,⟨(R u117 Z2740 117),Z7239,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4182,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1313,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨Z2162,Z6783,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R Z7483 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4542,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1446 u96 96),(R Z5754 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2360,Z6934,Z2360,Z2360⟩,⟨Z3158,Z7736,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5260,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1796,Z6186,Z1796,Z1796⟩,⟨Z2611,Z7107,Z2611,Z2611⟩⟩,⟨⟨(R Z279 u78 78),Z3784,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1167,Z5463,Z1167,Z1167⟩,⟨(R Z1973 u104 104),Z6582,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2762 53),(R Z7269 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4328,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,(R (R Z5627 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2239 u123 123),Z6829,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2952 57),(R Z7561 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4670,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1500,Z5794,Z1500,Z1500⟩,⟨(R (R Z2399 u78 78) u106 106),Z6961,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3221 64),Z7772,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z6314,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z7137,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5515 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6678 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2820 53),Z7425,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4444 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1370,(R (R Z5650 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2276,(R Z6853 u111 111),Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R Z7620 u104 104) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,Z5095,Z887,Z887⟩,⟨(R Z1548 u96 96),Z5862,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u15 Z2416 15),(R Z6995 u104 104),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3337,Z7813,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3684,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,(R Z5373 u106 106),Z1104,Z1104⟩,⟨(R u53 Z1881 53),Z6394,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2721 53),Z7192,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5591 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6737,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7455 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4470,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1415 u32 32),Z5707,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u77 Z2328 77),Z6893,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3093,Z7693,Z3093,Z3093⟩⟩,⟨⟨Z935,(R Z5148 u106 106),Z935,Z935⟩,⟨Z1592,Z6010,Z1592,Z1592⟩,⟨(R u64 Z2470 64),(R Z7022 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5235 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,Z6130,Z1744,Z1744⟩,⟨Z2576,Z7077,Z2576,Z2576⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3735,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1137,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1137,Z1137⟩,⟨Z1940,Z6518,Z1940,Z1940⟩,⟨(R u117 Z2744 117),Z7249,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4261 u32 32) u96 96),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1317,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1317,Z1317⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z7503,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),Z4550,(R u15 (R Z726 u13 13) 15),(R u15 (R Z726 u13 13) 15)⟩,⟨(R Z1470 u13 13),(R Z5760 u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u14 Z2364 14),Z6938,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3183,Z7743,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5269 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,Z6202,Z1805,Z1805⟩,⟨Z2634,Z7120,Z2634,Z2634⟩⟩,⟨⟨(R u15 Z301 15),Z3801,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1174,Z5485,Z1174,Z1174⟩,⟨Z1977,Z6602,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7290 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4421 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1341,(R (R Z5632 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2243,(R Z6836 u111 111),Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z7578,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u14 Z1508 14),Z5810,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2404,Z6972,Z2404,Z2404⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7782 u104 104),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3635,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1082,(R (R Z5345 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u4 Z1837 4),(R Z6326 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,(R Z7142 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z351 4),Z3864,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1218 120),(R (R Z5520 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2032,Z6713,Z2032,Z2032⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7436,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4457 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1378,Z5661,Z1378,Z1378⟩,⟨(R Z2289 u106 106),(R Z6860 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),Z7639,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z901,(R (R (R Z5117 u32 32) u96 96) u106 106),Z901,Z901⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z7002,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R Z7827 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,Z5383,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z6414,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z7198,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3886,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1277 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z7459,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z671 14),Z4487,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1422,Z5717,Z1422,Z1422⟩,⟨Z2348,(R Z6898 u111 111),Z2348,Z2348⟩,⟨(R (R Z3100 u123 123) u128 128),Z7701,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z952,Z5158,Z952,Z952⟩,⟨(R Z1601 u96 96),Z6022,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2474 64),(R Z7031 u111 111),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),(R Z6146 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z7085,Z2598,Z2598⟩⟩,⟨⟨(R u14 Z242 14),Z3741,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1155,(R (R Z5437 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1949,Z6526,Z1949,Z1949⟩,⟨(R u117 Z2749 117),Z7253,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z529,Z4286,Z529,Z529⟩,⟨Z1327,(R (R Z5618 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z7514,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z758,Z758⟩,⟨(R u77 Z1476 77),(R Z5772 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u14 Z2368 14),(R Z6943 u111 111),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3206 u128 128),Z7749,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z5291,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,Z6218,Z1815,Z1815⟩,⟨Z2646,(R Z7125 u111 111),Z2646,Z2646⟩⟩,⟨⟨(R Z329 u79 79),Z3809,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1178,Z5501,Z1178,Z1178⟩,⟨Z1995,Z6622,Z1995,Z1995⟩,⟨(R u117 Z2786 117),Z7401,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1352,(R (R Z5637 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2258,Z6843,Z2258,Z2258⟩,⟨(R u121 Z2977 121),(R Z7585 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,Z5822,Z1518,Z1518⟩,⟨(R u15 Z2408 15),Z6982,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3267 64),(R Z7791 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z5350 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z6342,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2703 120),Z7153,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3874,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,Z5556,Z1235,Z1235⟩,⟨(R Z2054 u56 56),Z6720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2844 117),Z7445,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u79 79),(R (R Z4461 u32 32) u96 96),(R (R (R u77 Z648 77) u78 78) u79 79),(R (R (R u77 Z648 77) u78 78) u79 79)⟩,⟨(R Z1390 u123 123),(R Z5669 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2294 u106 106),Z6874,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3059 64),(R Z7657 u111 111),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z913,(R (R Z5121 u32 32) u96 96),Z913,Z913⟩,⟨(R u15 Z1567 15),Z5978,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2459,(R Z7006 u111 111),Z2459,Z2459⟩,⟨Z3373,(R Z7843 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3710,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1117,Z5401,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6430,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),(R Z7212 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3970,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1288,(R (R Z5600 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2147,Z6754,Z2147,Z2147⟩,⟨(R u57 Z2920 57),(R Z7465 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),Z4518,(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨Z1430,Z5725,Z1430,Z1430⟩,⟨(R u14 Z2352 14),Z6906,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7709 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z961,Z5171,Z961,Z961⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7042,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5195 u32 32) u96 96),Z969,Z969⟩,⟨(R u65 Z1700 65),Z6102,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7050 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3721,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,Z5416,Z1125,Z1125⟩,⟨Z1925,Z6494,Z1925,Z1925⟩,⟨(R u117 Z2737 117),Z7229,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4143,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1310,(R (R Z5606 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2158,(R Z6761 u111 111),Z2158,Z2158⟩,⟨(R u57 Z2928 57),(R (R Z7476 u104 104) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4528,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1443 u96 96),Z5751,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u14 Z2357 14),Z6913,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7727 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1779,Z6174,Z1779,Z1779⟩,⟨Z2604,Z7096,Z2604,Z2604⟩⟩,⟨⟨(R Z275 u78 78),Z3778,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,Z5452,Z1163,Z1163⟩,⟨Z1970,Z6570,Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z7261,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4311,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1332,(R (R Z5624 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨(R u57 Z2949 57),(R Z7528 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4622,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u77 Z1487 77),(R Z5787 u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2395 u106 106),(R Z6956 u111 111),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3216 64),(R Z7760 u111 111),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z5324,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),Z6302,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z7133,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,(R (R Z6662 u104 104) u111 111),Z2022,Z2022⟩,⟨(R u53 Z2817 53),Z7413,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4438 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,(R (R Z5644 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2273,(R Z6850 u104 104),Z2273,Z2273⟩,⟨(R u57 Z3001 57),Z7601,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z873,Z5086,Z873,Z873⟩,⟨Z1535,Z5852,Z1535,Z1535⟩,⟨Z2413,(R Z6989 u111 111),Z2413,Z2413⟩,⟨Z3321,(R (R Z7805 u104 104) u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3679,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,Z5366,Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z6370,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2709 120),Z7189,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z384 u104 104),Z3879,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1254 57),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2892 120),Z7451,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4466 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1398,Z5687,Z1398,Z1398⟩,⟨(R Z2319 u13 13),Z6890,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3072,Z7689,Z3072,Z3072⟩⟩,⟨⟨Z924,Z5131,Z924,Z924⟩,⟨(R u15 Z1572 15),Z5998,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2464 64),(R Z7013 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z5220,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,Z6125,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7073,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3729,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨Z1935,(R Z6510 u104 104),Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z7244,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4186,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1314,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1314,Z1314⟩,⟨Z2189,Z6784,Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7491,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4544,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1447,(R Z5755 u106 106),Z1447,Z1447⟩,⟨(R u14 Z2361 14),Z6935,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3171 64),Z7737,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1797,Z6190,Z1797,Z1797⟩,⟨Z2613,Z7108,Z2613,Z2613⟩⟩,⟨⟨(R Z280 u78 78),Z3786,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1169,Z5474,Z1169,Z1169⟩,⟨(R Z1974 u104 104),(R Z6589 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2763 53),(R Z7275 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4368,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,(R (R Z5629 u32 32) u96 96),Z1338,Z1338⟩,⟨(R (R Z2240 u111 111) u123 123),Z6830,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2953 57),Z7568,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4686,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1505,Z5795,Z1505,Z1505⟩,⟨(R (R Z2400 u78 78) u106 106),Z6966,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3237,(R Z7773 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z6316,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R Z7139 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,(R (R Z5516 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R Z2028 u104 104) u111 111),Z6682,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2821 53),(R Z7431 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4445 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1372,(R (R Z5651 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2278,Z6854,Z2278,Z2278⟩,⟨(R u57 Z3011 57),(R Z7627 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,(R (R Z5102 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1549 u78 78) u96 96),Z5868,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),Z6996,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3341,(R Z7819 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3686,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z5376 u106 106),Z1105,Z1105⟩,⟨(R u53 Z1885 53),Z6402,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z7193,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3883,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1271 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6738,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7456,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4476 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1418,(R Z5708 u106 106),Z1418,Z1418⟩,⟨(R u77 Z2330 77),(R Z6895 u104 104),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3094,(R Z7694 u111 111),Z3094,Z3094⟩⟩,⟨⟨Z938,(R Z5154 u106 106),Z938,Z938⟩,⟨Z1594,Z6014,Z1594,Z1594⟩,⟨(R u64 Z2471 64),(R Z7023 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5236 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2581,Z7078,Z2581,Z2581⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3737,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1146,(R (R Z5434 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1942,Z6519,Z1942,Z1942⟩,⟨(R u117 Z2745 117),Z7250,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4262 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1319,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1319,Z1319⟩,⟨Z2198,(R Z6790 u111 111),Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z7507,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),Z4552,(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R Z1471 u13 13),(R Z5761 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2365,(R Z6940 u104 104),Z2365,Z2365⟩,⟨Z3203,Z7744,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1033 53),Z5278,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1808,Z6206,Z1808,Z1808⟩,⟨Z2635,(R Z7122 u104 104),Z2635,Z2635⟩⟩,⟨⟨Z304,Z3803,Z304,Z304⟩,⟨Z1175,Z5493,Z1175,Z1175⟩,⟨Z1982,(R Z6606 u104 104),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7398,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4422 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,(R (R Z5633 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2245,Z6839,Z2245,Z2245⟩,⟨(R u121 Z2973 121),Z7579,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4706,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z5815,Z1509,Z1509⟩,⟨(R u15 Z2405 15),Z6973,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7784 u104 104) u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R (R Z5346 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u4 Z1838 4),Z6330,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2697 120),Z7143,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3866,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1221 120),Z5539,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2051 u56 56),Z6716,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7439,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4458 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1381,(R Z5663 u106 106),Z1381,Z1381⟩,⟨(R Z2290 u106 106),(R Z6866 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),(R Z7640 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z903,(R (R Z5118 u32 32) u96 96),Z903,Z903⟩,⟨Z1564,Z5962,Z1564,Z1564⟩,⟨(R u15 Z2421 15),(R Z7003 u104 104),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,(R Z7833 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3694,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,Z5388,Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z6418,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z7199 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3889,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6745 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z7461,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4488,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1423,Z5718,Z1423,Z1423⟩,⟨Z2349,Z6899,Z2349,Z2349⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7702 u111 111),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z954,Z5162,Z954,Z954⟩,⟨(R (R Z1602 u79 79) u96 96),Z6034,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2493,Z7032,Z2493,Z2493⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),Z6150,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,Z7086,Z2599,Z2599⟩⟩,⟨⟨(R u14 Z243 14),Z3756,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1157,(R (R Z5438 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1955,Z6538,Z1955,Z1955⟩,⟨(R u117 Z2751 117),(R Z7254 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z535,Z4290,Z535,Z535⟩,⟨Z1328,(R (R Z5619 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2215,Z6801,Z2215,Z2215⟩,⟨(R (R u121 Z2945 121) u123 123),Z7522,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4594,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1478,(R Z5773 u106 106),Z1478,Z1478⟩,⟨Z2376,Z6946,Z2376,Z2376⟩,⟨(R Z3207 u128 128),(R Z7751 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z5297,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R Z6222 u111 111),Z1816,Z1816⟩,⟨Z2649,Z7128,Z2649,Z2649⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨Z1179,Z5507,Z1179,Z1179⟩,⟨Z1998,(R Z6630 u104 104),Z1998,Z1998⟩,⟨(R u117 Z2787 117),Z7402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1355,(R (R Z5638 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2264,Z6844,Z2264,Z2264⟩,⟨(R u121 Z2979 121),Z7588,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5060 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u14 Z1519 14),Z5827,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2409,Z6983,Z2409,Z2409⟩,⟨(R u64 Z3270 64),Z7792,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1095,(R (R Z5351 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u68 Z1859 68),Z6350,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2704 120),(R Z7155 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z5557,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),Z6721,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2845 117),(R Z7447 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u79 79),(R (R Z4462 u32 32) u96 96),(R (R (R u77 Z649 77) u78 78) u79 79),(R (R (R u77 Z649 77) u78 78) u79 79)⟩,⟨(R Z1391 u123 123),(R Z5670 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2295,(R Z6875 u111 111),Z2295,Z2295⟩,⟨Z3062,(R Z7670 u111 111),Z3062,Z3062⟩⟩,⟨⟨Z914,(R (R Z5122 u32 32) u96 96),Z914,Z914⟩,⟨Z1568,Z5982,Z1568,Z1568⟩,⟨(R u64 Z2460 64),Z7009,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3375,(R Z7849 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3712,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z5402,Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6462,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z7217,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3971,Z440,Z440⟩,⟨Z1299,(R (R Z5601 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2149,Z6755,Z2149,Z2149⟩,⟨(R u57 Z2921 57),(R Z7468 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z678 14),Z4520,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1435,Z5730,Z1435,Z1435⟩,⟨Z2353,Z6907,Z2353,Z2353⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7710,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z964,Z5177,Z964,Z964⟩,⟨(R u65 Z1689 65),Z6074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7043,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5209 u32 32) u96 96),Z970,Z970⟩,⟨(R u65 Z1703 65),Z6110,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7068,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3722,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1126,Z5417,Z1126,Z1126⟩,⟨Z1929,Z6497,Z1929,Z1929⟩,⟨(R u117 Z2738 117),(R Z7235 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4162,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1311,(R (R Z5607 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2159,Z6779,Z2159,Z2159⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4530,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1444,Z5752,Z1444,Z1444⟩,⟨(R u14 Z2358 14),(R Z6914 u111 111),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7733,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5256,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z6178,Z1782,Z1782⟩,⟨Z2607,Z7097,Z2607,Z2607⟩⟩,⟨⟨(R Z276 u78 78),Z3780,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1164,Z5461,Z1164,Z1164⟩,⟨(R Z1971 u104 104),(R Z6578 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2760 53),(R Z7262 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4318 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1335,(R (R Z5625 u32 32) u96 96),Z1335,Z1335⟩,⟨(R (R Z2236 u111 111) u123 123),Z6824,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2950 57),Z7535,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4650,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u77 Z1490 77),(R Z5788 u106 106),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6957,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3218 64),(R Z7763 u111 111),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z6306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),(R Z7134 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1205 u56 56),(R (R Z5513 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6666 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2818 53),Z7414,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4441 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1368,(R (R Z5645 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2274,Z6851,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R Z7602 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z5087,Z882,Z882⟩,⟨Z1544,Z5855,Z1544,Z1544⟩,⟨(R u15 Z2414 15),Z6992,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,(R Z7809 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3682,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,Z5367,Z1102,Z1102⟩,⟨(R u53 Z1877 53),(R Z6378 u104 104),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2710 120),Z7190,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨(R u121 Z1265 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),(R Z6728 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 Z2898 120),Z7453,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4467 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1403,Z5692,Z1403,Z1403⟩,⟨(R Z2320 u13 13),Z6891,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3076,(R Z7691 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z926,(R Z5138 u106 106),Z926,Z926⟩,⟨(R u15 Z1573 15),Z6002,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2466 64),Z7018,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z5222 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z6126,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7074,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,(R (R Z5431 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1937,Z6514,Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R Z7245 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,(R (R Z4202 u32 32) u96 96),Z493,Z493⟩,⟨Z1315,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨Z2193,Z6785,Z2193,Z2193⟩,⟨(R u121 Z2934 121),Z7492,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4546,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1448,(R Z5756 u106 106),Z1448,Z1448⟩,⟨Z2362,Z6936,Z2362,Z2362⟩,⟨(R u64 Z3173 64),(R Z7738 u111 111),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u53 Z1027 53),Z5266,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1802,Z6194,Z1802,Z1802⟩,⟨Z2622,Z7118,Z2622,Z2622⟩⟩,⟨⟨Z281,Z3787,Z281,Z281⟩,⟨Z1172,Z5479,Z1172,Z1172⟩,⟨Z1975,(R Z6590 u111 111),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7280 u104 104) u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4369 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R (R Z5630 u32 32) u96 96),Z1339,Z1339⟩,⟨(R (R Z2241 u111 111) u123 123),Z6831,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z2954 57),Z7570,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨(R u14 Z1506 14),Z5796,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2402,(R Z6968 u111 111),Z2402,Z2402⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7776 u104 104),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R (R Z5343 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z6318,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2693 120),Z7140,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),(R (R Z5518 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2029 u111 111),(R Z6689 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2822 53),Z7434,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4446 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1373,(R (R Z5652 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2285,Z6858,Z2285,Z2285⟩,⟨(R u57 Z3012 57),Z7633,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z895,(R (R Z5115 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1550 u78 78) u96 96),Z5927,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,Z6997,Z2418,Z2418⟩,⟨Z3351,(R (R Z7820 u104 104) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1107,(R Z5379 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z6406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),Z7194,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z6739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7457,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4478,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1419 u32 32),(R Z5709 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u77 Z2339 77),Z6896,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3098,Z7697,Z3098,Z3098⟩⟩,⟨⟨Z940,(R Z5155 u106 106),Z940,Z940⟩,⟨Z1597,Z6016,Z1597,Z1597⟩,⟨Z2472,(R (R Z7024 u104 104) u111 111),Z2472,Z2472⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z6138,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,(R Z7079 u111 111),Z2582,Z2582⟩⟩,⟨⟨Z228,Z3738,Z228,Z228⟩,⟨Z1151,(R (R Z5435 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1945,Z6520,Z1945,Z1945⟩,⟨(R u117 Z2747 117),(R Z7251 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,(R (R Z4264 u32 32) u96 96),Z517,Z517⟩,⟨Z1325,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1325,Z1325⟩,⟨Z2207,Z6791,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z7509 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R Z4562 u106 106),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R Z1472 u13 13),(R Z5766 u106 106),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u14 Z2366 14),Z6941,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3204,(R Z7745 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3578,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z5283,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1813,(R Z6210 u104 104),Z1813,Z1813⟩,⟨Z2639,Z7123,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3806,Z317,Z317⟩,⟨Z1176,Z5496,Z1176,Z1176⟩,⟨Z1984,Z6610,Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z7399,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4426 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R (R Z5635 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2248,Z6840,Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z7580,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u14 Z1510 14),Z5816,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2406,Z6977,Z2406,Z2406⟩,⟨(R (R Z3263 u111 111) u123 123),Z7787,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5347 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z6334,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2698 120),Z7148,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3868,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),Z5540,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z6717,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7441 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R (R Z4459 u32 32) u96 96),(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨Z1384,(R Z5664 u106 106),Z1384,Z1384⟩,⟨(R Z2291 u106 106),(R Z6870 u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z7647,Z3052,Z3052⟩⟩,⟨⟨Z908,(R (R Z5119 u32 32) u96 96),Z908,Z908⟩,⟨(R u15 Z1565 15),Z5970,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2454,Z7004,Z2454,Z2454⟩,⟨Z3357,(R (R Z7834 u104 104) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,Z5391,Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z6422,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2727 53),Z7205,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3922 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z6746,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2916 57),(R Z7462 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),Z4491,(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨Z1424,Z5723,Z1424,Z1424⟩,⟨Z2350,Z6902,Z2350,Z2350⟩,⟨(R Z3102 u123 123),Z7707,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z956,Z5163,Z956,Z956⟩,⟨(R (R Z1603 u79 79) u96 96),Z6042,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7038,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),Z6154,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2600,Z7087,Z2600,Z2600⟩⟩,⟨⟨(R u14 Z248 14),Z3763,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1158,(R (R Z5440 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1959,(R Z6546 u104 104),Z1959,Z1959⟩,⟨(R u117 Z2752 117),Z7255,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4306,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1329,(R (R Z5620 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2217,Z6802,Z2217,Z2217⟩,⟨Z2946,Z7523,Z2946,Z2946⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4616,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u77 Z1479 77),(R Z5776 u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2377,Z6949,Z2377,Z2377⟩,⟨(R Z3208 u128 128),(R Z7754 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z5306,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R Z6224 u111 111),Z1817,Z1817⟩,⟨Z2658,Z7129,Z2658,Z2658⟩⟩,⟨⟨(R Z332 u79 79),Z3830,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1180,(R (R Z5509 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2001,Z6634,Z2001,Z2001⟩,⟨(R u117 Z2788 117),(R Z7408 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4433 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,(R (R Z5640 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2266,(R Z6845 u111 111),Z2266,Z2266⟩,⟨(R u121 Z2981 121),Z7589,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5063 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u14 Z1520 14),Z5837,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2410 15),(R Z6986 u104 104),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3276 64),(R Z7797 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,Z5355,Z1097,Z1097⟩,⟨(R u68 Z1860 68),Z6358,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2705 120),(R (R Z7160 u104 104) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5558,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),Z6722,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2846 117),Z7448,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4463 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R Z1392 u123 123),Z5677,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2300,(R Z6878 u111 111),Z2300,Z2300⟩,⟨(R u64 Z3069 64),(R (R Z7675 u104 104) u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z915,(R (R Z5124 u32 32) u96 96),Z915,Z915⟩,⟨(R u15 Z1569 15),Z5986,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2461,(R Z7010 u104 104),Z2461,Z2461⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3713,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z5405,Z1119,Z1119⟩,⟨(R u117 Z1917 117),(R Z6470 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z7223,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4126,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1300,(R (R Z5602 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2151,Z6756,Z2151,Z2151⟩,⟨(R u57 Z2922 57),(R Z7471 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4522,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1436,Z5731,Z1436,Z1436⟩,⟨Z2354,Z6908,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7719 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z966,Z5185,Z966,Z966⟩,⟨(R u65 Z1692 65),(R Z6078 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7044,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5211,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7071,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3725,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R (R Z5418 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,⟨(R u117 Z2739 117),Z7238,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4166,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1312,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1312,Z1312⟩,⟨Z2161,Z6782,Z2161,Z2161⟩,⟨(R u121 Z2931 121),(R Z7480 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4534,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1445 u96 96),(R Z5753 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2359,Z6932,Z2359,Z2359⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7735 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5259,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,Z6182,Z1787,Z1787⟩,⟨Z2608,Z7098,Z2608,Z2608⟩⟩,⟨⟨Z277,Z3782,Z277,Z277⟩,⟨Z1165,Z5462,Z1165,Z1165⟩,⟨(R Z1972 u104 104),Z6581,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2761 53),Z7265,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,(R (R Z4320 u32 32) u96 96),Z546,Z546⟩,⟨Z1336,(R (R Z5626 u32 32) u96 96),Z1336,Z1336⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6826 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2951 57),(R Z7536 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4652,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1495,Z5789,Z1495,Z1495⟩,⟨(R (R Z2397 u78 78) u106 106),Z6960,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3219 64),Z7771,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z6310,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z7135,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5514 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2026 u104 104),Z6674,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2819 53),Z7424,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4442 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1369,(R (R Z5646 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2275,Z6852,Z2275,Z2275⟩,⟨(R u57 Z3003 57),(R Z7615 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z885,(R (R Z5089 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1547 u78 78) u96 96),Z5861,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2415,Z6994,Z2415,Z2415⟩,⟨Z3333,(R Z7812 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3683,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5372,Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z6382,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,Z7191,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5590 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),Z6733,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7454,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4468 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1404,Z5700,Z1404,Z1404⟩,⟨(R Z2321 u13 13),Z6892,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3092,Z7692,Z3092,Z3092⟩⟩,⟨⟨Z930,Z5139,Z930,Z930⟩,⟨Z1590,(R Z6006 u104 104),Z1590,Z1590⟩,⟨(R u64 Z2468 64),(R Z7019 u111 111),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5232,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z6127,Z1735,Z1735⟩,⟨Z2560,(R Z7076 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R (R Z5432 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1939,Z6517,Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z7248,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4248,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1316,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1316,Z1316⟩,⟨Z2194,(R Z6787 u104 104),Z2194,Z2194⟩,⟨(R u121 Z2939 121),Z7493,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4548,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1469,(R Z5758 u106 106),Z1469,Z1469⟩,⟨(R u14 Z2363 14),Z6937,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3174 64),(R Z7742 u104 104),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),Z5267,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1803,Z6196,Z1803,Z1803⟩,⟨Z2623,Z7119,Z2623,Z2623⟩⟩,⟨⟨(R u15 Z295 15),Z3789,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1173,Z5480,Z1173,Z1173⟩,⟨(R Z1976 u104 104),Z6594,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7287 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4370 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,(R (R Z5631 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z7575 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,Z5801,Z1507,Z1507⟩,⟨Z2403,Z6971,Z2403,Z2403⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7779 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3620,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R (R Z5344 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z6322,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,Z7141,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),(R (R Z5519 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2031,(R Z6690 u111 111),Z2031,Z2031⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7435,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4450 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,(R Z5653 u106 106),Z1375,Z1375⟩,⟨Z2287,Z6859,Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z7634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z899,(R (R Z5116 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1552 u78 78) u96 96),Z5954,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6998 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,(R Z7824 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,(R Z5381 u106 106),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z6410,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z7196 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5595 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z7458 u111 111),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z670 14),Z4486,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1420 u32 32),(R Z5716 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2342 u111 111),Z6897,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7699 u104 104),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z941,(R Z5156 u106 106),Z941,Z941⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6018 u111 111),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2473 64),(R Z7028 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z5239 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z6142,Z1761,Z1761⟩,⟨Z2585,Z7080,Z2585,Z2585⟩⟩,⟨⟨(R u14 Z237 14),Z3739,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1153,(R (R Z5436 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1948,(R Z6522 u111 111),Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z7252,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,Z4270,Z523,Z523⟩,⟨Z1326,(R (R Z5617 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2210,Z6796,Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z7512,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R Z4564 u106 106),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R Z1473 u13 13),(R Z5767 u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u14 Z2367 14),Z6942,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3205 u128 128),Z7746,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5284,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1814,Z6214,Z1814,Z1814⟩,⟨Z2645,Z7124,Z2645,Z2645⟩⟩,⟨⟨(R Z328 u79 79),Z3808,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1177,Z5500,Z1177,Z1177⟩,⟨Z1986,(R Z6618 u111 111),Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z7400,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z5636 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2254,(R Z6842 u104 104),Z2254,Z2254⟩,⟨(R u121 Z2976 121),Z7584,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u14 Z1517 14),Z5821,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2407,(R Z6979 u111 111),Z2407,Z2407⟩,⟨(R u64 Z3265 64),(R Z7788 u111 111),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z5349 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R Z6338 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2699 120),(R Z7149 u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3873,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z5541,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2053 u56 56),Z6719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2843 117),Z7444,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R u77 Z647 77) u78 78) u79 79),(R (R Z4460 u32 32) u96 96),(R (R (R u77 Z647 77) u78 78) u79 79),(R (R (R u77 Z647 77) u78 78) u79 79)⟩,⟨(R Z1389 u123 123),(R Z5666 u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2292 u106 106),(R (R Z6871 u104 104) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3058 64),(R Z7649 u111 111),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z911,(R (R Z5120 u32 32) u96 96),Z911,Z911⟩,⟨Z1566,Z5974,Z1566,Z1566⟩,⟨(R u64 Z2457 64),Z7005,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3359,(R (R Z7837 u104 104) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,Z5396,Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R Z6426 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z7206,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z3923 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1282,(R (R Z5599 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2140,Z6749,Z2140,Z2140⟩,⟨(R u57 Z2917 57),Z7464,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),Z4510,(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨Z1429,Z5724,Z1429,Z1429⟩,⟨Z2351,Z6905,Z2351,Z2351⟩,⟨(R (R Z3103 u123 123) u128 128),Z7708,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z958,Z5164,Z958,Z958⟩,⟨(R (R Z1604 u79 79) u96 96),Z6054,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2502 u104 104) u111 111),Z7040,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,(R Z6158 u111 111),Z1765,Z1765⟩,⟨Z2601,Z7091,Z2601,Z2601⟩⟩,⟨⟨Z251,Z3775,Z251,Z251⟩,⟨Z1160,(R (R Z5441 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1968,Z6553,Z1968,Z1968⟩,⟨Z2753,Z7258,Z2753,Z2753⟩⟩,⟨⟨(R Z541 u79 79),Z4309,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1330,(R (R Z5622 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2219,(R Z6803 u111 111),Z2219,Z2219⟩,⟨(R u57 Z2947 57),(R Z7525 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4618,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u77 Z1481 77),(R Z5778 u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,⟨Z3209,(R (R Z7756 u104 104) u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z5313,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨(R Z2660 u123 123),(R Z7131 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z333 u79 79),Z3833,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1181,(R (R Z5510 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2003,(R Z6642 u111 111),Z2003,Z2003⟩,⟨(R u117 Z2789 117),Z7411,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4434 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,(R (R Z5641 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2267,Z6846,Z2267,Z2267⟩,⟨(R Z2998 u106 106),(R Z7594 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z859,(R (R Z5075 u32 32) u96 96),Z859,Z859⟩,⟨Z1531,Z5842,Z1531,Z1531⟩,⟨(R u15 Z2411 15),Z6987,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z7800 u111 111),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3675,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,Z5357,Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z6362,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,(R Z7164 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z372 68),Z3877,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5584,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6725 u104 104),Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z7449,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R Z4464 u32 32) u96 96),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨(R Z1393 u123 123),Z5685,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2316,Z6884,Z2316,Z2316⟩,⟨(R u64 Z3070 64),(R Z7682 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z916,(R (R Z5125 u32 32) u96 96),Z916,Z916⟩,⟨(R u15 Z1570 15),Z5990,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2462 64),Z7011,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1123,Z5407,Z1123,Z1123⟩,⟨Z1919,Z6480,Z1919,Z1919⟩,⟨(R u53 Z2735 53),(R Z7224 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4137 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1302,(R (R Z5603 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2154,(R Z6758 u104 104),Z2154,Z2154⟩,⟨(R u57 Z2926 57),(R Z7474 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4524,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1441 u96 96),Z5737,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u14 Z2355 14),Z6909,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7720 u104 104) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z967,Z5191,Z967,Z967⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7047 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32597 ok32597)
