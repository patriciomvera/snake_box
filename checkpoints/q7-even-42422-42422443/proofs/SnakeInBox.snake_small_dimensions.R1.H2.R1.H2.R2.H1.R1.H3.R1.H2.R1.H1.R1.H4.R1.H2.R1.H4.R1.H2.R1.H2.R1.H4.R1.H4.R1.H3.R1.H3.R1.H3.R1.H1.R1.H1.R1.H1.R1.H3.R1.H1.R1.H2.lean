import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473693) (lf 7231817313704694988822) (lf 90117)) (node (lf 8412526037914533249156) (lf 1026943869269082208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 119860458373196) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338081) (lf 846766896543399972) (lf 6510338081) (lf 6510338081))) (node (node (lf 1138699) (lf 3260743) (lf 747685505382268960) (lf 1138699)) (node (lf 59926403915789) (lf 1117018059967332380) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107537483) (lf 9298167931624653324364) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915945) (lf 1044959921273897028) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3424627) (lf 846773492338098224) (lf 1812127763)) (node (lf 1466419) (lf 9371864819434403758126) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9372063002007264231514) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 8117360102938608271372) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537051025421) (lf 1008905281503756340) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289616048152) (lf 9150422830154240180278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909840411) (lf 15234924624) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 1044919785878257690) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3227943) (lf 828744800177422358) (lf 1597575)) (node (lf 127005875364007) (lf 837769590141796380) (lf 127005875364007) (lf 127005875364007)) (node (lf 8338874188302428700867) (lf 14362001492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101264032) (lf 1022418282294476848) (lf 15101264032) (lf 15101264032))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 855771895499833376) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 11543412780) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 9371909873022863589454) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443))) (node (node (lf 98966248267908) (lf 3383707) (lf 846777890384609336) (lf 98966248267908)) (node (lf 6863008549520194945170) (lf 9371927869829187059758) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 124807187226684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 990868890144440332) (lf 958515) (lf 958515))) (node (node (lf 12819112079) (lf 688133) (lf 12819112079) (lf 12819112079)) (node (lf 94905178124558541550665754) (lf 7896134305132256542774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 1022425977131155478) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457101795695841518534718) (lf 90169886359588) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3375413) (lf 7969714100451206758426) (lf 122887)) (node (lf 7046897705) (lf 17046683676) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 125358956118106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070778040516) (lf 124806918438968) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 918828891648401540) (lf 3473755) (lf 7305658340891777351716) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 9371873825534146887724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464516) (lf 1135024762163740756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023323630321834) (lf 855765302456598540) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 1105948) (lf 8117540273311982485564) (lf 2214797335)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748119) (lf 76972458377228) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 738668409583337486) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813465) (lf 16643981317) (lf 15100813465) (lf 15100813465)) (node (lf 9224218816401005428890) (lf 119859250413626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51132995575837) (lf 1022421579353014298) (lf 51132995575837) (lf 51132995575837)) (node (lf 1729451534465302624) (lf 846777894948012088) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 8117423161029972967450) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 125351037141020) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 139653412798566) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999206) (lf 1130524465366270012) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473615) (lf 3457383) (lf 8117360117232259432486) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 9150422825756193669166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 9298140915524447191126) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269))) (node (node (lf 7969822190145161576596) (lf 1135001673023848492) (lf 990900775847329862) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 1144013269855010868) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 137998239399950) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 828744804740825110) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894341157) (lf 1008919575289135182) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 1144016568389894202) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701911) (lf 1022420480244023328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 990896381559013438) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 8117288050842128351254) (lf 286731)) (node (lf 56628003266595) (lf 1135043454599921784) (lf 56628003266595) (lf 56628003266595)) (node (lf 17114325175) (lf 136353133035596) (lf 17114325175) (lf 17114325175)) (node (lf 53332555735073) (lf 1022435873675477028) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5033271307) (lf 3440973) (lf 792721500716531744) (lf 5033271307)) (node (lf 90673421238057828838834188) (lf 1144052852273938460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 9372062994310682837068) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425576) (lf 1044959921408114758) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161191059) (lf 3252619) (lf 855780691592855600) (lf 14161191059)) (node (lf 3557187603) (lf 8486430111093989425198) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712428351662) (lf 846753701128798220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129505521677) (lf 12214902838) (lf 51129505521677) (lf 51129505521677)) (node (lf 136901614297241) (lf 113261912113206) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584816600607743361050) (lf 138003474448476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 855771900063236128) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3440941) (lf 855766397941694486) (lf 1335443)) (node (lf 8486322024707362447494) (lf 1144014369366392860) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926681115941660810297348) (lf 15435874388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 1022421580829409328) (lf 811075) (lf 811075))) (node (node (lf 42333143965709) (lf 3539285) (lf 7305793446681575456800) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9371927887421373104206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 1044959922884509788) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 3506559) (lf 855785089639366712) (lf 84023517546404981246148614)) (node (lf 11363716799950966136882) (lf 9372062977818008420398) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230532) (lf 1022399588180606988) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 811059) (lf 855765302590816270) (lf 811059) (lf 811059))) (node (node (lf 12819030159) (lf 14362386518) (lf 12819030159) (lf 12819030159)) (node (lf 105016045559987) (lf 8486466144289054965814) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605909) (lf 1130524462816133142) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204511707326) (lf 91269397872678) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1171591) (lf 3522869) (lf 8117315074638915878938) (lf 1171591)) (node (lf 15637749927) (lf 1008918473160097820) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 139652607492186) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062975421309026468) (lf 1044959920468590648) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731956875) (lf 3318163) (lf 792723699739787300) (lf 9731956875)) (node (lf 97318524510351) (lf 9371927868729675431980) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1135026961187029076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893005) (lf 81373256466444) (lf 893005) (lf 893005))) (node (node (lf 5972959257) (lf 810742499852582956) (lf 891817186132803646) (lf 5972959257)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 118761685926038) (lf 124803965763596) (lf 118761685926038) (lf 118761685926038)) (node (lf 7852564565) (lf 8117414147233648443406) (lf 7852564565) (lf 7852564565))) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 137999044706330) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260675) (lf 990893083024130104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3244351) (lf 882790195668746266) (lf 1646727)) (node (lf 11611234443) (lf 981902372551442460) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 7896134317226884448332) (lf 7047028805) (lf 7047028805)) (node (lf 7047274597) (lf 1044959920737026108) (lf 7047274597) (lf 7047274597))) (node (node (lf 5435957261) (lf 3391851) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 113261375242286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 9150611998930776129622) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909415) (lf 8117288045344570212364) (lf 909415) (lf 909415))) (node (node (lf 10404368996933625331722) (lf 927837189810274350) (lf 990900775981645894) (lf 10404368996933625331722)) (node (lf 100617327796375) (lf 9298140896832749518900) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 124804905730074) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032761) (lf 1044917586855002134) (lf 8121032761) (lf 8121032761))) (node (node (lf 88255274414894044026257412) (lf 123154362794068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138551150198956) (lf 9298122885732774887482) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 1022425977802244128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 108861583917126) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522851) (lf 7305658333195195957270) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 11543085084) (lf 100616656707747) (lf 100616656707747)) (node (lf 4765294659) (lf 117661569302606) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 846767996055027750) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403029131) (lf 3359055) (lf 828750297735561248) (lf 10403029131)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 1035941170838667342) (lf 13893198019) (lf 13893198019)) (node (lf 1117020815994978472) (lf 138003473989712) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013756563) (lf 3375485) (lf 882802289357127728) (lf 12013756563)) (node (lf 12550840499) (lf 1008901980485746734) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 892977) (lf 8117450174931155845132) (lf 892977) (lf 892977))) (node (node (lf 85837127663781805736280076) (lf 12483338298) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116994424628740264) (lf 123157516910646) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 121510733373595) (lf 1022401787874983958) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 87970863104032) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3359023) (lf 990874387568263190) (lf 1089541)) (node (lf 3288670247) (lf 688156) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 119861129461846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022438073504071728) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 8117459193125526880288) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9371972923417646891086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056431) (lf 6493893502061884063756) (lf 2056431) (lf 2056431))) (node (node (lf 12282175639) (lf 1089543) (lf 990893079400251448) (lf 12282175639)) (node (lf 101716973740197) (lf 7896026217641687826484) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1022408384273760268) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 81373390684174) (lf 2056403) (lf 2056403))) (node (node (lf 104464343318670) (lf 15033171973) (lf 104464343318670) (lf 104464343318670)) (node (lf 103916399648923) (lf 9298140897932261146678) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1130491477735243802) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849825) (lf 855780696156258352) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 204807) (lf 3522871) (lf 7969786158045244817434) (lf 204807)) (node (lf 12416589993) (lf 963883575726948380) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 138553498501216) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 891816086956720188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745222795) (lf 3375461) (lf 8560118002699601379364) (lf 11745222795)) (node (lf 105015240155279) (lf 9371756733043346669614) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1035953265466703956) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 8117243009348296425484) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 8117540274411494113342) (lf 12416393367)) (node (lf 34638307581975) (lf 918833285667848244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1022401787338113038) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 855762000834707470) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 8265060181606887161914) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499295962) (lf 124804905287706) (lf 138553499295962) (lf 138553499295962)) (node (lf 3514795) (lf 103364025778236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 3547567) (lf 1044919782925271066) (lf 1646725)) (node (lf 12550758563) (lf 1035947767908483100) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 1008918473160163404) (lf 13490512069) (lf 13490512069)) (node (lf 7047274569) (lf 1130524465500487742) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731956877) (lf 3539307) (lf 8117423167627042734118) (lf 9731956877)) (node (lf 97318524526761) (lf 123156980039726) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523156041) (lf 9298194958719975735382) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735143) (lf 7305649320498383061004) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111115) (lf 1008901982968873006) (lf 1044956066809086032) (lf 14698111115)) (node (lf 855785096552431766) (lf 9371972909123995729972) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1117015867454570696) (lf 124806382125104) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712007896) (lf 846761402273595418) (lf 16712007896) (lf 16712007896))) (node (node (lf 125905692565667) (lf 981902375571374166) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 9371927876426256826426) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932669026382) (lf 1022438072430329888) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227927) (lf 9932882000) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 7010555464011580047382) (lf 1597573)) (node (lf 127005875314855) (lf 927837185984806940) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584323) (lf 126457662455886) (lf 14161584323) (lf 14161584323)) (node (lf 15101296856) (lf 124805710479398) (lf 15101296856) (lf 15101296856))) (node (node (lf 11476787339) (lf 3244369) (lf 846764696245076000) (lf 11476787339)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 8265105228598277226574) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 127558583386192) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3473789) (lf 96763332132912) (lf 810731505810817156)) (node (lf 12282388643) (lf 9298122879135705120814) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 9372081023002843512934) (lf 14698569875) (lf 14698569875)) (node (lf 663601) (lf 76972122832908) (lf 663601) (lf 663601))) (node (node (lf 10805797007) (lf 13691297868) (lf 10805797007) (lf 10805797007)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 846759199962005526) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548160517701820) (lf 855774099086491684) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1155205) (lf 3211569) (lf 6493974574551758274586) (lf 1155205)) (node (lf 3825541157) (lf 15301640220) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 846777891659677752) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552868493) (lf 3342681) (lf 1044923081460154400) (lf 112711552868493)) (node (lf 34637904994319) (lf 8265060173910305767468) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 9372081009808703979598) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859755) (lf 738671712144752652) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 102258473926661) (lf 891816086621175868) (lf 118209782145171)) (node (lf 103916265447573) (lf 7896044232040197341236) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1022420478901846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 7305604285601620901902) (lf 1728691) (lf 1728691))) (node (node (lf 1297054836503805968) (lf 15301640197) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057741) (lf 1022418280818081818) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024121) (lf 972874286468104240) (lf 1024121) (lf 1024121)))) (node (node (node (lf 598033) (lf 3277113) (lf 8117414153830718210074) (lf 598033)) (node (lf 3154485291) (lf 1144027563506122780) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 138553766936676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 972880880249536572) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842263877932630150) (lf 3506533) (lf 990882084149657636) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 9297978763947629002798) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1144050653250650196) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 6936669403027247153164) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877013) (lf 981879285692973100) (lf 8560181070686570725444) (lf 14563877013)) (node (lf 105015777091763) (lf 9298086853637220974644) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603545) (lf 846754801915494414) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 972855591146553358) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 9298086856935755857978) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034775) (lf 1022408385615937568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 1044938477575929916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384601) (lf 3342661) (lf 738678305187987488) (lf 1384601)) (node (lf 26941055131661) (lf 1026943867054456860) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 8265123241897275113548) (lf 15638012101) (lf 15638012101)) (node (lf 8121032777) (lf 138001863278660) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456909) (lf 3482023) (lf 990883183795601446) (lf 11879456909)) (node (lf 797232803100295312) (lf 138550143057966) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223439) (lf 9371954915616207143002) (lf 6510223439) (lf 6510223439)) (node (lf 8523735087) (lf 8117315066942334484492) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983751221386) (lf 12080685108) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136309) (lf 102266795671606) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 124807187431484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904768684216) (lf 84672328106010) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 125906229469349) (lf 1117010363385823237) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911309487) (lf 9372080998813587701818) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 1044959918857977888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 120956211937372) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 8117261029244364079126) (lf 155653)) (node (lf 8412526040113556504708) (lf 1026943869403299936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 123158993305676) (lf 17114325179) (lf 17114325179)) (node (lf 6510321753) (lf 1022425978070679588) (lf 6510321753) (lf 6510321753))) (node (node (lf 1006739467) (lf 3342663) (lf 6789194540624220913696) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 1117019159478976540) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107553867) (lf 9371954907919625748556) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 124807857963078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 3473779) (lf 7969840213335401267248) (lf 10134659219)) (node (lf 3691421747) (lf 927837186387722286) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 9372081016405773746266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 792710506539778060) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129237069837) (lf 1144013270325116980) (lf 51129237069837) (lf 51129237069837)) (node (lf 101717107974313) (lf 9297996782744185028662) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357961290) (lf 118757188722776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072827) (lf 792721505279934496) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3260711) (lf 8117396137233185439766) (lf 1204363)) (node (lf 6715398561535624495238) (lf 12214255644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 14630469716) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 846773493613166640) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3424597) (lf 7969849211738563002400) (lf 1155085)) (node (lf 130304812884109) (lf 117659287601196) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 8265123242996786741326) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 120952923603036) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3408255) (lf 7969840217733447778360) (lf 1237015)) (node (lf 1482805) (lf 9298167915131978907694) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 1022395190134030348) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 974947) (lf 747678911533727758) (lf 974947) (lf 974947))) (node (node (lf 10403111055) (lf 1089620) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550600218) (lf 8265069186607118663734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 124804636737558) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114808558) (lf 792724803814817830) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 188423) (lf 3424565) (lf 8117288053041151606810) (lf 188423)) (node (lf 11342766245) (lf 927853678659469340) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 126458467762266) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062977070778040484) (lf 138001057972280) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1171471) (lf 3490139) (lf 8117315080136474017828) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 981879282807242796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 1144031961552699476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 81373256351756) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 117656804573212) (lf 990895278423507004) (lf 3825410071)) (node (lf 828761849185206420) (lf 119858847760436) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 124803965648908) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 7305658328797149446158) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813457) (lf 16644087928) (lf 15100813457) (lf 15100813457)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1022424877887946778) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 855785094202769464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3473723) (lf 855768597904474138) (lf 1187975)) (node (lf 11745468587) (lf 126450682986524) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 138555109113976) (lf 5973286983) (lf 5973286983)) (node (lf 1044962122311188646) (lf 103360737558588) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957263) (lf 3539303) (lf 792724800190939174) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 9297996778346138517550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 9371927891819419615318) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 6789122472035066576908) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 11678031918) (lf 108857960038470) (lf 1269787)) (node (lf 101717107859607) (lf 8043744285419708792884) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1022438071222370318) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 846759203250339862) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 1035941173053407310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916332548268) (lf 8043744288718243676218) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825498701903) (lf 1130506871300915232) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 104463537520702) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 720658410059857942) (lf 548875)) (node (lf 56628540203047) (lf 1144050653720461432) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 138552156323916) (lf 17114325167) (lf 17114325167)) (node (lf 6510321697) (lf 1044959919126413348) (lf 6510321697) (lf 6510321697))) (node (node (lf 1812062219) (lf 3457357) (lf 8117360113933724549152) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 95669054717996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 9372081008709192351820) (lf 13758980291) (lf 13758980291)) (node (lf 1049465172316979368) (lf 124809065988176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403111059) (lf 3449251) (lf 7969849220534656024624) (lf 10403111059)) (node (lf 3959873587) (lf 9298086850338686091310) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 9298194966416557129828) (lf 5704933443) (lf 5704933443)) (node (lf 7449944145) (lf 8117414146134136815628) (lf 7449944145) (lf 7449944145))) (node (node (lf 51131384602653) (lf 927841587856785462) (lf 51131384602653) (lf 51131384602653)) (node (lf 136901614280873) (lf 12214501430) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825607806998102042) (lf 9932922974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 87970862989344) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8117423158830949711894) (lf 1597587)) (node (lf 8486322024707295297670) (lf 12482723868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 16643981396) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 124806381568048) (lf 811043) (lf 811043))) (node (node (lf 42334217805837) (lf 3408215) (lf 882793493264105504) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 8486511193479468286030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941707) (lf 127558583386206) (lf 1941707) (lf 1941707))) (node (node (lf 10256777044238889312262) (lf 3539327) (lf 8117423177522647384120) (lf 10256777044238889312262)) (node (lf 11363716799950764785700) (lf 9372080992216517935150) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 882786900355088398) (lf 679987) (lf 679987))) (node (node (lf 855771900466610318) (lf 14630469637) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 105016045559979) (lf 9150548930943806783542) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398294557) (lf 124804636852246) (lf 51133398294557) (lf 51133398294557)) (node (lf 140204511707326) (lf 990883187419480102) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1237127) (lf 3408183) (lf 6936768489915630878746) (lf 1237127)) (node (lf 11879653541) (lf 1117004865827602460) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 125359358771296) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 855787289937690684) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3342687) (lf 8117360116132747804708) (lf 96216999387275)) (node (lf 105015240155303) (lf 9371954890327439704108) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097415308) (lf 1144034160575987796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 892973) (lf 1044916486806503436) (lf 892973) (lf 892973))) (node (node (lf 5973155865) (lf 11543085061) (lf 972881979022901310) (lf 5973155865)) (node (lf 34638441930791) (lf 138550545711156) (lf 34638441930791) (lf 34638441930791)) (node (lf 972895731106496662) (lf 1044959917515800588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 8560136005003482988558) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 1022435873004388378) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 101165002637368) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3277119) (lf 972862187813601306) (lf 1187973)) (node (lf 11745452195) (lf 1117010363385823260) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 8265069198701746569292) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 1022424880303865918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3441003) (lf 846767994779959334) (lf 3288604689)) (node (lf 1450033) (lf 11677630510) (lf 1450033) (lf 1450033)) (node (lf 130855776895118) (lf 9298185951520720978006) (lf 130855776895118) (lf 130855776895118)) (node (lf 1040495) (lf 720652912501719052) (lf 1040495) (lf 1040495))) (node (node (lf 12550627475) (lf 95663149137925) (lf 990910671452045392) (lf 12550627475)) (node (lf 855785096552530086) (lf 9371927873127721943092) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136903762043033) (lf 124805308383264) (lf 136903762043033) (lf 136903762043033)) (node (lf 8120901689) (lf 720660612706992154) (lf 8120901689) (lf 8120901689))) (node (node (lf 88255274414894044227608580) (lf 136348368306260) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 138551150149804) (lf 9371909862027747311674) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364418639) (lf 124805307826208) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 990900779605524550) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 747680006884605974) (lf 1138821)) (node (lf 127004935774371) (lf 94563637493788) (lf 127004935774371) (lf 127004935774371)) (node (lf 5570617411) (lf 119860592590926) (lf 5570617411) (lf 5570617411)) (node (lf 6510223393) (lf 1022420480646676518) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476770955) (lf 3408207) (lf 8117396142730743578656) (lf 11476770955)) (node (lf 103915460059277) (lf 100067101294636) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698537163) (lf 1117005965339295822) (lf 14698537163) (lf 14698537163)) (node (lf 893027) (lf 6644547664) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3391869) (lf 8117450194722365145136) (lf 14161240211)) (node (lf 12148170915) (lf 1144009971320127534) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 9372081021903331885156) (lf 14430134467) (lf 14430134467)) (node (lf 860241) (lf 882782499087351820) (lf 860241) (lf 860241))) (node (node (lf 10478164998020038606860) (lf 918836583665713157) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116994424628740248) (lf 126456051843126) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1126020867820241098) (lf 1022405086409916438) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105000063196) (lf 1044923084413141024) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 106501) (lf 3408175) (lf 82469680971798) (lf 106501)) (node (lf 3825541159) (lf 14362001436) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 123159664394326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 1130524464560963632) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017453136398098436) (lf 3178841) (lf 972865486348484640) (lf 81000834017453136398098436)) (node (lf 34637904994347) (lf 7600977387255553949740) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793849541) (lf 9371981930616901648462) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958091) (lf 639588118269378572) (lf 1958091) (lf 1958091))) (node (node (lf 14429659287) (lf 94566925828124) (lf 8117423179721670639676) (lf 14429659287)) (node (lf 101716973740181) (lf 9297978767246163886132) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 792710506875322380) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 7305586271203111387150) (lf 2056371) (lf 2056371))) (node (node (lf 104464343285902) (lf 15033475168) (lf 104464343285902) (lf 104464343285902)) (node (lf 103916399583387) (lf 9371927874227233570870) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 1022407285701640218) (lf 53332555767885) (lf 53332555767885)) (node (lf 1040505) (lf 882802293920530480) (lf 1040505) (lf 1040505)))) (node (node (node (lf 204805) (lf 3178809) (lf 8117360110635189665818) (lf 204805)) (node (lf 15637815465) (lf 981897974504865820) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 139653010145376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108202919607636519910162470) (lf 1022425979681292348) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 13892706443) (lf 3391845) (lf 8117414159328276348964) (lf 13892706443)) (node (lf 131404458762415) (lf 100067235512366) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784527) (lf 1117018059967332436) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 5903651734897633214476) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 927836090298646572) (lf 972881979425620030) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 8265060178308352278580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1022405085873045518) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7969885230639977381902) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 33538661785629) (lf 9371864826031473524794) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520908) (lf 137999044821018) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 972880883537870908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3178821) (lf 990876586725834778) (lf 1253521)) (node (lf 12550758539) (lf 1117012562409111580) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1117004865827668044) (lf 14564270279) (lf 14564270279)) (node (lf 7047274537) (lf 1044959920871243838) (lf 7047274537) (lf 7047274537))) (node (node (lf 10805715087) (lf 3285391) (lf 8117450189224807006246) (lf 10805715087)) (node (lf 97318524526737) (lf 125356003328046) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412365) (lf 9371981935014948159574) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 8117306059743079727116) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698373275) (lf 1116988374025961518) (lf 127550328914000) (lf 14698373275)) (node (lf 855784546461073558) (lf 9298194940028278063156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008925627905540248) (lf 101165002678328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712007864) (lf 855768601528352794) (lf 16712007864) (lf 16712007864))) (node (node (lf 125906229436579) (lf 1008923973335646294) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 9371954898024021098554) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1130524463487221792) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 127553281785936) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 792716003158392854) (lf 1138823)) (node (lf 100617059360931) (lf 819754091852234780) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 136353267253326) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844512) (lf 137999850012710) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 13624270987) (lf 3260753) (lf 8117414157129253093408) (lf 13624270987)) (node (lf 130304812916909) (lf 9371783753541599313964) (lf 130304812916909) (lf 130304812916909)) (node (lf 8043708269824413548682) (lf 8412679181188222074958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 138004279394384) (lf 909355) (lf 909355))) (node (node (lf 83572884127876) (lf 3506557) (lf 990888681353740336) (lf 83572884127876)) (node (lf 12282388627) (lf 9371909855430677545006) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 9372081032898448162936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577299093589848621104) (lf 1044912086343876620) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 12819112091) (lf 13691314252) (lf 12819112091) (lf 12819112091)) (node (lf 34638710399003) (lf 8265060179407863906358) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 1022420479572934678) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 882795696850763812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3244337) (lf 6789122479731647971354) (lf 1220741)) (node (lf 7046766629) (lf 15435874332) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 138552827412566) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 1022420481854636088) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 774698310208405636) (lf 3359067) (lf 8117540257918819696672) (lf 774698310208405636)) (node (lf 25841409253391) (lf 8486421102795223040044) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1026938369496236116) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 792714907673296908) (lf 2056395) (lf 2056395))) (node (node (lf 14429905047) (lf 229381) (lf 8560181066288524214332) (lf 14429905047)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1022421578413490188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 137454121795762) (lf 6493974567954688507918) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10625756950164750401552) (lf 15301910628) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224227824150620029098) (lf 113262180548666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 846761398985261082) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389599329) (lf 990888684977618992) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 335897) (lf 3309881) (lf 846761398649716762) (lf 335897)) (node (lf 3959791659) (lf 117653516222492) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 139653278580836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 1022435875286089788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3359079) (lf 990882084283973668) (lf 1187857)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 1144052852273938516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 693631313797922828) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416458905) (lf 1008900883457245228) (lf 107758448410692) (lf 12416458905)) (node (lf 101717107957927) (lf 9371873829932193398836) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1022420479036063758) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 990869989656068110) (lf 8523800631) (lf 8523800631))) (node (node (lf 29140078338083) (lf 1117004866700378188) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399665325) (lf 9371873833230728282170) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034767) (lf 1022413883174158368) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260681) (lf 891817189756682302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646745) (lf 3162439) (lf 8117306070738196004896) (lf 1646745)) (node (lf 33538124898341) (lf 1035951066443415580) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638143177) (lf 9150566957436944203852) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 1022435875822960708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879587985) (lf 3539313) (lf 7305739412282139934768) (lf 11879587985)) (node (lf 97318457409680) (lf 139649654702126) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436465169) (lf 9298194960918998990938) (lf 5436465169) (lf 5436465169)) (node (lf 7449731119) (lf 7010555458514021908492) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888236557) (lf 12080701492) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511025036863824265240) (lf 7896044233139708969014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454455960) (lf 124807321649214) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024123) (lf 972862191840198682) (lf 1024123) (lf 1024123))) (node (node (lf 125906229502117) (lf 1117010364392734806) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325111) (lf 113263388508236) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 1022408385884373028) (lf 6510338137) (lf 6510338137)) (node (lf 3375389) (lf 127553281785950) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 6493974572352735019030) (lf 548869)) (node (lf 8412526040113757855876) (lf 1035951068658057312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819292335) (lf 125358016593996) (lf 12819292335) (lf 12819292335)) (node (lf 53332555800609) (lf 124805576261668) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1812045835) (lf 3375437) (lf 7010555469509138186272) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 9298185946023162839116) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899561) (lf 1022435875957178438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 3506547) (lf 8117414165925346115632) (lf 10403094675)) (node (lf 3959857203) (lf 8043708253324154880046) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 8560081960708442816524) (lf 17114718383) (lf 17114718383))) (node (node (lf 51131384569883) (lf 1144013269854748679) (lf 51131384569883) (lf 51131384569883)) (node (lf 136901614297269) (lf 9371783759039157452854) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961242) (lf 124809066479704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089211) (lf 828750302298964000) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3375405) (lf 846759198686937110) (lf 1335435)) (node (lf 8486285992611741450374) (lf 927841584031383580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 15033172052) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1022420481317765168) (lf 827491) (lf 827491))) (node (node (lf 42333143932939) (lf 3473749) (lf 8117423164328507850784) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 9150566958536455831630) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 124809334472796) (lf 1958125) (lf 1958125))) (node (node (lf 10256632912558071889926) (lf 3441023) (lf 8117414170323392626744) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 9371954891426951331886) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262711230546) (lf 81373256507404) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 974899) (lf 792714907807514638) (lf 974899) (lf 974899))) (node (node (lf 12819062935) (lf 1106004) (lf 12819062935) (lf 12819062935)) (node (lf 94905178115550791936065562) (lf 9371873831031705026614) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555816989) (lf 137998776270870) (lf 53332555816989) (lf 53332555816989)) (node (lf 140204511707326) (lf 846767999343362086) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 319495) (lf 3473717) (lf 720660609083113498) (lf 319495)) (node (lf 11879653543) (lf 112155823800348) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 136354072559706) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 747687704405524516) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 1144008871808499756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 1008926169741606996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 893029) (lf 972858892768444428) (lf 893029) (lf 893029))) (node (node (lf 5972893719) (lf 125353251864604) (lf 882809985938522174) (lf 5972893719)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 1022435872064864268) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 792711605111881742) (lf 8389566549) (lf 8389566549))) (node (node (lf 123156108083344) (lf 16643981319) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 1022425977399590938) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 891813891221798968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3506491) (lf 7305793443383040573466) (lf 1253511)) (node (lf 11611234467) (lf 136347495596060) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 139654620758136) (lf 5436416069) (lf 5436416069)) (node (lf 1071983720075411622) (lf 124807186989116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3309929) (lf 828753596270444582) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 9371783754641110941742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855776895174) (lf 9298167937122211463254) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135037413527748780) (lf 6936696424625011425292) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 50029725442067) (lf 11678048302) (lf 1044943972181082182) (lf 50029725442067)) (node (lf 105015642841255) (lf 9298122882434240004148) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 1044959917650018318) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440164409) (lf 82473304850454) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88255274378863047984037892) (lf 1144027564110495822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 8265105217603160948794) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938767) (lf 1022421579755667488) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 990899680093896772) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 6125057705276382412822) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1144050653854679160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019321196298414) (lf 139651667968076) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288977) (lf 1022413883576811558) (lf 6510288977) (lf 6510288977))) (node (node (lf 2885804043) (lf 3490125) (lf 792721501656055840) (lf 2885804043)) (node (lf 103915728511147) (lf 9371729710346070769708) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 963883575726997582) (lf 14698520779) (lf 14698520779)) (node (lf 9150634525732254580904) (lf 138003205521488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3187075) (lf 8117423173124600873008) (lf 12013723795)) (node (lf 3691405347) (lf 9371873826633658515502) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 9371981942711529554020) (lf 5704933395) (lf 5704933395)) (node (lf 7449747505) (lf 855760900383555596) (lf 7449747505) (lf 7449747505))) (node (node (lf 51131384569869) (lf 963870384875814966) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614280857) (lf 117659958689846) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733439179) (lf 15234924638) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389369917) (lf 972865490375082016) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597603) (lf 3506477) (lf 8117450180428713984022) (lf 1597603)) (node (lf 1384489) (lf 13690830876) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 16912449620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 138000521101360) (lf 1876195) (lf 1876195))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 8117450185926272122912) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9298167932724164952142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 666610819571761164) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238822162438) (lf 3342721) (lf 990893079265935416) (lf 10256777044238822162438)) (node (lf 11363716799950966136868) (lf 6863008549512073887796) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587207) (lf 1022405085738827788) (lf 48934106587207) (lf 48934106587207)) (node (lf 111830139851395718072385586) (lf 891794099609845774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87971266216078) (lf 14630821978) (lf 87971266216078) (lf 87971266216078)) (node (lf 105016045559963) (lf 9298122883533751631926) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 1044959918186889238) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523849849) (lf 828759098391986224) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1368199) (lf 3424567) (lf 7010555466210603302938) (lf 1368199)) (node (lf 12416524453) (lf 1135019264605519900) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 126458870415456) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 1022421581634715708) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745239183) (lf 3408225) (lf 828752496758816804) (lf 11745239183)) (node (lf 97318524477583) (lf 98967723868206) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1135030259721961556) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 6493929530858903093260) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 11543814188) (lf 990896377800818750) (lf 10268893333)) (node (lf 34638441930775) (lf 139650057355316) (lf 34638441930775) (lf 34638441930775)) (node (lf 118761685827734) (lf 124804503027726) (lf 118761685827734) (lf 118761685827734)) (node (lf 7852433461) (lf 7305766415188206534670) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (node (lf 33539064438813) (lf 139650460008506) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 1022438072027676698) (lf 139103322218701) (lf 139103322218701)) (node (lf 3449251) (lf 855787293226025020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253509) (lf 3309887) (lf 990876586591518746) (lf 1253509)) (node (lf 12550791339) (lf 1144031961552699420) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 9371873843126332932172) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 124807321092158) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436088337) (lf 3457387) (lf 8117414160427787976742) (lf 5436088337)) (node (lf 3288719405) (lf 117659421818926) (lf 3288719405) (lf 3288719405)) (node (lf 130855776862350) (lf 9371972927815693402198) (lf 130855776862350) (lf 130855776862350)) (node (lf 909391) (lf 6493992581253686394892) (lf 909391) (lf 909391))) (node (node (lf 14698111123) (lf 95666437783598) (lf 118753564754000) (lf 14698111123)) (node (lf 855785096552530070) (lf 8486529193584326639668) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 136904298930377) (lf 124805576818724) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 792718206745051162) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517145063587) (lf 136348502523988) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 8265123232001670463546) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 137999447359520) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162391) (lf 108861584031814) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 8117315072439892623382) (lf 1204357)) (node (lf 100617059377319) (lf 1116987273641295900) (lf 100617059377319) (lf 100617059377319)) (node (lf 13356277955) (lf 123159127523406) (lf 13356277955) (lf 13356277955)) (node (lf 106389051217826615441096736) (lf 1022421580158320678) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13624254603) (lf 3440975) (lf 828750298675085344) (lf 13624254603)) (node (lf 103915728511141) (lf 7896026213243641315372) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 1144027563506171982) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 15234482256) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 891809488611885104) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8043744282121173909550) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9298276032309361573990) (lf 14430134419) (lf 14430134419)) (node (lf 860209) (lf 891789698342109196) (lf 860209) (lf 860209))) (node (node (lf 10478164998020239958028) (lf 927843786880041018) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1116994424628641944) (lf 136351656640566) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1126020867820241050) (lf 1022407285433204758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105000063164) (lf 792723704303190052) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 303109) (lf 3440943) (lf 1044917583902015510) (lf 303109)) (node (lf 7046766631) (lf 14630469660) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 125358687682646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 96763667791920) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3227993) (lf 990879885126402080) (lf 95117487743115)) (node (lf 34637904994343) (lf 918828887621337132) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 9298276019115222040654) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 693635715870965772) (lf 1958059) (lf 1958059))) (node (node (lf 12282159251) (lf 98959536390149) (lf 8117450201319434911804) (lf 12282159251)) (node (lf 103915996995749) (lf 9371765743541136310324) (lf 103915996995749) (lf 103915996995749)) (node (lf 47834326425623) (lf 1022418279878557708) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 7969669057857863204878) (lf 1859795) (lf 1859795))) (node (node (lf 104463940632718) (lf 15033171975) (lf 104463940632718) (lf 104463940632718)) (node (lf 105015911276715) (lf 9371954895824997842998) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725987057749) (lf 1022408385213284378) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523817057) (lf 891809493175287856) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 204817) (lf 3211577) (lf 8560081968405024210970) (lf 204817)) (node (lf 15637881001) (lf 1008919572671741980) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 103360737443900) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198697611) (lf 3424613) (lf 8117423166527531106340) (lf 113811198697611)) (node (lf 131403519221903) (lf 8043600166933097791534) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 1144039658134208596) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 6493947545257412608012) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 94566926155820) (lf 990896377935134782) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 9371864822732938641460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1022408384407977998) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 8117459183229922230286) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013887651) (lf 963882479503720524) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810925) (lf 927843783457488954) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944780) (lf 1044959918455324698) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 990895282047385660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3195205) (lf 6125057710773940551712) (lf 1384593)) (node (lf 6862972516324592599178) (lf 1135026961187029020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 1135019264605585484) (lf 15638012103) (lf 15638012103)) (node (lf 8121032805) (lf 1022425980218163268) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456911) (lf 3408241) (lf 990883183661285414) (lf 11879456911)) (node (lf 797232803100295312) (lf 126455514972206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436465229) (lf 9372062999808240975958) (lf 5436465229) (lf 5436465229)) (node (lf 7449927727) (lf 738667311011233804) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868947) (lf 837768490630152197) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 9371981916323250487348) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 124806918996024) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16711876792) (lf 882790199292624922) (lf 16711876792) (lf 16711876792))) (node (node (lf 99517413531813) (lf 1026938371845161046) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 9371972912422530613306) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051153) (lf 124805307940896) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293463) (lf 990910675210174552) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 8117360108436166410262) (lf 1204359)) (node (lf 127005338427555) (lf 12080021532) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 138552290541646) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844512) (lf 1130524463889874982) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476885643) (lf 3342673) (lf 846764697184600096) (lf 11476885643)) (node (lf 103915460010125) (lf 112161729380396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9150548944137946316878) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 1022438076188426328) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3539325) (lf 8560280138883256778800) (lf 810731505810817156)) (node (lf 12550824099) (lf 8265123225404600696878) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 124805710831654) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 8117540246923703418892) (lf 958563) (lf 958563))) (node (node (lf 10805764239) (lf 13825064965) (lf 10805764239) (lf 10805764239)) (node (lf 33539064487979) (lf 9371864823832450269238) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1022421579084578838) (lf 1810525) (lf 1810525)) (node (lf 8523800671) (lf 90169886244900) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1351813) (lf 3260721) (lf 6936696432321592819738) (lf 1351813)) (node (lf 3825606697) (lf 16643981340) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 139652339056726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022421581366280248) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3391835) (lf 972865486751203360) (lf 918813498284261508)) (node (lf 34637770743823) (lf 9298077842039919706156) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886822541) (lf 1035945568885194836) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 828743704692326412) (lf 2056363) (lf 2056363))) (node (node (lf 7896026202252887867526) (lf 1089564) (lf 990895278289190972) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 113261777895476) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1022424876948422668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 720654011073822734) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297089471455625232) (lf 15435874309) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029082) (lf 12482936890) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 1022420479841370138) (lf 68725987057693) (lf 68725987057693)) (node (lf 1024097) (lf 96766956126256) (lf 1024097) (lf 1024097)))) (node (node (node (lf 598041) (lf 3359035) (lf 8560136011600552755226) (lf 598041)) (node (lf 3154468899) (lf 119852807913500) (lf 3154468899) (lf 3154468899)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 990895278759051324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140973581) (lf 3408231) (lf 7010555472807673069606) (lf 1140973581)) (node (lf 131404458745999) (lf 8043618181331607306286) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 8117261023746805940236) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563942553) (lf 1026915281966759980) (lf 1044942872669454404) (lf 14563942553)) (node (lf 101717107957911) (lf 981883680853753908) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 1022424877082640398) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 720658413683736598) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894275619) (lf 1117004866834595916) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 963872580610719802) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 1022418281220735008) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 104463537406014) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646761) (lf 3211591) (lf 747685504442744864) (lf 1646761)) (node (lf 24741897609229) (lf 1135030259721961500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9298140910026889052236) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1022438074846249028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 792721505079378060) (lf 3359091) (lf 828759094768107568) (lf 792721505079378060)) (node (lf 97318457376912) (lf 7600977388355065577518) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436448841) (lf 9371981937213971415130) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 7231916387398939181068) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537319477275) (lf 918833288956182580) (lf 33537319477275) (lf 33537319477275)) (node (lf 11511308765289750364184) (lf 8043618185729653817398) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1794139) (lf 124807724302404) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 990876590349713434) (lf 1040507) (lf 1040507))) (node (node (lf 6641602578041397330052) (lf 1135024762163740677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 13690896460) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338129) (lf 1022413883442593828) (lf 6510338129) (lf 6510338129)) (node (lf 3391773) (lf 6493947550754970746902) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155659) (lf 3178785) (lf 720658409120333846) (lf 155659)) (node (lf 1368103) (lf 1135030259721961477) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 126457528238156) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321745) (lf 137999715794980) (lf 6510321745) (lf 6510321745))) (node (node (lf 2885787659) (lf 3391821) (lf 7305703374689027883040) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 1144050653250650140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521035) (lf 9298276018015710412876) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129425608) (lf 124807858077766) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013707411) (lf 3539315) (lf 8560136023695180660784) (lf 12013707411)) (node (lf 3557187619) (lf 8265069182209072152622) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 9298194964217533874272) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 8117396131735627300876) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537319477261) (lf 1144013270459334708) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614297257) (lf 112162400469046) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 124809334915164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056411) (lf 846764700808478752) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3391789) (lf 8117414151631694954518) (lf 1597579)) (node (lf 8486322021408760414342) (lf 963870381587218460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 15301640276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1130506872374657072) (lf 843875) (lf 843875))) (node (node (lf 24740957921293) (lf 3490133) (lf 855771896439357472) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 9298140911126400680014) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 138003474006108) (lf 1941731) (lf 1941731))) (node (node (lf 10256777027746147745798) (lf 3473791) (lf 846777891324133432) (lf 10256777027746147745798)) (node (lf 93091568025198314593337380) (lf 9371972905825460846638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 124804503011340) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 846758103336058894) (lf 811091) (lf 811091))) (node (node (lf 12819062927) (lf 14362001413) (lf 12819062927) (lf 12819062927)) (node (lf 94905178124557991190806554) (lf 8043744286519220420662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 1022435872735952918) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114808510) (lf 855775198598119462) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 581639) (lf 3506485) (lf 8117306067439661121562) (lf 581639)) (node (lf 12416524455) (lf 981896874993221660) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 138553095848026) (lf 127007486189767) (lf 127007486189767)) (node (lf 1044961022799544484) (lf 1130524465097834552) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9961593089371192508422) (lf 3277151) (lf 6936768495413189017636) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 9371909854331165917228) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097464460) (lf 1117012562409111636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1024109) (lf 990873291277959180) (lf 1024109) (lf 1024109))) (node (node (lf 3825475609) (lf 136348368306204) (lf 891817185193279550) (lf 3825475609)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118761685926086) (lf 1130524462145044492) (lf 118761685926086) (lf 118761685926086)) (node (lf 8389566517) (lf 846754800640425998) (lf 8389566517) (lf 8389566517))) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 126456320278586) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977997) (lf 124804905173018) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227907) (lf 101165002522680) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3522875) (lf 8117450182627737239578) (lf 1384583)) (node (lf 12550774955) (lf 138546787287068) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 139654889193596) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 1044938474623098940) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3359083) (lf 828753597209968678) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813011087502) (lf 9371954913417183887446) (lf 113813011087502) (lf 113813011087502)) (node (lf 1957999) (lf 720652911562194956) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 918829990421299246) (lf 972886377472131142) (lf 50031738724379)) (node (lf 105015642841239) (lf 9371909858729212428340) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 124804637294614) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121032793) (lf 990874391326457878) (lf 8121032793) (lf 8121032793))) (node (node (lf 88255274414891845003001860) (lf 117656804573268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150198964) (lf 9150548933142830039098) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 1022424878290599968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 1044942875622441028) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 6789149499130388987926) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1144052852877934716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 13825114190) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1022418281623388198) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9597722763) (lf 3539277) (lf 8560081971703559094304) (lf 9597722763)) (node (lf 103915460059301) (lf 98967589650476) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 981897974504915022) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 124809334456400) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161207443) (lf 3219847) (lf 855780692532379696) (lf 14161207443)) (node (lf 12282405043) (lf 963865983540953134) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 9298276031209849946212) (lf 6107619411) (lf 6107619411)) (node (lf 7315726417) (lf 8117423153333391573004) (lf 7315726417) (lf 7315726417))) (node (node (lf 10478164998020239958042) (lf 12482723845) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 833265998702641304) (lf 119858981978166) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510733439131) (lf 127558583746664) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 990879888884596768) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 891795195900248086) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 13825064988) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 17046683732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022435874480783408) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 891800692518862880) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 9371954909019137376334) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 1105925) (lf 101161378644024) (lf 118207768879251)) (node (lf 103916265447603) (lf 100067638165556) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775721031) (lf 1022407284762116108) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 81373390569486) (lf 2056419) (lf 2056419))) (node (node (lf 104464343318678) (lf 14630838362) (lf 104464343318678) (lf 104464343318678)) (node (lf 103916399648939) (lf 9371909859828724056118) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 1022405086678351898) (lf 51133398229021) (lf 51133398229021)) (node (lf 1040509) (lf 846773496901500976) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1630343) (lf 3473719) (lf 792718202181648410) (lf 1630343)) (node (lf 15637749925) (lf 1144026463994478620) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 136354475212896) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 882808887701962812) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13892722831) (lf 3514795) (lf 8117396144929766834212) (lf 13892722831)) (node (lf 131403519221927) (lf 8412526041208705155118) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784583) (lf 1144037459110920276) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 675616915288408076) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 11543830572) (lf 104459913527358) (lf 10805780631)) (node (lf 31339772698647) (lf 7600977391653600460852) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211594469526) (lf 1022399588314824718) (lf 118211594469526) (lf 118211594469526)) (node (lf 8523817079) (lf 855761999895183374) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 7600977394952135344186) (lf 68723570860077) (lf 68723570860077)) (node (lf 123160135155916) (lf 1130524463084568602) (lf 123160135155916) (lf 123160135155916)) (node (lf 3482023) (lf 882808890990297148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384581) (lf 3350935) (lf 84668704227354) (lf 1384581)) (node (lf 11745452171) (lf 1008926169741606940) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 981896874993287244) (lf 7047159881) (lf 7047159881)) (node (lf 8121032807) (lf 138001460625470) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436219409) (lf 3506539) (lf 855775194034716710) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 119858445107246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 9150621006130030886998) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909359) (lf 6936714439023520940044) (lf 909359) (lf 909359))) (node (node (lf 12550627467) (lf 963865986829303854) (lf 120952588042320) (lf 12550627467)) (node (lf 828762948696850582) (lf 9150611980239078457396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136904298930329) (lf 124805711036454) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904835801273) (lf 828747003764080666) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99517413499043) (lf 139647037456468) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 9298140900131284402234) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932669026390) (lf 1022435873407041568) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3211543) (lf 120956211920976) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 6936768487716607623190) (lf 1335429)) (node (lf 127005338443943) (lf 11677319196) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713411) (lf 125358150811726) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 1022425978204897318) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403045515) (lf 3457359) (lf 7305757417884556427296) (lf 10403045515)) (node (lf 97318390243469) (lf 8486322023603420708908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 8043744299713359953998) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 16845094992) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 3441021) (lf 990888681219424304) (lf 99516071190675)) (node (lf 12550856883) (lf 8265105211006091182126) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 9372063008604333998182) (lf 14698569923) (lf 14698569923)) (node (lf 7047094321) (lf 990868890010124300) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805797015) (lf 13690830853) (lf 10805797015) (lf 10805797015)) (node (lf 1116994424494424216) (lf 138550679928886) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1126020867820175514) (lf 1022418280549646358) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104999932092) (lf 828752501322219556) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 565253) (lf 3457327) (lf 990874387702579222) (lf 565253)) (node (lf 3288670245) (lf 15033171996) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 126458199326806) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 1044959919931719728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835723) (lf 3277145) (lf 87967239110688) (lf 112711552835723)) (node (lf 26941189316623) (lf 7896125292435443646508) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 9372062995410194464846) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 720657313635237900) (lf 1859787) (lf 1859787))) (node (node (lf 14429642899) (lf 98964972404764) (lf 8117459208518689669180) (lf 14429642899)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 846753702403866636) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 675618015739559950) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 9372080996614564446262) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767837) (lf 1022413882771505178) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040481) (lf 96766956011568) (lf 1040481) (lf 1040481)))) (node (node (node (lf 335889) (lf 3227961) (lf 8117396139432208695322) (lf 335889)) (node (lf 1400875) (lf 1035941170838618140) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 136354743648356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 124807186874428) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13892968591) (lf 3457381) (lf 8117450188125295378468) (lf 13892968591)) (node (lf 105015105904783) (lf 8264961095818015064110) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534031) (lf 1135043453861691476) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315497005) (lf 6789095450437302304780) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 963864887317676076) (lf 8560280146579838173246) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 8265069185507607035956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1022413881966198798) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 990869989521752078) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 1008918475777507404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 8265069188806141919290) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499295948) (lf 1022407286104293408) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 103364025892924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646737) (lf 3293509) (lf 7305649331493499338784) (lf 1646737)) (node (lf 1417261) (lf 1144034160575987740) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1144026463994544204) (lf 14564270277) (lf 14564270277)) (node (lf 7047258185) (lf 124807723745348) (lf 7047258185) (lf 7047258185))) (node (node (lf 10805715085) (lf 3457393) (lf 91265773994022) (lf 10805715085)) (node (lf 97318457409704) (lf 136351119769646) (lf 97318457409704) (lf 97318457409704)) (node (lf 5436465225) (lf 9298167939321234718810) (lf 5436465225) (lf 5436465225)) (node (lf 8523735119) (lf 747674509326467084) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073868939) (lf 12080021509) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772813337) (lf 9372062981116543303732) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018962432152) (lf 103364025933884) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904768684216) (lf 891797398547382298) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 125905692598437) (lf 1035945571099918422) (lf 125905692598437) (lf 125905692598437)) (node (lf 1432213954964701238) (lf 9372062984415078187066) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6510338141) (lf 137999447474208) (lf 6510338141) (lf 6510338141)) (node (lf 3326231) (lf 118757188681816) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 8560081966206000955414) (lf 1335431)) (node (lf 127005875298467) (lf 963869282075574300) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 139651802185806) (lf 14161633475) (lf 14161633475)) (node (lf 15101296800) (lf 1044959919260631078) (lf 15101296800) (lf 15101296800))) (node (node (lf 13624369291) (lf 3375445) (lf 8560136014899087638560) (lf 13624369291)) (node (lf 130304812884133) (lf 113261241024556) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 9298122896727891165262) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 124809066037336) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 3359103) (lf 1044931877553291312) (lf 98966046916740)) (node (lf 12550824083) (lf 9298140893534214635566) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 138001326563388) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 972854491634925580) (lf 958547) (lf 958547))) (node (node (lf 12819112087) (lf 13825515598) (lf 12819112087) (lf 12819112087)) (node (lf 94905178124558541550665770) (lf 927841584434233398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 1022424877619511318) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523604031) (lf 990882087907852324) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1613957) (lf 3309873) (lf 720660608143589402) (lf 1613957)) (node (lf 7046832169) (lf 16912449564) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 123159932829786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1022424879901212728) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 3440987) (lf 990879885260718112) (lf 918828891447050372)) (node (lf 34637770711055) (lf 8265069181109560524844) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 1117010363385823316) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 846758103201841164) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 229383) (lf 103360401899580) (lf 1253401)) (node (lf 846777897163571364) (lf 12080283700) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748167) (lf 1022425976460066828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 720654012013346830) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756950164750401552) (lf 15436128358) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224227824150619963546) (lf 117660227125306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 1130506870898262042) (lf 68725718556749) (lf 68725718556749)) (node (lf 991329) (lf 1044931880506163248) (lf 991329) (lf 991329)))) (node (node (node (lf 598057) (lf 3391803) (lf 7305766421785276301338) (lf 598057)) (node (lf 3959808043) (lf 123151745450012) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 138553901154406) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999238) (lf 1022438074309378108) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731791) (lf 3424615) (lf 792724799251415078) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 8264979110216524578862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 9150566962934502342742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 693631314737446924) (lf 16980484301) (lf 16980484301))) (node (node (lf 14564139161) (lf 1116987274514333740) (lf 990899676470018116) (lf 14564139161)) (node (lf 105015777091751) (lf 1116991671688134708) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 124804099866638) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 792716007721795606) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894308389) (lf 1144026464598868044) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 1116994970223018042) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001999) (lf 846764697520144416) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 972881983049498686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7379454317793767374980) (lf 3227975) (lf 8117315077937450762272) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 8486511192379956658252) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 124807723860036) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3391859) (lf 7010609521500759752752) (lf 1204243)) (node (lf 97318323159184) (lf 8265060175009817395246) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223437) (lf 9298276025712291807322) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 792710505600253964) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129505521691) (lf 98964972666932) (lf 51129505521691) (lf 51129505521691)) (node (lf 11511308765289750265880) (lf 8264979114614571089974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52233044189211) (lf 124807858520134) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 84672328220698) (lf 1007707) (lf 1007707))) (node (node (lf 8412490009117514285188) (lf 1117012563281772634) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 117661435084876) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 1022418281489170468) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc2963c425180506fe40581be98e3168c63852c5998a16fc63c4c718b5a16a463852c38a9e15ca66ec78519ba339e67385d90bb617746504ce7a58632bc2f28ce6a587179c2f48c9899bb1e1c3c292c319f2328e65185eb19b94b0e3c38785192e4b0667185df1951325e2f085e3192d4afe6298c3f0bce30ca904d20919034afc64085a719994afe2cf85a118e9482667b8c7d0b6633223f0d2090fc14af60bc81aca577319c1f98af8a5734ab463352b79216213295ac74b1203242c480872ca567242445a52b1900e1f8e48687e2a55f2424405528da55e4a3467052af8bce17ac65352ad97960fc45cb52ab91c2218a916c75d0a7248b432752a9921e1f82953c13b06dd4a960ae92a381f601fa950c7e1121e1fba94fc89f0a494a765008a0300fd4a6e40a87d6a53323844225297916a242444c529580920ba2949c0410066020c06e80c503ce205e3f38909102d4a460af807e91871d642f3850f0b0a230c467886512520e8c34d87a0a51f15942a4528d8bd2327a945c3a310ce162a944c511083a114a433c86710e223123d2c7850dfa1e92456c90b115923a637684f50d4623a426d51cd8f02059c2d791cca50f21c44335285909e238647c88e0a44f1a8c9138862a4471e041f89222a50746ec48852818a1e17642c1527f80fa0bfa93ed23f0d8122464908890a45f189c917527b8d6e1cd42cc52798876193a8dac5bb0dae02ac8da527782fe3dca93ac251072d49ce0558425095d49c624484c0a2ff11e403f517b8f1245ec1e0917f063a0c7c925526f8f121e5a936c80d0fb71f6c030517b8f121afc138827322f549ae40588579212215a474c8e9122a224a42dc8c910b549a6287853a8fa71f4c41248ed91da1a8a933c5c90f2d49263c48739063a0c7c924859a9227145c01747cb8f96244a932c31709a9498e06b84eaa44b1e2420087050f5522ee49088ba8f531e241398177078115d63c48317244915c62b8807b0ae90bee3c487a885ef0bec03a82f68f53100c3d452618f12100c3d3525f8f1205cc8c3525d82760dca92dc495092200ba92cc45109c919563138654a4af18bc37f84510cc9495624491f4880f101c3d252538492090c32152518c5e18cc11248e78fa6239c351524f8d460b044748915106549363c786a312222484473482d911a233c41647d18fa2230a45ec9151179492e24c9249892e00ba923c48f091600ba8dcd1b91179107e04f841f022600ba922c3df0dc20a9a921c6690ca1490691a8924a47f18c4319802ea47b2464445c8f9111546862e691a0a4771b2c27a847f015612b28fac6e323e948e628485a70b05217e31686d90c851f3e06b826d07fe0b9226ac13b06d90b16313885f10c61f2c3e7883311ba23b416284d50ca948de39c854e89ab13543514835906a48d648588dea467097c160523184b20bb4160439387261a8a917c43b0ca948b647088f9115d48ae07c82fca42b1e8490a82c0a4531a8c460922791f223b2912c3fb077546c68d887a0a4470c2c1cf522184be0c2c1d3521f8a0e14e290ec511243704ec2a752198b0612b445d89211109447e38c8713223d485e45d8921122120de47c8836a42b20dc47c8926a427088c38082268fb723cc3ed5211882a1152907c03d0486072c100520d86c20e3a905c0fb038902ee01c8299017548264878808a40f14442ca41078212041c39d520586220eea901c30f06d9480639c8546a3ff00ec0ab807ea3cf196c23a91e6a3fb072c0ff51fb809e106c2448452a157091412182a6a15342a4230845f215542a68578465215147e636d868aa3ef11c426051f58f12099c36051f38dfe47c624486c0a3cb098c8f251e7809a479a8f7c04d048e01fa08cc105023147b611e837aa3d704140ab8118a3d3098c371848d0d8147568ea82eea3cf089c0168456a3cb1c0417151e3809e11d403f50b98e2a1c6485c51e185320bfa8efc7850e7547761a2838ea3b70cdc1c751d9a3ae02f437182a6a3af00e405d51d5907220564878814a3a7090c02681cb044d474616591cf809a0914114487b921a21ea8d7c7810902059c8d787d310ba22ec8e6c3a50e5616228d7c7fb110a46bc0c851cb83c20f4c3e651c98f061b643ca46938d261e3c48887d310ba23f41cf869f0e591a4e34986970e5a0e7c8e3c901121621828e2c103023d46663c391988f9b170421287490156189431e88d50f9a20a444491910d4212ba8e1c0730ae523be44686a30fa223ba8e0c5070aa614e28dfc70709dd46f60b68171005d462628887872312166c24b8454a377248442e51b98f96248a8dbc13b036946d6279847f095945e68bc859aa367112c01751918dae46428d8d19507454636312874b0da246328d7c613095946b636f85cea35704ec2a451a986220d128d3c8bb0a1210943e9889f0a4146960d782d10359468e3168640a3431b7c3cc519f88ee1dc28cec42b005d466e3c385112333124c2c951978f0e46228cac9232327245442f519181560a228c7c305073d46360f0863ca31711e434751898926461e288859a872724544744391872601e41c8518586160e928c1c317063a089a8c0c77f0a1216a42c1491f9242247a8bfc5990e720f028bec5b30a4145ee2cc91798a2e146401751778c5e1c041108664a2eb177c23f843b09b51a26039807905fd1a1e343807d0d11) (ReplayFast.packedGroup 6 0x1f22479c48111e50c9e3a58326858b1bec162520d8dfe49628d7c5af235d47863c0928a91d311fc47451db8efa48528ecc77f24311a4e3bd8692a39b18b4989518f8c4e48b28c4c4812399230e3c088c2a2f31e1c8bc518580724762320c62d0c8145d63ae9278925b1e1c9334921809e46223e6c6d70f9924563799174921f189c99844078f0a101a486c781231d242e31392e09213013496d490784a24a8a482c77d25fd240e3bf928091fb054490648f98dde48c247bc3ef244123ce3bf9238824300e409048f1849a476a46dc0f923c1194e313865287471e041d146398c4a18e2327c6270c9d07a601a81e883cb00d40f241e7806a079a0f1c03503c5109e01b8426885300dc21440b1806602c2056c033015902be01980ae816700cc0594129808604a2093c043024d04b6021812c8257010c095412580860492062c0410189031e02080c6841f0114107420d808a08320f5c03503d5234e3c09184887f011c21f443d808e10f2220c047088119463138650904f245441347fd922a1ff2443c915110d228648a88a0919f245446947df92421f7a44dc92111b500464798010904723cc411483d91e620f23f4c8f30fd12206479889a90ff23cc44047c792121f1a410c90910411fc648487f090e3242443f41c990e20722428c87110a121264388848905f21c4417480590e22012458c8cf1161229e46788a6911b233c4464803919e200a476c8f911d9232e47c88f69087242c42148a39216228a437c86f119521e64378878917321bc45c489d90de2272472c86f1259220e437888291932324472486d919221b241fc8c9107d206646488188f8b243c3e24875921e21d23e1c90d0f852076486881c8e5b241c39648eb920a1cb2408c9030e591f7e47e872c8d4723c435147dd91d61a8a0e4c811039101863ef80608faf1f7403047d58fae01823e4c7d500c100463e480108f8f1f1c00847c58f8a00428d8c3f30df21df40b3825f2361490e374862724850e7e3c0839e874f1e041d343a18f020e821d2c78107491e3e3bd878e8f431df43d045878efe161a2c5c77f0b15160e3bf85828b0b1dfc2c245898efe162231dc6250c7518f6312863ca3971b5c8e5532f809e4cba986c63126194a260279288a427013490940bb81f202ea929c62d24a548460279210a48b099c92247cf8e0e1f3a8d0c7832341461e3c39186a40f1e1c90352058f1248128fec24323f947ae01d91eaa3cf09248f3411980760462111c04d044508960268224844f0134113422b809a08aa22bc04f08ad116e027845a88ab013c22a4453809e114a22cc04f08b11e9e3c287a68f471e143d147ab8f0a1eaa114c04d045107fe01e81fea30701348c145978f0e165a2cac7870b290f0e3c483c28b371e1c2cd45938f0e164a2ccc7870b311e5e3c18796817f00e405f40bd807202f20ebc63303ad10863188420823f00ec08f411b8076046a06cc04901b119963178664a38b00ec8e2413d809604f2060c0390181047601d811ca67f00ec09046438c5a190a323c62d0c8d198e31786628cc318bc330465f8c5e197a0fec03d03f9081601e8204840300f41004203807a080a218c03f086110be01f842e886b00fc21a4433807e10ca21bc03f086d0eee3c483ba877b1e241de43bf8f120efa1e0c7890781191631686448c9318b432447998f061e623cac7830f291e4e3c18792a4f71e1c93d5251809a49423e1c7c30021026e04d86c0a67b2be41768aaea677115c318841d0e754ce639d811526654cde35c827304e21cec99ac5130a2a00ba999c6b90d6e028491f53318de21942997c41b08a94cb6024804d05c54cae31686430ee6093498d53298da207841425327862e0fec92e5325a64a4c8e027854ca62718cc35c820105514b9e0d0862087130e24989519f87124b9c3bc4641a33e1902653cca726454c962a68549083a1152653c5e30bba329a991ccad0bd233da990c49501a6028298fc15d03894c36239847708414b3e2b692ce98eb4c345268c750b5631f298ec15302a21dd298dc7710ee6057c1c753198ade188298bc48909d54c562b5854ca6270e1c03f531198be10ec61d51499ff206247644fdb9e523f742688fda9fdb3fc479884d11fd93d467a8914f09a24522987c04b009a0dca986d30d0b8216bc664530d94ce169c53a530b871204c41b6485d8c4e1bd43af820b0ca11f4e3e9885c909b15043ba43278c4a2344420863b064e199c1ba877286ab2184485884d06a94c26422882b91f220aa8c0c48323014c1e01d8d78a60b10ec7435303807600f48d4518f84be463a980c28d0d813e6601d803d1f314bfe28785e70b09225e47c8896a5fb14fc39d52fb86421cea97cc78104be0fbc1cf52f78c2e482a97ac32711af235c47c884491ab23544858828a5e720dc43151c7a38e1cb2978c03b007a4bbe18792ee9063248441852ef870a0d0a976c22f1c3d4bae2b2877091bf237c4858894a5d323e446b52e782a60dba972c5fd1bed4b8e1f98e6ea5c31bc432752df8baa187a3ecc9090fb2018294dc0612536078a96ec8d51216245a96dc2cb04494b662a181b2a5af2bc496acc4d04162e42969c79f18a54b4695292a30ee922ce45987ed921a1fb2967c56f00fd4b3647088c0916b22d448492cb901606f2951c15b254523fe48a88ff0e594b260dd92afa55e)) (q (ReplayFast.packedGroup 6 0x214642e820b11c621441ab53978d024e5c33254ed881204f2097c029004604bca3854eb820e5372a74c13d29cf043c086873aa9cb122438394ca910710f43f5c8830fd5538ea6c87c8a9c31a9435984c48997199434544c389961aac26154df897e12dc36054dd82aa046aa6dc6dd0c8553663f68124a9af195c2718454a98f1ab435f84c6a3f3056c079917ea3e311eca6344ed88ea196c8fc91f108a9139e27384eca88701e4a21400d824a003410647e581161f94a4054d582b60712a69c2fd04a253461298778a99f066c3d354cd8d4a1acc26354cb8dc65042a64c15d0af133be3348ceea98f1dbc34754c581f60bf403c81c4a98703dc98f54c180fa0bf2a5fc30f06d548de09d923724b952f638082210cc152ee3708798a973095423d876f0d2152de0888091076205e2a5ac8e1102152ce088873aa963073c10054af820a046a1aec35d0e7552b631f84328fcb1f9405848c78fd2231aa55c09101792076107881d102552a665f87b31985529e04180c7015e1f9695487e4a94b1eb43da8c50a94710542a747bb8f76319a3fccc1b182a1ed460f4169820205a409387f10ff1528639b836ea93f124c2cd51b3a66a51c42a38137236552761258200a937496ca275499849a07fa8bfc03f22fd525e31f8436a92b035c20654938a221522a48c5e72361523e28d873a96bf1d243a5873d16bd523628785071991522e1858692a91304040925487846208bc864548581c2037c844548382ae0ce41cb54818116031aa3fc0ed01c63ceaa3ec037006a3e6aa3dc46b1d3151e62988e94a8ef3a5c2988da4a8eb143c2838ccaa8e751cc5bb874d19b151ce39f874116c151c699a8548a75f1d1c9d7546f8e721522a36c115005d51ae12f82c2a44311c49105469838e078aa33c29703fd51961e68a1ca8c7518c1e383c91421518e54c83d31455518616880f505e9517e1eb8a10a8bb00fc01c84c4a8571e24a15545b82b24cfaa2cc267077d515e055819483b70c1c0ed832aa8830c5ca2054558aa6141c292545381ee0302a28c6ff043e1992a27c6ff0d81513637c87a0a897210c194544987ba0c443ca86ad0781511e18b836c922b13cc8da891511222212a22c3d926cf1d149b3542f862e0ff4a179430a81b1b3ca06544380e60bf2a20c3f904da0f0aa1fc481095d50f645d87faa8774cdc1dd54398dc20f7c3ca543784420dcaa1ac1fb068550ce1c2941ca8630ff43d5542f8d6a0f0aa16c6e10f2950ae18b873aa77315449dc542983b2108c324542780e6046a8edc6f923b5509637f84510cbd508e0f0874b0c75508635083a68e4b1c943d0541f87962432a0ec30f0681101e3828406a8371d444805419870a1dd2a0bc30f070a0cfaa0ac2630555504e13182e4a823098c360540f8a121612a06c4250c79502e0fd8344a8130c4499b9204a80f092c17e540587621cea41dc83b10ae0e02a01d33707815006244920ca7ff1a742c153f58e8e1b549fa48ab914222aa9fec08f005d4fee0b388c2a72b1d1c9ca53f983f6190a9fbc75f04162174942d28506a54fd61ea878ea7e7189c3af8900a7e30c441de522d8df648b225cc4b90d814fbe3ef8910a4db49b40dc53ed8d3e4e229f5c6bf05554fa618583a0a7cf03dc26253e5848e08a29f1c6a50f5549f60bb8175077249f29f0c15b07294f7e226802e853f0a7c36053938a0e4e4a9eec1fb27b71b7432453d980e615ea9ebc30507494f5612d83a2a7a71c1c36053d18a0e14829e7c3110e754f361339204a79707bc15353c982b601fa998c48d26614f1e2e3861e8323200c0c853c5883210ba9e1c6fd0f454f063a68900a77f21c444c53bda5d218e29ddc7710cbe154421c8538a773199c3b853b7804a0c829dac67d2757197c33186a50e02494c9d58222a7671c0432f53b1839e07f29d7c3d70a4e4eb63c788a712354eae0e58642a753105422953a78d9e154c3a485070b664e96212852109524e8e44588a4a73b19fc9ce8770a7431cf4287855727094e7e2e6935ca73b1bf4239847b0cbd4e6e2b6867f0ee1032e13780cb05c94e661248222a72f074c111539587ae1e3a9c9c5570a714e4636c8792a71f11cc9c6c4750ee119063418640a71709b417453898fa223aa9c3c6d923454e1621292a2a7071dcc9c0c47b0ee9493623f924ca6ff1dc49bec2550d154dee0fd868aa6f309441c753778a7222b445f483f907e1f5a9bac15702394dce13683ba864f078419353718cd649e63679278a547169c95188f2a6df173430f536d83f60cfa9b5c923117a23ca9b4d2170f1d4d9e36a878ea6cb0904119890ea2fb10942a985070e9245f29b1c7c50fc94d86094935f8fda1f229aec6df0f254d6e3558792a6b31224272490b8eba249c49288e1115a242c29c86670aa21de2481c5a10902240a9abc7050f454d5631c852126a7229c46c53518b9e1e4a9a7c6df0b961e4a9a6c4f312294d2612f9348a697124c2e48592a6930f443c7928307454d1e44b88c0a68b1b7c3ca53438dbe1e629a0c4810b054cc62e38592a6271acc3d1524d8ef6097c1e8924ca5ff094c34552e18a124b6e2418582a5471484945c8a3117d4a062888592a4f3109431c52678d9a1e3a92cc25f074d48e6129868ea4631c0c3d14895912a22b429c522d84b223b2273c6b309cd488620a8456a4330e4c46e52158f86) (q (ReplayFast.packedGroup 6 0x315c5e48c45181230ac0b384251b8556763b495858c5a18c421a8c571812562c61555639a0a077c1ef83e10dc21e4c2e495631b1d560e5168a31084a28e2ab1c77328b6047cac68105147a2f24ac28c448fc3039404280ad0fc206eaaadd4d9100d341668283e10c5a18bc343877528b618bc31692ff2ae537be38c8dfc9a0b11ec104c62103bf0f84316862f0dc2077c3b1959d04123414aad8ddd1bf2558c346847b0ed637baab1c3e100f24cfcace86e107c2077c6828d6b2ab71d8c316862f2ab6558c0e2807b00f205543468d8e9a0b560c0ef862f0cde3132104d59d2b06077c3b183e10c5a18bc37082092b3e37e4ad086751a095686ace86e107c208240ef87632b3e19bc6fc559f8c5a18bc12a868d00f60e5a961c62d0c664b0aaced59d2b06077c1f0862d0c5e28dc6258c4d0cd6567c6a582992609567e0bd8d8f1baa516c8f5958cab3b077c3b1959b8c5a18bc3435599804602f2acbc141024d565602380431b41564e2d28c22997b18b43178cbd0cd632eaac6d58d2b231d9c3b48e44ab1b39243b58ea0ab071efc0ef4e9d819e13aa302c6050c1e182474e46059d1e18147455581874a55f63508588aaeb18b4319824f040155ae12782a883bf0f84ab586e103be55f4aba95832b1a1dd4a2d95811ad5563e9458524a6ab1b3c2129354ab1b1dbcabcd56f2af1560e1f0956b0ee2516c370957d2aea560c0ef558b884a35f2ac4c5d92b0f143c2c2558582ce3752ac1d57f2b03184c6c0557faafe37aaabec3e10c5a18bc370807700ea01acab1957d1bd61a2cabfc7131bf155f60ef86010c263a52abdc62d0c6210caabccdeb0c1a37baabad55b2af155be30886131d1555ae0ef86af0f6e1e8c6325569869e364aab0c03b2ad1556e035806d03892a0e316862f150219a454151cd82ae4cfa8cfc62d0c5e01a4033868a83bf313c0ef956094f7361c0c48d26936b19a453d42098412056c03581c493633aa40bf956a83bf473414c919f2ade1b841f086af0d7218b431781df0ee64e0c345824905c255fa0efcb4505320a744d98277041218bc626862d189626d44d886690c5a18bc982876f26fa1174aad8ddb1bfa38ac71780ed03be0524965c7d92595556e38c8deb1c0a39b474580eb07e6077c0a4883f05dd4c1674c87191c6d47361f0862d0c5e473403d9383271e312c6268669260a4cfc6c7530593661dbc3178c4d0d5e1adc39a854709ca30ccaad9305182947368cf956f07c21b84aba91cd136e55ea8e6c9b30c5a18bc03a91cd25fe312c6268af10cd20fcc739557baaea55bc8cf89b30d721cdc31786330dc255f494e957f044a55eaabfc773233e55bc39b82492af70dacabd529d82be01fc128929caafb26cc31786330ee21dd412a8389044a55ee3178c4d15e22e441f9820b1c2955e6104931f0ee955d68cf83e10e6e18b431786e12af20bc497f931b261e26ccaba55798d5e1ae431682a9241e0b82abac62d0c5e0bcc1c492ff0ee54a7612682a8a33f0fb4ab783e1078a1abc35b89e1233e01c403e938311fa0dd4aba938f09ca556c94e55758e6a15a42a4555b93c21adc39a8ca30b3628160b8816d247d278635786b70e6a18bc0258049009e28142a784ef13e6556c4f052c3849a08028cfd19f2aea0f84316862f26fa1dc40af933f1b1e1c546b8529d8c5a18bc6258b45189a1d2c18287570de21e84a258924a33f55d41f6956f07c20f1435786b70e6a1cdc31786330c62094448488fd2aee1dc498d919f080a4a7407a84eb08aa4b0a651c79b19ce328a94ec3750c5a0e2494e898112e21d2c182890d28962182abbc62d0c5e4df2abac62d0c5e1dcc345877307c201e4129933f2ae735c4ab8c7191b0155be1ef8bc284bb3a1c74f85331b550826ab194d48393097410481dd060e0722ab6c255071d55ae6ea8ea90312363c6a59569820a024491f55678c5a18bcab2c07b00f21a2aab1c07501f603dc8e6556198a61abc3d1555f918a4a1c1d0555d8906161aaadc5eb26092fb638187aa97cb179c2ee8be497c72f8c2f08beca77f11ac2fc84cf087a4efc28155598d4a1ab4172555783a60c82aaac6dd2345554e0a985430279554620a8432aa9f124c275554d8a8a1ceaaa5c247044d552632d8770aa8f072c0fe554581f2475a1ddc31d04e20eea9ccc6652732197aaa1c649049e468a57ec4ff09f22bf2aa0c6e3055954fe0ac8118aa7b03e4262553b809601240da553982e64924a9a5537891a171c2cb553582e654cc1e152498e724922a99c6bf04e209cc8bc553181f64c7aa97c4252a1154b61ee8794a2eb189c8ba552b8e26136aa94c70305f549262cd84992491549e2888546aa4b07bca7941bf8fb206faa91d25f02e61afc1e151f38c5e47caa90c48d230d547e0b9949eaa3b04ec2a6483981ce0bbc05692a91071546e089851aaa330c5c1dd55178382159c310551591ce2092a89c8ed102154460e18620aa1f15943b8877504aa15248d5931d071d54369e2842f082a151aa85d2e91181542631c84a9111b223446c4205849e0812a83c479086d541618187deaa0719f43bb5501912e136aa7fc3750aa21dd2a7ec78529f70c3c39d54f983b21922a7bc25b073d53d60e58222a9e70c448d4833f02ae046aa78c1fb0dba0a9aa77c2af055607bc134802ea8130e1490153f98dba4fe2471c7892811) (ReplayFast.packedGroup 6 0xf74b275643891e590aaf2c24d2bc958861249620abcf11dcaf35469845e51a2a6bc47529ad52fe1c294bea2eb1bcc8ba54458b865112a33c24b28cd52160719484a8ff03bca3f53658eae4d92487c757121d2426122890891ef1e0447b412182aa048246dc25111b5576604795d8a9eb090ca7a568f82aa52baaa8c4712aa134160788d04ad1b10245f6568b88ee55ea9d4c471275148462389210a3fb00f48fe56898e0e035c174568784b60fc41cf568587fa5462b2fc3152cbd5a0e0fd93dd09765502b40c1670b0d59fe2f48586acfb219c1d2567ba3721e82b3cc47b0af54a461289290acef055cafa47c988d603bc3e441298a6604040945675808605143ec567380fa01dc17f409b838e079204cc0f501b2026404d56718d5613aab37c5650a99525e23c9496acdb18fc100566b82364cfc01195fb03ea475ab34c0f914f9599e35a86bf09dd599635286b5054d105e20b842e907b20f4406566390aa0e0253aca6714de29742da8a74acc3027c04e86c0acbf0c4c017565d8cae1b029e7c789279d193e350869b112e238426d87130c9d596e189831524b54f462df93d0acb311fc2545657a72a0c0c9f742e78a9a21342a342df85ce1ad416f42c38dde0b0ab2ac6270dd2239ab29c67d2979594636c8798ac9f4814b26c6ad0f3158feb1f84c0ac970c5c9b9564982aa046ca5781090b31591e1e483a0ac8b03dc53ec09123ad299e53e859f0b4a168c5334cc594de33142e18cf6aa6b1ce4a9a5643816e590613480a0a2cf3d648b684d122cd58fe37191d7098558f60cd859694fb58f453e85a914bd58f62d885ab199958ee2328411099e581a45bc7db116e15828fdc4e72442584c8fd86ff09d558e62179613082e1392b1bd4d910a558d622995e108ad58ce03c8075038958c621784330db6190ab17c2910d8158462679610ac5b00dc23287daac5711cc03f55df8116577a936c17b006603b40a0926cac53057cb0056278c2e05742bd54b38a56565a157c11329650a9615286ad055d589601191d6ac47484c32f56218cb6089ab0fd2af0379587623c8432ac3711d422b561983fa55541005617897602f2713c15f0ede11ec2bb4e259c4a389c0838faeaab7556c0dc561581ee02f2b09c41508e210ba463c4770ae517c607184d30bea15fc06388c70be102be04280aeac23118421e52c982824b24093560f90b61fd2b06c247071d582e35584eeac13023c07880bcac0f14dc21e435986b21ceab02c24f23c5580e29b8c10ac0309541cb55ff81224612afec1052ba557ee00a801d00fd57e60e78320abef004c00d807eabeb041c08d55f386621ceaaf8c461099e140aaf7c07300ea0d64197838ea4db010c93655ed91fe237432a55eb800e02baaf4c1070239579e25d842eabcb0cc410055e3823a0ccc39d55e18dfe1982049c093012a1b02a56c4792959551e1219546abbf134406355dd856e0312aedc29b05ed576607891d6a58b00e407b807ea4130f84a5d4c75883210d2523ca4724124b142da85b918dd291e63892088b5b31d42d695d90b8616fc52355d98b5a29742e28c6e8b5b16c42d485ad1489575e27084e30d810b2616482d50d8156d613f80b0851708ccada428385061a5c14555d580ee01d4219802d0401574e0ac811aa38701dc8e155d1845e071c0f355cf84aa0934321400590fe1f6c002843ca59703ac965409981320b2406c55cd859a089401280d8ab97022c0624d399d6a05f475f41df8dc2077c3ca4d2b9a72061c0be8d2aab930a9c15680f90179571e2998dacab8b18ec467c8cf11b942ae855890906da089a53ccc4b0cd231324dac9b514f1570e1c292c2ab8356f45e155bf8092018c17482fcab7b0fc45c84d759af235d2addc0df1abd33463378cd0ab73128c07480b2ab6f1cdc0d0819d06e556d61a5837aab5719bc62a446988d23a042328e98a5db56ac9768e0aab6705246c24d399b7a05ec69c55b1807a00e4156549d8c5a18cca4e4cef81de03846af4ce98c5a18bc6778ce8ab5f0534081811aab5b059c5e44d799af20c946b653bf88224efaad5c23b046a37ea234c46d08d239da94dc1c7253556a66bc817d1ad1569e07280ed1a85569625d8434841308246bc55a38036018c05e550f9506375294ec33b2585486e74c860f1d41341604780d88413061c69341df9a0a08240af83e103be1abc35b87350d7218bc31886e1273e516cad18391191a543c1cb857700ce01bc94e80bd011e13ac22a921aab471dbc634cd8f0e263602104cc690411359e6bf85331acd558e47688630749543e03a8073072d326e15b8d64991b01ec03e8396950718b45414c698dc2077cac283e11a0a056c9cf91cd2ac6323464d8c691b01326e317863108ae01f49c78396991b1cd4a8791ab072131a63168631086a1abc35b873509ca151c6348d8d1afe133c2978c8c98d335fc6c684cf0a5e18b4634958b1935558e8e68d849a0b077c3708d052ac6561630b8792aac7558c68281df07c24e7cad08d852b421dd43b59584ab43055499f5591824e22cc2af53bf8a5e4efa682cd052ac70f84ab18e490ee65642acfc105023d5646316862f1aea516cac88c572b3b19a462e5563aace4cfc6ba4a83950619d451c47e182f61f82682d5631a0a077c1ef83e10c5a18c437087690f264e7c3b985c9086a567408f8105147a)))) (q (q (ReplayFast.packedGroup 6 0x5984baa57d988464f72bebd6eb27315f5698f815d00ee15ea29dc1230a755f4eba0975eaa0b1d54a8257cd8b3e5f32a08c6e103be504221bc477086d23be4779658aef75dec09357d18db21922be7c03f007a1922b7cd6f92e655f362ed92e0a70b14249c257438a0e5d0abe5c1cb05515f2644584a8af8f189c379848311d904e609c85150229506e313941aaeb707ecbad8648af8b0c5c1fd96b502de4c3c0b5923eaf87013c99a954d02295f0692597bf8d6e1ceabcdc30b0e8a5e6abdec3fb2a715eee0b99536af73099c1f5572dae5a0e92925c31324955ede0b3858899fb2c841108cfc8cbf1bfc32f57b5acbe1ceabd9c7450ef6141cba457b18d3e1ca41cf579b8a0e5e6abd7c56529255eb61c28776877f0f0c1df831107d55eae2d4940eadb716a4b6d57a9884a5962bd3c70709d55e960b996b4af4709b41ff83beaf430ffcb5d579f88fe23b2926c6d30df64932bcec6fb11d95e6e3b08692af33059cb9e5797809a013c33248238d7e0aa2106c20d10461fcaa45c75529155e5603e8224ae7b1424b9e579383960892bc8c6e90cde1d4432846458dba1912958d2b103755e3e01b8526af1b1b6c322480f90de203aba4c6272e915e2e083811eaf13124c2cb52fb805600b497d5787914e211abc2c4f52cb15e0e2499262af03086ca5f470b884a1d2431284810b4e1b24974888b11da49e438584a8aeff1014a1b577d819a03f2bbdc0110fe55de6446976aaeef1484bbac8a711d55dce31386f311d95dc60b3975f2edf219c1d1576d8a221ceabb5c5a7287d05862b38160aed300b421596b8aecf0c6c01757658e0e124c3605763812205e2bb0c43309855d7e0b39710ab0322ec8dd9580aebb008c08d575b8846149abacc70709c95d5e07692c8aeab0abc0bc543dae2250f40c95753acfa5c42ba8c8612e9f162434e8900ae9b1704780574b82ce5d04b8857498eba240241ac2c1106a1942489d537266205c40b68912ad470c4cb5157478a121bbc12f87810d925c44b9387230e525d02ba2c6fd0cc15d0e2ab8524ae831e0445f88c512024a1c34f83a6ae7f11dc21757118b4e5c42b9ec4830b115c9e2d384812e4d5a8e13296a2ae7709ac10e81d6ae7300f401c82a4ae671924b998642ae6f1064b995735a7ba4fe4b99c479085d321636486c519095cc624484c6ae5f122406184eaae5b1ca4476572b81561b5c14342f580f201cc17a572988fe12bab93d2292e215c962699116ae471b5c476572184a20bd2b8fc1f5068d5c760ab94aeae37099c18883db07814f361ed93ccae33120c2c5571780ea01cc1ca5715aa6649241e057138cea345225ec3c30d6a1eaa25ac4b5097a1b02b88c5092e193c1e82b909302f63c1ab87c1871d955c362408588ae17024c05e5709830e3af2b83c25305f918e62d38638ae0b1224931570381f20302b80c6a50d661302b7fc47708655bf636f92708c731d2436286750a12109424086392a161622b26d64d07815bb6b768fbaadf719f4330519d8db6468c8ce8642adf307cc017564b83e6075a1fcc3f92c955bdeb5c96cb085d5bd61ff96acade717040558f00ade319f49da86430c8e11c420a86db085d5bbe7f08f8903123b02b76cf6d02fe3e0ab75c04f089e00bab74c24704495b9e359859aadcb48a42c456e3a3fa0b84174824b2d795b8612982feadbf1acc1724d0d8cde3432b6ec701043a075c1028660adb714242c456d9809601240d956d7868256bc90156d5ac26468cb69c4752d9934066808cb70bca33d2b68c5090d9616ac05584f523b15b3e21796cdaa861a3c8d156cbad7201f423c96caa4a7494c11256cb83fa190ab64c6cb050d5b1e0159630ad8b009c28d56c38efe142447f56c18c86462c32456bf80f2091c08d8342ad7b03d417f48b18ec2189c21d95e311d60d44458853cad77035c0d8519d83e64672b5cc6492a8607f2b5bc8e10ca95ad618b83fb0785498e3839262ad6709b41ff83c28d47120435188ed250e23048c456b1812202faa4cc3112d6204148d4949906815ac618894f303fe01e4126811b06815abe12f830b109f082c1a982c1106e213a9e5c26527955ab61369204ad57033c27356a98d9a1d0c31d56a7891a165a925c739062a492c2cd45958b2a165c28c8499005d5a9628b84970b255a8e0f781d6a8a304ec228920d0a9e514428a925aad43097c37a95638f02558ab4fc25926515a76367862503c209641e988e7104a4642b42d4310d6a5a12b4dc66b10b954661339518ad3345dca5e969788ea114ab4ac51126615a4e3be86f904be0fcc476886311820e9c3958588aa2b0bb412c9515050d5a4601282652b913bbe05583d31ddd571636286692b8a53daaf6c82f12394a163af820b250a53de334885c878f0c141e394f699a319d466855e38c4e57b2276c24909d9526e317949aa8071e24a01543b8f1250ea93ec78924f957760ab95e2ab7f019cadf4005808e001299bc789266d4cee027933a91d31b2447451d9890247629e8c74527a14b2608092c88be3022c2f84be5811657725f1cbe517c51f9606e87e4825f01b409751f184aa47c2428c75f10a14a8e28492a2a70b1d249c2568786165a1a094c1450251577e07195deab6b039cada41c98c4a0722ae6c0f52b99529e06e94a6a3f309548fc5465878e5192a2fc3d528bd59b6127966cac9f) (ReplayFast.packedGroup 6 0x6214284873f06161e049e19357142e4be4430941b147562761e28509310a1cfc3aa830b0f0262742d38811313e1d94591975f079a0fb445f87a5283662865a38c5f300e2aaac4fca39239228fac4ed29f0eaa1e04c4e8765079a2a7494f8c0b300e2ceac4ed29f14594fb6284878102ce5d7c9f69752b10b627c94f87b30eaa0c2c6248c67181a62745a698071482059cc428ab0b13f4a7c3d9875506161e041e28c4918ce303428485a72392204462d577786f22d32408c73f0c4a5ddc21286cf102162763c08765148162663d98a40a53f1ee494f5895917e231448092870d3e0e9294fd29f0ed31efc3b4529fb13a4d5c9cf989927861cfc3c08c472d2a4cc428298950f4e0fb451f8af9253e317ac4cd3c30afa6262c4ed39f31371ecc63358998e7e1d5462f866f06161e046238af918be1424a5a529f8c4e4a7ac4bc5ab0b823002c4ac75506161e0467898811631167e2cf85b71469624e62385ab147d62462ec8167281d16d62da8c0ab11f623c2e185bf1459623e60585c1147d623636c97ceb10f1094c43588b892648329ecc07727b16226b5880bf0932461a477c47f11dd621e2799658b10b096cba9588386f22b32c40c66f29694be618592f896d719d462d4ac99592601c5b5587f9826177460a4431882a10c2a10d193117a5082c3ec0cf01f92af63648abca3d31e1c317870123d156460a29590b0f713ec26d5879ac1213aab23c1672c8d5086a10858aaf3f1b4cbcf587782c6527ac3ac7810df2097c476569183de5a42a14d42923212c8e0b38b22969f13fc5a758578f06615a591c7810e7e14245915873ac1206b2c2ec40d03614dae9b587a0a37361742f491b8b0e31cf4367863ab0d71c1cc3554138e0e504a34cd287125621943e8850f0bce1e8434c858ab0df311c0b38a3eb0db19bc8ba586b81ae0b8ac34c5c91849619eba08588b0cb059cb86c5af2e19204640887672779618ebf28922ae9f059cba7586188a2153ac2fc5eb18615e662d59798b0bb1bdc2f487a0a6b74d6c2cb585b8dee17ac3d04b0b8df22c2ac2cc26305c506460c8886496171bdc58554b58c4e52d442e583f91c22172bbbc625084a5ddab6fc6bf2dbd0c36315830d0fbd4fe6288878730aa4fe42a3583d829a04f2c19d8330ed22e42c18c3d3300b0964176972a8ed360f43b4840330615e46c0287a28ed31da41e2983117860c2cc1e83ed08162bc49e1825f189a0e7cabec86311c25e423b4c76917860c2c3c08755307a0fb439f91c91896189451b983f187e14242d5957cb07f1da48e48c4b306260f4205934315e24f0c60188cf1899522e12f83cd01560bb41cf87d32d911da6c188bc3307a0fb439f8c51146e170c1e8948b2f3614246198c3f26ae1da2ba8d4a518a52c8e2d597412ea260fa3b4c30b308a4f0c0b18b2311ee218c43088e1256e1da43dc8d06a507097c94158578e0e5042c2ac62f2ed9614e8dd890cb0a30f148e4584f87920ca294fc25f06161d5439f85071202218447b839f030a4a7ab4dc30b074d233eb4d88cf26e14a0e1cf92830f1d61363338662ae871cfcba14b238f722c8aa79c311068a0414a79580988961082b9ac03f00721322a25d44b122d4eae8d1961327554fe6189924b089e46f28c5d3dd2e6a4fe40fd918b004e01d41299808b0970f34b4358498416218495b83528ecb16ac3b256b7924a1e82458c6f3116122beb5b88aeb08b14442cd9845240d1da63aa820b10ba1da41a958478cde23dc955885cb08b12342eb58438b860f44bcd584182a204f2c0fc25f303d55f60b389012e822184abe583f82ce55f6abe83a6b07b1e9cc1857238f02096cb91583b891a172c940572388fe5c8a9b8c73f26e15e461059790b07305cc9249522850309f414088eca40b0f7490286ad2a59238e1ee88e2b06f59840bc572d879a096c365972ca65347f41b748d58d8a0bb4a1188d5265160d60489614b0675facc18c7b318a5235e0f0942311ae0caac17d3350a9560b61e483cd152160ae3a9929f8e7e141c2ab87df253d60a645f8582a51714949458582b04f035c3839825a4c61afc172582384de0ba2c10c7b918a14f46914973ca6a7109493c935327a1607e37d847f11cd5e76241979c8ecb142439f830502ce0f243b285890d421a748e383a4b03b035c0d9581b8d6a0aaac0cc7392ece125c2cd5817877a567c7ea581587f20eec112581384be0e923b2c3050e7e22fc46287d11146210c943852506520e943b2869f11d560462469280b01f1b1447655cd848a5732c06d6cb2f9e01fab50c6272d412d5e5ab8b52b01714448d5576786325d9ac04c0bd0549601e37083e10f296016359918696af13d45ab580382e6481ab7cd7cf2df1600619a873aa6274c4c94057c1af82461abffc03d00760d129ccc4510dfe4e62927c6270dea082c927575b8dba5d6a8dbc405236d5ff606b82dea687172c9a157fb8bd24b829ffc8bd27fd5f963c091932fc9230e0b385ab11855fe61218224afeb1be4bfa51b9a3724b6abfbc1b3035e025c06c57f58dee2c1abf9c4770af55fc623a854cafdf34140d6417782ee05d491f54c180ee5302bf6c7850e0a47a2bf5c4090f4d5fa636f952ca3c3059c8f057e7a3265ec2bdcd7b9078512f6201817309795f96bd888feafc7122426257e188121eaabefc4b30d815f761ef9518afb7)) (q (ReplayFast.packedGroup 6 0x50841d389230d361e82b8cc50f2e315e9e24497a69e1b3c343cf8f189e1302ac7845819b1f261548c38499303148be3ae922eaf6b1e1c35b84992f695efe3c397bf0b355f063c385112f81603e3ab87a0a7af1d7cc2453c18a124f0234ac16727ad1a4e312980e89631c9c38e87230e521a4a255c4b10d2a12aac93c62f0c5a1a32c92c6650cc2106cb4b42c187de4be410592f30581648e12781feb2430c7413883c2865b210c196522f8de648bac8fc497084159fe241967eb23b1d34195591b8b8a1b4c9ca540b87b65c6c188940b2e3a4db2c8cc091005d5db63c3976c91271bcc21d86270fba0e4c91a88932a5754ac8ba59178b563fe2c8ac1af012e06cac89c03d00760d0a960cce7258164464228b98b21f0cfcb3b8344b1b747f433298db0cc1642ec858b92b21b0f748e4590b919e2f1ac84c3fd0f4d641e5e588cf172d20860228820adcf5b9c3d559058b7a29d21dcc3b92a65640e23a8454b1e31894c78488d8d9e49e42d9888cb03f1e04c0f59018d4a139213ac1cd04e963fe24685c7098163f65e698fb87a229029e8d2dd18194e4e24193d097f31d4c9c9476997f21da45db58f9b01648742398920b1ef0fcc1fa8b78b1eb035c22884e6b1e71574c1958f18da248b2c77c44b09c9621e92087a0911b2234c43427d8d4209f2c76c0f9295563ae12c83929e2302ac78844e18d7e138417458e9884a23babcec25f2f3946068c085a926d1639e28484250b4e149ac72d3312956166a392c77d0dee11fc4768863124e1c941cf5779884a5de4a06480191162002457c123040e22bc29e51c78efa0c2c8e39222b1c710948af58e18eb646e2926c5c52499637e9188c1aa5bb16fc93c92dd0f1d63763de8c4ea7bf1bfc10f84eb09ca034c9ef58db88ea093c34858d9891a166ac6bc44b0a9d59ee2f3967b1209635637686ef1619634e6138675185563466168a310b62308ac49d8930b8616a451a58cf8cde19a4687427d84fa12ba9d3c4f308fe4e9ac66c8f32a165032c65c70309c9632627298c788e6115ac62c0fb05fd63062d798c0b187124cbac58c18dae02ac8ec58bf8b6262bac12c6672845563ebe685092b1d48de181874d11fd46de09d870701ae10148db81b3304a48dc10d8215317e51c4a8e8549013a111439c82e5120e0db2c5fc15d00fe11cc2735237880a48dc92e9689089609bcbb3582581ae1c1c07d9824b17b1114273534b804a00a40bc529b8a224d2a410c22f253500363f888210019020e04180c4b1771cec157858f02f162c614a9546aeef150439d5651853259a28bdc155023135ce05f80c12d625c0ca29802300e60474b764b2381f20bfa423d279084a5de2422c7b918ce30bc42288472eee2d341818a410e7e1e5437086d916d62ac45918c5a908f211c42289d3139e62a45e69715185e211c3dc8c6731522f344228d730b92314c2ae8a41268630342e094f303b262c439f8425281a236445385289ae730bc5209343181a17044e989cf2ca245ec9048c5b2d6252645588425005a02ac21a8f10908f21143dc8c670f2e21143dc8c6731522f346b998bb185e31242848a410b5662f439f889f0a4e5fa442358bb94821ee463398a9179a2d341e99439156135ce6178c490a121dfc422873f0f72319cc548bcd0ec60d246b9889f317662f41c88b4d1c725412c5ec8bb189230bcbf48c0d2e22058ca2458bb908a1ee463398a9179a0dd4bbb8311067e0764c5d97e9181962ee45292e9185e5034c584d73985e142452085ab108a1cfc3dc8c670a4a149c2ae8c530b9a211e606842531612116617873f0f72319cc548bcd0f121d543b18349078a0f741c89777169a0c0c1948841108a31243bf85090fbe188cbc58d72908b0f1461798a9179a1ee463383dd169a1cfc520977706060ca442388a71006211444583df156262ec60685c10156064cba18163187a465c60f91b518a6172490358bb8f724d3c6335219a4322172c5cc0bf2d6209cc1e058b784163182c5ac5f922412c8e1e98b22b16702ac55858b1a392316a9e9c26d27a562be28785e525b562b6a228c2eb15701ec0e258a9919e1ecc617555d82ce16942ed955ca87f16bca1f58a7890223b2c52c85f2a8e1982c51c4032a71627e3c194faaed31b6cbb457658f0e5d925f2c0e117c904be032812eb0b71d64c2d58558f0e6152be2c62d279d50363a4940ca8231e0ca0856578d725f1293cc74924f132163638c84a8471b44a1151f9809247e2af2c1cf2bc955f68f1807f25eb0124273529f8e8e595a8c5c4812a11452603a869096471b44a1181e125e9233e3dc8768902345247c847698ed22c8c408989d2786317c467989f2afa4be2467cb23102262749e18c5f253e302c51f8763078a0f241e68b4b155e462c62c88cf313f4d5c57c58498616612497c589d8b9262169138792b103109462d541b87920f345a68c6727db601c558481196464a7c3d9875506161e046338c0d14821efc2e098330b924e4462d88110a0e1e4c355928118792c8e3dc8b22a44f1a943d14b23a7da2c8cc42929f0f02506c3938c010d9248c49ab87a318262bbc373847f04be489c97c541b9646621439f875506161e049e193571886620457753eda7da2c8c1e483cd188e2d0cc038aa4a7db28d4591c30b0eaa506c59183ef0e7e62749f69885253e4d5c573541bb13a) (q (ReplayFast.packedGroup 6 0x1dd4932847b06de634409d8572b2071ef463358d18c5e18b434387750aa21abc35b86a70c621594b0d98d10f264e7c2e484e51892316c6178c3d181a307c2f29384b1a318bc318862d0d0e1dd42b2961b2c3a154433386af0d6e63442728c61187a4d4c60f85c7087631242f28e86b1a3154435b862d0d4e13049a9cc5b18ce30bc61e8c0d0e864d4a99cc7350e6e1cbc0cf819b2671626e316862f312701dc03a868ab05f18bc3189902b02f18b468887731a1a5ee46328c532b1a4e7cb458c2f181a62047404d0d8c5e3432c0ac62d0c5e316c3348c60b01b2bec1768ab09a2f17646244d0d9a1a19d43348d169a1b18b43178d0c9a231dcc6644d0d9a1a3442bfaccc3192a1794665533382064ccabdcc7bf325d5a763168633052a092c0ff5523898e10d2a8bc1df07cd4e063ba847b25fd4996316862f0d0e0924932532788f61a2a932d3810d15326e64d8e1e991b323462748d584b2235266bccd70c2618448b54cd7a176183485a4ccf96ee2dc43358b749993319c3dc8c64904f3ef43cf8fb087f31ecc66b432d89025a72018c3fb0f4e0cb49939265048e0c5ca91813b00620e5c66483f9302a0f14a8b8826991b60cc6674827904e32343df8c52904f058cba88b49147a31146158c4f0e9a14242d285dd281e22fc46288a3100a209c29257518f6a59fa3ddc7bb2ea2313a018c32d00620fec3d38317261e238ca52d4a518c61ebc63254a58f72626a3ddc7bb18c61ec463247bba94a1eeab3fd8331849564e139816f2d690fe6018831707f64c3c93293270276057c664816f02d60fe29c9c48109062fea906c6270de64e4a646cc65072e3234a94815f264933261fd926502ae057c0189327048e0c5c987813b0786483409c827307f129d6c828a6714ea16dc66447f1b066313a1fcc21f2dd660ba196c3fb00620c5c9859265264e091c196831707f6548c01896570fe25f74ac7813b28121e2498595e907f21744ac9967f146e30fc7f0879f322d59fe3db83f8ab2730b43d88c24ab1f624cc6847f180620fec932831726164c9c1239523065a1fc4a2ec59f146220ceac98c248b3f167c51b85ab187d209e308818e8ffb209c41947f18fe251741fd9265062e548c9879327040e091c018965707f204eca04954726160cb43c4942b266e5ad4289816f0a2a00bc10d821f2b1e1e440b183c532121ff2b38caef05da2a923fec5cf2ce2217c3248667096645fc3608709019e06cc0db87b7189a28dc3fe890eace31edc6268af118962d1455382590cd223527d0c1e11f41563e9c887930dbe04eca0496710ad214fc1c496ab0f6e563ab38c7710d1611d4a8e558f8efa5fd451b8c3f168a2a9c60a8af11806312c241969ca8bb1fc41fd813b28120faaa1dc7af18a11fc6018831707f64c3ca1d43f987f60fe4c8487f12fba319a3f8c3f932120fec932813b28120c5c98580312cae4c3c993852b06921e241cc954728ba563c63395e9266e50acb5a85130a2a05bc017821b043e2bec17b82ed1ebe3ec47ca83f703c221a462d87f110be04ac8f881451f71563ec848ab08ffb23743fe818ea8bb0fec09d940932122d32906d6b3324208921ded7b907793e66016821f08a9268e352967087f30fec93287a7264e091c018831726160cb43de8c52865b04ecb3785650ee254448f1403180624d5c19687af139d0cb601883f9264e0fec9328247065a01b41cb83dd13910cb649e83fb24ca0c5c9879327048e48340b1803126ae0fe41e2958f027650241ba89c912f25f74a2e89bb129a07843a58f99139e1e7c4d185ab281e0cb445f558f87f60c5ca9189aca8bb01b403580170db26032498c5b72b1d00c61fd8017264e499412382250f4a01b418b8031072e5ffc1ee89c3139e1eb44e440a58dba19f4321403187f65174a8c83c52fba099c09d9409002e4c9c9328247044a1e949068163062e548c3c489ad134624f44e789791392624c01889bb0dba5f3a018c931006202943668999272a1b8c48891f3117659fc4cf545d87f604eca049265062e548c4d689a3127a16acca189a3127a0fec09d940912f225341e983172a4626b42d583eb28ba605aca1c03b007e24f44bc894d07a6258c0359721002e00f41768fbb1f5e3e543c881e12d7226eaa2ec3fb0276502418b952307d617542ba86ad0d7e5172906c017264e0fec9328247062e04ecb5983c3044a1afc0358013036a483406c544ba8961e3aca0d7670e75237e9a688df22e9582e54c80ab145545a6352960a9eb745bc7ad84d122d164fe28881dcb27b19f45e3593b8dfa5e5ac75c47309c958163808221324a50422cad6a5237a16529b1c6d531d548565e587b91791143601e96048a1717240b9935a83bb012c027854e81534d8c06340a5b236246c4018193014a02a40c789171146246497487450da6109496e940d275e14a411d846f03ba142c2868149242964e62e084251e2164deaec84e6b26b0c6439d59338a9e158c22a56e7a4925efaa92d23f0f0e1cec28b9525005d12f60b984bd0e725b9ac98c9a3134a01fab15c04f2c5564be3db8c64ae6b1afc3569734b25b18348a64191879a02ac0c893d4b25713cc7f85647860a591a9eac3cd27a94b36966922e85831bd416059298daa0f643c758498b8202ac05f8f20a8430dac0d2836ea68f120cc57934709bd1a662f3850f0d32) (ReplayFast.packedGroup 6 0xec3198631012e04140174cdb875a0f9a667c6af0d720b841bb8e728393072457d48d7823a14b40ef88d707ba333c206980d05ee38a2667ccdb199e047446b83dd03be0f14346862d0c5e318462d8ab114822f343af825b06160e7c43188e12486081c1a78d0d0d1a1abc35c82e105c657640d381a9034234a429a817b1b253436572877299b714b49e84ccf823a235c3468e3d1a1a0f74296840d0d1a14b4667837719b5333e3468ccf1c91336e0ef86af0d7218b4317863332461a1c9c192ff19b534360ef8ab099b76424aec82e2999f1dcc6864ae5b1365b8248ec15d25ed235e0ef862d023a0f14346852d169a0c0c62d93d115621d2c36887730cce235a326c1df07c50dde317863304030924113411d8d4e0724cac891d1c9a1e5408e414d969a641462d411d8d1a38ec66d8d210ebe1abc35b86b90e6e188c31686a7023a0f040a6930724fa319c62d8c4914821b342d8929f0a1230ba0a6c68d169a1cdc35c83c11c76336cc899570823b1a3471d8cdb0a5a1abc39a86b90e6e18bc0a68d9b023a644c19f834123a6040c0d2819f035248fc6de97bf1bc2356c1008081028e037c17180c515ca2c843f18167100e06e208ec11d1699080639b862d0c66644c19f834128ce4cca0a6c11d0d1a38ec29687370c5a18bc319834f1c26089c8e98249067e39a43b98cce823b14b43178633023a384c1138249302a39a208ec68d1c760ddc191862d0c660d3c6cd864d023a01e40a682011af11936191868d1c7618b431786330c62040c6bc9575040239a403e864d1ca604dc22b411d834a067c0d48dbd1bc2356c06f95cb0fc6201c0dc811d2b51336e025804d19b5247648e8d1d03be2d3455883d3148134765a68c6707ae290248ec68d0a5a1ae439b862d0d4e18bc319833f06824f4448e992303be319cc7e93810555247629693d10d1a1dca29acdb51b220d3c6dc4413aad237620e4c52d0c5e18cc158822b039210346b88e14839314b415886b90e6e14d41e18413078218bc319822b316e36d4520891d1bb206846aa808b03920bda48ec17b1a621f2e14c82f68a6b274c4e7957088270ac4296862f1ae21f2a0e4c62f18c21d7c37a89cd13a218b462d86330a5a0ac41158db51a3a1a3470781df2e36658c6338b4d1232245c48e8743060607241bb88e1256e0d5c9f98655020214d4209977a8f9718bc2968633056208ac70a9961075a14b49e8862f18c218cc158822b1c1a1a343b9866710ba23743e5980d32c718b462d86b70e6a077cb8d8c6714822d3436693950b3a16c42cc8c48b2c31ae439b86330c620f040b7816b13a6273c0174cdb9b360d3c70947698ed2336ab57c75f0dea0fbcb57595f99b61ee466c595d80f601f41ca595b80f601f41c74d138c5a18c49cf84348d1b344cabd8d130a5a1a3403d807d08ee1dc41ca5911b2b63a0a6f4d9111bd151eea3d846f08da3a2aa3dd47b1d41656e74c864d1c3164466ec864d1bf163ee31786332a95562eab896b29a271a3468992c3067660546c75573b206314a6f7c3392399344e6f78d130d1a1adc31686a70c5e316c63086691d0239a446d8c2f098a10946064def8d1a18b43178c5b18c219a49824d138d1a14b435c87370d4e0f14689834507224c6c12882a71bdd55c60b595709a27344c033803b0d4e0f143ca86b90e6e396c1e081052ae305bc91f53d1b22231926b8d8b715f5344e29683c50e6e055c1c786a70f2a1ae472d94f307811a3635c87370d4e344c3ca8d710d1a5c741e08e5b979a63ec633468d8d1a1dbc316862f26fa4e3c6898d711cb6394c39a95af0a96366c2998c3c9ae3344c12a852d2ace467cc4d917f0e6e4774617862d0c6655c46b894670d6e1a9c262862d18b6562c6064d1384aa14b4ab3838f233e626c8bf86670d6e1a9c1e283392ae60bfc46d81df098a344c61752dd8e924b72689c62d190a344c3a293d118b5344e3168d132b16322aab9c2552ace14b41c783392ae562dec5b8b98b2b318bc630595781f65352caace950c1a3a7a717cddb0c2238baca9cbcd07de2e62ca8c52d17311a36317862d04aa14b4346807b072932265ce8c771912233c5e9594fab5e5282ca6c0f92bee475aca3c47b328d652e6b5994982f635a2ca3c253324d651669e84a51ced63f64e986b90e6e55841e098fca5bb1b3496e594383fe0cdc155592f84920892c90cdd71bba0c946f059099c4237fc13f8d34b1cb08e411e8dfcb1a318bc318854308ad528639b862f0c660db448494a0b02f093c286847b09954d4e06984ea99671ba43768cb28a5b6344c0b862d0d4e316cc0a86c50a5a0e1466481df15624e7c3c98c0d0b9230bc52080ab108e3122296d8171bde077c6648387302a274c4e798d10d6e18b4353852d0ee2154496785652d164d4ca9e93048a5b605c6f781df199218b462d86c531a218bc9be876f313611d4c8481df18ce2d345e683cb0ef64b0c35b87350d721a9c52083e7055a396c729852d31ca244462485b1272964264e796568a5b18b462d874b0c5e31844e787350c4646acb2b8c3d179a1d7429683050fbd37be5a692c3302a18b462d8ab103c2382c12a989b05fe37bc70258d1b02e18b462d8c53302a6344bdc87bd070a570c6338b4d1c16077cc82c1e115616346629862d0c5e1a1c3b7989b29aa55e2c0bc7370c5a18bcc0b86872ace))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc465f49b59b8252bc6e0933f19360ddc19c89b51ca605fc0be8e5e936b326c94e8e2928f60ddc302862f0c6626d46ea8dcb1b662a0c0a4803504765eb41c582271b6a01140df49b599364a7471483770c0a06dc316862f1a26186c4da4c8180963202689c2fb28f60ddc01f86330c623a8471f81490096040c6dc802f011e359264dc2fb1c5251ec1bb8605007e18b431786330c621ddc70a8d211c8a2a0c02581031baa00bc0478d651a2636e415894671c6e5fe464d4d2186ee38a4690817f1c7534861bb8e2905f637546e38dcd031636f438b8db70176008c6904e539b9a062c6de4e45aa1e2a0c71fc37705f618bc6d68a6b259214ac9104dc19b820bea714cd9f05f5157e2358503252e157a41ec83d05dd385e02380451c2d38560a481471c8936e6020837705f618bc68981bb0562201c40687e3290213349088db90fb600d470295df1c0536e6116925125d9344e95895ca994703b4add4be78d5e1adc2728d0494d7375474c8dad14d65d5a5d5c7370c5e18cc112822705b20db2535cea12b8e3a2229aca6b19be2eac5f381670a691fc6080959089d301940e2437789d20bec6dc82fb2d160ddc3f884791c511fc6b458e150d5e1dc435b87350e6e18b4aa881a1033a06643d5854f04ba5efc27294a9194665543f8437785f65a2c35786b70e6a18b43188d130f4604746cf8771086a5544998854709ca0dda71ec713260938ee74787131d51345631986310092023c01787350e6e06740cc811486ef18b431783770f5e4a3474f8eab0ece19a468a4e29ab3655dc3ba4e159aca1c4c6af4e138ee22a0a706c6af0d6e13aa0b4c53702d1379e1b198fa9b87141c2934db99b3e55fa274c0c305f61abc35b968b1b7213a46f38dc32b5e097446b8c109b870bec0618db91bce1adc35784e91afe0becb458d811b1a36142688dc29bcf36e4b4587350a8d36e635786b70c5e36e26e1c52f1821370603d957a9b7313ac9084da785f6368631686312b49328e08e87350c5e48442a78ce7192f325c65148d791ae3a542688e8684bb09746d3852f0a6236826d3ce850a6e369a6b8c04b021635c26cfc62d0c6258726bec1051a4355ec03d811a91af134c26c8e8285f7235c690861f05f535e623998d09a43235c35386b7098239f46be96490f2616b246bcd7d2b5e235c6e182fb1b72379c30b8e7b1cee11ac35787a3023a39fc6be81550be61cd43538d9f0a9234840a28e130fee22e499f8d790ac238fc3d683390f2a30ea46bcdb91bce066c46b4d799cf639dc23582fb0be635f43b585612b5e367c6bc87131d0136e673f8db9036e188417d4db99b820bec2f98d7d2ba639dc6dc80ed2c3d37066e08d7c9bf71cd4025804f0a95366e02493fc9af318bc318852b0a66586c73a4d5d9bde1e52640c103247d31c66388c809a7b5d748eb4c7d8f6e50ea4f8c5bb0b7a31f22fac6a70f250bee35b87351cfe35e473e859305f6370c2bf85f51a7a060c2fb8a6e8beb35e435b86a70bea1304b0445f59afa56bc17d8d7d1c1a06b217dc6b70e6a35e42c98e7f1afa1abc0828d0d0bea34f4ab080910096013c0ee81791b3e13bc17d8d2119ce27c22facd7d1a1a028c35b86a71af213246ae8e7d1cfe1abc73b84eb328a17d42698c6a9a1b01246864d799af239dc73f8d7d0e6a1cdc2ff85f91bce39ecafe8dfa9af335f46cd8de70e6a38546e181052bfa39ec6bc81970a9230ca70acd7d0e6a1cdc0b18dfbaf7e37ea709c1011a42049a706c15501ee07126fdc6b70d4e53742e885cf0046077c26293e723ad366e6be8d9b1b830504ad78d9e9b3739fc73b80ed1afa06f4403880b0fda4acc6cd8e7b2ba636e66be80ff0206367c69095969b3739dc73f8d7d08d636446908d790206367a6c8c55f31e615826bcce7f1afa00ec35786b70c5e18c42958d210a5e367c73a804b08b64d4c91f4d718c6618c401c99189ab7091416692509aab0aa41f14d318d9e5422041c0dd01053486295862f0c6214c429b8e7b318e39d268ec7372d3a0d04a4e4d0f853a5762667c08f2a892b9604780ba91af39ac3578e7f0d1b1eac3cf811c8a5b31040f08aa486ef1ebc3d98d0e829b49943b9411d829a654408e83ed0d721cdc1f78bcd13a6273cab883c2829b2bec0a6811d07da14b435786b906ee35541704377999e0536ca8811d07da1a3429686af0d72077c0a68bcd07de4f4457d877306ee2b94170414d8c66077c316811d07da481410199510d1a14b49e8814d0ee6199c6ff8e0b06960ddc6fd411d8a5a2e6408e88d7199d344635b86a72a7a1314afb80ba999f1a34664862d0c5e4e043b949838c5e18cc12282268393356c02681c88827104c6ee41c98d5e1ae41ff92951ab5047629681c911ae1abc35c811d1aaa0b8a08ec11d039235c439b868d1a42260c5a68d31179a14b46888ccf0d721abc9968735034e06a468e97bf1892059c5204d7183921cdc3468d2113061ae4357932d1ab5344646b86671a21356e39b958a9307644c4c14d318d1a14b439b8d31068535561bb8d109a631ae4357932d0e6a1cdc31786330c62474c19e82e305c203440d481a728d934463468d109a430c8c46b811d0392348469881630646235c08e86b90e6e0f0c1f34d3186461ae435781c9265a235c08e8d2105ca37046868d7a9a430ffc1f34d1d9a1a370416c85349a1b) (ReplayFast.packedGroup 6 0x5efc2a4933b04ba0bd40e483e31aea2d8c50f8167167126d6032873700721cd40ef80b70ba248fc0b681148a6b13ec209854b0072345448344fb8826152c06d823f08461adc39a87370c5a1a9c317815509f6537401180bd23ae1304ad08535067e0a640e286170eea1524343958d260a38f450d8ce88a6b152c20984fb29ba041406d802323ae5684b8d81df0d4e1adc11f8423017a130439a87370c5a18bc319946703ea241c5d5836f136a166c30b85490eea1a1cac685351c7a286ea3c8e8a936b1cd439b97bf0ba113ee209968f082613eca6e490799de355c0718e2a8a3b35440718dc689f7104c2a5803900aa016406d823f08461abc35b87350d4e18bc3198631003a008c07f80bd23ae13040ef859d29aa244c2f9861709f613ac2a481b50f46116c1f6811d04ba049c3f987f710fe22e434695910ac214743a787ad193e46e4670468d847e3a144da8e8a89f7036c2a586b9253a008c6f791851ab6104c35386b7047e108c06d854b004602f426086b9253a37bc8c294d50c2e1cd42a485f300720074483825101fe015402c84fb06924f843b1938f04ba049c34687f30fee21fc45c85611d0a26d6b1d8e9e89f71a9c35b823f0846036c2a58023017a130420986af0e6a18bc318825129aa56dc30b854927c21dc4b0d84e504ba2e8427d868c8827152c14587350d721cdc31686331442289c6d781011bd6038c0778d531bb6356c4d895d928ce2b9408a8277078226d48e68de1294264842098b2d07a2286a513c28b144d28861458a21144f37ac0718d531a1a35aa510c28b1b5e04042a587350e6e18b43198deb01c603bc6a98ddb1ab626c4aec946715ca045413b81df144226d61458dd71ab6376406d873706460cfca348251102626d46f282d105f928868e694a10826648459949b1807218cc3188d9a8a97152c06e80e905161abc6f58d5f1d2a1e8c08e879f034239b2346ce190d6e1cd435c873703420664adb8e6d0786371c2cd835116f6289c0b38ba68a970a2c3578d2d1a92350c0718d2303421a3469d428bab4e03b46518049011e152c4d8828a8a9755846c0428b81da368c2a5823f0c6618b4a338e05051618dc74c8ca31ab638640248039011e48fc5728e5701b61cd435c87371b8e0f0408a817d14d639b41b9835107362882535c25300721cd4317863105a22f9cb0d91e302b215224d8c03914d50a2e07686330a9618b4a338e051946356c70c80490072023c91f80ff051639b44d88813136a368c535cc811b0126d602a835129b126c60e3805703ca09dcaa2428b8a960a2c12880ed0c6618b4a338e051946356c70c81c7009200e4047923f01fe015402b80db0e6a1cdc16881a928c2069c5f38da3022a09dc8ff81e51d2a11cc4098e8b0fda22762988126851703b42a58ca31ab638645728e570c6618b4a338e0500aa015c39b862f1c820cfc1928b6d2ba2205442a837b0516082c73682d1159d19b63ad830b0d311816208843c841b0834092454b81d603b471543778a6e330217dc4610fb508fe17d968b05f618b4318961d05f6181431686312b4a22744d882350cda35bc1bb866d113a26c411d854b045a08fc53589b504125a746b64a6b8d7218b435386331bfa650c96149b5b1f635b4ae18a829363363c336c89d0a960bec30283770c5a18c4ad2929d02ae554497694af31f60d8c4d8866d2436352c6908a6a8cdb4a7497698fb06c6015c116823b0cda34bc4da8d951b66183c4fcc17b259126c6750823b1c11227644e8e8b0e263a8244ec377036e55e417d862d0c62227424e8434913b0bec3028377150a1814a3d854b13f229c444e8ceb06ee05241ba8da71362326c3ea92a9015e32f46bf971d1b8932f668981571979344e6c084cf1b19326e3898d42913b33ac1bb814906ea0bec31686312af610d403d84bb2b4e26c43ea8061255222742818d43193602be0bd80ae936300d401989b11a4d33ae70b8de72b292a1606d8ca32b4e023cb0b4a71950a0bea4fcc2fb0c5a55441bb8e9901da486c0a4947b1d12011c4fc8d4b006634840df49f985f63684302454b85f61814316863119d629c42a595a51a95152e17d860519d629c43bb83771c2a51ec3168631086a554425d8d451a8634d43b6860f01da152cad78d268a9734fc0238d450e6a152c694853313f222da675c6b90e6e18b4353862f0c6608b4675823f048208ec11a8e211bfe383c0ff969d1a3a56bc8554ceb845a18bc3198e49047a08cc11c8e371c3e382c113994f1a3929c653883771c2a51ec6758d2106ee039401982fb0c5a55446898e889a430ddc17d817b1b1e35f46ea4d13808e06fa675c77706ee0bec541817b2af601ec65ec71319373604a578dc6950b18b4aa84a71aade0dda4fec25522fd26d63178633253a4bb470182270a660d8c6ca49b19a5e4a7469a460585f618b431886a70c0a1adca91466d848208ec720929d1c0918161bb82fb0c0a03b40758ca31d1e38ac04780bb1cae062c6cf8d812bb2077c6ad8e8f0d6e1cd4316862f1a1a1664aa899110cd9181671489b50c0a363a336ca8514c616a453846059c52384c17d89b52af601dc034862d2aa238a41bb803f136218146c3817f1ad118166c295b30e6a51ec302862d0c5e35c453e854b2b2a077c65e8c9b1c76170c6758cf113fa19b433588b6997b359c6c24c9b997a)) (q (ReplayFast.packedGroup 6 0x25660098979002a27244cc893d129a0f5453a8958927b26a4035806f05fa005466783e72e7101c600a87b9139100663a3801880730f2ca0f82c110c61c54c1f401987964a0a009c93d133e2e9c4ad894d00d626a4037895b05f201c449e89490026036400c93c308aa13d401c82ed2232136488a4039807200f47598f4104fe3d124adc9490f461a944b349558d7e13124a8c2ed2d3d24f60369231139d24de28785888d23272400ac01512f2601c4a68ba70d225ffc4a487950d4a1eac1f686df060200ec01e91a913322644a45893c802b0c8c00a806b0d221e5436f89a900de1b8417c988d007a258c4dd894d133207841768cee802b01ac34889a900de1e5437082f9002a25c449b895a8d231a444a883dd13211a461e2894913522554333869112c6262497c886311c221744b6d3c3137d1a464a8988d00de01c4978869092ab25444aa92f112920f844b683dd078a25764d48963129a0bb44ae496d9352005c03787a52e8a088c1af8ae492a325444aa4967935201ac01c803d00de1ad464d495f8f261b841f1495d9352258c4df899113120b0612f82c092ab00544e187bf136525461e28949311a01bc4a8943912aa1bf4a18931b0cce25664d48963137625e446a894c92ab25444a4988d00de01c44aa83fd0d164c6a4aac7a7129125464a489a900d600e401e806f12a210243d582fd0d4a1ad46aa495180de4c6cc4680710d164f0c4a4c06d139d24ce105922e802b01b44e78933311a005400c806f00e262749e1868b25d6146c3b987830f461e9c35286af0f2a251e1ac873b128b0cbc98d4933997a62344d4806f00e224cc4b98691128a4e7c4b34945935225b433a803b007e10947f34933928a01b4505989d13fe251cc46803b007e01bc03886910d8a27ac3a485ab126625244ed84250902639c7f388a50e265f224a4c6e1135201ac01c803d00de1734b9a8c9a926725144a3806d141662744ff89eb0b5601bc038988d0d2226a4035803d007e0be44af82ed1292276c2e68933222618dc8654949807200fc5b64945966601b44e7988d128a109401d803f00de01c434886751fcd25163d189990d661a9401c803f0b9a1322351c77f0d4524ce01d8fbe84af0fcc12f91e080db26a44b187af13921edc3d9825700da601c4e189b3129a4e7c5b192f1133226444c498f7127a0c2ca454257935201ac03782fc80db1edc036806b007200f40378071126e24cc3709739248a0aa41e289b31322095c49e939f0f260fccc9889990b925dc44d64933b11a1edc3d7803b007e25744a4895b273e1b143a58955126625442e0842519463ecc2e487150e32462c4ac4937b11a00ec01e82ed126e28044c081e11f2924dec468039007e4e7c686894503c225fc49b8b6d12f9251601d8039128a27640558eba9a1b00ec01e8f9499df13fc8644ceb894a4442674c59102f1338601e803f2f19333e4d4806b007200f403786e304ce326e17e82a8974f26a44b14a6b86062f9a4b0c509237125764b0988d12b926a65998ba700760054009803f19c262344dd89a9129a29ac370893d13221e4c3db89b3273e17244cc89ad02f2109466749a999c22e9c4d48999273e1edc4d949a999d226a464d898899d33384c4689bb16660f1449e91cb079a25e4981899099372ccc670988d1376326c9788ce8935333ac4c8825b16663384c4689bb084a08fc3a4862519362e9c01d803f0eb65a1c8e388630a0e142497489a9135a49e48c6866712f25db43b9832f1f9d33ae5998ce1311a26ec5b18ce992f2472c49e4ce1974e1ebc4e44ccf82ce3dd2662c6d724e533063ad91c6997b62344dd4c9b9936270a651c03b007e328c2128fe4994700ec01c895d128a02ac7634c9f85ca484c16f4c9b8f662e9a640c04326c12f9e31292b4975707847774ba7a6ae273a5d0d55f0b092dee2e1979a96db10940558efc96c70f749814b399d7e3e1c0bd8f70966701b4035806f00e264c2596c43b243d2b96187991294d70f7c5354acf8e924d52542c4550a9d29d636d97ce94e30c3cbb64a6b84c61b84ad84a67809a012c39c8372944f013c97a4a21a2fe4f7417f4a1f849211d432d868a907b20f40de443188e210c250dc07d088e089218fc16b063e5aca4dac2cd2bae573432e8098920f0adc17748b9a4624f0c22c468d80f201f4b63811a8b330504aad454ba55e06e229ac75f296913ee367952e8827175cc6c85d08517164c2d64059851601646c986af1b46038c6a78dab0f4604743cf81a11b390bd653a8a6719890166209854b0072036c39b862d0c6613ec29a82f502b6116c483805928ce094453e97032e4253540e4939f07d206d420291dc88b700e468a40598826152c27d853505ea056c02a805901b61abc35b87350e6e18b431786330c62241ca338251053253548ee83450be6185c1a491ab24ea13ac3b1845b04ba04ac3f987f710fe22e42b0868c8a6b036c11f84230d6e1cd435384c128a65824a5581df0b3216b474780e31ac50bd6209854b01b61adc39a82f528a652ac0ef859b0ba90bd627d84130a961abc39b862d0c6614d4a33834305ea173430b87750f4604744da8d7516961eb45a449b585320faa28ec6af0f4604746bd879f1b190bd620980db038a14d4319854b0c5a519c27d84130072036c4da8ccf14fa14740ae807b0e6e0d0c39a872f0c5e) (q (ReplayFast.packedGroup 6 0x2fc0608023284d1b360198035006e3e7c75c84bb1f350cae483874d065518f640188ea8657141cbba4175865605d449d863d13721b342d886c713421d149d68e568d9b24ec1eb83d107b225dc4c7940b129518f63a1863d11b2229c72b89a08c7b00d401b86cd0c791ea6126838e82eb0cac3ff893b078a0f5c1e883d9125e26ac4bb898f12960c44b8d87a902ea387a3ffc32b006626844d5893b0e8a170c40089970da61ffc3c7899d122e246c45188032f1e064c28298769003268449d85c30e8a00dcb4a89a71b86228c48b86c70f1d1ffe3698e45247a1e3a3fdc80103250cae4de89c7273e2b944d0894b0dc2601ca1c87930f2a16742e489ab078a00d43fd8939065624d23fdc3c50ff6264c4ba874d0d9239ca3fdc03302ce1fec3ff819295cb26849cf8035132e2b944d585c927221e5c4dc83c50f9a24ea572c6cb006600d401b877f0b4e2b94240976b1372222444291c911465954729825b0e9a263c1ee89769ceb1b5ca1f4e738b8200cc01b943f2746394a736c1c1038601fa735c6f1087617ac8c74e6986ea1de26a8c3f51aa1395e2d48e5286570c14284874d2f1e5e1c195472b8e560e923ffc7ff0a12228cbc747fb8e421c7c0198167032656043fd4e538a125e3a724c75923710a2619593090511391601980372e5118f63a1863c9c7f050c1a68d232c1e47b2638c229045601f40168454912b1d7421d86f30bca120c287889509b5072663889f119ed004e00981c89c77004cab84e3780264ce2714c0132f81387e00995249c2f004cbda4e15802658aa709c0133281383e00996e69c17004cc0c4595802616521dcc0130771382600991b69c0b004c9ef4e03802655f26fec0132fad379e00993f89bcb004cb8a4ddb80265d9a6ecc0132379375e009983891c7004c4714dcb8026628a6e2c0132f85370600997bc9b7b004cb2b4db980265baa6dbc0132339244e00989129b6b004ca9c4db38026492a6d5c01328a1369e009965a9b43004cb2f4d9f802654d26cec0132a6528160098a049b37004ca774d95802649226c2c0132935360600991b29aff004ca014d7d802651c26bdc013266935d60099336883f004c20f438980260e226b7c013259d35b600992d09ad3004c9524d678026496a6b2c013248d358e009923e9abf004c8bc4d5b802647ba6abc01323c500be009802e80ff004c03f4d538df23382675cd5319d6445c251911299d7129c6754d539e023bfc2508efc9aa3082c69f4d4f846208f4872449b813e126a6a2c74324cd34fe917924130b534ee11493e504921de269ac5650c3134be0e093189a531c1437e82249a47050c092468d8d1a01e403e811b267e00ac0fc843293b31bbc4ec42fb808e0bea690c77f278126d66ad89b48b3304042cc4019860a006268ec7af07f134562f293469a271dec9b146998eb21a62410c0351041343636797a899df17cc960427d8d2e09f2670c7592cf5333e3bf979c997b1d148c04ca387a2506a483c5b7120d326e398893c8d2313d43484be58f124f4a4f8c5a513e12e9e359992496db18ccc9a4b6389123a72599c74931cd138638384e0908f1b3c4234ae58d9e5de253ac3ef27ad267e3a6899e8c0b117c30240d5892a035201ec4730079282e07b94d4897b100c25e4a018a2660224ffc5cd2df90c6e37598d482730c6c09c49eb8f025cb24edc30f2dad27663659514939f1dec94f49c984d65b724e1c77f2e4d26fe2d7943c9377090cb5f49b38dda61ea4d6c5ab312126a63bd979e933f0c14c2743298e9a0ca23b2c77f0ec926663a095048e171dfc3854991809a56fa4c4c5c3275d2606364978492ff0cf4c58497d847a4b2a4bcc63f12e71064b0e4971852e59a217dc0ed05f51fa63f483d907ae2a3a4b6c6a10d3e1dfc28493c13051241e3a69454907f08c441f890692cf14cc8b34963a05e134481948f9a66254dc246969527524a2423991f70986186c37196448e5b23cca8592788b030fa41f583b106850e9e284875b0dd60fc4b61872d2a26248c94387a10b020e9a3f4d45f143910f63f4887f018e002c21e47d7806603a43eb47fd84b20bb447c87fd2e55257603b80750d1d256e00987710eea09549e4495981ae1c1c1ff938a929b051c30081bc929354dcb0440af81ca02ba236c46508da456249ec1592be905de00981772ed9205eb2993b48d2311fc37684da8c8f08cc1a7837f2c1e04aa142c6cb04b20bb41424529804e00ac0bc4523a8d2205c5f242698dc609a405b82a887cb004c39c81dd301200ba1eac145024d035613780d5014101c627f84f517ad01be294871f0a4501b6009807f2522094c3b9406b8e02594cb7d95472de100fe01897a50a3500f62a195530056115a01dc7450b524da4b6d40178d4a1ad4156401380de00fc009806d13524bc400b89cf12c6262418583ef00760dd4942896c8077005c4d4896300264bc44c4806d139e00fc01d803d068e0f1497c886311c253dc4b64017802e264201fc0171322004c01f806b27ba26ea035c94d00d601be03889c280d71a441e7801325e2005c01e803f1376191c33e895c802f01b493089ce802b09641e6972b0fa64be2009c0151392004c4cc893d129a26a44b1897907aa24f44ac866719c226a4035806f05fa252400a8017007a0bb44dd866903c226fc86386fd2e8a1eac1f283fd0445) (ReplayFast.packedGroup 6 0x55dc668835f06b61e943d58a732522624a668d3570f461bf469d4a878eea1dc40ad9179273a4d5cbf58d3a950303ec9ab94d2942b1b8417f452394ca148c191877502b628543b84a658eea056c3b88783299e1e8c35286b50dfa1e5415481c514ca624cab68a19065e1abc539d7370e75148e3ba87a30f4e1a943ca8def25ce066c13fcfa91f6e3e747618f2f1ef209fc29143fd871e0ff41f14a65a83250bc1f14a63a4624d5c0ad94cf08ee49043d3931f0f464f0cbf581a1033e01d403180f70d4a1ad43599211071e4f943ca80a10a9e0cbc19b8a6183ae35ea52bc0fb01ee48c43b9819f08061e8c9e186a50d6a624c90887950c7e295a52ed241230e173a50cca192345295e2a782a90e720d0c1f14a1982b6192419b8a15afd655b2509ca5710ba28621d3d80714261ccc39b87392be60cd494f8781061e0c043d98a230f6e1e548e486c3205e28545408c4f04b618944968a6514e61d241d34a13861e284c52e8a2894bf1ccc39b87392be60cd452f4a138e661cdc39c95f3066a284cc038a5fa39240ba509ca13150e297619a8a45a44e1e52509c33503b24a7c46792a50d4a1b0c36f86d90dc2636c3cb8a5f0f02172452e8a4514c2284c6688a630902096cc38965511a14a9619a8794a53f0c44515529d946e1ef451f52958d0e11d490896cc94bf1efc52f52918d4a1922944c7bf146d4a163b986830d0a01fa0d5c13d03554a0e0bc991f005d49f62879377315d49e62b28620a4e7004c5f245278e9a149a933cbcb11ee2e5a932c62f29f547d66b291f48b5316a4bd5921726cd496e3809410a4a311dcaf28e7b0e75492e2309606839b07340fe47f1820211ac3f898f311654926146829b2bad491e02188b7000622ca922c63f2bca25cc39d524182ba15ca91fc62d0c925ae401481cf291d48f627a98c0a43f1d6418285e712da47828f7c4251b851a660b38698a3db0fcca4551e38b822b3a8f0c167074a219c48242838a1e179c4dc88c1111620ac14151df8c9e224a141c0ab0d96179c8ec943f0e32108ca7c828291e7179c479427d884a2344412888524f212ac13e87172d911f7e0f08f9e864f1f7c1935181804a4602113c1d3044d47760b38ba0a39f3cf483e82b72111471e3098ff0a37b05fc7fc51b784161ff2481c25f12051d5e3ad87570eb22ea2835ca57143229d45125041a0d6184c82051b389fe630255fc4ff157d2e761f783f3173946b617682c0a3532fac2ec8bf0a34f5aac701519d82f63e228c7c0f500fd431e15790c6a31b3b247bf81831ff10d56185875b06aa4fa28c5d53b036a06bc079807ea303008c19049eb81561b2c12d84812ebe059c386c8c1118a222c4159287095a5cac38689eaa2ff16ac8b35179809a092403f4535860614d28b3c3050a12059cac0884092fb051c4be4dc38a0e5dd46e151598e92469cb8851378a1e630288ac1cf04054446157873b218f4edc0bc50ab932e1e5a851c25b2d352c2637786ed0dd22c22850c451088a4dfa84cc1871f21425e176801494a3179c2f48a509d133a247e650718c2618448b6505589ea2c1a524ca4909ea295231dc7490c7540be18999230ee5234e1fa8a168fa71f4c4694abf89ea2afa7f3c8bf11462cca5e7c531116501c60388bd109f22f3a7f2cfe50e321c548384fe5a09e1c4c82a4f9b8e2a4462657c3cd1f352fce5d183f1195d2ed6c758c9696ff5fc43b84adf95be2fcc5da83ef16492b7e7f28adf07ea2dfa7f2c3f307e22b5a734ce69227e180484c4e698bfa184c84e4ce7a39e075a55dc67d31492ade3338e6895672acc55d9175156d325e6738c969f9f1f7c4204cf999f21844309914a99f3428c30690a099df57dcafd817880fb01f403c8572992f325c6778cf89f37096c36b86a29ce729ac45f472ba32622f40b38e730b0a1a843954f7586220f74b264f41a43a04ec50f837092631d344984efda97e47f49774eef83aa1b02755c51123bd3a861c287729d3f097c1f983a29d3b125c70b4e95887654044604e8b80e60e3a744cf89030e3b02743c223048e09243b949bf87a602ac4df4e858efe5b92740c6a30e525d4a73fc24f04aa0d0a73ed263080a1afc6b3821b2d11334e1f6899296df0c145f342e984420ba25afcb5f16de1d346694e7b883210ca73bc00d067e0c4c11144638066039c3ed4129808604a4231935e916705142b088b307a939ce2d2968091b3189c21d88e8914f39cc46c989d15de236431a88a7273e2b9a46cc7bf15e1229e5798aeb0cea49e446c88a7166539ce3d98afa9caf63dc56983f115b5394e1768ae69c8b18b439d4e1f80621d643ab8c3698eb1cb49dc938495cb2304462820da50e27aa006c30f067d0026118800d0fce0314003800904192276080889c93cb124cc3c49c7835e52540d642e98dfe199422680d7080a0ba4137826b1bb600bc09a977e937b0fcca2649b9890216bc2c149ab8cfa1dca4d3c16727a926763da8c2a932f46b43ca49938de2603a420c89f10821d344cf898fa9fe1492218c43118ea10dc2a34975aede5cf20f9c1f324a524e61219792926b059c52c444fb22a376a068c5db0bba17cc67389e5161a101409d917704421c04a1b844f1bb60344c11492f8156222c41594290955240e48181672cf923ae3bf98a6900320048588185212d20060bf817d226d16661a785988fff)))) (q (q (ReplayFast.packedGroup 6 0x4bea7b0c6752b393d7eb468b8581e2023c5c24f598d1e1a1c12797d09ea71c0c79cc4eb1e6b139c24884569e5b00dc0768f2c9e57010c7954e7981d639e26b0ce7901de3582799d619005a072cb1a4f31a22a080c319873a9e5b11940df4f2b808e01148084f238c0241c278dc049231d3c56026807e9e0b3b0c3898eca9dff49ac1c04eb38e26407a758c24b04a20d1a757cf050e263bfa756cead01ca03b477f4ead9dc203a48444e1b9ace46fa06ece1b1e76037477040df81be3ab407480e31d5d3ab677380dd1e79037e07280ed01be3aca0f6c1ed06853a6e0a381411ec13a5e3b98da49d1b0124078807e8be33db47dd8fb71e4a17c47de4e79a90a51fc7a24e6fa1121c4c8474e439f7e1c4c7db4e3f849609441a14e2d9f7a3c9426c8fb49c37039406f8eb0941f272c506c7af13a528265068a090f66283a6d2cda50f726372506c7af0f722832703c313062a36846dc84209bdb394c54e4965955a0bb457b494f92ca0bb44a74c7d98fa55ca6e4c7012f2d369662887bf18c535a699e87bd162920ee27a8c1485df20ec1774afd95fa415457f4d6181c23cf269ccd39153a13d454f4d3985da394c67ec4f515d133b6347993b00fd3376027847100fd2df60268b7c99731ef44e54ca780823cca5d9c0e101ce3aba5c2d35701b12df66d0802f03960d1258acaa705da2bc256ec10b02792b5615a82b91e452a0638c8f1a94cb040471f4a29882a00ba50dc7191fe524d61f6834b05be2b4a463ce5715f51ec63709615055103460688a808c6f057446340d181a218dc2f98c988c6f181c53245a38e62053c0ae854881a317cc74b85a301a217842ee87b1027618da3d8ce970f0e1e1435d86b10f12325c5f1926309d62c540d092e28c6f3a5c06885a30f0e1cc435d86b10f0617cc2a785490c6e13ac3d8463788e6057439981a101e613546ad925c81a3168c74b87870f0a1ccc35d86b10f1203448d48bf10bb62f6c09d84e509d618dc222836d06e603cc51440d19d2e1e140688e6f0c6e066c6e48ca70bb624d231bc6bb0d62068427540d18b461e1439986bb0d621aa41f680d109ca13ac0799263033a0db41b9815b048e356c70a8d57143611c42228e8d1d36072c73c91a328ee381c31b8cec9453056c6ad40d19d2e17cc66e85a30e660fb498787870f0a1cc435e86b109aa04ec92e815b0a9e152412384731c2a35a47cc80f31c5a0b941128d610572192c0688cfc8b473a5c2d18cb9033237240ce81a11cde3a5c3c387850d76498c56a8add16fa2ecc0b38a2896fb1e141f78afa95bb3a5c56a8da50f0e1e143988789170a46a41a8834d30c2386c9f28e4295ab1e1c3c485dd15aa2df41fa8adc95ab0fc41f98ad499a3176c2f18c4899733a5c35d86b109d6168e2d185db0bc6329e3c287871891168e74b85f30f0e1e0c2d187b18f62329a2d1c7870f0a1e0c2f98cb91952168c7488c998f062a1e3c385d095032a0430992e495033a5c3008dec8fd71a9c35b84c48c0b1344aef87eb0c0920e6118883894cb17f4753436186c26102531d07f0466424a52bc1531c292916166824504452866b07837a91731b64b6993868fcb2ce40c38d388c8f00b4b5c452f83023ada004c2b70011148e3b9836f3126072c32443fd8c02471a1adc1430c8d09fe8e1931e840b0d6c9cf93570f461e0c35794eb0dfa48c49a283c5299e1e9cbf581a10806067c102827f0eea22e41ba8a0b1d863b1430683fd0a5e134c2688f1484ff0d6c9cf87a30d661b7c98f852327cd08163d3835b0f46028c102852329c108163f280a306b64e7c3d3935703425fac3d194c50f061abca7586fd299e4d143ba8771040a34ec0ad956d064609fa3f2c0a306b64e7c3d3840324624d5c0d097eb0f461e0c35794eb0dfa4d141e294e12422148c3ba83750fca17f429784d3099e3cb23f2cff70c1a3fb4297ccab17ae2c1c53a8ba28a471e0c1ad939f0f461abca75931f2386298c52b43fd8aa218342a68f3107fa3ce479985310fe10ff629784cf19310d6e3c1835b07fa29143ba87710a46056c12a87a30f4e4f0c45c86a50d5e1e540cf95f503425fac1c7832f14e63ab4795854d09461f9479a8f531eb214dc5ff47e5894603a479893bf1e6614c45ff43fdb10a0ff490794cf0fca4e0c81747e587fa483c94843fd8eea1dc412a815b0a462a043f2827706b61d8c3c187a30f4e4f0c35286af11721e540cf8a8707fa0e1419c832f19a229cc532864926fa117438c8f5f0be6038c7ca8fb51f723e8c0a28533045e491a3f2c35b0f06286490787750ee22a04291815b04aa1e8c3d393c30d4a1abc45c87952bea5fac0cd838f065e29cc38c87e4a41f185cc424a19a6ae1e8c35286fd0f2a53149078a0b29aa4a443b88a1931254a463d186a50f26535403b86b3299e2972907c7a30d4a1e4c35994cf0eea4e0c52e47e59f6a3ecc75d8f6d09a2128c3f24a19943218fc532502f8f461acc52e435b86b629160ae98850c2e533c3d186b3038a01dc52e48b98ee211d491887a71172067c992435b8a460d6c52282058eea1dc412a815b066e0e3c10295e5241e40bc47e87a6a05f10241b942058eea1dc410287910c7e2862543c775066e056c3b8825507fa1e9a102c79327221e5c37083370409148e3ba815b0ee2514cbf598072ad90d6e54087710eea1e0c2918a8700ee) (ReplayFast.packedGroup 6 0x1cec2e785190afa0f149e1935716120a7c3d383ed2fd6100c2dc82292636030c0d480d90ede02042398b4f08b205a451b8601205d2d3e5a78ec39ef23e2c0bd8ec291bf2f1c5dd8bb9177e237c5e14b4f80e22d3c57e8719121a4bcca3541c9a3861e8c35986a50b2e1e4c98f81c8a6fb470c3d186b30d4a1ce42cd85cf0f264df47a5d31f1e954df63d186a50d661ce42cd85cf0f261e9c1d483e6a6ef0edc3c28409218d4da6038845915fa4964431882b11c22acc1e682849e97174c7a553678bfa20ea0e4c1c925394d8eab5807ea20f0f341e88aae864b0c947d743459b420d1280dd58f1c31390e721901a9e5b1c4c38c91069d073914b7f4c7f847e06fc796845f1d052e6eab3877295ff2bfc5e88c7f235a2e6a9b0cd69030d4d7e3b995f325f54d56a55829d27b6624a9a9c4590e324ad29a3ca371806170461253398c2620ea872c6b50d4a0aa487295f8a66f2a2c5578a9900322a3a99ac16f063a00ba999d30d0ae54cc60ef82ae928f251c3b945b38b663862996c075071d4c667c193098e323e2a219c4c30dbe4e44263848b08654c1e77094a71e754c1637182930d814ace9598f829f2b314460a8c3f197a3092192cfad064a3e525d4d19f17513ad62cc817f03123ad25d9c0eb17653f667f787191f753c167ec8f8103023c12981c6e3055539e637182650551358673c8d60a6032f2c3de8bc2a53f4a7c952512da22e44b40708f568c8b0a5c322483b9076300a97dc77306b24c6a1b2c36506420754171522b81f248ac97bc06700d94bd6036806705f94b9e9738a3ca1375bb438c911c9dd33b4c774909aa25b44b488b52f1804e631a759c7191d6540d60be8fd89d5f05ec0bf8f1695033abc38a8a809c871c5481a457980d201942bc41c98392166250dce430e2a286a973c7b9147d3a3e14793b09c830ce43b94e199c823862718c93d0d4e1e4c5238e310e323a3a88ed11d1f154b9614c97029c831c6472052e38f7a28da968c2ff05fa1c14a0849458e7625143b951718c5e18b49938e2aa23b4b8c7f74e418e26447270cd1170e2a45c22d0cb152ce216846f64abf81ea01b2559cabf1565368e1f583e92f8a4f3c188862f25a11f961c48ddb0ee645e41b745998fca3e3a0a6c0591b46053470c8deb1b8e166472052e382fe3de2968ce2b1cfe1a2a71ec68100fd38ae9828e3d0e2a38aa85cc3bf07d139be85c8e6ea59f062c0bf8f70866b0cd49d852cb8cb60dba0c3cf831d76061c7d752c99e0244140c09052a58729f48eb80230b7144ee59b8b3f165e233c5a4512da06244b487a8f570013050c00444b9ad1612e2844d68b256105a681f90b7215e05a480350598bae3d2e524929c92ab0b94aac89548143123c0504f0b9e96134489d4ed9862262e22dcc1ad0b7206c2769d0891db23c2c0bd9058831b06140c68ed2a11305f40c59088a583474c1138342a56b3e0c7dd81891d75445688a8f929d973b2c7c052b39eda05ec75d427384e60362958c6a70d6e1302957c6a70d6e1322952ca3b146a28bc44a8a32a53f28dc27c8a2ea0230eb41f44c7994220bb450b49f1809643440b88dda839327c40e485c50b6231e267ed9071859011e023913c97531cdc39a90108eab56a46b54679b21630a22dfc103307916e60a994ec8b6b1d4c3aa8751175100e633c803919f916ce2d98c030b6a2ff22d9c5b318a216fc61245b38b6616e4616529180d201942b9526b86820d1c39b82a080130d3c004524785960bf28dfc70505fa2d5a49ac2bf1269329e0218ca6882f11dc20b51a9897a16548d483e706260d0a8d4c4bd0b2a07bc1f3518f80ee01cc2bb516588f61a3c03c8576a2bb5304a218576a253163c2e850e988ee1064b1850d182a62b72694c1cb1a513b1e874822f21a12ce614d93008fcb3df40bd8ec68a5f1f9459c852f1ed54456b878fd8a1ef061c7614ecb82f63b2a872c6a50d6a1abcc0082a89a4f652c69699491a4d3b660c4817f1db1423e1298f1aa113061c76e4ee99dd206048214df19be237840c28daea0f33b0c0c48fee808f011c838c3c907ae2f2a023c04707a22cda837c0b7017258fa82ac245044d40a615783ad306d4086b1f80bc9d371aac9f54b578d4a606a524ca491f0e3adc0c68f8e949329240c3818b1d8d29267ea81891d7d290e20181b288e73a6c5ab4459949213fc27c8a42853f11cc22c428f851e0a7a809c25b2ac5229e4538af29ec313d46044cb38dd632ca7a1cf312bf23912150c2a12c5d208e35588229a171b1c3628c5896e7051c7e34b69a62230721b4c36903a608aa5b2d0b71e7a136485746098bfe18248a14abd8d8e1b2c55e4b59b19e5c4c685404796b22dcc5b4889516c90106023804500823d0a756d49d04960a549d8873a8ce30a5417b40e79d5a039a236c67108da459422f915c9ebb424411c9078994f011c6534b579eba050c7c2434b8692555c1a54b4f96ae13e45a74f539ec256ac62b4ead81d63ab2073cead01de039c7734eb9806a00cc75c436583a60d941904d0989ce11cc7a940398cf213d45c48c19183a2cf401c8bba8cf32b9c6058b8717722cec01c8c068cef13e427f8bfa88db118423646718cee19e43388d0886970d2c8949029069e43ba1a5d05520420d2c8095055869a0d44872502fa06644bc837859921ed407e7df8454a02304546b14fbf8c62)) (q (ReplayFast.packedGroup 6 0x1544bf5840307d24d3c9cf935d252201f42b9859d045204fc0af87730d1618d4215863f0686368404081e90ec63edc7ce8fc71a9e0e0442a92a9102a56d4ae88ef688b32d948e78ae883d30d0c18087a708065fac9ab82f707da48c422c81e902c6069c979850109f22c547164501a78614042ff8c13181e2eec2848ba08a032c545eb8b0719560b045d14459a4624f0c94f41e985ee16e2007d2310f461e9c35780ad045e01c4a7084770c6e127419186b50d4a4f0c9ab829f0ec61e1413b83db02d219c4a2192ef0ae647442f98b4f2d4623c403180db01ea0abc48981790a520204b7f96310c6a1dbc00741c994262892007c4730b6611cc0e48501037a003c404880d2552205444080b103d23bd4af88ef0845f1e140a9822e80e302b419187a30d5e48c49e19357053e1e9c3b1878500e219c4a60944305ee4bbc2b9845904ee601c8e885f3169e5a8c03a806301b6070c07a87e111e217542c78dd90e76251c20795ef25fe18d40e484730a0216ce7ce8fc7047207ac40a96628a0306f44038809101621ec40a88570a6a3f147cb946921ce14048074535870208e411990c521824034280c4cf249507260e48b65216e42bcb019006839311cc7958eb91f0a072411c823320e907261c0885510b220543ed81eb08c241da038c0ad0f461abc35a86a50f4e4f0c3c2926100e217cc2b6856f02ea05a41f4878b040a627422c81c90a52069c157973f01fa146c0bc873b2bee0cbc116847301ce02b419193c324620a7c3b1879b0a0214d438c8fc71dfe06f229ac473194e42a403088e50f81140623980e71f6e3e0c255c1bd1016203442b82fb070243ea0e4c7a70f461abc05680710ade116493093c30d4a1ad42b6816907d20f1408681c888b31e14117d4e729d907263b982050f463c140e492ef061e0dbc1278d2883934f0c9ab845882d30aa419b81f503f61a2c3b94071a4c20f1405687a30d5e1a949e19231053e4d5c3d3878500fa470c98f816902c606940d38ca703921e4cc0393510b3a163c4a3873b29fa6004333847b0ede1a2c1808eb908e618d4324842308b2470c98f923101ce02b419187a707da4d5c9e180711f6e237c6f683a10d92218c4459659095602ac54f4071961201c457e93691a720e84431883711c248cc559822f2ba2522c40a8aff0a021f520e4c07d24c202b43d186b50d4a4f0c1f485d70b660aa423d937a82d349841e280ad0392175cc0393c326ae5fac8e1931f1e0a1162086c76f143502b608687a70f4602b4a7086b50d4a4d5c17b81692a82092c17e95d5081229ca0b4c10d0f4e02b43d194e108ee4d5ca218573273e05a2087d4ad0ee5043693080ad0f4653342ce810d0d6a1a9408782ab268a18dc3d381a70a5e2844365853488b328445158a17147646b4511410da4c202b43d194cd29c218dc55e85c70f4e04343d186af0f0a5fac0d685292dfe431c22c4abd815a1e8c08793450c6e4d5c35a86a505564d8494e410f8f4602b4a70810f0f4e100c55e91c3273e0f9a55ec7a724624d5c20187a30d4a0364bf580272dfe29cc13483e281bb2ecc06e4a738c7e4caa087c7a7021a02b43d194cd157a29ca086c78502a653b4015810f021a3a0a55ec7a30d5e1e9c3c283ad07ce4d3c9bb852908b25bfa539c7a3015a06b431bc6b30d4a29cc31b84c494e7185ca6643b788ee4f147df973e815b2af405683b726ae5304a21857327865fac3d3935728864de417b84030f461abc35a86a50f0a39143ca8773313a3d2c9bb8a729c8b336c2ea82ad0b1e05b4afc873a957b1e9c05683b726ae066c3f0d4c12886187c2b943b78f4e02b43d186af0d6a1a949e18785143611ec1578f57076e1e541d683e30552093c34581f108b210241904459855e3914c5d858f2d890ede7ab84590f4e02b43d186af0d6a1a9491893570f0a16741f68cdb0baa0aac2c78abd0e760edc3f08187267a1fa499b8d391e1237b27abc7a30d4a1e4c22c80ad0d6a1e9c1f6935719b60aac5248abd08061f860dd988f14611166a6780ac818713647ab40ad8f461acc35a86a5018611642ce8617015a1e5429785d50b361ce41e087e111e315bc9ab92c88fc31e8c35287950d6a1e9c1f6935705562af40dd45358f4e0fb49ab81bb947e287450b8019145502b606184590c2e15bc9ab92c9015902ce27a8a2e815b030c22c861701ce14d481785c9278615bc2f987a30d5e1ad43529231053e1e142a897eb24c253a41f18277055223c43b99497254a11cc97981bb100e202443d92a925ea1f8405695b90166002c832900120d213d492552f58e323aea979c7191f0540be06184590c2e15bc9ab902f25932d3c07a92c8a5a33dbc0bd8ebca5931e8c35787852fd653a40d6502f8186116430b8f048a6b030c22c86170ada1e8c35985d50b3614149e293c30ade1e8c35a86a526ae0f9c1f5942f1e960aa478288f1142e1dcc3338a3f143a28ec511877b0e8e14d27a5c56f26f20a545a787730c92624a782cec30b731c6495944598186187c91884590f461a943c986b30b2e16b406187a707da4d5c9e185512fd649840e185b900724a925a7c56f0ada4bd22dccfef0e261c647829707259111663d186a50f261e9c0b4c40307cd030e3d186b30d4a470c06187950bae165c7a540c3a46201f48e187a30d6607242eb92d1040a039c3c286af26fa) (q (ReplayFast.packedGroup 6 0x1e9c08c92810d5616863c98c7c8233044c0d387a7012e16840ac8105023205e41ee8c7c8b43044c0d387a7012e01242d080cf14c21e0c4a785690ad61e4c3b9807f22f21a9c157824f086605e22d0c1130332069c3d38a612722289426185a0960b5df48bc82e094c3044c0d381698f4e31f2038c07106861ce4a518da0822757f408987a70f464c4c1d686a502d252dc3c9803882d3044c3d186a502d21e4c6d2416982261e8c35a86a50f4e4f0c2b4879319b605a4808411382264a0435596a530061444c9f87931c2e0f9a4afd5510a9d044e089894faf7221366279751191910ce3c4816f07660ec471d8a610e75044e0898c7d13461e4a089c5690226012c0cb810b109a10cc0488abd02f110ceafe8c7d272210cc2d0c95f26a616e2089c5692bfa044c0cd94c318fa4e443c98433144a1b84aac895f129e1c642d0494f9e4a33ac5fd8a532e4a253a529cb05268d257e529895e822757f40d983ad190a52dc048803902f2044c6374c8583660eb42b585692bfa03f463e877327221e4c8bc86a50d5a0b8cc0b840d25de02b2637c7830f261a9c39d4bb38e3238ca57fc78307be2bfa5d1c2db0e111ec63d883e2969f139c70692fc960b16942dd85b718dd168652c85a122dd2bfe998817895fb1e24a024abd8f120ec471d873a8007000cacb4a7f99a229ba53bca770bc617745824a779642176c5864a59962a60342ee967094ab3cec846908709b24c1a529ca5514ee29642ee8a5294ef176c2f18a7694df61fc60f4a5594fe29542f48a6e95671e0c157809114fa0f7c0bc4a738b3e28c235ec33d127a4f3c35486bd05520fa2536d30523ad29a6244963e894f129c411990094a3447c7cd9172944b4e4423b8433086d284e3d993d092bf10dc2508a2c929f446c38c916e894312848b78f210946457a478c8f114a2294c2f58a6891e329b453b85e514b123964728d00896b108c11f82dd05ae12d2472c8e50bd2179c64e48e5994a17ac66f44a790460aa435a84e4894b18c431786b70d5e6322250c4a51e26128478c44a5894a129c8ad48df91be03b4075911891bf423407790b68f831f0446f817f03123b7a46fd04503063baa440ca41146a179c519485981fa4d8a42ac2f305e201fa41dc7072cce386c0e982e286cf06c40d683670819062e41d8855208a062c839485582fa061485f483ba13a416c0bf91428fc31f8441d8f8f02fa3df241dd2cf030a3daa3f0cf87259e3f5238bcfbd1ff61c5c7f847db9f2246f47bf47d59bee3a9c0bf8dd28f833c84839817b217d0e9e1a383a7068119de33b817d0316373a33bce6102fe36fa260c48922d2130231bce5f02fa37322f8c6771075020eae580831db516662cc8eb51ed6060c75b45b9a0f23e2a2d9c4952c8114d6520842b8f6e28da0fbc1f729b50ab636286cb155108be01281d1230907ae60587b9181107a69ab97ee83775664a6e40c388f65b34343409b81864582023c3cf0581003e3d1800f0d5e1e1449e400f801e054c3c287a70f4653b435794e6801f4d5c007915d001e07a201cc3e907ce0a741a1400fa6ae003c01c94c1288648aa01cc00f01364d5c9188d05035a02443d186af0d661a949e1829f0f4e100c01c8785143611ec1578047097662ec0bc873931fe1084948807d2386376434592c3019307c432440478f461abc04d9357001e48c468281ad0f0a286c157876f0d6a1a943d3840300725c043c9861f012205e4b528047252252b406495fe8137003c215815d0072026c2bb84772e021e8a04dc00f01ee4d5c13f8b4f001e0ab410287a703361e8c359963d00725c0404d815d01ee11dc8bc876f0f36563c89687190be1026e3d387a30d6658f4102901a8073003cb0481bb00725fac9ab800f27861e1452181ad012252ac03a918f238603e468487a30be645c414f809b313a5d5204dc6b50d4a06b4a55807501f245c411480db2d6206cc2ea816d0b1e08bc3b798930e76026cb3294f12bf1026e31a84730ec609dc14e83e72e660c8c207853508b206f4404880b102a215c04d8d4f03d60e04866409ba1be4324a43809a8a6b11cc38c92f3037a201c405887b10ae14d47d6422fa2e225149af96648377003cb04800f00721404023c61f238500e6007842b26ae4f0c11787a30d661e9c0cd8597040a003c07b95a3298616b46b7803904a63f6201cd7eb26ae4f0c00780f7017a009cb9f95a3298635bc10287a30d661e9c0cd85970b5a1a94918840307da15448d18e19190a4b9475881bb0072011a280d4ab035910ae30b94c2855b4d5c0d08bed1a0908be8b2915d1435003e9ab800f22ba07a69e19165143503268d48dcb07d102b64af83e6801f02b4064876f0f46003c35786b526ae1e140f494e1045e55040fd9250845f0bdc50d41e981924d5c0f482f7021907a63d387a30d5e02b4117800f26ae03241c5815f0d4a1e5435a878505560ab48df94c11e3657cc8e180fb0c3e06b42c785d4819348c400787a30d4a02b43ca83470682073c18a8773278611ec127868b0c7e5384359829f0e7210843d3935703f60bdc0f490590ade10ac03f802f019203f2215c2f7129e061c4a041e985ee49040cd81c30c2e166c6b785ad129e3eea040c76f07160cdc874894480e3600420c810e801f4d5c00782f724621e8c3d380ad00e2538423b8637093a0f1419193c3053e) (ReplayFast.packedGroup 6 0x17a43f240dd89ce0ff47168c14808302bc09d81370a8604242a0804b0a961dbc2b5847b0082068c0d28afd0f4e027c06e85cf0bae1e1c0b8976d0f2203f427380e700fe4a1416f86812a0e1c247779282849f334452c975914dd06e62e883e72eda0c4c6ec40dd8212010405781370a96150457e809f0ede06943d381a3009615ac63e8791307603f42628529250a5bfa020c0af2b5e4c6405795af008206a43d38e6f008202bc0d495af25661602020c54b0ede02bc08495af05f6012c2a08543026e06c4277847b0ad603f48bc804100fe08b412780dd0d020fb409d86670bae1e0c39d83011019037675c80dd256639047db81b910161f6430984f709fa31aa277d23109de1af439d42fb815e150cad7895f05f6127498492b314a91046208845f087d0bee084854b08f615ac3b780af0a8256bc2a1895f03620fb406e813b0096199c2ce80fd00fe08b4340824f0d9a25cc3c1873b0602203495982fa901b048c737871926ae3b0c50b8a2310a228ea17dce411f6a06e440682fb1f6d257e05781a90f4e56bc2c08e6f25650e863c1824f06b650e419a435bb00257e2073d17903a65df474340af8a9611ec08480af01ce0d6c2e785d72d6216843c385110b221e4414993552cba153a1adc10901ce02bc05181630b3a0f141ad81b307da0eb42f6934f2eda0c041d0929c929b2bc462682c117210e8698083a110cb21944018192901f119441045ed81221744a5b8783317510ce30081bd101e17b21adc0e7015e069c07887a718fa60ec559434b86e20b7c8728c6e85bb153c20687392841039e2a5876f021202bcafe856b08f614ac16e85cf0bae14440b6817302e21644bb6993f0f22153c2d089f901ce10cc8bc81d3143e196cbbe925281cf11ec3b780e7034e03f48bc834b0ec61c647e38f6506b63ea2073c0e706974ce47db40e781ce11cc3b187191f8e08f46d1832306960dfc42988570fda202c095894d20650b762a5876f015e57f42b5847b0a56257c16e80fd22f210ce5438f8285bb257c084854b08f615ac3b780af2bfa0b740d380970f4e31f43c1983b055e05e457f8031076610cca708b0518de4014841908d210a0d343cf8b9892bf04242a5847b0ad61dbc0578d55036603f41d6895e9b473f1c1c08857101625347f84d558212152c23d856b0ede02bcafe82dd034e025c3d38c7d0f0660ec157817915fe0ecc21994e1160a31bc7db86131747209c629495f94da1e0c3c8983b055e5f6c0bc94e112be57da536c1090ba205c4c9f8a6c8867012455e83b3034e1e9c2598a6112f212e433e8ba3086529b608495fd0a961dbc23d85d10f0e144424681731b460f9c3718071098927e6c3e83e5089629b428681d51aa916063d3853485bb1224c3e8e03049e257c26287910dc61602057c0af30e6152c23d8109015e15aca9084bb097e12dc16e85d08fcb30fc6128bc30a124772057c10910763c1408480af0b9e5e4429a40af8212152c41d876f0ad611eca9085d10f2202bc25d84b705b90a76127829d06690b763c181af035a012407895d9011e04341ef82dd1a0a48c450087e5292902be24e84730a56039c98c81b910124aa4767871913f23ff40578ecc9cdf1c647618534950f1d8c38c900721220d6c83e483b927a20ec5434e4392e629843c884c495031e1cbb69801276125cec2285d08a97152cad78a1a8a97152c52889731502530c7374a818c023a0a2a5c97327b24c7c54080e70a9657f450d435d8ee60d744a24e41828e3eb24b9c973143527e60a081b91d76201c40487ed255257ac09349739c82516a2a5ce6f0a563f940bd89731c860504080854b024d25ce759814113f2040409384ff12e53b3e40388090fda4aa476780af1ef13b3e76d8ecf1dd70404acb4edf8912632a75bd2d909cd198e33187089d6b4b6416f921d2aad3ac629f901e9d2360846274e83acfe313a71bc1a11c6d33162e08cc494271d8c5094e4582d64cd271dc245248d326630b8c989c631dfcbe34a5fb00e297a50ac253142933a62d3915893f303944fc409f813e33a244ec149113923e62e388f8837703dc0dd4e298ede58a270bc5652a4d37dec9f8e2883ef1a140fb4d29848634a2500c491140137160148dc4907f011441f4ded893a6122510c2531441374e3bf920c9b9b1d1ca254dbf89ce2d3c275804f1b4d29b603f8da11cfd04360498a6c821304246f7810902be0434b3c8a1a821b04340844bb383665b64085802e822748c463e41099b7e0424089920705ea056408d8bb31c6242240834dcb85c234126dfc1090226481c17a8fd89a9f314c684cc150bd230fa084c7830bea24f4c4281092986044c84d85349a0303ac0769116944b0564a2d83e11a7904260848a250226481c6808a471c622ece5d98e909a0328942fa883b8f0624f2084ca25098611dcabd8d01021113be35886bb09dd1af61d4883b06cd0d961d4836506cd04260ac945b0236042435e4d018f0624f4b4592ae9957626451e4a25944a044c9038cab148e3f62655ca25299a1e8c63e4a258226481c7ec8a25098629ce5298a7292e74a84057495f8ee61a144b9895e994f139c2a181b4991b627c6d392630819321615488230d6a13aa637d80d0f6e2c52530d6ff2aa2144c2a745a1a78a584c2a7411988ee58e2089c113034e1e9c08c95d90546168208cc113034e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30547ed82cbab82314a084c0df1fba3e7408482bf16ca2fcc5eb42bf96e63f1c11c8da282131edc5e68c2f1562307c6248c6104b61b2c6e940dd85a6020c06e902909664bfc0d686490a826002073c0410ad201c407393c326ae1f2c2b5811305ee0f7c3c1893d05d60f14bf58109057e13e4163c94d17850afe9e187a329c248447f48f2f09b23fc2073c071269e01042b5856902261e0ca9880e7049f06cc0d896d90a8204ec55e911081cf01c49a7876f008215ac2b481130f2254c43c180dd25fe039c1ff808307c612cc14a93da81cf19c417b87090c920a34bef40dd81ce15042a1813b0e7603741d4840c81cf039c0d6414d829a131a089c049157d01c6089807083ab198454241d38d124f6493f857a80e305dc03885d7008253149728c7d253a1e1449e81cf90224d9c2dc4177a6ae31f2084cb8918322eec1608ae880e3010408480410ba225cc246817124be59441f383e9053613140b48a712bfa1e1c02081a50106510cbf9993f010201c20a6c48b2ec1042663e87a326ae1f2ca6640dd85a60b2c33240c38d661a942e884c681070b1c16986c08083010471580410e6a1cdcab3919f313611ec03f808303be030cafe8e7f157a0f8a061c0410106077c084968b0d4e18bc0619567313647c406e81c502ee173c06091970be2371c6a1814d02f637aa0bbc0830082626cb4586af01ba1cd43d1854f305e05dc51287ea82ef626cab381c5175205dc0478e0c81bb010404181df08f6559cc4d91790d5e1ae46bc95af0f4607140bb95d905c64c6463780dc82ef349c29a40838212010423d95673136467c03f873703a657f473f85d102ee0f9a02fca77160d0106084804102ba152c23d8667078a59e43b7883b00be530c0e2807500c632640cb819b0f4e0abc04185d70b9e16843c885110b225db46eb81710a9e0c0421c824f300e07540ec81cf06b63a3c1f28db906e21b9c10385f11fba0afc3cf8ff0857f30bc5a68c61323a4a6432941d58c920aa4c498f410d6a07541318dfc849f5db4288807515020a743248db93125020e08480410a960574b3c805f032e530c536983b0f22071464c82af03361e9c079883b0ede0afc39d8b4f0a2614fc12783df15fe027c041424f833603cc17d871918de3f74b6f80f3049e314c60a879f1fd9093e38c824f1fe10bee0cd8fb717460b763db84f9183d0afe0cd819701e601d439c83b10a9e05e4294809f306e020c32b82bf05be0dc41a582dd1f61020e3718269295a4f9a02fc05f0a9601040ae810908f625cc3c881c53126020c2e78a5d0a222484c7c976d082e153c324813707410b7656f87b706c90afe113918305f50a7618e831307c5020e02081090a960574b3c8973038a03cc14e8ca700be624c03a82050f221e0c41d876f08f6462c2a0813702761cec11383a105be192438484b30d820ebc0ea808305be31bc16e8f251f5a24d456f90df0bfa438a14ec109008225cc2a5815d2cf2017c0e2989329861e4414e80f300c601d4102878308f614fc39d82bf066a4f9c244932e866b484431f8c84857f0ea419a83e30c923234908429d8082067c02f854b02120574b3c8973038a624c0798063298608143c88783107614ac2a78515053a590c6bd81f11cf10a7639c847b02ba071403a91a7033e624c07980632cf21dbc14e86bf0d6612cc6b286490a46474c17182be853b1ce49f3897906860f8c1ff83ab0e1212e202fc54b00820574b3c876f021211ec4d5868103a60714031805f0b9e297428898550d7e3a7424c8e0f29621ec202fc05f0082152c0ae967903a608143c186810ede26ac23d829d23150bee90183e2853b0424020815d038a03cc03194c30a9659e4340883b08f614ac7218a610d66122c247829d0a7e35ec26581cb043a208c15fcc6f1e4a3db47d98fb70c0a3ed214ec73b0a9e384c1d48da10cb610348f283e280bf074c2a5804102ba59e408481c501e6036ca6182050f221e0c3b789ab10761d8c2a08543026e04ec0cf873b053a5bfc2598027005a103c02f8083a872601c190405f8c9614ac15f86c11bfa0ebc15883e306460bec38c8f2f01061f9c42b88711fd210fc220805f00ba13641c0912e85f73c947b695cb0fce21c47db8fbd2c223ed216ecfb10e323f7215fc7010cb231bc7928fad1f6224d47d1429da9c225549cb41d392e604220dcce0730a9039e1d690290cae1c0432c82dc815f1aa435d84c480f31cec8c080be8083152c020847b2cf201e434793c3129d01062a581090ede02bc02585412b5e150c09b813b0082039c0d181a515fa139c3d385ed013e1e1cbb6829d03725ac42eb8277300e0edc75a832128fa074c15f85f108b10afe6b082bf0be22dcc17d83699cae0d96ca988c685f743bc7a79145228e117c41f42bf8be244247a290df057e231a0dccafd0bda12ecc1d84210371039e2a58109008202bc09d81372b5e150402589730f061cec17d80e726310beeb0485cf0362461cbc88db30d660d92073c29d021225cc23d813b0a8656bc3b7856b0b3a0f14a9086cd01ce3a340d495d9045a1a04124827728720bec075871916e60ff47d492d510790bee72087630b023edc1fe80ed095603f65e18c3f22ce3092073c13b0a860424ad7859d078a06c427383ed07520374180871901ce4d5c9e1836907fa4b5c7d440e78a6a0ff460a8c3f18a6) (ReplayFast.packedGroup 6 0x163c2c898bb01060b240d98153266627c21b6d27b06d9044651b8843022209fc63e897913c211ec2b9956704fe31f49a289e108f615cc0a981af07da06b41e28783127a4afc1ae95d91866314c61f8c252872230c5e149e1a57e29424bcd1c30b9e25e43c9879702b21a943558a250ae62ed43e049798b9e4afc3ed4843a52220344218a36929b172cb53480d8e6a2032421cc7d02224d3c3c3893d04fe286c23d857302a606b4b048f0486db166435e8596865330cc62985eb1829044651b8c7d129a25e4afe827f2386275c9a2935d0b3a058c2a88c3318a630fc61287590dd6503c67088bf07da210c456926902466454088876f14a1044609183ed078a0ca40bc892102220db2194c12307da0f141ee9447168a2e44181834d0651275e2e794ab102125e64a692be92bf024457f8a7c929b57f44a68ff112ab1c647de485190a23f5a4a6cc7d2bfa470c13f934f2956253495a87190b7125369a7887102e6058c2ce858f0f0630cc6298c03184a2f0c28385eb182a1cecbc1830115e21fa492c91ed23762a9c42098071689251e8ca8e9e907701f441d4945980644dc55349358e324762490cc3318a630fc5e182cb27f5231e1ac81b2911b3a843b9838b128921c608e89e11409214684c8ec8907f2d8c03f483dabb214ba41dd1c31c2a139a073d6d901cd203639b8a052f7d038679a92628013038400447eb843257823f4cbc318a60fcc57847e5a426032a3e5d14f0e32443a3d8c6b10d7613aa3b4d4e9027a18cc35b80231abd130626092f114d11af63c386ab0d661234b854671847e108c3f5466d80663afa325c64b0cd9191e323923e8c973c8c325466d9e4642f42fe90b28cc7299c1c44659981e154c608463f8c2218fa050c26f0141180e301992c81a30344a6f4653aa9e527c27386ff0a2e586c3bb464b8c1a17ec85b463f8c1a40fa207c40f187a177c60f4635869a348a305cdb30681181633f8447276517de77281832079032636e80c88bdb1ecc66341cdaa8e0734b4445e180ee4522044c089010e23b213ac6c1012609d22aec21d05c5152e3d98c868a7f312c9638c248a47178468b44ef9542138655484251539131e3c08b6e89731164610855d187112aea319465151d12661e48b3c88d30c3c1c29329282d117e3db8c3c88b3156c2a98c2a889f314451b83d9154d11066288a3707ae2d121f2c3e519ad02061c68080882f1fa451f8aaf07a62d2a1e7c3cf220e2a641ec8bca879f28ac50883cf147d103e2f185e118210f962fb83e487fb07bcc8743e58c06182c85e43b7a55a19b45cb43b1a676469a0dcc51103710ebeaec80bf012a13aa057c0af29c25f6a1d5cdf302f6351a0f6c31303d90e869e883678f6631121b2cc8301562b2a1aec3351f210d6e5a98ab9078e2f4215bcad51f4e0adc794434b96022e745e943359efe05ec764431d827610141b842fb82be49d216ecb8906f22cf215fc7691a350a364f48a03084a275a127c6b7140a461a0e9c5092515073e1ff82f68233059c4ba40e7889e0db206ec1b3075a06b2040c38b00fd01b633e95548083010403680811b4a077c0e9408180da1abc3d1804100da15a42b58081023a18b4317856925fe15ac0898e0d0f6e17c453c8e98810308fc21186b70d4e54f497b8d1080e308fc21184691bf23a646a58dd524da36b2036c0812462253c06e80710ad615a40408783008201b438381191402044c3838b4f09ce36fc2758739009e114424a8e1310aa41541f183a909c101b6020807100da073a06ec0e700db0204038878300821e4403681d301ba0a34a7297650b9d01b6020856b0ad201c408987830f2254c4040824f169e139c33882f70e72013c228844b07c201b403a82bf085e192497f92fb25b10afe02080710f0602043c8824f0b960bdc1ef83e10b3a0f1429a82bf01fb03f45a242bf8f6e30bc5e68c4922ce2d32127c707049e173c24982c92a9d093e24482c92f4d042612f86a281030204038804102124d5c0e7d5db0f2504260388783127a0204020953101ce4b9408441c78e025f6a084c1cf0a69039e9ae80708103010404080dd26ae02044a740dda88653042bd408180e21e0c02080dd0ee6236c128808126ae1e8c3d38671128e144487494e10b9d0206020807101ba1dcc128856b0ad2044c3c195310102173c288835d128e06ca040c0412a6215ac2b48071022603743b988db04a24d3c3b987910f06039c1ee8ea1065e251404097770a2a131404f81ac81cf15ac127838f11fa251c1af8405035a14fc331902881bb15a403887910f06010406e85cf2eda039c9ab93c30f4e19c417b92ff07520f843249613243a0eda073c07101ba173cbb6993f0a220104972876f04a615ac2b481130f0624f43b187912a62039c19183dd300e36cc5388e9d30020c4c18a82f702e20ac404192d9250610dc31a89ab2582037c2f88f9d057e3cf47ae8ee720fa071c94940e781ba173cc9f85110082199c2b5856900e2044c3c1893d2a623ab407381b31bae04ec1f183b710aa4f6c2f88fdd15be1edc6068c2f183e223462d40e7aeda14441d483e310aa0d9c2068591055e05c45b6921d167236e438440dd80e20104073980705ee4d5c2b5856904a665341ee8323269e1dbc0898783127a1d8c3c8859d2a6203740d981b125b2150409d81632fb66004380810905ba)) (q (ReplayFast.packedGroup 6 0x17acc2d89271246222c44b91930fd25ec4605988f08fe1b2427a869130ea343421c8af9102e31623f4d53702c63a7c9ea8af923d22aba263c4c716951d9e60e844f188d191e5dd98bf1781160eb298c26814b07ec052447d8e8a1d1c59f444f8bca29521b9c74919810d6e48888bb122e1dec28785b12e9d0b2628781670bca296452a4235a76a19f4b7889ab27364ea41268f3284071d74a5f88af2811044651b80198406006408884bd0806489491894390f4a1eac35287930b3a08d461f42bb8b9e191cbb484bb256605ac28d8afc846b1dfc60a8c4d15e22a9c11a84830d960964bb988c082233a0c10182c9057604449ab87710eea199c5e183750f4e0fb45c88af1189a0c2c9fb42c9afd6080a15dd3c3040508d661998af1829023628787530bca10ec96d927d118223843b391748033080c00c84bd05ea54a4164835b19ca281c67b8ccd291a0dcc6568d070dda4b84241875d0876230445f927d1a2a225c47088ad0aaa136c4d9922f22ea14f438782352cea38c43f3808d057603121adc019040612f4a9484030d8e11f49e6844f1f2a54a425e835a88fb1b1c10184bd2a5211041ad8f948593280410140199d22080c00c82c90b0631445e193570f4e0fb49e1847d15ae2c5c5bd8b1088fb2e443f4830b10c211f461947e9a5f22e422c1c409061e52fca0483852fc256bc69483428033080c9ab87a707da31445e186c7003111f661297b318990dce4f88ce486b727a46194203946e080c6294329890648a4c57420386b6080c63e83dd0dd60a24a2492050f2e30cc61f816307da1674670428982e65122101cc7d0efa0d6c37587b3189e50e46198b45154e1d641e98289187e4afc28783290dbe4d74612859d04062e4418183730f420fd457887e9117e62bc2c18c1508fa49ca3f4cb45184a1d34ba48be7189a01ac6254373924a248c9ff8d2084074afca1c8aa7168a04441fd83171b7a50ac9858775267e1dc41b9831f0a3600b4bb482031f42312a1b9c667154e2d1457888d518965da433e851b005204d4b748372865330cc61f850f154e0f4c601883b0b5e26e438988c125d2508c62586d905050a2663e87b3189e0d6ca1c8aa7168a30cc3be934f0ca6300c5c88c2523960c0c283874d189618b436c828915e209b418f83ff2eca01ac08f8329182a17c462688b11fb90a2661291cb18961d342838b91060602ac1e986cb04b260c4144882903b25d24b788c4c8ca70fec6de942b14ce367a1b0c1732a7636d21adcbc318a60d841ad81110fd230946198aa70b3e194c1e6941912411fa66198c7d06b6601c329c759184a30fc5a2859f02ce0f24182874d14b90d6e6298c3306b60d86ba88c4e86b731f49a78c7d02220d6c612836128322e446018aa7309617041e6825b0156218c8dd882b23225cac13e8719189614fe36c892e86c30d6c6128c7d0f0260b45a283050e9a0f8c3ac87830f2a280c8e486a70b3a5e2c6bb853f1b850d6e1ad8c7d06c20b2cc0386e103be098cbb286eb0eb21e041948793285a1e84c3483c51246141c8c997b1172248dc5a2436198fa1b840ef835b04c65d94202960506c20e141f089da86c31d643c08c25168a300c6268507060a1d342e086271f9d0d6e7418c3318fa4d3c578835b081a1fa4088836105ee2c54885910f0a6240642df8fb086c31fa463e98070dc229ba1adcc7d02220d8457887590dd61fa43d08653162a506412f89232326249c415982d06b62434b958a908ca71e0c0ef86e10ca648241f0989f2866146428b858f2b5e53acafa8a79035a0194a218d051b35194e37087e914dd0d865408b1505ee17ac3f48111182a506408883e3305a43fc8818e250a62405c0d281a906c2194a540caf118fa1b842f587e90222305453c8a6f94de1e4a53cc49303be1e0c1f0830f070a5eb4c4f943326da1464ad795f506de0194702956494df1674a1683c530d2141c5a28a6db0a62102530d2ab245d29762878a5712092966182874114af1e04c4a4a5582ce5c62512c50f30c9280e0568796803330945a28af10b860062500c4030f4927e69688f8493e333dc2f28cac93d330fc2f28c1493c30c3c1b94111822215c24ebcf8102fa3e4a4a3d05d206a427a4a2ceaf1dcd23f685a906d02f63c5a41dcc3f128a30ca177c23d05dd0b561e886c70e8a1e3a164cc5107a22f0a13fc94730b504460078a370592044413f88fd238601f441d878305fe0bf40ef91a504c656bc4eb94e5192e0d743ed94df05a60b540d849d78b9e166497287e0907757f403e91c311fa1e0c164811104fe0bfc0ef86e113c2054c0d28add0346042c2b997dd107611dcbed8179192e1acc04884c513ad27868e1811100fa0bfc17e826311fa077cafe8783059209fc4f094bb0b9e539464b885129be0b4c16a81b293c323f48e1811100fa0bfc17e82c904fe0f7c37081df0f062bfcbed82d3322925e61d6840c91fb0b24088827f11fa470c2e892bf0f82062c3ed829902b234f247ec2c90ba20bd4afe92bf1ff121c67b9919d1d81210e0d888fd03590db61f383e9062607bc1a142c9946e044413f8843238601f417e82ff234a054cad78a570ae60db4c61847b05922534a1682990be23b0a164d1a50f0e104c2eb87350a321dcc2c686e306c20b240d84843822209fc43891c300fa0bf417f8c7d0dc21e4c0b881730f0e) (q (ReplayFast.packedGroup 6 0x1e1c0368111144e0a3c95d810f081a1a04502816d02e234bc9e3861f0c4220eca57858f019e58246b78e891fba0fa41f381f7071607b421b928324921c647d84681836206bcad7894910e1043e1db8621094a043c30f859d25761a02108d7892332165439c821128411a0661d8af9185a2d2c28383c914d90ede22386ff2f2e0edc34087e91cd9197e37f97970e1e39b4223c4470cfe197a340c3b703861bfcbcb8d6f0d021c3c3eb8e872bc10ede31087dd0fd661bc6338c3b076e311a41dc1b315ba06c23f5c6ff2f2e1c3c6b78b6325bd1fa634095e1048e1de23eec4930dfe5e5caa784e501a6113422387d30fae39b437f954f019e124c272979701a611343e987670faf1a0410995e08fa737646af47679ade1882387c6810fd514f615f853d0e1d1986040834288fb101406b96d9036211f40d94217842e1a04330470f99fe1ecc681429f86162cac58c829f163d0d6e5d68bb715b22ec41f9835a8ce761bc6338c3b15f2311c60583f30b5e354a1adc1671aa50a3e03692310f5e2f343d7828f00da2e6461e8c2f06161d843a285c305aa610c1ad83ef18925e0c57d465581021dd2328d2f91731193e12d87d32e5505460a894e88217042c0bc46479ade1dc2147c28f0f5e2f32147c28f098f1ebc664447d821639f2147c06d051e04421b5c6ff2f2e3a84a0c939b0d0215bc03f8e6d16c6033c30f954f0ba90a3e14787af08fa5c146068c3d0b8a0dac6178c4905aa485cbaf447d851e1ebc1e88afb18c230f4363825f0dde189c3ae836b189216c428781670d4611f460683ed185e0b542638919060a23843238b4c86d731843ae8627023a043c6178b4d0a0e0c14263428f851e1ebc61e428f85d21bfcbcb83d1051e1ebc57d8c490d8e16c40b3847d07da30bc01d82d50902244460691bb16c64d64c098d2f088e0c041c4807f04320daa23ed3490e8a30ba147c6ff0c5e0f443c38493051e11f43d78c2f169a1b1c2e1850705aa0c1448b8dcd1146263a147d419127a0a3a174cdc905d1191e4e99409297e04d410386550ca2490c21c866718b6139c0698db68c3b1d643ae8c60851f50cc977828f07d116261058a6125f114f661d8167076d0ca631283288a731c9c391872914ae162212bcc3115da308424185e90a12095a278cc0123622b9a258c7591826524457444af972e354462f423b8f6632d20f1c7450da61e3c48b88a31232222c974850708fe109496e8d0d281a148425784f10476078c2ac88190fad09fe65b8c95119e2e92130c3f304fd0296182982a80db044403680a504c212c45f48bd917de003c29c935715c514e69e197eb178e2e0c105922f09ef237445e98af0b3a1862258c2610961137e0b3984689634f0c0ba8c3b188e317c1018c1c84c309845e5439d99fa318a130cc3b0f4e1e8c37386b32fd64f0c9ab800f04c2171c3c08c5f183a2be45cb8c0b0c4e097c10586c908fe1f7491a922e814b044403680a5073a2efc9ab93c32fd60f443638c31186e30445768b8d02ce120c18596a0873b2efc3d193570f4e1acc1f683d1001e09842ce85c7096230446108bff15da1d1492640a5822201b4052839d26ae5fac9e18bc716f22eec56d864704164b321ced3c3178e1d7431387a70f461b9c35997eb26ae003c36382610b3a171c5bc8bbb15b62ef45dc820b0e8a141c23f84f5245e273c46e8b37110e22846898d0d15325d6c5e240a5822201b4bf584df0f4e0fb49e18175014a0e741018b8f3086308a26fc7a30dce1acc3d383ed2fd64d5c1e8800f0d8e0294130859d0b8e12c426f82d530862444569981f170d137e5758b8b17fa097c97c89a910c50e76614984317250986b1e861c814b303cc218b8880db01b461e806d0149080e21d86f30eba189c28785e50906113c46088bf112e238445684df09b626cc8ba85390a7a1c3c27b86732cea333c71887e704c20312036c20300da319a087c787070a53ec7509419061e145c64d941d25de39fc1f4810f27ba4c9a036c06d04062f341ce8cc8898f1dec3a285c327de0b521cecc1f18c230bc2e182d51232245c47097b322ea0c141858667169a3a845cc4203822201b43d794a5179632cc101928d0ece317c5b48c1d188e2304241889711c254aa14fc3f10d31080e6598787183a17ac62f843b04060f141e48a0f220e2d2c406829f255a616c69f8927040e225cb5186911226302a14fd419127a50ca101cc5f087617ac1ce8b97185a141c14f83850406242c669429f87ce44e414f95a11fad0e7621d85eb0eb20fc4c2d89271246193c8c992228727310c1c98b42853f0a7c31043938876080a036c06d187a02963d78c3a80db04440528c67179a332472d8c1f0d8e01b462485e5197a30ba036c6c7183e30bc3a285c305aa2464488888b23760e4c606923b09ea26045588d0d084601b462d439393a6244ca9b88f902c6088457d92f930264d245cc830507da087ca5f8b4c814b04443d794a5014a2f2a110c701043a1992052c0a5291a1d6460e986f2b1e311c3b383b7237222fc1f683f315f2594c1108c59297e131a052c7870eb21df43178c2d183a272c28386eb1076616c3f4892512460f1488383c9169602946858c590c4a1d244808301073a0ff41c9891308fe302a41dcc1d255a0fcc57c91772ca652f447c8c590cce302cc478749084a11fc27a8d308fd3) (ReplayFast.packedGroup 6 0xca63c1939f300e0ca4c4b844e8653113c2568605079a0ca461889eb17fd0ca612d83cd06520e4c4f5923b171e22148dd9686872730045c3830b23c10ca628385eb079a1bac191840528323a8419485510cce0e4c73589eb180d18163758aa51546252c0b38ce104060fc45558329152512b66098a9f0bda2fea227c6eb181e308461193931542059c227426184c212b46178c3d18ca14f62838604895b098414f8663095a172490483b7269e482416485eb0f664d6c60481711bd914e62e0923a876f1ecc5564261853e17249048257273e4e443c9935b0d865ac413096a5086a30bc29c86ed0f022ac412d83b68a7331b45609939196109863c986c324121bac1308c2118221e045ff8aa3186a13d42e0825b06ed09863c986ab0b2614149ad81710f2e0f14b528435241214e413085eb0ce617046028a9d133618943a4825b0b2a330429e8b868ce73a8c8af84e104b637b4602899b0b2a14f43a48cc1170d098619182608a7b1014bc0426184c22fecc9c8c168a73303c2f58781134a2a845fe8c270b2a096c31288d911d230a421c822086370f24182874d14ad0a7e12b853d09e219cc14f8ca1198633d46718b670dda233c3b281672f32120c5d7875115ca33ccb028ac6853f51cc14f831b169a1e041e48c4902ce120c2d58539014a319214fcb6119b2332c64a83c9053d19ce6178b4d194645fc62446058aae17249a7939116d630348f18c5a8a7b095c278853d0c0a12b429e86eb0cc60d9c0b39799090616ac5728ce107e21ecc4e08aad172a080cb028c5c8cc71ecc615460584ae13c429e82c88bdb0f344f5453da73e280c2ce853d18422d04618855d879245fa29ec53d0f0617b41f184ab0f2a1a9cbc5855d167e2a3c5a1858393d62cea2aec55d1aee160a2f6c53d0f1609dca1683c50bda2cfc5a189771186080c1f898a12c0a2cba2f6d42d078a1b84182855d0b06189434f862723c2310c62096050cfa4eaa2c1c74d0a0e0c143ac87811f9d15761828759184626840b393fb14ba080c1f8874b1852160c5c5453d8932303c59e8c13243e3042278c5c9140512c66078b3d153e2fec8e58c16889f2b9422744ad8f6630e2194d1772d321074932431b994232a465b8b5b0ea61d9208cc5ab0231098659e9807153d095e9cf826104ae0c6c1478b0d16362c045948b21162613d43a994750bca1cfc2ab98c10eca4e849518a8d15a25f64593431b8636097c25684b1181a1b241e683c9078a1e048e48ac90b5e0ca4baf8fe71552601c5b84329992a330c1948cd4898360c4416923a895b0c6c26083c9079a13c436483cd07920f141f9825f2392157425681672e8e1c744e144ad8b821b241f9853d08fe13d425687b330b6337a256c3f3124e248c4459875232612b4394818124b115761f9855d02ce12042d796931aa6189465d455d96ba601c56144f187e613c46008bfb17fe625c2848e4889e32d44c038ab489830fcc12f84c10d9213c42f6853d0f66239466f87250eb2616c283871d0e52618a29ec7b3194913c60b384810b5e0844b4944c1898213c40b387b30b560fcc12f8d5312ea3272278c7b318f513063d98c7284af098418d8257194612c45868b1b16022c8458984c109ea51d4baf85e5318222ec546980710822b42258c25f181a1b246248c2f02ce3a0212bc4b10b3a1e5c1e282570983625c57544b189622bbc5738ae915d61424baf85e909ea22ecc608a8b1082601c56644b186360fcc12b83c5079a50b454e8aa1154a043c551425787e6097c25882570eb217acc2d84f112461b24bf38724896312c46084261a69e09842e4831b2722280c3c9935b24121b0c17b980d2d6213045808a8d2de62c4a260c78104be0ede6068c1f185e316c2e084f506ef1894c744261a69e0982164c7b3183509862e48a030f2e4d6c90483c502c605c41308ae715d22bb45458aeb0bd637b2130ce9f10c620ac1648261154660145ff42c997f6601454f420d918223141068ab0853f1d4c164428f8f662bda108c71d0a7101b6147806d1795043e3ac85e726d501b6087923100d9043e147806d0222043c14f821086e309ac2ae42178e0e5e5c10b435bab5e1f82108d7830a7a5c1406b84e72f0617549318491144e187c10882178e0e181410b8e6c853f0444036810f05d25c1406b92632f06139c24885d50423631c30c410f821e52920fbd61b09cd07b63cf835c821f0444036828f076e043c0fb81c3257607b420683710c3234ec2ce835b06160a7ca698211041643bc38c90dc86e34aec0e186170ada19cc26080d3033a06645349221188e059c83090631ffe417c2d5837683db0dc40f6861886e307dc0e081c3144e0edc30b856d071219cc26081a1033a0dc48bc8772898347ec260421199e2346434c8cfa807b139c01e81ac83ef187c0f6c59d18ce4aecc378c3b15f2354c623410f80da0444513828f076e1e1c249810f0386070495d81ed081a07dc30c8d3b0b8e1dc4a6982110cc6527c28b87750ed255b40da96a301a61f4a331c1992956553c4d184e70d6a14341544211a67a0fa488390fe83ef185cbc496a50332631c27341eda57607040e18493144e07b430c94d30b8e07dca0c83e72b4208446ab83870ee9084627284e70d4a1ad40d0960905564cf47d841f7944e1dc40f6c1c30926185c2b68d6f233258f43318210821f)))) (q (q (ReplayFast.packedGroup 6 0x1b54c9482350e3e230496d443583c61ebc61e8b4d0b62307cc5f87d112361b1c9ca430d8df20fd418193f32d6d08d6c94871d2459078e085811103c6311cbdd836107da0ffc1fd823518ce05cc1b083ed2f765c6c61d8c1d185a302c557985b061a249a11acc670efa30ec60e8b4b185a2be45cb875930b6623c28384af060624945f388a318b25d0c11a8c6283c7042c08881e30f5e3124bdd8c1f02e65c6c6068c2f1562511448c830d911614e20f1c10b02221ebc62481732f760d841ff83fb086a30f460f877b061a2b445aa8b61130e261459a85c50da621143a285071bca1d840f1878e861b1d1c3bd8c0d185e2e649e8991b0a0e1d84181891717ce4fcc62d823518c1078e48c891116ee0c341f588e104ee078c5b8823512662dd221ac3c507ae25ec5a1839382e637920d5d5ed3009048e05f80c12bb2008cac980730355042e101923100db048c5e68123177e044403682030246042c1c980d72e0a2a645dc8bbd2f062f042f3848111e6230445f888b115a498c2738cc5092210e4b098bc517f24e1c5e4867d2c350e4e088806d0406048c085939f177a2a6456d82590df22ee436b877d05ee0bb41c98bc10bce12044798e3524510e4e2e497892d620bdc5de8a9915b62ee4176960b2e99042e5df810b300e13c45e08bcd0dc2601c2f38bc9177a1cfc2ab85ab03a612045dc85cd2e624dbc090991682171b849cf87930b9211f4227855d30ae125421a8bb9177a042c1f683931799042ec0e810b2d7515765de8bb9179a1d642f386eb1cae4daa227d39f0dc211f4227980703be1e0cbc58bb9177a1e4c2ce86c909021dfc5e68b3715b61d642f388f30dd61d346c588c126d623b40e983ed056614fe2a888272a22534a23ec6e10f2617245e0444f8dc2113c3c943938dd6043a091c2032462048a14fcb8f053e308a091c393024630f218dc25b2e56209445d91bb2311048e1c9811100da080c0918ca30a7e11f46518123300e2d3418d939f18190c6e182850f02ce5d7cba9831b04be1d8430e8afb05d22e6229fc393185d11f69cf8ab1181a1b2c12d8167144a16bc24080ab0e190e4e1c9811100da080c091847d0aba4e7c29f455d8f66048c23e87590a12059c2d5890506364e7c2ae87590246179c0b385ab120a1f4449489bd117e22b49cf86eb19c20fb41f88583078a0f343cb8a8b155a16d454945838b5614242c18329155a27ac60445838b562a4c4f58b868abb16ac2558583151d11f6091847d300e1ecc61c855d168111f637081230b5614240b387590bce24143e8831b125226f4c038acd30ae1eccb828b4916761e4c375810f086a0fc423e8b2e8a7f059c5ff8aa30dd616bc24fc481195e0f341084393822201b41018123093e30849cf857d0dd60e4a24fc66318421b843ca83c50f26167409187590bce4fec8d883f117162bac227d857086a11f2130c5ab0bd9048e227825704c2048c2278c310a0e3124c03939f0f06625c6008aa5079a096c24f80d70a7e612c5c79419061e0ba42b6933b09cd14fe0558863237620acb9591910e3209f429f8c40893f2a9412d83cd0d921bac3c0967115de5cac00a91ed105220944178b8f0e421ca445188e711f6506475085510cce148424f871a8b6b506430b847c8a7b14a4a8d453b85da2bb227bc8a715ed113e2e497890f261a9430f81992a9d048e09184f11861048e278825704c213c46248a030b3a4e7c27885070eb230045a183c90e9a113c577812307c62a948e484dfa3963102091c70701ae13c45a18305135e280ca169857092a10d457f96bb035a0fb420281232fca2e3c4258357040e616417882f30ecd113e1e483f314d910d606b8617042e3cd49c684e684c310d49cf980718461724bc481632f0630bc1308aeb1d3e2ff455088631056601221aca030b92308a130c3cd1541095e62287b31891080e0368111040609849e18bc72fd64d5cc4e800f04ae2f0421a85ab17762efc3ae843b0bca62bc93e88c10aae23845708933170110d65ee8bd517be0a1e27b986c84c3080c036811104c20a1c5ed8bf717d62f8439f8557086a2fc424185e50b56074a21acbeb0a7a2f82143c203022201b413087b3179109869cf826117b62f4c5f58be109ea170421a8bf10bca4b84460888b112e2604686869108460a1c5fa443597c24e7c5e985c10b925a949ad93910f2610d40b88bf50dc202fc2128f11153509869cf8bbb177e2ee45de85eb09ea17041308bc111e623044458897130234343488423178a0a1e21d993d270d09865de939f17721724b529391086a638c5e2420d8d960bb412c8286840701b4088820d2fd64f0c9ab989d001e2c2412b82610406113c0b3979909062314572928709be233c47b8af689bf5e6446088e1172a16d43b284df300e2a5cc368a9489bf2e4cc368b30889f2e3c14fc8cf1889080e6118167171630a414f9847161e25ac101429f82ea080c65f426184ae5fac9e19357313a09845c488cf183509865818c8f19262e7c26f8c9084af0814310420d80da044412b8261053e4e7c6519807089e1bb429d8c4902ce5e64241820c8a775fd46658cc3158a31dc256c50f2479113e6548c9518da2b042d589ea8727308c5fe8aa10b5e0f3412d8caf0e524782194d4192812154429d425784c20a7c12b8329300e198c9cf87b3076e625c60485ed1889) (ReplayFast.packedGroup 6 0x14147984267981a0fd45c3421d810e002c074d5290215021e088800b021603a4043821d294906ae13687cf0e0e26440bac2f7063e256410d8266810f042c00580e9035605d411a82f7267a0c1c043810b0016044407481ab02ea08d4183830907da1d5c99e8c3b13962e5c62f8af9155e082c12c91db0bce311cbdd839318160f143fe430982ea08d499e82f70612021e1b08c3b010e311c2f3910e861305d411a8af9046a4cf417b86f907da18bc9e786ff2f2e30ec55787590d9609641848c470bce1e8471a8927106e23ac161972f18150c2655783ed06221e240b984932f76145c1c983b918160ebc1e293210d821ff43e986e5040e592a183c1ab18cd0ad60558d33050302ac24089d882eb4f34a05971b02ea0fb41ff8173188e319c375875718760a042f3988685032e5c62c8c5f29ee2be20d5c7af0222042c00580e90356087466442679ace498a10ec3fb06221e2498594bf1d4250641b5824908f60ec20d5c7af27a21ebc074800b0216099c085811105026034188878915f62ac41ec81ab189216c410e82b510562464c5642b584b25b2414298050146076460686db1a5e5bc4bf18643244210b434291a6843b096437786c713a6047462d86251a8a246441588e111d60a1410e8c0d03b21bfc2238b631a5e57d433041ab87b25eec6178c0d03565112140c10b07b6502cb8d817517322bec62d8c610e8657140ec94f2846b0ffc06b87cf046a25620bad3cd07fe18bc0ba426787fe035c3e78959279a08d63448245318a20ea10ecb9918c253dc62d41758dfe5e5c9e6971b24aa05ac0b781a702ea1994b51832882eb0f6c13394f513465722074d4a50222042c00580e918ce1e2410e83fb1b7a0c5c9858361077a4c3caf4828102c62d2c61d8c470a1e179c0ba958f0b0a22fc4518c2d0e9a14fc292417587f60d846238af902ea317c1758715046a0ad448788dd117a563c48242358bce1f2a10ec1110216002c0748c670dd630ec5a58b970eb20c0c1838c5f0c4e08741ff87cf12b25c141b090551816311c1de86c9090216bc28785e702c63a144b68c2c843b317c3ac8b970efa2be4043821d188e143c2f38993046a248a10ec77d2a3e30b4282874d04390c1e5a58b9706061d643be86ff0326021c1838c470a1e179c3d08925115a29ac62c867d27750c1e37f862f13962d2c3c4817309265eec6ce8393185a1b0460583eb311e1d3436e8c590c4a47ba140c3fb062e0ef40b58e7c846b317c31392371859087610583f50de2189c1818759061a23fcaf1884b0a6e0d5a074c0e9098d078e5a18b8f06f23112074c7af01d1064e37f979703c505d637f97971b820872074cb4d0e8e0444085800b046a0efc2d88175050204743bd84cd0f120e64363939518c2274461e861d122e244448d86270a1e228cba488bb1006273c1808309060e2e641fd930b077a57a40b1970d126e121c24287c7185e21a444c852707ee064c2928fdd08ce03a428143bf8d8e28345a68c61187a312430e862702e6124ca4f8dc10b2e14145cc859d139d0ca6226802e846b044400586ff2f2e042c5a682350afa08742d8877b0d8e30f49ca850f0652245a10ec6ff2f2e111c1fd831726161c3c41f821c8653085c33e89ab2df6091c98d4235823a1e243638c4902e6124cbdd949f1b3a30bc6f286c1181a14144c483eb0dba620210ec65f25bd085e5cc87610469078e18f83ff01ae256410b821d03c606c215cc76114d50a061eb8b4c846b2d345358c5a83c705bc5d9844d1c35063e930810a81630964449400b8216498400540138f723112005c23518ce002c08581e3046a004c61d83112d66058cb7a83c507fe4f342be928d0efe143c3ac8c1d09061bdc2c588c1117e2314974889711c222b440294a5155e0ae43658701277619f43338c590c4a30b4ac7863b0502064a009c235187608d40f180b10eb2078c28782350afa4a34085800b07fe09b43bf8013183a62bc45f83eb077e2d2ca52937306022f9c0c78c0b141e3914bb48c58831f2d2cc5788c1112e22fc3ac850f0efe063a15ec43b23bd004e3ac850f0afa4a3418f80130efe1e2460e84830dee62bc46088bf1696529444b88e11396063c60582b90e02532c8fa821d174d0ae662f93112a55063e3488439262245dc40b8b9714d63162005c23503c6002c633818f0afa563a0c7c57d251a30ec2878759183a62bc8dc88bf115a0fb43ac808706525292005c23518ce08d461d81e3046a002c058c5ab1859002e0f1823516161dfc00580b1090662bc460933d05ee0fac4158af9082e2abc10682851c460a02058c2351839002e3ac81e30a1e08d4585857d251a042c1338c1d23722d2c00596b5010f2be41fa8b96801762bc4628805117e228c46084830eb2143c8dc877f02c60fb413b8af907ea2e5ca8c83c5057230b43a685270a4a064c0c785590aaa03940de8809255221d4058800b010e1a4c21342b99196225c44584f513021b2426e842305720af438d86930cce555462c423583c6042c11a84350f5e30f460f85e52dea0c44b59816307fe4f341e28ab10b5230ba11ac1e3086a1ebc2278c3d15f6307cc5f87d11236179411a8ab0889f042c60f93cd07b6502cb8d83fb02d630f457d98bf11822384974811d0afa316c5cc893318c24f3ca79851b03b253d420e984d2d5108d624185b10efe)) (q (ReplayFast.packedGroup 6 0xf3412d80ab0dae46ba008c17500225ee20b2d46309562cda084c6ef0211048e2de85a5188d031e8388b3707a22d2a008c0110f6e05d2053c5f318f900460ba8c3d042e31242ec850f02462ac48d98c0d32064d145588c3d0a1e17648d98c0d0dbe12245a6811d099a0f8c1cc8be515f6603461782590bb216941e989cd13a2154c3a6890703a6229444f88a9090e1214415883711c222ec4248951050a0834ac481db18b60764053816500221f1c321886b0fce199c33e80c718c20b0c42e83f6842f2d340ba8c3d0246085c61789071152201444f91bb114a20ac2db8ab107a608d41f18bcd26860c1412d83c7181a0e941f6980528ae058c57d81b72d7508d655881730ca608d44a68afb300a303210bcab1169a319c2de93f506ae245a091c32d02462f345a6830507921e0461e8783023a05d41d88c490b4a143c2ec816717421cacac483ed11ea230445f88c511164a1c1d298130d2e1a6c3508afb01ae5394a098c0d05d613fc254871b0846199caaa8c5b042e19a41748c608763048c1968bcd169a0c141e48c3d02ea17cc2498c2f30ae241c57d889f1152097c8dd88490ca20e7c1d2899f07da058c1ba859b0e724c2c3ba8393a70615ca1b5d105001243b21abc8a3120e30ba196d4390247640c0ba403f843a00fc0ba810b0222142ca1c812303c10c7e3d98c0886131df459d8bff180a2e1c3ac850f1ce662ba15ec3091525048e28582ad0efa048c0b183ad0766567c9c8939f0f2612c4352806b27260cb4460888b057a2a745fe8b3b180a625c3ef98f12dc62b9a15ec5af072501ae0358c008507634c59f8aeb11aa309a0f6c50f0a123082091c5f50a161e249cf978b055a4634a298d7302460ffc69c911c807f05d410e810b007e04420d5cb3f18560de45c5406b954a2d0c26f8c22807f1e442e6859d0a1650e40f082ad078a00fc035816307520cb4460888b0f66306c556923b181101ae156806b2b423fc43d98f61059101ae03580bf01821ffc9728027004a286cb7b85e080d71674035831f07fe047c0f6406b855a0d5c3d982c90cc62ab4b688c08807f1734285943903c21e241b581ab02c605ac1d683b32d62142c1e285cd0f22078401f859d055a1df41d49393065a230445f92e91116225c456828317f62a745fe8b3b17fe1b2c2848759057a301c0358701277660946024283876248ec608828309610ec654f8aa307261a44035843b15550ea66098aa5180248ec05587fa864f304c27a8c00807f1e442e6859d0a16078415683c506ae0cb4460888b10560c9c6de942b007e106401696b909620e4c5738a9d167625446024393a47613bc4c043278b9a0c9a1abcc13154a2d0c60084c115dd0ca654983f515150c9e0f086eb05ee0ab41948357064e2a2c57684ad15d106ae3c4836b055a0e4c0e086171fe20ea4a2081aa87530ab417b895487271e241b582ad07260ffc091835c87271e241b582f70726048c05f80c10752009c011851b1436626c39d4393855a0d721b5d33f239a2e6cbc541e1983e2d3461e8ab106d64e4462d81e1189217949cf8c0d319a30ba1b5c5cd0b92303462494750bca48f2156c2ad0bd2179c608432da726161c2c585af0a1e2ffa18bc317065a06240bf8ed4865b414c0bd8f00862f40e484581831dc10ad678382b5031205fc76b42b5856a40ea186cf851f9205fc7b743079f923e140c48ebc856b060c77142adb0be304a0bac21d021609b40ba428f8f662592136d205289254b40d389a282eb044410e8175021507b60f68870807b0ebc37f803c83571dd4ab68770832706742754175832609b4a1c82ad056a0fecac980bf02ea06ac17b828f065105d60c99439055a0ad4ac980bf062e36f41fd826d0f1250ac985850514ce57a40ba87cf06520c1c57d8a8b15da2b9c36580ab0bce0cb2183c3fb060e1bac1868357953a394c413430d9c3e1dfc240830d0d922aac55186270bce26e446087d111da24a43d082b31f790ca66248aa5180259c40558f030f3e3bea15ac19328720ab4136823505ee00f415a832915f62a2c5768ae70d9602ac2f3850f065b16bc49a8f0286530bdc18386eb064e1d5c5c38a9d17fe301c1338e53041609642f391da864f0c345498aa307ea043c55042b5856a2bba01ed4532bb25ac401e8620860f1dfc6308b4d181a2ac431383d305010ad65a18c49154a2e3c6218c0107a60fd48db42ad8dbe17344ff9731244264da0c9c1930dfe09b43c49439060e0ebc15682e904ae0a3e15a828f15f50ad617b82b50f662ab41868c08855b08d41568a1315ed0ab617b83af07424f441568a1315590ad63bf8b4d181a2ac4c0683d305690c1e37f86df0b9a4c5c8f995d9298d0ab61c8830d05da2e1c59d8bff18120de42f390fc84db17240b9978883271bfc3c4939f28722aec2238193075e0bdcbcb850b04da0fec18b930b0e1e197cc3e807e84db09b457d8a8b159a2bb45778ad315e61df43ad86cb064d09b617b826d0dde0c1c1568a93061a2e1a156c2ad0efe1d6c184830d16762ffc602832786060f4c28786250e960c9a186c2ed0efe02ac6998f030502179c1e98b4086131d6c3bf8a8f15462a7455483030bce143c312874b271226e2183c77f169a3034558832d18b509b617b8b4318922a945c78c0118820c0c29698310efa1d6cb3880ab0c4a1d2c77688291202) (q (ReplayFast.packedGroup 6 0x14e229fc74f0eb62e5229ccfc12e123e12004cf631f4a3c9c0048fae874b048c1d2452d93f212e41ae4527a30e093c35e4525aa4262221a5d55705be0d4c72b834a8a07050c7b144ef8be20d4a151c29305461b02274d2cb0eed137e7308e5f222113760178d7b31ad136e2a6804f1af9130e06995d704ca3602224c4c31aca41ba10cc04f0892086473644d595a6620c57b44c7a31a12e40c1cfc91ede060c75e44c1aa1a5b2c218430d861a12e625c81e2895b64540d98aff2d790e3e09d8133071d06367748ed3031a17da21ac3e307fe2c52001c043100e202c3f680030fb10c9638b93d1059210d42f496710649026e256809a89730a0c2f493d0895f078c2d581aa82ff3fac0bf8f76895b133c2698f548957402c84690952102002479f44a99d8a05ec7bd432d865a3f4224cc8230dc609a473c8a2909891256a00925b01b109fe13f8bda86970d2c27f8ade890f2eec60d98a91711121616485e91fd911f607c82d32e15117e67382a888b30a544da81d683db11ac281929703d9113e0488179003a11369a58d7d026e05e221dc40d05ee3a240c38e57301910d659e8b4d0bd22d0a216c4053039105e5c88c53187e638460a43fb8ad615a403f43db8cfa468a0e3c62f038d0f6653f8d4e87af19fc71e43c7ab9e55421dfcd0530b90ef609d83b1035d0ee609d946f09a90ece7c381491fa50ec609d84052fdd0e969bc87a923090de687b8f8a86d734ac6f04353a242409488083531e8d0d5e0e5822e86530ca455840afa42219c40574353801243aa196cf8b02fa3de2184c37917210b767a4836b204d0aee4eb894685730e4418681ab03c616ac7be8167050b2f241bc8b7885070b7460d4235835a2e14297412fa67e047ca2d812e83db11ac2b041db8b3e20ca0e9c0773155048e03a8e8a8163053ca7440a7a24e62d489140a5a9aa056c996403f80c613a2008c75d1659002e01f800b002202946188c11014e0064101939f24c250e40f68bff187a2a8c27a82ad3181029e005803f014e30e40088c11014a30c45a087830be616940588205001e4d5c3b88aed0cce048c55182f707a6130417688d517fe38bc61a86df268a4d74bc582bb07c5048ea1c942d177e0f141828122816300fc22f40a780221efc1019261007e1ecc61e40a5807e002c05287bf1872029c00782050c95029e01f845f014b002c00880190a16080a01fc03f014a177c0e980a7046a2d0c2418285118222fc44b92b701624d5c56686fb09f2003c26d8775087210ec1ba8b470dfa1e94bf0866507da100c5978207166e1d84185835281631efc5a440a783a600fc05285df00161e0c008823506124d5c0ed9345078a029c20194390f561e94357978b05061dfc2418285117e228c4838aeb154230a436580b085070bdc6119671001e154c7dc40a7a6ae0a0c14288bf118a228c943890715d6029c5de42839782308c00789070eea22a41ba8849133d076e2ef85f30572100ca1c87ab0f4a17c437381db0a1e120c1428e9505050ae69ab85df0be617c4196877f0a1e0a1446088bf118a238494383a50aa21dc4333917506ae1bf43d2867d2fc20fb4b238b7905722f121d2c89527860d5e5e38c0715ea0f241828902865b2f046008aef0f020f24376800f08fe097c3b888d9188619f43d28c4107da1a4c431890c861308d401f80a508b21efc15ecc2b12623112141cc07155613ccc60423583a600fc05285df0be6002c3c18011046a08149a787a30be21abc85b978b238d08d62ef85f30ae211649a785f122d907863db8b4c83a7074c1418b4c83b7300455289151885074e052803f0be6002c0e981db0ae212e40f085df0b6e241c44f891f057a1d643da985b046a2f241f883f3087210ec5ca8af722ee317215ec783023a2f346328781060a60acbc58d8283c3267461741db807e029415e81e10aa624c40ed42bd8016074c01f80a5057a4d3c3db8907115221244528897179a30344cf93a7269a0dd462d89ab18c10af661782838f6e00fa0e9c03f014a074c14288bf1146241c0f0c7b7185d074e01f80a50016074c0edc7b71891074e9a794390f6e30bc6068ab1120e4e8c8da40a5807e00441418c130bb2143c2d2877f03b6306c2ad8b3d0e8207840058c0f014a241c5dd889f03a622ec34e95891332058ca178b88850700fc00881db03c2002c25e8bbb014b2cf43c08c1b0ab617cc3c18c0f0ae216dc0528d830c465e2a0edc1e100222cf401f800b0506304c2ec85a50efe1964607874d120e227c0e988bb0d3a56244d68163177650bc5c4876103b50a0e9ab8ae9167a12f43d38a031776303c1f6859d0932141c53641e1802200fc3db8c1e807f063c141832d0bca143c005803f02224684085850b002250e40f0800b23921e5c3ca859d0d5a15d4184923d05790cb6005803f239204448d0810b0a1650e40354283801600fc8e481112342042c00894390961002e005832d1695048e0b3955d10ce604a005c00b065a30ea053c25f0d29002e008800b06ae029c196812320e22f2cbf5935727862e5c57c858918bd048e2ef8403097a1e940918c472622317c3ae828286af004460e832d80221ef4005432b8b4a1caa141c6f305050a162d298ae8507120cc57927d11821834a8040a78022029c0054235920e22ac8e04011a462004210bc2831541076e181832a82eb) (ReplayFast.packedGroup 6 0x1e442658324844302fc01280c100ea07f4b81800b015e162432485e1143501e600580af0012162418685cd2c1206b409b81b10f060efc19082210dc201e2190c64d0ea908863c1847d14361e0c7df873b085e0c841108f5886974f4424283a086131884057416f8a7e4f42057c0090f06002c057813b00620c249c1877302de64fc11785871c1614449a7921d0dc21b640b6817116da287c7a081651b7213740d392ff09dd0c2605797eb129d05de06985b2815f00240058177015e0d2c0cc8309134608ba1a5c00b015e48c40048309025e05bc11787750a224d3ca8f86a50dc201044f2978308750c2605782bda462253a057c1770012002c057963303a600fc0cb819b22f606643d382bd02de08bc6b68587269e05cc0b6824f2eda1b840b2834b1f990af60bb80af03360c22057c17700121e0c00580af02de08bc3ba8511269e05cc0b686e10db201047a196b102ca39a42b040af82ee002400585ed07920af49e187a30f4e498435781a50f261e0c2f682af0082524c2a685cf2ec602ba15ec00902ee0b9ca9f8551109a1fe49e882bd0bc65d449a7992b18110af642687f927a25d4415e8b4885cf192c42641778012002c173800b06a6161c005817703a6253c9e187a7033e1496bea9324879317dc00443098f4e253a0bbc009001605dc173d231232e0b9a0bbc00900160c248e283c90b3227e4297835d0f2208bc0bb43c98a4a002c02083c88a4b0c2400583c9238a04cc00485270a4a05bc2fbc7950bdb1a942abc7a3129d149e8e486e1045e59e415d894f27863d4a1e4c00900160d4c1e483e30a4a498417343c980160024370822f0c963a0a1a9c0090b6a002a184c00900160c2409789f90a5e0d742c3817787925e440bb4309835a07a4b04952105cf05bc4a7409583865fac09d87830a9a0ee42a4939f080a1ce439a80bd28a64a9c04a942d04321c2415142c78a160f8c4964285a73e514a141d36f2d61094e1d683e2846b06cc9cf9608823344ec14181ab09aa0464142422f8b0e1e520bbc1e30612176c141416f8eea01048554009801600240b7804b02ee08bc2b282e70ef2094c23a8e6d24f108be3288177001605bc099804b001208bc07d82350aca53442f6423582de0d4c117c177001649e4005800902de04dc8e2817707ce031c09d94a526ae4f0c3d192310f4e0bdca6092390d6606940d491871f8214bc3f082830baa188419684bb2aa619147a98f0a82ef1814004800b02de04cc905822e82df002c0b783e724c2149c0bb416f846a002400582c724c205bc293c589294905bea62953107fe05bcbd142c78cbe002411a800b018e05dc2c494a526ae4f0c3d192310f4e5faca6086b30336068499291872c4e3f0414181ab03c616ac8a1913d09a63d220bbc009046a05dca62423580160b1c2c4865900160b1c2c4865100160b1c2c4865f0012031ca529357298248c42c493c324721e8c3578785046a149c88a87131fa1149ec769695055e5d8a163c00b045e0f9c2c38650845f17dc00482eb018e31f49ab93c32fd639a41634009801600242c48659045d0e8e9e881e3050625840d5422f874608bc1a9c19f0c9d08be32883a3018e0d4c117865f0a4e002c9038fd5294a5fac2ab465f825e002a117c3a30a4e002c00483a306a6568406381c3240e3f04a52935727861e8c91897eb170a078c0d585ab05ba34a41174353818e0e8c00580090a560d4c09785039f823ebc281865e86a70d4c293c19b0c9d0d4ead08fc106a612febf594a486a70d4c0d0864e86a7070c30b854d009e149c30b95a10baa12fc7eb83530cc348c4a5243538a9a12e49ab93c3252a31c479683528ab315640cd816f82de0eec26d45598a9a013c2ac465f847a19b42f986171fa63f443b5846b01de271445b43a38016002493c83a30cb319441f3430d8016481c18687da8747002c00492790746194693094a48747002c00492790012187c2ce83a30c9f1e9ca5243a38746058c1f69215294a4d5cbf5839d22761ee4363874726922bda1d1c0c70012002c3118fc1242a52949ab92312fd61e9cbc884d50506078c1f6825f02ce412c6dd83a30e22333c4314623a8b61882004c00b1b4a161c2fb86232c66002c09780c718fa4d5c9e187a72fd608a40cf81a100123f02311c6050bee188c3278169834a05a2327c1691b4a002c3ba80c70c4604bc0d38c7d26ae4f0c91897eb0c9e4c4c7e082f5269608ac16e464f98fa1e142b485d10a223ac42a74623801604bc4b9861d8fc218161f385f7a4c231f21e4c30927a217742f181e3232e0a0a08cc3c904be04622f6c3fb05ce355c3bc45c59f961e7c7e145a9a11e16a22dec9730fc116de4b985988b6b4d143ca87970b9e1aac8c344a989523e322d8c7b90f660afa2d4cecb1f25167e7ee86130bfa429a2c5c3cd0c9d16262b287748b0f01043ba42b79d8618343098f8c80bf3f8c02f8fb0845f08bc115405f856e017a2c1c6010bf63e322bfc17b1e3915d689485488ae301242a68549264a1cc439a84c2813306b42a69249013115866018b45154e2eac625455d806e00d486b41d183a25f2a2adc65b325d047e99f811f00e6589202fc05f14ee2c742f48b2489bf031c1f397630a2a137a0c4cefb031242122acc5490e7235fa2abc39103063f5c7b8857f03c50c266278309168915561c888510972))))) (q (q (q (ReplayFast.packedGroup 6 0x110424e87630a5604e4b2880dd026655b470c41399e9244f47fc83b32282134c07181ec81cf024404a812301ce0466a558a7d285a60ec4af40e782d215d204ac13b0062602c04a40af8cbe000c00580af0722188407395d901bd039e001800b0cbe02bc073960902324d7430e411987225824371808f32b6048c25b8973092a1dc42b881332ad9039e00580030cbe02bc1c880df908609543b840af82760ef409c81ad0a9a15244d880492bb2582439886e3098502569a584da80f30fc41aa403d932e2922004cfb90c223e0a001c00b001202bc0018031007a0f8c04a807903360ee430b879680f3002c0018031001202bc01e939f012a0b1c294816302765fac2c480e707da10141f191c900f102560058003006200f41f1813b025e025441e81ac812b002c001813b015e070404a831d080a08541dc8563231502560058009015e000c09d8031007a0f8c0b2812f273e514c8e482c70b1214ac17b85031faa625c10b403d800602bc004800b0dc2025401e819b2b0a0ee201ec0af0012002c01e929b000600c404a852926de1884b9f813b01ce069c1f6842d02c65fac2c48a271b56139c45c8078812b02bc0058009000600f40978139012a1b849cf9585015e002c0048003007a04bc09c8095038607042c4951d2356013c222961308a21ce403f8f59254e091450d409582761b849b781af035a012406780d32c12137418c92a71c760742035c5630a9900f600486e1000602bc005806b007a00240058003015e18842b180950a22172490e817103ba5a942ca8ddb1f324a9a04ac03d0016000c09d80310a52039c0d3840507da0024057812f273e18842b185a102c25fac2c4816303be1b843c1942d055e5f6c57f97630d6a006c03c95550c920a5442c407989ee01e43d99473179a30346249747185d01e65e48c09188a30ac5af9746807b002c00480af000604bc370803d00d756140e186e102760ee48d580950a9a101439c92a71c7608640e89795264900f609d81af035a0ec40b086210ac63b0c38c87130b524aca001c03d00d6066c004800b015e16240019231253607040b1939f00f250e499f93d103d21712035c009015e000c005803d0382037c1428119267e06dc2c4929b246201ac0c184af02dd01ae0058009015e1624001923127a24a6c01e81c1267e037c142811900d606dc2ce816f1f961e7c7e183ff039e0a3c7d6416fa7a21df40b781ab03c614245098b9518122d24556830301561d341e98d250c7a0652035c3e302ca01e4509806b1f8104662e686df2e61037e0058009015e1624001929b246250e4509939f00f256b41d0406bab5a078a01ec003015e00249b78119007a037c0b1806b00160c24a2d8589253648c49e881e90b8a14e41ff897883d306ac0f18a1318122d244df8aac823301aca1c800881bf01ac00480af0612516c001936f28725e8401e82f71e0901ae0058009015e000c9b78589253648c403c816300d501e650993d122760e840b78b9518562f24604874d060614241f897d280d70c2400580032462271c09b9553015e00249b784e72c12002c0019231001202bc2c48a1326de4a6c31189f906ba4f440d581e30f3e1e74284913b172a2f24604874d06065d2a001c009015e000c28584f08007002c001806b03361e9c0b18009015e070499f8589273e01e4a1c93d101be185c9c8926f02320f147e584af0441037e0058009015e1624001806b03361e9c0cb939f00f250e40b186190ab216741e2822080d702bc001800b0012070499f858900f24984a1c8285098e185c2e693d10592037cbd196b30f220a7426096b900d604641db8fcb03561424509923d1811037e9e882c9098e167412b80df0bd23f2a08cc4b10bd201aa06fc16f09720e8c9e884d506520fd41338b9501561dac78f4079800600240578079241e000c00580790f4e067c9e19357015e070499f93250a9a530423a8a1a80f3002c057800303824cfc2c480790c2e4f4424383a10bd2645c0d58fca80f3002c05785890c32167450993d1090e44ec1d0816f172a30ac5e4874d0bd24b84181850907e2059cba04003801201e43d186a50f26002405785cd001601e43d38009015e16249ab93c324c204bc1f681e903fa1e8c35281a50a5218842b184550f2a094cb9f8f592d9e069c06f934b045611cc2f9852b1ea6286c23682951fe63e4c1938f69037a0464763800283fb27e408c81e283d3002c03c92610f4e4f0c05781e9034a14a49a580912ec6136c28a993283d3002c03c80af025e49849e1858903d207f415c913a83fb02bc00485cd001604bc2c487830c42158c2a081fd25ca3efcaf38f59143507f68e4832d0d0e1c4c15d407980160024057858900f2058cacf83090ac6159c11a8555060e0f142ce85cd03fa0a0c1ef82208507567c29483e32e7e126c92d8f5914360bcc1788cee846b02bc30f800900f202bc141800b0b120c342949763026e08d420683090ac6069cacf85cd0936496c22a834a861b50e41414307860e12e44084221a7a2198c1648a1304420ea20fed59f0aaa25e40fe943904ae4f4433182c91426088628485e9181248f455641fda7a20e841b481190b8901e60058009015e1624184856328b60c3429685cd2c1206b40d881370a82554c03c943907fe02fc0609703004e009403a842f044607f411086a50db2) (ReplayFast.packedGroup 6 0x1040ee856902261d541a09433010235c4aa580f11b7e07520fecd8d01fa12940f480190d5e1e8c207411981fa07a43b7847b023205642b980fd03d21cd439b86a7045e01040fe97bf0826085208cc0fd03d21cdc316862f014a39fc99340fd8eea04643ba80fd2e3a088410480fd0eea0ce4001422181fa08840e7956084431dd411080fd0e6a07a408f8412844303f40f486a724f637bc6f8879905ea18da10ac2f50c6e37c208fc6a703be047c19c879481fb1dd407e8119823201dcabb8770823307a4a6a40fd83d21adc39a82150442164c07e811903be0bd46c34221844207a411f84230d6e18b43539579098a173c146880c844308540f487351ae255e42a48018842b07a439a87371a4e5efc10a85d12af2077caec87711c1a3534c1788d7182908560f4927b03b6361a0f4c6af0d4e17cc110856503d2185c11541e98e6e1cd40f482212bfa5efc2b282150d5e093c3d184a5055a0472110c1e90eea091411086a71ab909163ba87710e6a09142a3424f9bea37440bd8d488433639471041e9842a08fc21186b70e6a1a9c10c859309921e4c0f442198d5e093c2b287a3094a04746c682190b920ab210cc24f0d5e1e8c2b28218849f1cd42f986a70c421dc43ba825502b6093c00181c32a5a355c2a3810a849f08fc21182150d6e1a9c26287750ee217541108e17048b4e3cabb42218d5e1e8c10cc5f3010d085e19b82a8842b08fc21186b7042e15bc10a811b0046088410c8217042a57f42b285f30d5e09149cf87a3010d0916ad7987284431cdc39a8217042a57f4bdf85650be61abc3d18221046b1ffc0ef85d4842b085410b85650be61abc353822b8f461e4c0434215842e15942f986af0f46088410b8565042a1abc3d185f32d62077c0434215842e1abc3d185650be60854110d39f010d085610b86170eaa1cdc39a97bf0baa4b9410a807522e1086607b9020842f17cc35787350f461dc43ba82550c4203dc0ad82151aae151c0434215a73e077c06042099a560dac69681811b5d07f6afe971d0ee907a62d68d8683c70f3418d41d1854209d20e7c01d00ca046a0c2c6771be636c40c28de2835738fc59141a780d2019cc934195832a37740a18d92832b05040a38d96831300a408d417587d242e418896b304e505be60d88cf177505a627c8b8882c32ac46248bcd02ea30320afc30f29d104e60c4910c825f05ec77c4119847e108c95896b0822708246b540fd94f635aa07ac63f2081039e2bf90ba81bf152c64540919f5e3e0c0be8f6c807b18bc3c38493289d002e020800e8007002c001803d02b6024407380a5812203d401e82050f06002c001812f29aa0294cab803f01ee04ec0188a0301be01043c883e30a9a15243b8980b03be14542e78499248a5f8c07e871907b23fc207ec00b000600f4a6a80f7012203d4052803101be0f8c0ef80413016280c2e787910ee21e0c09d85490a2a00fccab854d09324914bf18205025e0f647de40df81ea002c001803d014a00c4a6a80f3025e1e549a2942d1346059406f40f580160244001803d02b603d4073c5650386039a07ac003007a0294bf58c7c81cf02bc09d956d25d502be2a6804f16fe256a056c1970a9102566ba83c2812300f4001815b2c0249d48e68a1a807b002c0018091007a159471482fb28b6286a01ec09128b602543c1800b015e02b409d8031008214bca16803d268a0594288816d02e264fc5b684dd01bf17c47e840ad8016000c0488095015e516c714815f26f2010405640af808216d4a1693452d610266b048500812b024400580950aca04bc02085bd0132292463e800b24c25fac98982f509bd02660058091012a15a4001856502be17443c38511327e093c04c825102264de41c788c68133002c04a812f0122159402080030ede0264056c1870e2a445204cc00b012a04bc0488565008216f42e8800302e2057c63e87a32fd61ad41d24095800612fc1c840918c42002c001809504a20e3c2a680ad01ea02443c180af0ee2152450a87350a22144c3ca94d70132069c2564099835e469404c9460812302b40058003012a09441c7854d009e024409785490b6e1cc439c8511012e15d426d844d149209c41f5829b08b102b60058003012a09441c78091108606cc8f5811901be1524288803d078a0374056859d0c9603f206fc39124ea1014a2140958c42002c00180e7025e024406f804902721dc412a838f0a9a15245bf87390e6a1444289803d02c2069c04b809509b62bfc226812304e205a41f292b527221a2c4e48b1482d3535c3c187910b9e575c27682e12fed0586005800301ce024409780df02721dc412a838f0a9a152428994d70f46144401e87350f060124959835d0b3206bc2c1879102c20f8c26183d882c350e421a41398b6e069c0d187a70aea0f9440892d32ddd037e00580e7025e024400180df02321e0c3b88255071e15240d987350a22145401e83ad04a602b40bc86e10b9e09a4bed924529c1046607380df02d2037c005812f012215d40d98cdb1491037e06f800281cf1884057c00307225fac17340918006002c0578091012a0e440918a7d29561b8c08c862101cd046604881a3034e15342a484db0ee21cc439a85110a264d2c13883bb29ae575cb2884ed1b95039e00580af0006024404a8391024652ac32f80e73022113c08c82f507ca)) (q (ReplayFast.packedGroup 6 0x1d7c1d943b7a3a6072cb11418f831e0d621d9c6f5041620d21d8c565001d0ea60259322874b100c00188e300310e8e8e4942d15510d661ac8086839b0734aa3824b2ff90e861ee96f48727066cb8d437d828658dc1be4371a8120da21b5c15528390d7618383ce80db000c036830f254d0d660018f7500d90d5607184d1087903660d681af081603621a9d54f09ce1bfcc6340e185d2035c070434b8c4215943c581f7001e1e2c0c943299ace63bc0174327871a1dd2192c29f1781057e927871502bd0c861f98aee863b472419b97d0861b5fac518830d14550c6e5188c7514710c66aa482e2861b077451e430989ea2eea183c3c50f290c0e33a884685f74724a4c944885e71dd4197828a85e362cc606415f8c4e097c90c405980b2057a173c05925f90a8e02c82a281630164058415180b2054216ac0591119034602c80d0858f01641fe42bb80b2627a15cc05929f5074602c81d081070164041410d80b20432157c05929d10ab602c902885530164bed42a180b2600214ec0591d550a6e02c8c9a851f0164538428d80b224f2145c0592ed90a1602c8dc485070164b30427580b25fb2049c059012509ce02c82ae84e30164aeb426780b257ca12ec05906b1095e02c95dc84a70164afa425180b25532127c05929d5091602c94ca847f0164a7e410780b2041a11ac0590d8108be02c873a8457234c511416f82de2e2204ac311012908863d98a4a8433059c24f4215815639d208cca3f02322902104cb7d2d4507de2f9821c83bb233c51140c181825c0c03a81dc83d314ec55141df80b259da0eed609017e030416f80250fc900f6249949f09d6268c28b86b5007905de24981771abd06ae6ca8db307cd069e1f98a2a807b00f40fb419381fa29020accc2f0f5e30b2094c5890b0d047e2c4822e823b170c16a40bb8ad22dfa052c70106e102365d981b080e30514094405980b201c408f405980e217d403880590d6e1cd4145405980e21abc3d185f5023a0164317862d0d0e01c40f48ea880e3016439a807100d20234052861703ba5322052c0a5011a00fc03840a5814a01c46fd804f009617340ac40a580e2016435787a314110236038808d00b2069c027804d00961cd4316862f03ba15e412e89fb13e627d44fb866b243637a2046c0710e6a0774032806900b215dc310407180e21abc3d18059129d01c602c86af0c5a1a9c317808d0c2e1e8c08e819303560294ca381df00b2651cafe862d0c5e5a7405d95af2942260c9768f5300e106ae04681ab0149077e3ca81df03d31ebc5ac41df8ce2016411f8e991a96128c3d7854a83570164ca38c688327064c35787a300b21a9c3ca94a48327023435787a300b21cd439b81932bfa5efc11a85cd2949064e39b80a525ca0a642e681ab07d502362f986af0e6a1a9c04681df0b9a18843ca87a3014a1a240c9933f2b5e0f742a4806d0431064e0ef94531c6e147205bce3f2d7902360468671101a1752046c6b903d21cdc1048d7107821cd435b86210b3616742ea808d0d5e1e8c08e83cf033e39943cf8e4c811b35c439a86b70b361abc3d185f3016e358c0c9813704420232104c6210d5e1e8c2f9859d0e6a152410498352ac2171c22d80871c1a0232104c7350a921abc3d185f30b3a1adc39b872f0c5e166c0528087011a498c27294c1267507a631086af0f4617cc35b87350d7208541048d710b361754122822b03d109160cf90b8845702dc6b18221826e021a10ac0f702aa34f414c80a484131cd42a486af0f4617cc04381e883fb0f445e4408d80b218bc5198a3b146a28f40468a2e83d30164316862f0d0e2a0c6c741198f5a28f205dc2512905029602c862d0c5e1a1c71540598176029408c806700b224748b8415984ba0822052c1191bf6013c02580a504ba250a08cc6af0f46047408c86a703f904660f48119032a056402c891d1c5507a608c81950c5a18bc99381e902b31a9c3c9823f08464ac405286af0f4612940ac41e980b2185cb1941198ee21dd408c83392aee4e3c05286af0d6e1e8c12284e5101a08aa08cc05902b60464ab6411f847e108c958405980b21a9c3ca80a50d5e1e8c08f407d80fa0bfa0acc6b70e6a164c2d688f11d49016602c80bb814a08fc21192b10431016610a81950442056408d802300b202ec11f84230d6e1a9c12741958aca010202cc221042a516c19e8def03d20564ad7819500b257f4052862f0c62631caca83930c5e18c4c63823f006e1abc35b87350be61e8c252859b18fe23c46fa424f898a029410c422b91e23632110c2150442085435780a50aca1e8c252811d1b1a23c42e480fc844302940058534843308fc3169582842b55e431080a5146d082611f862d13aa279c21289f483fb1e5405280fc83d30864c7282371bfd07563968a34823f03f408e41199b7a545c1f140fd8f5e28fa052c0fd03d2029408c877331364c7a08cc0a501fa07a4a98876f1c55044e0208572814b03f40f4823f08461a9c0528113008257f408c92b10f3249ec0fe411981fa07a40898041014a57f41048159267e04643b9811f1bee1742089c0a501fa075408995fd041107f66f88a470c6d075608987370e6a03f405295fd2f7e129408c81e90d5e1dcc3d1811f192e17440c54113814a04646f78772814b046407e81e90d5e1cd439b872f0c5e18cc31880a503fa) (q (ReplayFast.packedGroup 6 0x18940f3420f80b618ac313862506920bd472c8145029635dc6cc8e3906c63844107881f102a47140f3c3230676079a1bbcd1f0519079e0f38e0085eb347c1468d76858338fc17f4259a6ae2bc451b800305822f0c1d284032a5212f462893cd012a1e9460a8c3f05ea1b1c6128aa702c6313412c8dd2858328dc9e197eb24621e9c3d183ed0d4a0ddc12f8781189a2e4460a82c104161d7c97c871105890dde1e283d10f2a314211fcc7902ce16bc364848106ee0f34545823f301a5a4c1f987270e3a1c8c3949866847f31e41bb83cd15160e641e783c50d9208fc1d1437798f2042409e86ef0dd61bb457d923115d104262d7848102ce08443648109151508fe12f86ef090216bc0b387810732189434986a31d0a218c0b2850511ee08fc54940d5885e098c3719303054e02e40fa8048811302240c980b381124b9c0448a3f093a022406a85d7076a1e8c35283b1016628bc2ce8a31278611fc3a28a3b08f628e432087710d0a10f206ac08925ce022494e83b10c31022651780b301aa0acc0449289239228e4c4e847f0e7a19d45188a350b4e13ea159d8990111035606a8089811228f206ad28904f61e442ce8089145e11fc059849d0b9203543109899278628d45188a3b0e7e19bc23d8a392daa0acc2f28a3308361e9a159d16d22e61dac4ae912f02b658041df831c81ab09ec2e487910b3a022451780b33132154437686c92786003c51a8a3114761e9c9ab85630efe1cfc06a8627142e28e4b668423080623bc12f8a2a84f7022413cd8851955022613d80890f2502b690381950a2202b2044c377146e126c1bb8a370b9228d43bf827b146214242ce8a2f0dda02cc3648a412ff617a474988c10fa2476444588e1119623ac49480891a1a596451c8423270e0f6c3338a3b0e36243c4c98279056620e21bbc5f304f60ddc1028795086f002c32543778be614d213dd2270a6a489c520877d0db228e43708a11145e1bb405986c9086e16743c885c9146a28c42f498cd06ee09ec89f4437a44e290436c86e1145e12743cb86190c3e065421b9453146617ac25044ad832e37da1fec45131ea5aac10942e9a4ca52f48bb83fd05d21074b4b44a582022f3a24fc5090b565eda17dc31f181907a617d980703d1126e10283b5876218821d0c403240907a60f49261185d07a63db8c250cc607a417dc003146107a69cf86eb18460f741d082fb240a1e5ca248ed905ee00a41f6819b0b3a058c3108ce10aca574c0f4818714b501a61da806889330a4ca6344958cae08d2243cfe124ee3e22242d807000511f638588a5166511ee33484fa88db0e0c0fa800c87fb04ecbbf41f98d0a07e4321424988a20922122c04f0489006e00d83fc874b006c1d2432980360ca20d5c01b035505de00d817688b7006c305409580360252226c01b0ca90f5e00d83d687f7006c1fd444980361122223c01b0c8d110600d87d2887b006c73641b9803606e2040c01b010110be00d8854868b006c1a2441f80364a0a1dfc01b13f90ea600d8e7c8713006c4ad42f98036288214ec01b1d39087600d85948407006c70441cf8036379a0d6c01b2df1037600d8da681a3006c6d040bd80364b1204dc01b1b0901fe00d8d7a80d3006c6ba40678036107a032c01b0711018e00d8d66809f006c6b2404d8036357a025c01b23fd00be00d802e8093006c03f403f81a20f92010c29d0ba1007eb1981d30d1d006e01f993b0042012402784e71282006c4f18003089a4d5c9309807131625a44ca895305da00761e682c08037006c4a0801d003e006200ec03f0036012c2ef800f0039012e01f993b0042006c4a08063009a019c001844d26ae13e4c0382f912de11044ab82ed21bd00fe223801f9282000c01098070092013c273801b003e17cc10183dd05f500864a0801b1972087200ec04f0092012c27c843d077d006e031803f0036019c025804f2cde01940e7935705fa01a46768a1a803700fc1d4804b009e59bc02484e71282000c031804d003600840338069003a185c504846d0f264d7490486a50d5a02f4217845b05fe0b8c67585c1301a026c164401d807e012c027966f1282000c00e801b003e01240d68a09300e187c2e4817901ba0bea01fc44708f600fc024804b148511ee01f801d00360124025993f257911ceb3794a488db27bc3d989ec88b7277c3d989dc88b30a341a044558806080a227c54d0a351136026804b0812278206ac6cf01a9111e4e987b7136d11064c6896f041627da21ec96722c510ee2ed92da8137026c7ad424988761bfcbcb942508f6495c124843d30c2054cb55807e887b509437f84412cf21dbc3d1843c8883150437f988b262a1394a0086ab0f464d443dd443d89ca1aac08f8c7c8877509423d92570492159c8d34435945629d451d41fd947a07f46314047808e3132216c7bf1d05106e0cf854c87fb368411743cb8dc6099411a4213a732495c228844704263c540999314877717641dd42f3800628fa063c0c7147e031c17983cb14550bce0638a1c81ab142424093a48127024c06a4257a7c61e4a10cc19505e504f62d782188207040c12b813c87eb4f640ca91c287d7220ca4043e7828252221e9c5310bf21fc212bc54104ad009e013841b20410f261399762878709546ab43bf92c63cda1dec00314390eee0b385a52b0d0ee60018a408767) (ReplayFast.packedGroup 6 0x11407f9009206240dc816901d0bfe11947b3897d0672408a07fc003064603fc84590ad216a41ec23280ef1042050c84983391f1d03fe00183231a020504081823101fe4754a3490da8207432c88b880f222503fe022855d00060c8c11891d528d2436486b8f9f0bfe119419c897d219d03a686190e1202a41fc87990f921ea08dc0758043028258b42ff87f301d214ac77540e580ae5824078808f0342576400181a901b25a9cb8d8323030a36246f987d51b520a6419c8e331c8e022c1a4834f081a0b6470e400d80ae023c07881a10352003406cd23101b1003600680571b9e068482181a92006050402190732bb2000cb8d9609081a469416c84b520a6340482496a320ce1124836823101fe17fcb1680e90fe652ca006c0571b9e06a480196092d4e41cc0d09043000657640478f5f001a415c12e835f2d4601fc07481df0bfe4472006c34906460dd40459053052e0a64006408b828203ac11e837b10a6215c3f6880b0256148c0de408581e238ea02bc121010a015c6e7808b2086000c0c6833920ae051c19e904704723b740728323037a202c42b83812cfe0a3431040e981d2040a090c08520e6022c82185ff20d903b65c78b890bd22e62073cd5b32ba158c057408b80ae02146e7824e810b021409080e70116015cad788fd01da0f4c3e0412180ae02141d5828c81d303a41ac410388aa0d62045c61f010b0684001808500ae3c3c0bd90a52b5e40ac080818122660cf419c912b01160d241a790f100ae56bc81581430086055407991550242049c08181891489040e86a82391e1e040c88641218a56063c2fe914c82071fcc231845d0e2a45e48ab408b810a015c78795af2056060489983392256050c19e90d504720c8c0808a191a4502160458057031a02146f782b4810b022c02b8085238a03b4080818d06ea0d340a186350fea216c081812106fe08cc11e831712fe04bc53141218116015c04281208207022c02b8085238a03b408086350fea216c0a1834d020608e41bf81218ed6516c07340858116063402b8323067a0ce415a810304720214ad780ec820741ec0bd8ef281db3b440bd900881c756bc0d7408b80ae03cc0aa8003033a07142f980610f4e022c3cf80c527a200c4901833903be1e5c72d8e60818b159405740a980525372045c3231e4240dc0c09143067a0ce486d913104720216080834d0286286431a4073a236299489840579efa1664079819d00ae0d247b3810103423f841a683510306056ca6a85f300c214ac7d58d5b08ba158ccae8ff50ec622ca030c00300c24fc408540618006042c1ac964f2e3603a40ba40578b32015c0d08fe080af3df42cc80f300c207142f9819d031e46347b3852b0f3e040402b812c80c316640a7815b02ba3d9c0c18ff502021dac0a2837c80af1fd43fb886d10de17bc0b383f680ab265c2e84053829203b42af983303d90146b0984e68067040402180ed29c5001e18a833e8003000417a8e588003014c6ef8d7700aa3664000810100e5000672a80531bbe35dc0aa846b000e393c02a8d99008601440308d5901e6022c1ea80330fe61fb4000887f2d1e015c6dd8e51010a3374aa88d37045a04843e4868d05f2388a045c05502063662019c155000e393c02a8d99008618ac31483d50fde1fcc3e2887f006a00cc02b8e01018a34da030ce5500a6377c6bb815508d6001c72780551b32022c03080350066380469b80f701520f543f98355018b59ac2388e508153014c6ef80331a6e03dc01a8e0102aa001c72780551b3214cc7288cdd0a1a092c73387151c45018607180071c9e01546cc804300a218ac31487c500c21fbc26684d1024e394429593a8811735dc0458073ad1e36ea030c62b0c5202a2029ce55036e1544310805280af18a43138533087d014e30780ed08d601546cc80511cc614c445a8d90800f01543148625000e0bd472c8467084e10a46bb849d0a3e397472a84a31a6e06ec6ef86210c1e173ca498110800f052c6bb800706ee3962003cd770c4e01546cc887310f60794728803710f204946ef81e71b761fb43f18877119220640218051041e01cc0ab8e3900a6399c02b8061047208cc11e8e011c22388c0e5865b0ab6242415882cd1c96356431a800701890796299841080af18ac312805701d603947118d3714fa25c413b81e51c01083e43981251bbe079ca578dba83cf1fb402a8d99113a398a0a5c4651ca904960928d76828b0c8c001412590e61fb401b80551b32010c028862b0c520554a6e80ff020a1f0c6dd808b1ab203cc0d08127024a398c7258537069a0d442988e511c72384472c82471c29040e2988e6280bb2fb41b4405b833a188202ad5af1aed014e31386250eda0904237867a80a318ac313805b00a2377c0a381411aee38e46cc805306920d8c8e28e11103a079a029c0511bbe05046cc8d77028e38e40a48e59027e347c081405180a25a3c6bb4051841e015402e86291b76014471c814b028639646bb8d990b7e398c0ce852b0a86356472884d907d501466dd8d77041e017468f86290c4e0e9443e80511b3216fc8e2852b066610fc1288e5080a3014c028805d00b604fc31586290c4a05140808e59077e079c409881b0f8621e404580851ab234dc0799609093a109c727847723f21a3402443bf9a3e041c9ba43a580b620548e681e78c56)))) (q (q (ReplayFast.packedGroup 6 0x1eac4a740058f261a943d58535129e1e5c9ae800525ca253c3cb809b032a044405483dd26ba482400287b705d62e645588bcd181a162c27f80ab1289026e04d8a37129e1e5c9ae920927220444094877107160ce400298c525ca0bfc2dc989307fa17c204dc3e50be6095c90493910f06026c054d2090f2658ccc6281d304ae1ab4352879707ba253c0569241015102b60ca80a9889a03cc17283690c06452c30391508137023c4a740058f2e0f743c986e10d5a1a949ae85350152001404d833902520062054c5350f261b849ae96b101521edc6068ab109fe16ec0558f1681531e4c370935d0f2e0f7435686ab0d4a02a417281a30222033409480bb010102a6b58853515be31bc09c8efb03320d94088910f09d602b4684409b8a6a1e5c1ee87930dc21ab4352935d000a026c56f8c6f1f61026e3c986e10d5a1a949ae80c105ca1664079963303a604441fd844c800b1edc6068bcd15622e642dd9097000a0b9457d40938f061e1463e408fa8320a3477e408b8116453c2fd914a811718342fe9152810b145c21040538c1e014a03fc763085901eec4e82f280e7080c070403da32e00f2038c399257101ae18782e880c30a0c049405d84860eda02cc69d0421015e12c811080971ccc02c40458ad601ec09993248087099422f403f8ec616c201bc77f050100d6151926a8067008c14240278f060a32006c787049e116a003cd1d32bd001602b95d9000e0a64002827701e2000c19193cd001a067401980270f0a36246f987d51c660ce40758e47028e00d409d83690562284c17740358c020182013c057001a57640038003000a4f3468780f12b5e009c030803502a23d7c97797b8806b57640ce9209007201640a983e4804f015caec8007000600340ce8005006656bc9e692090526343c0479609027604cc01a80270e7201fc1a196a3006e0e2c021935705b600fc30d82ca808703c468282130451009e02b800700060034099808f006a03c42a38027003500d60ce9609011e15040ca801b09164c3430f857a806700340ce80052b5e121a006c057000a06bc006906122aa40ac0198035229900ce0e08032806f00a4b51811b13760e5401c40339ce2094c7f0400d806e035c00281af00ae5824b5395d9000e000c9e6920906460a64149808f01e200cc2f981c100c2010c00680451ab6158c26d821b0382039a022d6a305c201fc358822e801b015c078808f000600140d780072bb20a641919209279a5824b53803701ae00cc2f980610086343c1a180a900fe08bc6e7800d1c65010e39c80d1004e153a019d4c3038a53540aa836d26ae136c64b803320e500de00281af00ae576400193cd2c121b8c0788d05006e010ca6a920300b9010e0d780030be60704938806117da0da4187920324ba0e0c6ad8cdd08ee153201bc005035e015caec80070006482414996090dc603c48308e7120564554138914d1dbe00dc01ad4c307a64542019c073206d009e20a8026801b36a45328e46800f003402b95d9000a516401a80330086001c3c283691ce1010e02b8035006634140ce95d900064824006800528b203c4271870306d23f840aa81c5006f17cc2398060800f582468284892bb2000ca2c86e3011e03c41e581d1006e17cc0e0927126b2018466e8329078e001a01bc1c529aa055493540338086015cb0496a72bb2000c904800528b203c40ce80330d761e146e78e711cc23a9c01b839b1cb607042d18be280670674aec96090dc6000c019920901e209140838003062a0d0408a94d50a2a07da021c0572bb2000c90480052c1203c43598705006a067401b81c118f900de00186e3038a03542f991f700d6018201ac00501c61f82019d3cb059a5a8a006c00d033a0d6a006c0572bb2001404780f1035e000c00681c529aa0daa006c00308da0c3c2f9843d00c2158c2a484db0e620b1a002c0572bb2582404780f1001a000c0d081a92e36036407280371a0a103401990bf201200d43f0804320fe11b4804830f06921224371800523ee012c1b74005a16a040485f84cd1002139429b846105fa04b4b32908b0fe60cec11880ef000a050c849403582020d24b0484892bb21b8c0788d0f05260a64086907b04e2422cb8090b5006a08dc85880ef0a6e01c423090bb190211dc09f81431d1a0e0c849403380ae000cb0480f1011e0684aec920903520364b8d8037081a0c3c682848901ca5a9c3718045052604341389701006602141178107051a1064227408580720d7c7d5403380ae00dc68295d92c121b8c072804501e20a4c13882991a1e003404781a1000606a406c971b081a0d2410380850d9a5bb40bf911d1ece08c4230814100650216001830f03520ce41b74045801a05f402b960901e2023c0d095d9000606a406c971b006e10341a480e52d4e0c8c13b87e1031603fc1f387f51032010c876946921a60cec14b912501164412021d5d908da3414b0486e301e20d7c04283571cee08940838291013500de07280572c1203c4047800d0342576400181a901b25a9c371840501ae0b6416882d7096a5a8c22480e9054e1f840c5833b03ea045cafd845d01fe0114021803720fd0116022803721260d3c076403782fa441489a913d0c12449401b897c81ff409c0be900881d3015c00681a12c1206a407284b505a20b6415880032bb209dc687855d01d2) (q (ReplayFast.packedGroup 6 0x28c401f83c5079e28e4b3281d90c4a285c12f87810d8a18ec46888311136239c16184d7039100fe716906a806f1dd43c281df1f79007682691092216036480c4007851e001a009c01d0f7e3a0c0098003007e019401b407b800628d2032d231016500de00980031955004e01f801d0f66004c00298070b9200dc6558ab1185e3124055826106062f34c868c5a806f00142e498070742019401b8a1115422a640b380bb0c720f141d14065afd60c9201bd3c3300e0e840328a2b26ae582c5de8bc715b60c0c3138bc530a200da032c0650cf21ba409e806f83ba28c2032c407246208fc0f18088807f0074009807f007e0014c03939f0b3a172417d8c01153a28b45fe93c307421b2c6038bb904b6059c9188dd317f500fe00e8003195628c49308a2b119e5fac511401d803a253c01f801318ca32ac0018005300e4e7c2ce85c9155a30246158c450d9613d405585090bd2476200ec013147a01bc9ab8003300e2bdc4b28003300e2ab4bf59261172a00745e4403f80260194c6f894f188a00fc63286eb1956000cc03939f155a302409e826d17910196c6f8013129e17240478a3c807f0b2465b40138ca25294bf5803f0f722f24363877b294a004c61c806526ae2bda032d23118360194037d3c318b901965ca820b1792097c1f78761058a07f497c4013807e1ee45ca86c70ef63694a5287a324621e9c9ab80070dce1bf460d83ed15ee004c62e848304be057a01fcda5294a01943d193570dfa00fc93097eb18c6317c57c9215172e61bcc234065a94a5faca5280e12462318c62f8065294a12f41ce4065983a30eca52800f1b4a0a1c009403f800e0a3c03d40178e0a501c00b40138026311a003c0650d564a0400386a50f46172401f4065800e524c03280072f5e185c989806f011e5292037c0072f5e32aa032c06f00ca1884afe800700ca05cc30f85c92f5e5a5428894a52786153c0f596d5252a3d4c7f984f502de303a037c61f0b92001cbd7866080cb481c2e49791000e00febd794a4800f5a5400392812336481c35586b3034a1eac01f8089149e1e4c07e403f800e4a04288829d0005001e09b96950a221e1c2ce85c9013605c40b9809f032e068c0d280a90c421e9c96c85511d6e0194001801b0842108c03782bf191209fc4c0803f000e222c5fb8919023901be3d7823b07f2037c4c08889114601ba04dc5c92d2a1444a4f9791022a022404d87af149d04566fb800281633ce427391c32a91012e27387b1070a0c3c99d924109d101260a7819d033e139c3d88107009602c409a94bf2676087c32e8048820f139c2258545026609440cb801b017a0374083410d9fbe3f742fc8fe28207549c2258102821308642e7410789d61ad499041038a22465c080c171003503fec0383bc81e31ad435282170555018e197822e80931c3c031804901e613aa077d433026a04c408d40ed8f6e6032035d44903364812032c06b00c903ae1e6832a81d31c1c03040e78a4630c42ee8c3c815b1884325811080d70224110403181ce00c40568385023229040738031015a0e141c18a3d034e285c3c1806b147603a451c866b0f3e00149cf85c9145a075451840e98db25b0419b879481cf00c41f680e72d5a0f740c940e7806229041158385195501960448a4e806303ac07380310ca622040c980311466194c51a81c302b601941cb9601147a093442f8a39273e28b49d08a3080cb01941c3939f088e03a451640eb9482070c073819319561e7c032856d273e13c43b88a2d146a03a6341831a81cf03a407380ad948202b451140e984562902073c15b07da0d84b069379024655b41c897fd05be067406288f114a103961f687a681c34f0ca5240d988d6129206ac4d3099e3d32066c6e30299030660e87af183d02fe5ab87a28137465ca90809a815b0fc4515405b88a20924273805b0a9902a6bd7819724f1026e0448a4c8107020c17b408f8006001604787930d4a1e5c1e283dd26ba48249c88005015202b404d8a99178a2f045e6862526ae00dc56d409ba4124d743c986a5011e001405480ad0136308c5508c2f03c64d5c11f409ba4124d743cb83c50f261a940478005015202b405d8c492fc248249ae8797078a1e4c352808f000a02a405680bb01360a7a05dc26115624d5c08440ad8f463032054d35d0f36026c17d939124121e5c1ee8005013602a45de8bc52c162f041818bc881531bac002808f241202a4611813d154102a69c89209011e001404d86eb06ce04f40b38aa90c722ab2002c08f000a17cc3c986ab0f2e0f74940810a8137023c00285f30f2e0f7469a810a811f1e4c3618797078a0f749ae9209272209e45168a11147228ac13d825b24622904375809b011e288a04dc6252446218c4758a35233228c42828372811f48249ae87930d4a0ebc9c887831d425064146808f2a0e0bdc63c8cea811f101477e40058f2600149138534800b00143c9879707ba4d749c8808f1d066214088819502520864a0c833903b6026ca4a90a122d1026e2f88fee811f1e4c35285570f261a943d180050f2e0f141ee935d24124e443c1808f01360c3c1c28ea10572506414d92ef1cfe07fc8fe802506de508405f819f0b31026e1f687b7181a2e645588c5b179a30f4185825b073e2184451917d185d023e10c87b702c100163c986a524124e443c18005011e) (ReplayFast.packedGroup 6 0xa749ea821d250e1674495807d0eb61e8410c8a5f2392000421881b9083e01142218253068e0dd4040807901b6300c9ea886303225c8c0a0843280fb00545c84011802a004402b807c811b005451b8289000501f600a801118a500c68e1807c802300440188a4081170554ad7968f231500de197877480234d3c0088013002a08143d1864b0d4a002c3ca4011981a009c60f84f308fe000c61780370d9200446fb828b02c605cc1808bcd300e2ac41789889079a35048094011983e103c61e93ed274e316c36c8553236a02ac4448885111e004c4568891105e0c1c0088691041a318421c881715f501ee2c6829c8057014450e4027a462014424980150f060ef4045808d004e040c088807b00ee033c93196ab09d60da420686ff19f2115c01594dd021901ee00a878300a20ef401381030222023404592310926498c1b4840d19f207140aa810c804f124c04480270f2a1a94c75807b0b9601441de9807075e02340459231002a1e0c93189a306d21034067931f01020a3474483a6804f01ec04480150b9601441de8783021202340459231004e1dd43b8806302a2163c4e381d3071203cc01e402780f6005404485cb00a20ef40848111011a022c91883f5004e5e0c00a931f06d210342cf408d8112014403d83bd0b9600543c1828f05720c3c1c285190a2e0ea4046808f0f2250649c1828d0ae60d4c977931d01a60dbc0d691fc811f0e141878783282e03bc22c846906de1b64a8181f2811b01ec02883bd0f06022415c858f0a2e0e142e584930dc20f84b48817701de003422080b50131022e02882890779022600a82bc80ff014407f407ba4620144002801503c22d12039cbbb15d20fbc5c4406d9ea203547a784d9228d01ae920808a80c300544a740518646000c028405b802a14d2028c0150a6a0c8c00a926100a2051451b8a2b146a0c149ab8a1704be016c03088c5250e03941cf4061a46228bcbe68a3080b70f14a16816480a30c8c0018031a4624d3c00e40158026126c028800319564e7c00a805b1459005602d8a310062016c51c805b002a01442be8c7511024bac2c482550aca18840e1838f0189016e0018051802a00c42f99807273e0184028862128a6070c0e0806b0216004c9758589018a199c1eb83c3033e0674273805b15522ac454f8a9d154217a4396405ba726016c6068bfd17721bac0b38ae5093d016e0558cb3027a2f341848f0c80a315440288061273e601c00a8031181a316c617842500d9014600286170be60184c03805b00e601440854073800a185c9cf83dd28923b64afe885080b7001430b8061273e601c00a85e70bd201ec039805b17fe49e418f405b80624e7cc0384e100c200542128c35182e016c62a86f1027a09b45e2407b8bd2179c2be8bfd154207a46108c0f177a016c09e86f1185101ce00286170aa216749cf9807002a00c42848073153a30145ff8bfb0e921b4493c805b0a42302460388a50cd64ef2039c0150a12001430b855100c21674c03803100da2aa461a821524f2222462b88a30e7e1482036c509000a16743a48ce90a42058c0b388a528922a64445821480c300142ce939f002a15f40188a41145a28e451887490a1210940308551159e4e1429086670bd2220445292eb145e016c9748a3d26e228ea030c621273e28c40188a39145a601c508801500d628ac12d847c803b02245164015802a00742e48005077100766248015802a142c03d850b000a601c9cf920507ba512476c83ff02d6066c310801d05ee59c4ae98186802b00c40308005300e4e7c2ce85c9184628d46208c01154a2f041e687cd0156096c36886250be6042c3be86eb04fa46ec473968708fe2e3c60982032ce20052030c00309e228d2018c06100e600c200ac5f300262f045778c01064200543fe8b8f040e0e1403640738db254b42f9810b002607e403f4061a39200c4c0393910b92173436c8783003a28b415980d70e0e498c03084e70d7e03742489613035a4e1caa1802908ea01cc21e96210c420234c358b4f055a1a2415791a480a349e40094031800601449c885cd145a4e442e691c90566023c04d961309ce582401894db094e11e4a21908e8063026c9c891c907be17242f981f1052a59b4528803125d632aa04dd39123921734159808f142e1bbc1ef85c90db2550c5188a41146a069c0878a3300fe004a047c26301ae139cb09955527b6032423a829500e65884c354051a72217348e483e3000600741ff8a2d0566073406b80512fa1007617b8c79003901fe93c92eb0d0610f201bc6ed0dd6307a018c10b1101007601b808f0c2e32ac3b8807f006e17342e4809b011e185c2ce801d0cce32ac5188a35145a14249a0872d0fa228e4494867d1476264c0188774803b00dc03f85cd1956172404d808f0c2e1e7c3b185f3145a2204159858902b6070c00e83c309cd026e01b8a40803b06840cc819d0039023e01b8a410c42154401b859d0be601fc2e685c9195649e404786671c4e24fc49d8a31146628d451688810a0e2b3c9a09119211a237c87e8a39118213f40a389ab11c206fc9b28a3a811f2204528407f806e064a032cc490f5e311a01fcbcd0f5e2f2a01bc01309360ed430b87a708061dc49ab8a2b24621dd412a86670f4e056c3c281df06ea00dc0d087a30dce1a941f693c30386102421e83c30c82))) (q (ReplayFast.packedGroup 6 0x1560008a3e80a700042e840518002317a025c001151101260008bca808b000460e4033800230ea018c0010bad00be00085d2805700ac0cf81c3015e004a015c5650025005e35986a50f0a020c07d8016803f000403240158ac61114c5e819d0a9900260008412800b31f4000c00101360142000c0512fd2007c0008015001248c41028005033e074c9e18524800300544a7801f00a600ac00a8009000a007c0cf81a103a60004017932513465e9c9a8402f803e002400a8005033e15242898783049e066c2a6946f006600ac0d0963300fe63140528701005e09bc18c402b80a2007c3c18009000a067c127840d061e4bbc1c29433254e065449c84e90a99001600a80092c6601fcc6281d300a200043c1802b000a1e9c0309409011600c40cc934b0a5209cc017809d193e0da47d84031802a0024b1981d3003e00ac0308051036a462c079856b0899001600a80092c6601fcc6280052462609c6374005802a00240e98051000a03cc98f87a7089a253a002c02b036a00ac0188051000a00049a5801f002a00240e9878300a615243b884db215615349928067013a1e4424a402b805600c63d380608057007c01880450a8214140158009040a0054b1981d302761e0c0ce8051020e00142ce80491fe23fdc306807c8093014400f8015001258cc3c1820503a60674083800107b100c601880150012053c0e2801f027604dcb19807f318a01441898223044e484c0658db900a64802018c02b0012081400a963303a6007c09d8783033a0144083807f318a000416f836900bd007e00a80092c66074c025801f0116015200fc04b0062002400f8205002a58cc03f98c503a60144024982706e1012e004801f040a0054b19807f318a074c028819f0342016c02584e7081a1c1c93186bf05c602c48f394d5263e1dda02dc0090f06093c02ac0150012007c1028001192e04440e98ff1248218347fb40318012005408881d300d500ae00a80092c66074c045401f8112005400481112c6601fcc62800100c24f0c00f8a510f7e016a004c0130012005402b864b00a6003a004c051000a002401581052ba601e2015c055001201fc00a8063005629f48e1864a8057018c0478055005600c4428408f80c601e400487910026014404b82bb01221e0c04782d4812f000429e408f8012434400980010f061dbc13982a9011e05e2048c05500fe0bdc1b4840d01da3ec2047c009012e0154000934b002a1e0c04780e90402325c0d98ff105a6184c255408f801200043c181c680c7018c03cc64b00a9018e029801280ab004c028801500560004004801900a61dd41c6877104aa5064002878304e605e404b83c90b9e015436f80630a0a023cbf184e700f23372047c051000a167403ec001002a0b2c20b40798dbe01fc3c180e905ee61f2029c051000a000400a819500a900c600080e6801302a402880050012014c03e8079013201fc00a8689022600c43c8807f002a0bdc028802b00021e0c01b82c1016e006409480450ee20cdc2e785150a260284017973b04d6624c0eb831d059e12cc11a407980a601f4028878306720166146877480a7002403f801505ee014c9ab894e80a7014c03f801500120264344811300620adc01540538f060a34325400980f20144009805300b2023c3ba80a906720022047c02b002a1e0c005828d0121016602987b700f200ac0008c49179a059c047405380a200142ce8079005601fc0008015154e2f0c61f86cb04b6078c1e6816700b240e48258c250a12027c62986eb1d0a0064241852b00824144029904e813f005402b408fa072184c827407980fe00ac0288005000200540518079154e2a643db8167156203d4005805480f301e405182ed013e023a051c07f00020054b388c3f0f6e4d5c624409f80560f3402880050b3a028c0b388650056059c03f95d927aa0fb40d84079813e02a401580790aa23c1400980ab00a101e60098051005601e425480ab86721dd203cc71900a200142ce802b00fe000400a800b0082044407387b71562312407588cd0c2a01e40158601066902a602880050002005402a409f80fe2a64176808f95b600545e187b726ae2f3203cc02b187a0eec4629287134e0fb4071403180fe5c0c07c96e10dbe4d1446d8779023e00c202dc079194a176464e4051800600ae04f802b0dbe023c3ca83c500a228cc50e8195023e0f74a0c83751446016c9ab93c3086a285a04fca3d002a4a22015c02b0137005400085cf0009023e04780e500b5026603f9672806301fc00a8030811f00542c080150856000451a808f1482058c0288a1d2892005403f8a110a1e28dc3bf8a2b2462102c2048a2f142e288c24180990b3a10ec46088c531e24a1c51c92f90db20d7204cc051000a2872047c015000251740478a410a1e005451b85d90b0a2314943807f1456284485184091445023e04c808f142d02662008a40811f00040f4807f002a0ac417b8c79146e176429580010aa6023c1d689972235023e03f801505ee31e4828800f0a6902361c69957017a505203ec0151d0501e62ef85db19bd01163c1822e804f4bfc34581f52cc9004618982c6800300443db8015011a2f0c00a8001154e00542428a368003005451b83cd0006044414780112b7a60ec288852b011a009c2be87830dd63a0c6fb828b02c605c40b6831301a2) (q (ReplayFast.packedGroup 6 0x28c93c4007ab5e0002001c5f3021634bc0374001800a17cc001810b001200ac0098003009a00142f9810b0012070c0058617089a4bac23a80a3033a005405280070092007c00080a1012e059c0368fed0bd2120c0388ca30d8e00ea004c0090009000e0028003001300243104003a4c200142f980030152021c023809524c200142f98087032e028c009400b800a1864004c0130aca0262002c013000a003c00692610022005c00480210136014a004c0170022074cb199261001a018c0058003001e0024012802300321ce401886e3009e590c26281a101e639ec04594d52869006693080630f0a08bc150809b005e09a49ab94c480130064004851700a500660e980630f0a000c02480d1003600c43718019098a014c73d82750ee2110433e81fb0085006603d8052802f00440e99261001a018c00587850006005c3718499003208d4245848f01a2008401388232416655c0aa8342804f07ec0664021ac66074c05e815500710066a6680b90899005e9188057001a002c00787a30d6602c452985f100ea45ba008c00d086e015a007c00d001e0104002825900220f940cb819b03a601da008c00f000a0034930804d008200da007c005001e49840b1804924624d5c02f806b10c6238401993c300a1003e3de8018801b003c006809303bd003e002800d0f0a0162006c00d0006008400b80030052003c010801103a658cc01681c5241602f40798b5700c23a6c013402d805a000a010c003001e0084016c15d064d0086001800d002205cc0078089005258cc0e981710042164490580bd16ae009e01f800480435a9410e834503de0222007c011005a003c0188a492d62000c014821c801f003c056800f000600440168173009600f42c7800d0a8e073c010844306f212343c380890172009c0408034801f00b400881710006012c2c7848d0f0e003400d930d001e015425d804500b6576402381b280b702e4040971f07f5015601e83788097004424692810032003c1f2402d802200f41964011811a0044049805300a9005e02393f10111004600880f729aa530c3ba401180221e9c0024011808e0044002801716ad00463d18004801b00440298005001a3f42014c02d00510046025800524c201343c2805b0022087202dc0050f0a49849ab923100ae013402480552c66531403286e32796088c02d94c72605016eb1981d301ee3414a6180bd29aa053c053945d05b901563f083c91491012e00280470f4d012600180490be65fac04380130aca506201cca0b00710126bf58004808b150c0428020807b003400240218f0e163c080400da4c200f40249811009a096401084f9008a12b4a37800b00ba4984026800d0f4d01169308259003a48c4325800b1cd22eec1e880448093498400e923100ae4d5cbf584f900e6303c60880451776610c0b4403da46217c200ec05500ce02ba003c007007a016c04c97bb0039001e003969500d200f601e9231016e32aa01ed231007a02dc1a5808f009500f6918803d009a001c024403d82e60d84bc481a10c2e00f2037c09f251d01a6001801c80cf4984048406594e602ea030ce9b2c81016e04c80ae807b00f43b8405580f2004c05a8090809b000c51580af0122000c0268a3d2fd601ba026c055016a4b8a024c0b7015d011e02380b30026011c00280910156021a023c40b24c2102400980490f7a1e8c37e804d00fe020c03e8aa7008e2e42024c40908160fb403387a308160194009840907da1bf4024404da4c202d40344049a4c2017c024805b00c2014412f830b07620132033c06524c217cc030809d00be097c3d186fd00a25abc1d983750cce019a05dc02f0be244f2041c08315e101361d98ab70099027e3988252810b125c042409d8be601f2046d2610009005693c8565038600542264037806e0082013c6b52d061dc423a802681071ef402f40778f4a2fb499240758bf645aa02ec07500ee00ac02e407780ba01d42b287a7013d01d602e80750132024203ac05d0be64984034c10b015d017600287a700ba5352007c00f0009017600280f701f6017402b819b080610243d1812301e2018c0348df7238501a60418a73005e450c2fe913c80bb535404e83c502ba01dc0cd805d06220f04034857280bb02ec07b80fb013a0f140d08089054a2d5c74d81fb09d652e402e83852fa9017604e83c501f603dc04482a506622d5c03a807703425c5c206808d30b21aa402e8267083a0b9c22940bb81ee03ec1e29261017e022204ec3c529aa048c04e9685000902de2f98003000e021a006c19b001902be51980910f4e14ac0079231003a28bc1869357142e01545158409144601e431093c30eea066c51d83752a6e29d41058a350f1a02ba05ac7a70157159405540b38be60012058c0310b2d02be96698ae815700ac31040a987264f32052c02b0f4d028e0e180c4805300940148208809b1bd43af884e807f1eac0cd804c8067011402f8061126600ca000c001007d028600080c0813f0004a5240218002008204ec001018d026e00081aa813300040fb409780020562048c0010325023e00080fc810f00040434071800201c2044c001079d020e00080c28073000401c407f800235a203ec001260101e6000929c80d70004933406780023a5a032c0012679018e00083e880c300045cb405f80022be202dc00118a1) (ReplayFast.packedGroup 0 0x3a001400080070026000c93085f3010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36536 : (runProg 6 (evenMask 217) (s36536,get4 s36536 0) p36536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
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
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h10 h32 h56 h64 h78 h79 h96 h104 h106 h111 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z7180,(R u1 Z4 1)⟩,⟨Z914,Z4650,Z914,Z914⟩,⟨Z1594,(R (R Z5590 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u64 Z2464 64),Z6361,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z175,Z3647,(R Z7420 u111 111),Z175⟩,⟨Z1095,(R Z4891 u78 78),Z1095,Z1095⟩,⟨(R u53 Z1879 53),Z5691,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2701,Z6622,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R Z7646 u104 104),(R u1 Z398 1)⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨(R u56 Z2047 56),Z5836,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u117 Z2845 117),Z6825,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z660,Z4286,Z660,Z660⟩,⟨(R Z1420 u32 32),Z5428,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2310,(R (R Z6146 u10 10) u104 104),Z2310,Z2310⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7066 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7242 u104 104),(R u65 Z27 65)⟩,⟨Z961,(R Z4799 u78 78),Z961,Z961⟩,⟨Z1706,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6450,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z225,Z3708,(R Z7455 u104 104),Z225⟩,⟨Z1121,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨Z1935,Z5724,Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3881,(R Z7691 u104 104),(R (R Z492 u78 78) u106 106)⟩,⟨Z1282,Z5291,Z1282,Z1282⟩,⟨Z2157,Z5915,Z2157,Z2157⟩,⟨(R u57 Z2918 57),(R Z6878 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1470,Z5455,Z1470,Z1470⟩,⟨Z2350,Z6206,Z2350,Z2350⟩,⟨Z3237,(R (R Z7092 u10 10) u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,Z7302,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1791,(R (R Z5626 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2607 u122 122),(R Z6510 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z280 u78 78),Z3738,Z7494,(R Z280 u78 78)⟩,⟨Z1151,Z5147,Z1151,Z1151⟩,⟨(R Z1971 u104 104),(R Z5759 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2752 117),(R Z6739 u10 10),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7759,(R u4 Z551 4)⟩,⟨(R Z1337 u122 122),(R (R Z5343 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2219,(R Z6005 u104 104),Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R Z6953 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4457 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1498,(R (R Z5513 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2366,Z6258,Z2366,Z2366⟩,⟨(R u64 (R Z3287 u32 32) 64),(R Z7118 u10 10),(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,Z7366,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R (R Z4862 u78 78) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u123 123),Z6556,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3789,Z7574,(R u4 Z340 4)⟩,⟨Z1177,Z5232,Z1177,Z1177⟩,⟨Z2016,Z5794,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z595,Z4182,(R Z7819 u104 104),Z595⟩,⟨Z1373,(R Z5381 u106 106),Z1373,Z1373⟩,⟨Z2267,(R Z6080 u104 104),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R Z7042 u10 10),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z882,Z4528,Z882,Z882⟩,⟨Z1544,(R Z5550 u106 106),Z1544,Z1544⟩,⟨Z2407,Z6310,Z2407,Z2407⟩,⟨Z3373,(R Z7141 u10 10),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,Z7198,(R u1 Z13 1)⟩,⟨Z930,Z4724,Z930,Z930⟩,⟨(R u79 Z1598 79),(R (R Z5595 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2469,Z6382,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z182 1),Z3674,(R Z7428 u104 104),(R u1 Z182 1)⟩,⟨Z1101,(R Z4903 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z5706,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2714 u120 120),Z6646,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R Z7654 u104 104),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z5263,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2857 u120 120),(R Z6842 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z667,(R (R Z4318 u32 32) u96 96),Z667,Z667⟩,⟨Z1430,(R (R Z5432 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2320,(R Z6156 u10 10),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7073 u10 10),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R Z7259 u104 104),(R u65 Z31 65)⟩,⟨Z968,(R Z4812 u78 78),Z968,Z968⟩,⟨Z1736,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6458,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z243,Z3715,Z7461,Z243⟩,⟨Z1125,(R (R Z5121 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1945,Z5731,Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z6694,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z517,Z3885,(R Z7699 u104 104),Z517⟩,⟨(R Z1311 u10 10),Z5311,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2162 u10 10),Z5962,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2927 57),(R Z6892 u10 10),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4434 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1474,Z5476,Z1474,Z1474⟩,⟨Z2354,Z6220,Z2354,Z2354⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7101 u10 10) u104 104),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3570,Z7328,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4842 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,(R (R Z5631 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2611 u122 122),Z6526,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u79 Z309 79),Z3756,(R Z7506 u104 104),(R u79 Z309 79)⟩,⟨Z1158,Z5171,Z1158,Z1158⟩,⟨Z1975,(R Z5766 u106 106),Z1975,Z1975⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z6745 u10 10) u111 111),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u4 Z564 4),Z4126,(R Z7779 u111 111),(R u4 Z564 4)⟩,⟨Z1341,(R (R Z5349 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6018 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2954 57),Z6997,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z833,(R (R Z4462 u32 32) u96 96),Z833,Z833⟩,⟨Z1506,(R (R Z5518 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2377,(R Z6272 u104 104),Z2377,Z2377⟩,⟨Z3323,(R Z7124 u10 10),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3609,(R Z7374 u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z4868 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z5654,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 Z2667 56),Z6562,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u4 Z347 4),Z3803,Z7586,(R u4 Z347 4)⟩,⟨Z1181,(R (R Z5236 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2026 u104 104),Z5804,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6789,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R Z621 u15 15),Z4212,(R Z7827 u111 111),(R Z621 u15 15)⟩,⟨Z1381,Z5395,Z1381,Z1381⟩,⟨Z2276,(R Z6106 u10 10),Z2276,Z2276⟩,⟨(R u64 Z3070 64),(R Z7051 u10 10),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z889,(R Z4564 u106 106),Z889,Z889⟩,⟨(R (R Z1550 u78 78) u96 96),Z5557,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2415,Z6322,Z2415,Z2415⟩,⟨Z3386,(R (R Z7152 u10 10) u104 104),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3486,Z7220,(R u1 Z18 1)⟩,⟨Z945,(R (R (R Z4755 u32 32) u78 78) u96 96),Z945,Z945⟩,⟨(R u1 Z1663 1),(R (R Z5599 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),Z6409,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R Z7438 u104 104),(R u65 Z206 65)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R Z5712 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2718 u120 120),(R Z6660 u104 104),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R Z7661 u104 104),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5270 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5861,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u56 Z2874 56) 64),Z6859,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨Z676,(R (R Z4370 u32 32) u96 96),Z676,Z676⟩,⟨(R Z1442 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2330,Z6170,Z2330,Z2330⟩,⟨Z3204,(R (R Z7079 u10 10) u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7279 u104 104),Z35⟩,⟨(R u4 Z976 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R (R Z5617 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6478,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z251,Z3722,Z7470,Z251⟩,⟨Z1129,(R (R Z5126 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1950,Z5742,Z1950,Z1950⟩,⟨(R u117 Z2743 117),Z6719,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z3923 u32 32) u96 96),(R Z7727 u111 111),(R u79 Z525 79)⟩,⟨Z1316,Z5318,Z1316,Z1316⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R u121 Z2940 121),(R (R Z6898 u10 10) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4441 u32 32) u96 96),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1479,Z5486,Z1479,Z1479⟩,⟨Z2358,Z6236,Z2358,Z2358⟩,⟨(R u64 Z3267 64),(R Z7109 u10 10),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3579,Z7338,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4850 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,(R (R Z5636 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2635,Z6541,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z321 79),Z3775,Z7520,(R u79 Z321 79)⟩,⟨Z1163,Z5207,Z1163,Z1163⟩,⟨Z1984,(R Z5774 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6760,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4142,Z7787,(R u68 Z580 68)⟩,⟨Z1358,(R Z5353 u106 106),Z1358,Z1358⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7006 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4467 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1510,Z5525,Z1510,Z1510⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6282 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3337,(R (R Z7131 u10 10) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R Z7386 u104 104),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4878 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R Z5665 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2672 56),Z6588,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u68 Z361 68),Z3809,Z7601,(R u68 Z361 68)⟩,⟨Z1209,(R (R Z5240 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2031,Z5809,Z2031,Z2031⟩,⟨(R u53 Z2817 53),Z6799,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z640 79),Z4226,(R Z7838 u104 104),(R u79 Z640 79)⟩,⟨(R Z1392 u123 123),Z5407,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2289 u106 106),(R Z6122 u10 10),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7058 u10 10),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z897,Z4592,Z897,Z897⟩,⟨Z1566,Z5565,Z1566,Z1566⟩,⟨(R Z2425 u15 15),Z6334,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3425,(R (R (R Z7160 u10 10) u104 104) u111 111),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7229,(R u65 Z23 65)⟩,⟨Z952,(R Z4773 u78 78),Z952,Z952⟩,⟨(R u65 Z1694 65),(R (R Z5603 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6426 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R Z7447 u104 104),(R u65 Z213 65)⟩,⟨Z1116,(R (R Z5102 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z5718,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),(R Z6666 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3877,(R (R Z7675 u104 104) u111 111),(R Z487 u78 78)⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u56 Z2879 56) 64),(R (R Z6871 u104 104) u111 111),(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4422 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1447,(R (R Z5442 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2346,Z6193,Z2346,Z2346⟩,⟨(R Z3208 u128 128),(R Z7086 u10 10),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7295,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z5622 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2581,Z6493,Z2581,Z2581⟩⟩,⟨⟨Z270,Z3732,(R Z7477 u104 104),Z270⟩,⟨Z1137,Z5131,Z1137,Z1137⟩,⟨Z1967,Z5752,Z1967,Z1967⟩,⟨(R u117 Z2748 117),(R Z6734 u10 10),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,(R Z3993 u78 78),(R Z7751 u111 111),Z535⟩,⟨Z1326,Z5331,Z1326,Z1326⟩,⟨Z2210,Z5990,Z2210,Z2210⟩,⟨(R u121 Z2944 121),Z6925,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4445 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1487,(R (R Z5509 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2362,Z6250,Z2362,Z2362⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7113 u10 10),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,Z7358,(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4858 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,(R (R Z5641 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2646,Z6549,Z2646,Z2646⟩⟩,⟨⟨Z330,Z3782,(R Z7553 u104 104),Z330⟩,⟨Z1172,Z5220,Z1172,Z1172⟩,⟨Z1995,(R Z5787 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6769,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4158,Z7801,(R u68 Z587 68)⟩,⟨Z1368,Z5371,Z1368,Z1368⟩,⟨Z2246,Z6061,Z2246,Z2246⟩,⟨(R u57 Z3011 57),(R Z7028 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨Z1520,Z5540,Z1520,Z1520⟩,⟨Z2402,Z6298,Z2402,Z2402⟩,⟨Z3353,(R Z7135 u10 10),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3641,(R Z7405 u104 104),(R u68 Z171 68)⟩,⟨Z1079,(R Z4883 u78 78),Z1079,Z1079⟩,⟨(R u68 Z1860 68),Z5680,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2683 56),(R Z6608 u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R Z7627 u111 111),(R u68 Z372 68)⟩,⟨(R Z1231 u120 120),(R (R Z5245 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u56 Z2038 56),Z5822,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u53 Z2821 53),Z6814,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4262 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1398,(R (R Z5418 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2293,(R Z6130 u10 10),Z2293,Z2293⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7062 u10 10) u104 104),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z905,Z4609,Z905,Z905⟩,⟨Z1590,Z5586,Z1590,Z1590⟩,⟨Z2459,Z6342,Z2459,Z2459⟩,⟨Z3445,(R (R Z7167 u10 10) u111 111),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7184,(R u1 Z5 1)⟩,⟨Z915,Z4652,Z915,Z915⟩,⟨(R u79 Z1595 79),(R (R Z5591 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2466 64),Z6374,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3651,Z7423,(R u1 Z176 1)⟩,⟨Z1097,(R Z4895 u78 78),Z1097,Z1097⟩,⟨(R u53 Z1885 53),Z5692,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R Z6630 u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z415 65),Z3839,Z7647,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5258 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z5837,Z2052,Z2052⟩,⟨(R u117 Z2846 117),(R Z6826 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z661,Z4310,Z661,Z661⟩,⟨Z1422,Z5429,Z1422,Z1422⟩,⟨Z2316,(R Z6149 u10 10),Z2316,Z2316⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7070 u10 10),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7244,(R u65 Z28 65)⟩,⟨Z964,(R (R (R Z4800 u32 32) u78 78) u96 96),Z964,Z964⟩,⟨Z1712,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1712,Z1712⟩,⟨Z2507,Z6453,Z2507,Z2507⟩⟩,⟨⟨Z228,Z3710,Z7456,Z228⟩,⟨Z1122,(R (R Z5118 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1937,Z5725,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z6689 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3882,Z7692,Z493⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨(R Z2158 u10 10),Z5954,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u57 Z2920 57),(R Z6888 u10 10),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1471,Z5457,Z1471,Z1471⟩,⟨Z2351,(R Z6210 u104 104),Z2351,Z2351⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7095 u10 10),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,Z7303,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4838 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,(R (R Z5627 u32 32) u96 96),Z1793,Z1793⟩,⟨(R Z2608 u122 122),(R Z6512 u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z281,Z3739,Z7497,Z281⟩,⟨Z1153,(R Z5149 u106 106),Z1153,Z1153⟩,⟨(R Z1972 u104 104),(R Z5760 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,(R (R Z6742 u10 10) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),(R Z4016 u78 78),(R Z7763 u111 111),(R u4 Z554 4)⟩,⟨(R Z1338 u122 122),(R (R Z5344 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2224,(R Z6006 u104 104),Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z6964,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4458 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1499,(R (R Z5514 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2367,Z6262,Z2367,Z2367⟩,⟨Z3317,(R Z7119 u10 10),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,(R Z7367 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2663 u123 123),(R Z6557 u111 111),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3792,(R Z7575 u111 111),(R u4 Z341 4)⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨Z2022,Z5795,Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z6782,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,(R (R Z4202 u32 32) u96 96),(R (R Z7820 u104 104) u111 111),Z599⟩,⟨Z1375,Z5382,Z1375,Z1375⟩,⟨Z2273,Z6086,Z2273,Z2273⟩,⟨Z3052,(R Z7043 u10 10),Z3052,Z3052⟩⟩,⟨⟨Z885,Z4536,Z885,Z885⟩,⟨(R (R Z1547 u78 78) u96 96),Z5551,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2409,Z6312,Z2409,Z2409⟩,⟨Z3382,(R (R Z7142 u10 10) u111 111),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7199 u111 111),(R u1 Z14 1)⟩,⟨Z935,Z4726,Z935,Z935⟩,⟨(R u79 Z1599 79),(R (R Z5596 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2470 64),Z6394,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3675,Z7430,(R u1 Z186 1)⟩,⟨Z1102,(R (R Z5060 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u117 Z1903 117),Z5707,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2715 u120 120),(R Z6654 u104 104),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7655,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z5855,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u56 Z2865 56),Z6844,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z668,Z4328,Z668,Z668⟩,⟨Z1435,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨Z2321,(R (R Z6157 u10 10) u111 111),Z2321,Z2321⟩,⟨Z3158,(R (R Z7076 u10 10) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7261,(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z4813 u32 32) u78 78) u96 96),Z969,Z969⟩,⟨Z1744,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6470 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z248,Z3718,(R Z7462 u104 104),Z248⟩,⟨Z1126,(R (R Z5122 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1946,Z5733,Z1946,Z1946⟩,⟨(R u117 Z2740 117),(R Z6702 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3886,Z7701,(R Z518 u15 15)⟩,⟨(R Z1313 u10 10),Z5312,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R Z6893 u10 10),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4437 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1475,Z5478,Z1475,Z1475⟩,⟨Z2355,(R Z6222 u111 111),Z2355,Z2355⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7103 u10 10),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,Z7333,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4846 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,(R (R Z5632 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2613,Z6533,Z2613,Z2613⟩⟩,⟨⟨Z310,Z3757,Z7508,Z310⟩,⟨Z1160,Z5177,Z1160,Z1160⟩,⟨(R Z1976 u104 104),(R Z5767 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6746 u10 10),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4137 u32 32) u96 96),(R Z7782 u104 104),(R u4 Z566 4)⟩,⟨Z1346,(R (R Z5350 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2239 u123 123),Z6022,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2955 57),Z6999,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4464 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1507,(R (R Z5519 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2382,Z6274,Z2382,Z2382⟩,⟨Z3331,(R (R Z7125 u10 10) u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3610,(R Z7383 u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z4873 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5656,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,Z6570,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3805,(R Z7591 u104 104),(R u4 Z351 4)⟩,⟨Z1182,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R (R Z2027 u104 104) u111 111),Z5805,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6790 u111 111),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4213 u106 106),(R Z7833 u104 104),(R u79 Z637 79)⟩,⟨(R Z1389 u123 123),Z5396,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2278,(R Z6110 u10 10),Z2278,Z2278⟩,⟨(R u64 Z3071 64),(R Z7053 u10 10),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z890,(R Z4578 u106 106),Z890,Z890⟩,⟨(R (R Z1552 u78 78) u96 96),Z5558,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2418,(R Z6326 u104 104),Z2418,Z2418⟩,⟨Z3390,(R Z7154 u10 10),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7221 u104 104),(R u65 Z20 65)⟩,⟨Z947,(R (R Z4758 u78 78) u106 106),Z947,Z947⟩,⟨(R u1 Z1674 1),(R (R Z5600 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2474 64),Z6410,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3682,Z7440,(R u65 Z207 65)⟩,⟨Z1110,(R (R Z5089 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u117 Z1911 117),(R Z5714 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2722 53),(R (R Z6661 u104 104) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,Z7663,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5276 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5862,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z6860 u111 111),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R Z677 u10 10),Z4373,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R Z1443 u96 96),(R (R Z5438 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2342 u111 111),Z6174,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7080 u10 10),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,(R (R Z7280 u104 104) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R (R Z5618 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6480,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z254,Z3725,(R Z7474 u104 104),Z254⟩,⟨Z1131,Z5127,Z1131,Z1131⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨(R u117 Z2744 117),(R Z6725 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z3978 u78 78),Z7737,(R u79 Z526 79)⟩,⟨Z1317,Z5325,Z1317,Z1317⟩,⟨Z2198,Z5981,Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z6910,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4442 u32 32) u96 96),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1481,Z5487,Z1481,Z1481⟩,⟨Z2359,Z6238,Z2359,Z2359⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7110 u10 10),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3581,Z7339,(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R Z4851 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,(R (R Z5637 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2636,Z6542,Z2636,Z2636⟩⟩,⟨⟨(R u79 Z322 79),Z3776,Z7527,(R u79 Z322 79)⟩,⟨Z1164,(R (R Z5209 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1986,(R Z5776 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z6764,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4148,(R Z7788 u111 111),(R u68 Z581 68)⟩,⟨Z1363,Z5356,Z1363,Z1363⟩,⟨Z2243,Z6042,Z2243,Z2243⟩,⟨(R u57 Z3002 57),Z7017,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4468 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1517,Z5531,Z1517,Z1517⟩,⟨(R Z2398 u78 78),(R Z6284 u111 111),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3341,(R Z7132 u10 10),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R Z7392 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4880 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5669 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2673 56),Z6594,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7608,(R u68 Z365 68)⟩,⟨Z1211,(R (R Z5241 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2032,Z5810,Z2032,Z2032⟩,⟨(R u53 Z2818 53),Z6802,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4242,(R (R Z7840 u104 104) u111 111),(R u79 Z641 79)⟩,⟨(R Z1393 u123 123),Z5410,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2290 u106 106),(R Z6125 u10 10),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7059 u10 10),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z899,Z4596,Z899,Z899⟩,⟨Z1568,Z5571,Z1568,Z1568⟩,⟨Z2454,Z6336,Z2454,Z2454⟩,⟨Z3427,(R (R Z7161 u10 10) u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7232 u104 104),(R u65 Z24 65)⟩,⟨Z954,(R Z4784 u78 78),Z954,Z954⟩,⟨(R u65 Z1698 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6428 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3692,Z7449,(R u65 Z214 65)⟩,⟨Z1117,Z5114,Z1117,Z1117⟩,⟨Z1919,Z5719,Z1919,Z1919⟩,⟨(R u53 Z2729 53),(R Z6668 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3878,(R Z7682 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),Z5284,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z5872,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u56 Z2882 56),(R Z6872 u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4424 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1450,Z5447,Z1450,Z1450⟩,⟨(R Z2347 u111 111),Z6194,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3211,(R Z7087 u10 10),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7296,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R (R Z5623 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2582,Z6494,Z2582,Z2582⟩⟩,⟨⟨(R Z275 u78 78),Z3733,Z7479,(R Z275 u78 78)⟩,⟨Z1141,Z5133,Z1141,Z1141⟩,⟨Z1968,(R Z5755 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2749 117),(R Z6736 u10 10),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7752,(R u79 Z538 79)⟩,⟨Z1328,(R (R Z5340 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2212,Z5994,Z2212,Z2212⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6934,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4446 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1495,(R (R Z5510 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2363,Z6253,Z2363,Z2363⟩,⟨(R u64 Z3276 64),(R Z7114 u10 10),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3586,(R Z7359 u111 111),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R (R Z4859 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,(R (R Z5642 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2649,Z6550,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3784,(R Z7561 u111 111),Z334⟩,⟨Z1174,(R (R Z5222 u32 32) u96 96),Z1174,Z1174⟩,⟨Z1998,(R Z5788 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2785 117),(R Z6773 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4162,(R (R Z7805 u104 104) u111 111),(R u68 Z589 68)⟩,⟨Z1369,Z5372,Z1369,Z1369⟩,⟨Z2248,Z6062,Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R Z7031 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z869,Z4502,Z869,Z869⟩,⟨Z1531,Z5541,Z1531,Z1531⟩,⟨Z2403,Z6302,Z2403,Z2403⟩,⟨Z3355,(R Z7138 u10 10),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3642,Z7407,(R u68 Z172 68)⟩,⟨Z1081,(R Z4884 u78 78),Z1081,Z1081⟩,⟨(R u68 Z1864 68),Z5684,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,Z6610,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z377 68),Z3832,Z7636,(R u68 Z377 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5246 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u56 Z2040 56),Z5830,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u53 Z2822 53),Z6820,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z654,(R (R Z4264 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1415 u32 32),Z5422,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2294 u106 106),(R Z6134 u10 10),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7063 u10 10),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨(R u79 Z1591 79),(R (R Z5587 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 Z2460 64),Z6350,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3451,(R (R Z7170 u10 10) u111 111),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7190,(R u1 Z7 1)⟩,⟨Z916,Z4656,Z916,Z916⟩,⟨(R u79 Z1596 79),(R (R Z5592 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2467,(R Z6378 u104 104),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z180 1),Z3671,Z7425,(R u1 Z180 1)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z5696,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2707,Z6634,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z418 65),Z3840,Z7648,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5260,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6827,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z662,Z4311,Z662,Z662⟩,⟨Z1424,Z5430,Z1424,Z1424⟩,⟨Z2318,(R Z6150 u10 10),Z2318,Z2318⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7071 u10 10),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R Z7251 u104 104),(R u65 Z29 65)⟩,⟨Z966,(R Z4802 u78 78),Z966,Z966⟩,⟨Z1729,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6454,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z237,Z3712,Z7457,Z237⟩,⟨Z1123,(R (R Z5119 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1939,Z5729,Z1939,Z1939⟩,⟨(R u117 Z2737 117),(R Z6690 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3883,Z7693,(R Z514 u15 15)⟩,⟨Z1299,Z5297,Z1299,Z1299⟩,⟨(R Z2159 u10 10),(R Z5957 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2922 57),(R Z6889 u10 10),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1472,Z5463,Z1472,Z1472⟩,⟨Z2352,(R Z6212 u104 104),Z2352,Z2352⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7097 u10 10),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,(R Z7304 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R (R Z5629 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2609,Z6514,Z2609,Z2609⟩⟩,⟨⟨(R Z302 u15 15),Z3741,(R Z7498 u111 111),(R Z302 u15 15)⟩,⟨Z1155,(R Z5156 u106 106),Z1155,Z1155⟩,⟨(R Z1973 u104 104),(R Z5761 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6743 u10 10),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4026 u78 78),(R Z7770 u104 104),(R u4 Z555 4)⟩,⟨(R Z1339 u122 122),(R (R Z5345 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z6976 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4459 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1500,(R (R Z5515 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2368,Z6266,Z2368,Z2368⟩,⟨Z3319,(R Z7121 u10 10),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,Z7370,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2665 u123 123),(R Z6558 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R Z7582 u104 104),(R u4 Z345 4)⟩,⟨Z1179,Z5234,Z1179,Z1179⟩,⟨(R (R Z2024 u104 104) u111 111),Z5800,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2805 u120 120),Z6783,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z606,(R (R Z4204 u32 32) u96 96),(R Z7821 u104 104),Z606⟩,⟨Z1378,Z5388,Z1378,Z1378⟩,⟨Z2274,Z6094,Z2274,Z2274⟩,⟨Z3062,(R (R Z7047 u10 10) u104 104),Z3062,Z3062⟩⟩,⟨⟨Z887,Z4552,Z887,Z887⟩,⟨(R Z1548 u96 96),Z5552,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2412,Z6314,Z2412,Z2412⟩,⟨Z3384,(R Z7148 u10 10),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z7202,(R u1 Z15 1)⟩,⟨Z938,Z4728,Z938,Z938⟩,⟨(R Z1601 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2471 64),Z6402,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z187 1),Z3677,(R Z7431 u111 111),(R u1 Z187 1)⟩,⟨Z1104,Z5072,Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z5708 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2716,(R Z6656 u104 104),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3866,Z7656,(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z5267,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),Z5856,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u56 Z2869 56),(R Z6850 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z672,Z4336,Z672,Z672⟩,⟨Z1436,(R (R Z5434 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2326,(R (R Z6158 u10 10) u111 111),Z2326,Z2326⟩,⟨(R u64 Z3174 64),(R Z7077 u10 10),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3533,Z7268,(R u65 Z33 65)⟩,⟨Z970,(R (R (R Z4826 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨Z1750,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6472 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z249,Z3719,Z7464,Z249⟩,⟨Z1127,(R (R Z5124 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨(R u117 Z2741 117),(R Z6713 u10 10),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3892,(R Z7719 u104 104),(R Z519 u15 15)⟩,⟨(R Z1314 u10 10),Z5313,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2191,Z5970,Z2191,Z2191⟩,⟨(R u57 Z2929 57),(R Z6894 u10 10),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4438 u32 32) u96 96),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1476,Z5479,Z1476,Z1476⟩,⟨Z2356,Z6226,Z2356,Z2356⟩,⟨(R u64 Z3265 64),(R Z7107 u10 10),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,Z7334,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4847 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,(R (R Z5633 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2623,Z6534,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z315 79),Z3759,(R Z7516 u104 104),(R u79 Z315 79)⟩,⟨Z1161,(R (R Z5195 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1977,(R Z5772 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z6752,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4138 u32 32) u96 96),(R Z7783 u104 104),(R u68 Z574 68)⟩,⟨Z1347,(R (R Z5351 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6030 u10 10),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),Z7002,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4465 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1508,(R (R Z5520 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2388,Z6278,Z2388,Z2388⟩,⟨Z3333,(R Z7128 u10 10),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3611,(R Z7384 u104 104),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4875 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5662,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,(R Z6578 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z352 4),Z3806,Z7593,(R u4 Z352 4)⟩,⟨(R u56 Z1186 56),(R (R Z5238 u32 32) u96 96),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5806,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6794,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4214 u106 106),(R (R Z7834 u104 104) u111 111),(R u79 Z638 79)⟩,⟨(R Z1390 u123 123),Z5403,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2285,(R Z6114 u10 10),Z2285,Z2285⟩,⟨Z3072,(R Z7056 u10 10),Z3072,Z3072⟩⟩,⟨⟨Z892,(R Z4580 u106 106),Z892,Z892⟩,⟨Z1553,Z5559,Z1553,Z1553⟩,⟨(R Z2423 u15 15),(R Z6328 u104 104),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3422,(R (R Z7155 u10 10) u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7223,(R u65 Z21 65)⟩,⟨Z948,(R Z4765 u78 78),Z948,Z948⟩,⟨(R u65 Z1689 65),(R (R Z5601 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2476,Z6414,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z208 65),Z3683,(R Z7441 u111 111),(R u65 Z208 65)⟩,⟨Z1113,Z5093,Z1113,Z1113⟩,⟨(R u117 Z1913 117),(R Z5716 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,Z3875,(R Z7667 u104 104),Z436⟩,⟨(R u121 Z1271 121),Z5277,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u56 Z2877 56) 64),(R Z6866 u111 111),(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R Z678 u10 10),Z4380,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R Z1445 u96 96),(R (R Z5440 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2344 u111 111),Z6178,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7083 u10 10),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3539,(R Z7281 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R (R Z5619 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R Z6481 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z257,Z3727,(R Z7475 u104 104),Z257⟩,⟨Z1134,(R Z5128 u106 106),Z1134,Z1134⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R u117 Z2745 117),(R Z6732 u10 10),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z531 79),(R Z3985 u78 78),Z7744,(R u79 Z531 79)⟩,⟨Z1319,Z5326,Z1319,Z1319⟩,⟨Z2204,Z5986,Z2204,Z2204⟩,⟨(R u121 Z2942 121),Z6912,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4443 u32 32) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1484,Z5493,Z1484,Z1484⟩,⟨Z2360,Z6242,Z2360,Z2360⟩,⟨(R u64 Z3270 64),(R Z7111 u10 10),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3582,Z7341,(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4852 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,(R (R Z5638 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2639,(R Z6545 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z323,Z3778,Z7535,Z323⟩,⟨Z1165,Z5214,Z1165,Z1165⟩,⟨Z1990,(R Z5778 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z6767,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4150 u106 106),(R Z7791 u111 111),(R u68 Z583 68)⟩,⟨Z1364,Z5362,Z1364,Z1364⟩,⟨Z2244,Z6050,Z2244,Z2244⟩,⟨(R u57 Z3003 57),Z7018,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4480,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1518,(R Z5532 u106 106),Z1518,Z1518⟩,⟨(R (R Z2399 u78 78) u106 106),Z6286,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3351,(R Z7133 u10 10),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,Z7398,(R u68 Z169 68)⟩,⟨Z1070,(R Z4881 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R Z5670 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2677 56),Z6602,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,(R Z7619 u104 104),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u56 Z2033 56),Z5815,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2819 53),(R Z6803 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z644,Z4257,Z644,Z644⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨(R Z2291 u106 106),(R Z6126 u10 10),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7060 u10 10),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z901,Z4600,Z901,Z901⟩,⟨Z1571,Z5576,Z1571,Z1571⟩,⟨Z2456,(R Z6338 u111 111),Z2456,Z2456⟩,⟨Z3428,(R Z7163 u10 10),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7234,(R u65 Z25 65)⟩,⟨Z956,(R (R (R Z4786 u32 32) u78 78) u96 96),Z956,Z956⟩,⟨(R u65 Z1700 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6436,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R Z7450 u111 111),(R u65 Z218 65)⟩,⟨Z1119,(R (R Z5115 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨(R u53 Z2731 53),Z6674,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3879,Z7683,(R Z490 u106 106)⟩,⟨(R u121 Z1279 121),Z5285,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5903,Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z6874,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4425 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1452,Z5453,Z1452,Z1452⟩,⟨Z2348,Z6198,Z2348,Z2348⟩,⟨(R u64 Z3217 64),(R (R Z7089 u10 10) u104 104),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3548,Z7297,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R (R Z5624 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2585,Z6498,Z2585,Z2585⟩⟩,⟨⟨(R Z276 u78 78),Z3735,(R Z7480 u111 111),(R Z276 u78 78)⟩,⟨Z1143,Z5136,Z1143,Z1143⟩,⟨Z1969,(R Z5756 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2750 117),(R Z6737 u10 10),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z543,(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7755 u104 104),Z543⟩,⟨Z1331,(R (R Z5341 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2215,Z5998,Z2215,Z2215⟩,⟨(R u57 Z2948 57),(R Z6940 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4449 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1496,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1496,Z1496⟩,⟨Z2364,Z6254,Z2364,Z2364⟩,⟨(R u64 (R u56 Z3278 56) 64),(R (R Z7115 u10 10) u111 111),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,Z7360,(R u4 Z156 4)⟩,⟨(R u53 Z1036 53),(R (R Z4860 u78 78) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1818,(R (R Z5644 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2658,Z6553,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z335 4),Z3786,Z7569,(R u4 Z335 4)⟩,⟨Z1175,Z5227,Z1175,Z1175⟩,⟨Z2001,Z5789,Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z6775,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4166,(R Z7806 u104 104),(R u68 Z590 68)⟩,⟨Z1370,(R Z5374 u106 106),Z1370,Z1370⟩,⟨Z2254,Z6070,Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z7038 u10 10),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z873,Z4504,Z873,Z873⟩,⟨Z1533,(R Z5542 u106 106),Z1533,Z1533⟩,⟨Z2404,Z6306,Z2404,Z2404⟩,⟨Z3357,(R (R Z7139 u10 10) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3644,(R Z7417 u104 104),(R u68 Z173 68)⟩,⟨Z1082,(R Z4887 u78 78),Z1082,Z1082⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨Z2694,Z6614,Z2694,Z2694⟩⟩,⟨⟨(R Z384 u104 104),Z3833,(R Z7640 u111 111),(R Z384 u104 104)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5247,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u56 Z2042 56),Z5831,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u117 Z2843 117),Z6821,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z655,Z4266,Z655,Z655⟩,⟨(R Z1417 u32 32),Z5423,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2295,(R Z6138 u10 10),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7064 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z911,Z4613,Z911,Z911⟩,⟨Z1592,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1592,Z1592⟩,⟨(R u64 Z2462 64),Z6354,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R Z7196 u104 104),(R u1 Z12 1)⟩,⟨Z917,Z4665,Z917,Z917⟩,⟨Z1597,(R (R Z5593 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u64 Z2468 64),(R Z6380 u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3672,Z7427,(R u1 Z181 1)⟩,⟨Z1100,(R Z4902 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1891 53),Z5705,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2713 u120 120),(R Z6642 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,Z7650,(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z5261,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z5845,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),Z6835,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z666,Z4312,Z666,Z666⟩,⟨Z1429,(R (R Z5431 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2319,(R Z6154 u10 10),Z2319,Z2319⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7072 u10 10),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7253,(R u65 Z30 65)⟩,⟨Z967,(R Z4804 u78 78),Z967,Z967⟩,⟨Z1735,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6456,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z242,Z3713,(R Z7458 u111 111),Z242⟩,⟨Z1124,(R (R Z5120 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1942,Z5730,Z1942,Z1942⟩,⟨(R u117 Z2738 117),(R Z6692 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3884,(R Z7694 u111 111),(R Z515 u15 15)⟩,⟨Z1310,Z5302,Z1310,Z1310⟩,⟨(R Z2161 u10 10),(R Z5958 u10 10),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u57 Z2926 57),(R Z6891 u10 10),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4433 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1473,Z5473,Z1473,Z1473⟩,⟨Z2353,Z6214,Z2353,Z2353⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7098 u10 10),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3569,Z7316,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4841 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,(R (R Z5630 u32 32) u96 96),Z1797,Z1797⟩,⟨(R Z2610 u122 122),Z6520,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z303 u15 15),Z3754,Z7502,(R Z303 u15 15)⟩,⟨Z1157,Z5164,Z1157,Z1157⟩,⟨(R Z1974 u104 104),(R Z5765 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6744 u10 10),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4038 u78 78),(R Z7776 u104 104),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),(R (R Z5347 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6016,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2953 57),(R Z6995 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4461 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1505,(R (R Z5516 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2376,(R Z6270 u104 104),Z2376,Z2376⟩,⟨Z3321,(R (R Z7122 u10 10) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,Z7373,(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z6561,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R Z7585 u111 111),(R u4 Z346 4)⟩,⟨Z1180,(R (R Z5235 u32 32) u96 96),Z1180,Z1180⟩,⟨(R (R Z2025 u104 104) u111 111),Z5801,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2806,(R Z6787 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z609,Z4206,(R Z7824 u111 111),Z609⟩,⟨Z1379,Z5389,Z1379,Z1379⟩,⟨Z2275,(R Z6102 u10 10),Z2275,Z2275⟩,⟨(R u64 Z3069 64),(R Z7049 u10 10),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z888,(R Z4556 u106 106),Z888,Z888⟩,⟨(R (R Z1549 u78 78) u96 96),Z5556,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2413,Z6318,Z2413,Z2413⟩,⟨Z3385,(R Z7150 u10 10),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,Z7216,(R u1 Z17 1)⟩,⟨Z941,Z4732,Z941,Z941⟩,⟨Z1659,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1659,Z1659⟩,⟨Z2472,Z6406,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z202 65),Z3679,Z7432,(R u65 Z202 65)⟩,⟨Z1107,(R (R Z5075 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1907 117),(R Z5709 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2717 u120 120),(R Z6658 u104 104),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R Z7657 u111 111),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5268 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2871 56),Z6852,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4369 u32 32) u96 96),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R Z1441 u96 96),(R (R Z5435 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2328,(R Z6162 u10 10),Z2328,Z2328⟩,⟨Z3183,(R Z7078 u10 10),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R Z7275 u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z250,Z3721,(R Z7468 u104 104),Z250⟩,⟨Z1128,(R (R Z5125 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1949,Z5737,Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,(R (R Z3922 u32 32) u96 96),(R (R Z7720 u104 104) u111 111),Z523⟩,⟨Z1315,(R (R Z5314 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,⟨(R u121 Z2939 121),(R (R Z6895 u10 10) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4440 u32 32) u96 96),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1478,Z5480,Z1478,Z1478⟩,⟨Z2357,Z6234,Z2357,Z2357⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7108 u10 10),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,(R Z7337 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4848 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,(R (R Z5635 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2634,Z6537,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z316 79),Z3763,Z7518,(R u79 Z316 79)⟩,⟨Z1162,Z5202,Z1162,Z1162⟩,⟨Z1982,(R Z5773 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2759 53),(R Z6758 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4140 u32 32) u96 96),(R (R Z7784 u104 104) u111 111),(R u68 Z577 68)⟩,⟨Z1349,Z5352,Z1349,Z1349⟩,⟨(R (R Z2241 u111 111) u123 123),Z6034,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3000 57),(R Z7003 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4466 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R (R Z2396 u78 78) u106 106),Z6280,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3335,(R Z7129 u10 10),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R (R Z7385 u104 104) u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4876 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R Z5664 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 Z2671 56),(R Z6580 u104 104),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R Z7599 u104 104),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2029 u111 111),Z5808,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6796,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u79 Z639 79),Z4220,(R (R Z7837 u104 104) u111 111),(R u79 Z639 79)⟩,⟨(R Z1391 u123 123),Z5405,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2287,(R Z6118 u10 10),Z2287,Z2287⟩,⟨Z3098,(R Z7057 u10 10),Z3098,Z3098⟩⟩,⟨⟨Z895,(R Z4588 u106 106),Z895,Z895⟩,⟨Z1564,Z5564,Z1564,Z1564⟩,⟨(R Z2424 u15 15),Z6330,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3424,(R (R Z7159 u10 10) u104 104),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7228,(R u65 Z22 65)⟩,⟨Z950,(R (R (R Z4771 u32 32) u78 78) u96 96),Z950,Z950⟩,⟨(R u65 Z1692 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6422,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z212 65),Z3684,Z7446,(R u65 Z212 65)⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5717,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R (R Z6664 u104 104) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,Z3876,(R Z7674 u104 104),Z469⟩,⟨(R u121 Z1274 121),Z5278,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5867,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 Z2878 56),(R Z6870 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4421 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1446 u96 96),(R (R Z5441 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2345 u111 111),Z6190,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7084 u10 10),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,(R Z7287 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R (R Z5620 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z6486,Z2576,Z2576⟩⟩,⟨⟨Z264,Z3729,(R (R Z7476 u104 104) u111 111),Z264⟩,⟨Z1135,Z5129,Z1135,Z1135⟩,⟨Z1959,Z5751,Z1959,Z1959⟩,⟨(R u117 Z2747 117),(R Z6733 u10 10),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z3986 u78 78),Z7750,(R u79 Z532 79)⟩,⟨Z1325,(R (R Z5327 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2207,Z5989,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z6914 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,(R (R Z4444 u32 32) u96 96),Z758,Z758⟩,⟨Z1485,Z5508,Z1485,Z1485⟩,⟨Z2361,Z6246,Z2361,Z2361⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7112 u10 10) u104 104),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3583,Z7349,(R u4 Z153 4)⟩,⟨Z1023,(R Z4854 u78 78),Z1023,Z1023⟩,⟨Z1815,(R (R Z5640 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2645,(R Z6546 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z327 79),Z3780,Z7542,(R u79 Z327 79)⟩,⟨Z1169,Z5215,Z1169,Z1169⟩,⟨Z1992,(R Z5786 u106 106),Z1992,Z1992⟩,⟨(R u53 Z2763 53),Z6768,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4156,Z7792,(R u68 Z586 68)⟩,⟨Z1367,Z5366,Z1367,Z1367⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨(R u57 Z3010 57),(R Z7023 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,Z4488,Z859,Z859⟩,⟨Z1519,Z5535,Z1519,Z1519⟩,⟨(R (R Z2400 u78 78) u106 106),Z6294,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,(R (R Z7134 u10 10) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3639,Z7404,(R u68 Z170 68)⟩,⟨Z1076,(R Z4882 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5671 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 Z2678 56),(R Z6606 u104 104),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,(R (R Z7620 u104 104) u111 111),(R u68 Z371 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5244 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u56 Z2036 56),Z5821,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u53 Z2820 53),(R Z6812 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z645,(R (R Z4261 u32 32) u96 96),Z645,Z645⟩,⟨Z1397,Z5416,Z1397,Z1397⟩,⟨(R Z2292 u106 106),(R Z6129 u10 10),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7061 u10 10),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z903,Z4604,Z903,Z903⟩,⟨(R (R Z1576 u15 15) u32 32),Z5585,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u64 Z2457 64),(R Z6340 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3430,(R (R Z7164 u10 10) u111 111),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7236,(R u65 Z26 65)⟩,⟨Z958,(R Z4790 u78 78),Z958,Z958⟩,⟨(R u65 Z1703 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6442,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3707,Z7451,(R u65 Z219 65)⟩,⟨Z1120,(R (R Z5116 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1925,Z5723,Z1925,Z1925⟩,⟨(R u53 Z2732 53),(R Z6678 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3880,(R Z7685 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z5914,Z2147,Z2147⟩,⟨(R u57 Z2917 57),(R Z6875 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4426 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1469,(R Z5454 u106 106),Z1469,Z1469⟩,⟨Z2349,Z6202,Z2349,Z2349⟩,⟨(R u64 Z3221 64),(R Z7091 u10 10),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3550,(R Z7301 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R (R Z5625 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2602,Z6502,Z2602,Z2602⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z7483 u111 111),(R Z279 u78 78)⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨Z1970,(R Z5758 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2751 117),(R Z6738 u10 10),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7756 u104 104) u111 111),Z546⟩,⟨(R Z1336 u122 122),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨(R u57 Z2949 57),(R Z6943 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4450 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1497,(R (R Z5512 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2365,Z6256,Z2365,Z2365⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7116 u10 10),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,Z7363,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R (R Z4861 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u123 123),Z6554,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R Z7572 u104 104),(R u4 Z339 4)⟩,⟨Z1176,Z5228,Z1176,Z1176⟩,⟨Z2003,Z5793,Z2003,Z2003⟩,⟨(R u117 Z2787 117),(R Z6776 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4178,(R Z7812 u111 111),(R u68 Z592 68)⟩,⟨Z1372,(R Z5379 u106 106),Z1372,Z1372⟩,⟨Z2264,(R Z6078 u104 104),Z2264,Z2264⟩,⟨(R u57 Z3014 57),(R Z7041 u10 10),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z879,Z4512,Z879,Z879⟩,⟨Z1535,(R Z5548 u106 106),Z1535,Z1535⟩,⟨Z2406,Z6309,Z2406,Z2406⟩,⟨Z3359,(R Z7140 u10 10),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3645,Z7419,(R u68 Z174 68)⟩,⟨Z1088,(R Z4888 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z5688,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,(R Z6618 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z387,Z3835,Z7643,Z387⟩,⟨(R (R Z1234 u96 96) u120 120),Z5251,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u56 Z2044 56),Z5835,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2844 117),(R Z6823 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z656,(R Z4274 u106 106),Z656,Z656⟩,⟨(R Z1419 u32 32),Z5424,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2299,(R Z6142 u10 10),Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7065 u10 10) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z913,Z4638,Z913,Z913⟩,⟨(R u79 Z1593 79),(R (R Z5589 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2463,Z6358,Z2463,Z2463⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36536 ok36536)
