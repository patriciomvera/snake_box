import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s40186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 1153035866164822072) (lf 90117)) (node (lf 11611234443) (lf 1135032458745249820) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1135020364117311566) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7010609501709550452748) (lf 1859755) (lf 1859755))) (node (node (lf 112709673787531) (lf 3539327) (lf 1153043563685855302) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 963864884029079596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439695047) (lf 1022413881966198798) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 1153025967741452302) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 6442893317) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 918829987938271278) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 1044959919260631078) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 1153018271965249562) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528357404707) (lf 95663551791132) (lf 55528357404707) (lf 55528357404707)) (node (lf 499761) (lf 126450683084854) (lf 499761) (lf 499761)) (node (lf 843875) (lf 124809335324742) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 1153035864956862502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7674728343549600366652) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 7895990176750040891422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 126450683084890) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 990906276626694156) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 102258473926663) (lf 140753059414120) (lf 113810124955787)) (node (lf 797232803100295312) (lf 7896125292435443646508) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396576851988690042896) (lf 1022418280549646358) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1126035161941164210) (lf 990876590483390486) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2080595991) (lf 9060483162) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860061) (lf 1144009971320176686) (lf 68723570860061) (lf 68723570860061)) (node (lf 12691792317210438467608) (lf 140752723509296) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445881521099197104318) (lf 990899680496353306) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239724199971) (lf 138546787041308) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953940559313576148996) (lf 927843783860142138) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616103) (lf 127558584336488) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 7674692308155511570480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598057) (lf 3506539) (lf 140752253845564) (lf 598057)) (node (lf 130304812884109) (lf 9371783745845017919518) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 139646433427552) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 7010438366023221690382) (lf 17114718439) (lf 17114718439))) (node (node (lf 401425) (lf 8053293061) (lf 401425) (lf 401425)) (node (lf 1515685) (lf 94566053789740) (lf 1515685) (lf 1515685)) (node (lf 14430134467) (lf 1022418280818081818) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 1153022669743390742) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218076303) (lf 774706000279355420) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 963872580610506806) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034719) (lf 1022421581634715708) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293449) (lf 8191147092427720228900) (lf 3293449) (lf 3293449))) (node (node (lf 2751782949) (lf 1026932871938015260) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 102262635233338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1153003977374351372) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 8560172052492199690288) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 1153043563148984382) (lf 9597722763)) (node (lf 97318524510375) (lf 1144001175227203614) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 1022420478901846028) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248886993) (lf 7674638246268285353998) (lf 17248886993) (lf 17248886993))) (node (node (lf 84023517546404981246148614) (lf 86870479028254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639543) (lf 963865983540707374) (lf 8120639543) (lf 8120639543)) (node (lf 52232641372183) (lf 1022425978070679588) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 8560226081394077073430) (lf 2089211) (lf 2089211))) (node (node (lf 237585) (lf 837764092583575580) (lf 237585) (lf 237585)) (node (lf 140200551866543) (lf 1035941170838618166) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 140752723607612) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 990888686185218086) (lf 3293463) (lf 3293463))) (node (node (lf 15637749925) (lf 1035945568885194780) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1135019264605683788) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 990883186882166796) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 7010609525898806263864) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 999920075904106552) (lf 548871)) (node (lf 12550758563) (lf 1144040757645852700) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 117654187360342) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 990895281510252556) (lf 1941613) (lf 1941613))) (node (node (lf 112159850864778) (lf 86863432089605) (lf 1153040265822011472) (lf 112159850864778)) (node (lf 1450033) (lf 94566053494828) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1022421578547707918) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 1153035863346249742) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 102261024309253) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 7896134300734210031662) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 1022420481317765168) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 990893083426488346) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348921001831055364) (lf 95665565057052) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294659) (lf 1135032458745249846) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 124809335406672) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 140752253665318) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3424613) (lf 1153029269363392572) (lf 565253)) (node (lf 103915460059301) (lf 963857187447685150) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1135032458745249882) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 8191327223218675843084) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600770206283894702214) (lf 112159246352412) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 9298077842039919706156) (lf 3959840803) (lf 3959840803)) (node (lf 114912858316945) (lf 1022424877619511318) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 2080563215) (lf 126450683084807) (lf 2080563215) (lf 2080563215)) (node (lf 68723570745373) (lf 1135002771931267118) (lf 68723570745373) (lf 68723570745373)) (node (lf 14564376776) (lf 1022420481854636088) (lf 14564376776) (lf 14564376776)) (node (lf 3162371) (lf 1153035864151556122) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 963872580610506780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543875) (lf 9371873833230728282170) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 140752723886174) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 8560136023695180660784) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646727) (lf 3359091) (lf 990899682912272446) (lf 1646727)) (node (lf 8707709976289488486540) (lf 9371873817837565493278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 9372081021903331885156) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 138546786828295) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1035922479141093420) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728709) (lf 1022435873004388378) (lf 1728709) (lf 1728709)) (node (lf 66528306077785) (lf 8191201127926667378710) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122608365592727) (lf 918821190502694940) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341871) (lf 102262634922038) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701903) (lf 1022425979681292348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 7010609514903689986084) (lf 3244301) (lf 3244301))) (node (node (lf 3288670245) (lf 1144026463994478620) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 1135009369001230394) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282128667113555558440) (lf 7674539165976971395084) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 990906279042613296) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403045515) (lf 3391869) (lf 8560226106682844512324) (lf 10403045515)) (node (lf 97318524477583) (lf 9372080983420424912926) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 1022431474018287628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153052362330144976) (lf 6936804512115580141582) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117658348609670) (lf 1035914784774340638) (lf 117658348609670) (lf 117658348609670)) (node (lf 1515688) (lf 95665565122606) (lf 1515688) (lf 1515688)) (node (lf 103367511432038389123694614) (lf 1022439172210409508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 999920073622405142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 794641) (lf 94564040146972) (lf 794641) (lf 794641)) (node (lf 139650796044462) (lf 117653784674358) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699514015) (lf 1022431477373730878) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244315) (lf 8191183122324250886182) (lf 3244315) (lf 3244315))) (node (node (lf 8560118009301034123428) (lf 6443188252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 7010555458514021908492) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 8191201146618365050936) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 1153043562746331192) (lf 286739)) (node (lf 33538393350181) (lf 774706000950558750) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996995) (lf 1035945568885276758) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 7969849200743446724620) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 94567060045852) (lf 1153043564356943952) (lf 1171471)) (node (lf 11215841098488869093392) (lf 7600896322462261133356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297806) (lf 1022435872199081998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023635) (lf 999920073085534222) (lf 2023635) (lf 2023635))) (node (node (lf 12483543195) (lf 113258758094926) (lf 12483543195) (lf 12483543195)) (node (lf 9224218816401005428890) (lf 963865983809404974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076770979996205891734) (lf 1022425978875985968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358887647) (lf 7674692296060883664922) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369281699) (lf 112155286749212) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 1144040757645852726) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 140754334384208) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 7010591507102250238000) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3424615) (lf 990906279847919676) (lf 319495)) (node (lf 97318390243469) (lf 1134993975837900830) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1035953265466703968) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 140752253452300) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 9060433948) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371873825534146887724) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 124809334931478) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 990888685111476246) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596047) (lf 138547525812320) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021037) (lf 9371972905825460846638) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696388194831515674) (lf 1022431476971077688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 1044956070164627482) (lf 3416479) (lf 3416479))) (node (node (lf 127004935774371) (lf 1035930175722176540) (lf 127004935774371) (lf 127004935774371)) (node (lf 15369609413) (lf 963872582892437562) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288167) (lf 7674485122781442850828) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 7674701315354766327856) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109962438246534) (lf 3506547) (lf 8191291221909447508030) (lf 109962438246534)) (node (lf 34637904994343) (lf 9371909846634584522782) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1022395190134030348) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248936145) (lf 8191048001141289992206) (lf 17248936145) (lf 17248936145))) (node (node (lf 936845489248256140) (lf 139647037456412) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638307581975) (lf 9371972904725949218860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810629) (lf 1044959918455324698) (lf 1810629) (lf 1810629)) (node (lf 13872496543863466033208) (lf 990896381692985366) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581552459926) (lf 86867861291036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705591) (lf 963882476215304246) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1022435875286089788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 1153029267752779812) (lf 3244303) (lf 3244303))) (node (node (lf 7046832169) (lf 1026933971449659420) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 927853681478058060) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257833) (lf 1153006176397639692) (lf 15638257833) (lf 15638257833)) (node (lf 3293509) (lf 990910677089189936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624369291) (lf 3506557) (lf 999920076709412932) (lf 13624369291)) (node (lf 131403519221903) (lf 783720899202629676) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 1022439170599796748) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153052362061512880) (lf 7010609502809062080526) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 466969) (lf 94564442800135) (lf 466969) (lf 466969)) (node (lf 94905178124558541550665770) (lf 7600896323561772761134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 1022418281623388198) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224653533) (lf 990882088310046746) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 94566053412892) (lf 11208532131) (lf 11208532131)) (node (lf 4228358201) (lf 1135024762163740726) (lf 4228358201) (lf 4228358201)) (node (lf 139652943691934) (lf 1022431477776384068) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211553) (lf 7969840207837843128358) (lf 3211553) (lf 3211553))) (node (node (lf 3959791659) (lf 138546787336220) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 9371909873022863589454) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 8191147079233580695564) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 8191210153817619808312) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 990896384243122236) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 774706005379743774) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 1026938370838528086) (lf 6107521035) (lf 6107521035)) (node (lf 2072813) (lf 7969876222341210996748) (lf 2072813) (lf 2072813))) (node (node (lf 96217938927759) (lf 3624108037) (lf 140752254074968) (lf 96217938927759)) (node (lf 11879702697) (lf 8486340038001930223660) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412365) (lf 140752723230734) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 6125012669280108625942) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 1026938371845161046) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 9371909855430677545006) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348809) (lf 138003474677808) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310257855) (lf 1153024869035114522) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1026915284316102818) (lf 6442893340) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 918836585008037946) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 140752723837016) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178801) (lf 8191183127821809025072) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3359083) (lf 8191327249606954909756) (lf 1368199)) (node (lf 130304007577741) (lf 837756398149779486) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 126451891093600) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958119) (lf 6124994650483552600078) (lf 1958119) (lf 1958119))) (node (node (lf 5435957263) (lf 125351036682247) (lf 5435957263) (lf 5435957263)) (node (lf 1548467) (lf 963864886311043116) (lf 1548467) (lf 1548467)) (node (lf 6107586627) (lf 140754333909014) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 7010591492808599076886) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421577519247) (lf 1035953267681312868) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 1135002771931463726) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 1044959920468590648) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 990883188492779556) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 927853678659469340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 1135009369000984634) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 7010438364923710062604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277117) (lf 1153025970023153712) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2885787659) (lf 3408249) (lf 8560262132181328658494) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 1026907583170740254) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 1022408384273760268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709681) (lf 8191102044336818536462) (lf 15906709681) (lf 15906709681))) (node (node (lf 1237015) (lf 837756401169678366) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1135001672419835948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 1022413883442593828) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 990900779739562006) (lf 1040507) (lf 1040507))) (node (node (lf 6509813789) (lf 1134993975837704220) (lf 6509813789) (lf 6509813789)) (node (lf 69823216672799) (lf 1135019264605519926) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451359) (lf 999902478013808700) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 140752253648932) (lf 3162391) (lf 3162391))) (node (node (lf 12416524455) (lf 1144027563506122780) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 112158239834188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 8191093036038052151308) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 140752253747248) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 8191327255104513048646) (lf 42334217805837)) (node (lf 131403384938639) (lf 9371729710346070769708) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 1022399588314824718) (lf 131405666967751) (lf 131405666967751)) (node (lf 958563) (lf 1153024868229808142) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 837765192095219719) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124557991190806554) (lf 8486340039101441851438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 1022424878693253158) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 6789194537325686030362) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013854883) (lf 837765192095219740) (lf 12013854883) (lf 12013854883)) (node (lf 516153) (lf 8053801014) (lf 516153) (lf 516153)) (node (lf 6510338129) (lf 1044959921273897028) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 8191210143922015158310) (lf 3178789) (lf 3178789))) (node (node (lf 3959775243) (lf 8053850140) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 1144027563506221134) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7231952416195958210572) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 8191246182614638837816) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 990910677626060856) (lf 155653)) (node (lf 11745452195) (lf 1144039658134208540) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1144027563506270286) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 7231970430594467725324) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 9060483077) (lf 1153049061244076102) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 94564040228908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 1022418280012775438) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 1153030365788028942) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 9060483126) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 918829989548884014) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068487) (lf 140752723427366) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544902529086) (lf 6936804518712649908250) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357437477) (lf 95663954444316) (lf 55528357437477) (lf 55528357437477)) (node (lf 466993) (lf 8053850166) (lf 466993) (lf 466993)) (node (lf 811075) (lf 1022439174492110918) (lf 811075) (lf 811075)) (node (lf 3227943) (lf 990910676418101286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106663500660870) (lf 3514795) (lf 7969876248729490063420) (lf 106663500660870)) (node (lf 97318390292645) (lf 783713203023888414) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 8053850202) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 8560226075896518934540) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198697611) (lf 102263641554972) (lf 1153049062854688862) (lf 113811198697611)) (node (lf 1466419) (lf 918828888023990316) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 846759199962005526) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599349) (lf 8191048005539336503318) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080595983) (lf 139647037456474) (lf 2080595983) (lf 2080595983)) (node (lf 4094009373) (lf 1026916379263762478) (lf 4094009373) (lf 4094009373)) (node (lf 12691900403601495359512) (lf 140749300523056) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9408965512754617893054) (lf 990900780007997466) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628003266595) (lf 139646432886812) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940561512800755716) (lf 927843784262795322) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 17181728988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7969840213335401267248) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 8560289152679581302844) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 918821191845249054) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1144052852273938528) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 7231799294908138962958) (lf 16040911055) (lf 16040911055))) (node (node (lf 663569) (lf 8053293063) (lf 663569) (lf 663569)) (node (lf 1548453) (lf 1135001672419590188) (lf 1548453) (lf 1548453)) (node (lf 1777875) (lf 846761398985261082) (lf 1777875) (lf 1777875)) (node (lf 16577781975) (lf 7010609507207108591638) (lf 16577781975) (lf 16577781975))) (node (node (lf 122608365592731) (lf 783713199668314140) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228309023) (lf 102260621656118) (lf 4228309023) (lf 4228309023)) (node (lf 53332690001999) (lf 882808887701962812) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 1153018272636338212) (lf 3326217) (lf 3326217))) (node (node (lf 3288670247) (lf 1035940071326973980) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1135009369001033786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 6493947545257412608012) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473729) (lf 1153029268558086192) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 990900782826569796) (lf 10403029131)) (node (lf 105015240155307) (lf 8486529181489698734110) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 1022421578413490188) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248886961) (lf 990888684574605326) (lf 17248886961) (lf 17248886961))) (node (node (lf 84023517546408279848181766) (lf 86867861291013) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279136281) (lf 95663551856686) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151174) (lf 1022431475628900388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 1153035863883120662) (lf 2056379) (lf 2056379))) (node (node (lf 6509797393) (lf 918828887084204060) (lf 6509797393) (lf 6509797393)) (node (lf 140200551866527) (lf 113257751363638) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579599) (lf 140754334220348) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326231) (lf 8560081975002093977638) (lf 3326231) (lf 3326231))) (node (node (lf 12416589993) (lf 117655797940252) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1144026463994642508) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1153012773467504652) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 7674692312553558081592) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 1044956072177893432) (lf 155659)) (node (lf 12550758539) (lf 138546787581980) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 117655797973078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 8191201122429109239820) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401546) (lf 86863432089607) (lf 999920077514719312) (lf 918828891648401546)) (node (lf 3288719405) (lf 1135001672419295276) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 1022424877082640398) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 990910674807488526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776331) (lf 102261024309255) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 927837186790375470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061571270) (lf 855780692867924016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953199) (lf 8191183115727181119514) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348923201055662084) (lf 1135002771930857500) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5033746499) (lf 1144039658134208566) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1022439175163199568) (lf 1859779) (lf 1859779)) (node (lf 3391789) (lf 8560289140584953397286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3457381) (lf 990900782289698876) (lf 1105927)) (node (lf 95119232770189) (lf 86867458834462) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1135033558256894042) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1153040261258608652) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 113254932381701) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 9371864818334892130348) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 1022425977131155478) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 990883187553255446) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 126452897726560) (lf 4228112407) (lf 4228112407)) (node (lf 11658900734477227884572) (lf 1144009971320225838) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12765696389844703002698) (lf 1022421581366280248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 990910675612794906) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 102260621656092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 963872580879171642) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 140754334498910) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309881) (lf 1153024870511509552) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3391859) (lf 8191246185913173721150) (lf 1384593)) (node (lf 8707709974640019669132) (lf 963857187716382750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1135033558257041510) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 1153003977508569102) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 138547525812252) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 94566053838892) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 124809334964250) (lf 14832836805) (lf 14832836805)) (node (lf 66527500640313) (lf 1153024868766679062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122608365592719) (lf 927828389891653660) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 1135009369000722486) (lf 8523341855) (lf 8523341855)) (node (lf 53332689936415) (lf 936852083230507068) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260685) (lf 7969840206738331500580) (lf 3260685) (lf 3260685))) (node (node (lf 3825541157) (lf 963883575726948380) (lf 3825541157) (lf 3825541157)) (node (lf 127007486189767) (lf 1144016568390189114) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757233557544) (lf 7969687071156861091852) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3195205) (lf 8191291214212866113584) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 1153035866970128452) (lf 11476787339)) (node (lf 131403519221927) (lf 783720896786710572) (lf 131403519221927) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 1022435872064864268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153052362330144944) (lf 7010591488410552565774) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 204823) (lf 86870479274014) (lf 204823) (lf 204823)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 1044959919126413348) (lf 122610110882003) (lf 122610110882003)) (node (lf 1711436586065756220) (lf 140752253534230) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10625756948515482959888) (lf 94564442800156) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 139650796044446) (lf 117654187327542) (lf 139650796044446) (lf 139650796044446)) (node (lf 139652943757518) (lf 124809335259198) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277083) (lf 8560118003799113007142) (lf 3277083) (lf 3277083))) (node (node (lf 1400875) (lf 125351037190172) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 963883575995449422) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 1153024871048380472) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 7231979464182001549372) (lf 548883)) (node (lf 26941055082509) (lf 6862963501421172195358) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 117655798022230) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 990896381021896716) (lf 8389500973) (lf 8389500973))) (node (node (lf 81604190059559036492267526) (lf 95660598853637) (lf 1153049061915164752) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 7896044227642150830124) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092566125265038) (lf 124809334865934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023603) (lf 140752253468686) (lf 2023603) (lf 2023603))) (node (node (lf 12483518602) (lf 113258758144078) (lf 12483518602) (lf 12483518602)) (node (lf 9224227823600260169882) (lf 963865984212058158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061472918) (lf 1022431476434206768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887615) (lf 7969840201240773361690) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11611218085) (lf 113254932594716) (lf 11611218085) (lf 11611218085)) (node (lf 14161600707) (lf 138546787582006) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 124809335472216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 7674674293757002055728) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3457383) (lf 8191291220809935880252) (lf 581639)) (node (lf 130304007577765) (lf 1144001175226859550) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 125352379449440) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 1153043559793541132) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 6442680327) (lf 1140973581) (lf 1140973581)) (node (lf 12416606373) (lf 963864884297777196) (lf 12416606373) (lf 12416606373)) (node (lf 941365585509941392) (lf 1022439171270885398) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 8191147084731138834454) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 139646433230853) (lf 6375858207) (lf 6375858207)) (node (lf 16980091053) (lf 1035923579860729902) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825607806998102042) (lf 1022435875017654328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 140752253567002) (lf 3514795) (lf 3514795))) (node (node (lf 127005338427555) (lf 102262634922012) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649893058) (lf 9298122885732774887482) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608413863) (lf 7969633027961332547596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 7969849220534656024624) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3539315) (lf 1153035866567475262) (lf 1138699)) (node (lf 26941189316623) (lf 86867861782558) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1022399588180606988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936113) (lf 1153006176531857422) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812127763) (lf 774706006386376734) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 1035922480349102124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960776290500) (lf 140752723329050) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496543862660726840) (lf 8191210135125922136086) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 999903581552459918) (lf 1026907583170199580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705583) (lf 112156226453558) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938719) (lf 120958896332860) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260687) (lf 1153035864822644772) (lf 3260687) (lf 3260687))) (node (node (lf 7046897705) (lf 1035941170838618140) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 963882476886474828) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 7231862344203410636812) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 8191327243009885143088) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7453250302387237781643) (lf 3539325) (lf 140752253911108) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 783720899605282860) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945547) (lf 1044959917515800588) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153051262549885104) (lf 7969840194643703595022) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 729113) (lf 94567060471852) (lf 729113) (lf 729113)) (node (lf 94905178124558541550665754) (lf 7896044228741662457902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653084887) (lf 846767996055027750) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224653501) (lf 7010510430214329516058) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476967587) (lf 1135001672419213340) (lf 11476967587) (lf 11476967587)) (node (lf 4228358193) (lf 6443188278) (lf 4228358193) (lf 4228358193)) (node (lf 1144036915261587614) (lf 1022435875822960708) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244321) (lf 990895283255083046) (lf 3244321) (lf 3244321))) (node (node (lf 3020251147) (lf 139646433181724) (lf 3020251147) (lf 3020251147)) (node (lf 7047094345) (lf 113256140849230) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1153018271025725452) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 1153025970560024632) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 8191210156016643063868) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 9371720695450234617886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1135024762164019286) (lf 13893214411) (lf 13893214411)) (node (lf 1941709) (lf 990899679556829196) (lf 1941709) (lf 1941709))) (node (node (lf 113810124972175) (lf 3624108039) (lf 1153043564893814872) (lf 113810124972175)) (node (lf 11879702673) (lf 837764096744439852) (lf 11879702673) (lf 11879702673)) (node (lf 44535523155985) (lf 140754333843470) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859795) (lf 6936669408524805292054) (lf 1859795) (lf 1859795))) (node (node (lf 4093878285) (lf 1035945571099918422) (lf 4093878285) (lf 4093878285)) (node (lf 8389107771) (lf 95663954804782) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769431) (lf 1022439173015715888) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445881521099734106334) (lf 990896381961420826) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 125351036895260) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 918836586618650682) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062977070778040484) (lf 140754334449752) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244337) (lf 8560118009296671146032) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1153040264479834172) (lf 1630343)) (node (lf 103915460010125) (lf 837756398552432670) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1135033558256894048) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 6493929531958414721038) (lf 2089199) (lf 2089199))) (node (node (lf 139277) (lf 125353386082332) (lf 139277) (lf 139277)) (node (lf 1466533) (lf 9298122878036193493036) (lf 1466533) (lf 1466533)) (node (lf 6107586579) (lf 1022407285701640218) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 7969822184643240591382) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014032031895) (lf 1144039658134208519) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 1144009971320422446) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 140752723574840) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))) (node (node (lf 1035923583082487942) (lf 963882476215304220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834057990211) (lf 1144016568389943354) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 7969669056758351577100) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244351) (lf 7674728336952530599984) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1812062219) (lf 3424633) (lf 1153040264614051902) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1035914782559698974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1022413881831981068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919761) (lf 1153012773601722382) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832447049751) (lf 918821194462494750) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1144008871808794668) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1022418281489170468) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 8191246163922941165590) (lf 1007707) (lf 1007707))) (node (node (lf 253969) (lf 1144001175226662940) (lf 253969) (lf 253969)) (node (lf 69823216607263) (lf 1144026463994478646) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418639) (lf 1044938474623098940) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 1153049058962374692) (lf 3211543) (lf 3211543))) (node (node (lf 15637749927) (lf 117653784674332) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 1026932871938179148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1153011673955860492) (lf 893027) (lf 893027)) (node (lf 3260743) (lf 8560289146082511536176) (lf 3260743) (lf 3260743)))) (node (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 1153040265150922822) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 837764092583657516) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1022401787338113038) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 7969849201842958352398) (lf 958547) (lf 958547))) (node (node (lf 50029859676187) (lf 95666572099630) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559987) (lf 837765196256067630) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804250415255) (lf 1022425978204897318) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 6936768489915630878746) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013887651) (lf 918829986595848220) (lf 12013887651) (lf 12013887651)) (node (lf 516145) (lf 138546787336246) (lf 516145) (lf 516145)) (node (lf 6510288977) (lf 140752723673156) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 1153025969352065062) (lf 3195173) (lf 3195173))) (node (node (lf 11745468587) (lf 138546787385372) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1026933971449806926) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7969822179145682452492) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 7969930289725995352120) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 8191327247407931654200) (lf 548869)) (node (lf 12550791339) (lf 126451891093532) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 1135020364117508174) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 7674692288364302270476) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 125353386082309) (lf 990910679236673616) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 94564442882092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 846754801915494414) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 7969930266636251168782) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 138547525812278) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 9298077843139431333934) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 1022418282294476848) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902398014) (lf 7010591495007622332442) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773096719422698307588) (lf 1026916379263352860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1441185969646010416) (lf 138546787385398) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811043) (lf 1044959921408114758) (lf 811043) (lf 811043)) (node (lf 3260711) (lf 8191327237512327004198) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3375461) (lf 990899682778054716) (lf 106501)) (node (lf 103915728511147) (lf 9371729702649489375262) (lf 103915728511147) (lf 103915728511147)) (node (lf 927853687049044106) (lf 138546787385434) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484301) (lf 1153035863212032012) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 112155286536197) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959873587) (lf 918828888426643500) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632368042000) (lf 1022420479572934678) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121131109) (lf 1153006177068728342) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228112411) (lf 125351037239301) (lf 4228112411) (lf 4228112411)) (node (lf 8389107757) (lf 1035923578652721198) (lf 8389107757) (lf 8389107757)) (node (lf 12691900407449987383320) (lf 140754334122032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249067261) (lf 990906277566218266) (lf 17249067261) (lf 17249067261))) (node (node (lf 56628540137507) (lf 918836583665713180) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758931139) (lf 927843785873408058) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 17181925596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 990895283926171696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1153043563014766652) (lf 1187975)) (node (lf 8707709976289488486564) (lf 927828390697353246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7305586271203111387150) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 9060679708) (lf 9731956877) (lf 9731956877)) (node (lf 103366442500260) (lf 1144008871808548908) (lf 103366442500260) (lf 103366442500260)) (node (lf 14832787653) (lf 1022420479841370138) (lf 14832787653) (lf 14832787653)) (node (lf 139654554501334) (lf 7969840199041750106134) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 105014031999119) (lf 86865042718748) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 102261024309302) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701911) (lf 1022424880169648188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 7969822192339821985828) (lf 3178765) (lf 3178765))) (node (node (lf 3825541159) (lf 112158239719452) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1144016568389992506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 6789095450437302304780) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522881) (lf 1153030368069730352) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476770955) (lf 3219847) (lf 1153030369411907652) (lf 11476770955)) (node (lf 97318524510351) (lf 9371981904228622581790) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 1022424876948422668) (lf 52232238784527) (lf 52232238784527)) (node (lf 15638077617) (lf 8191147080333092323342) (lf 15638077617) (lf 15638077617))) (node (node (lf 10604437638) (lf 86870479077406) (lf 10604437638) (lf 10604437638)) (node (lf 8120639529) (lf 95663954509870) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 1022435873675477028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 990910675344359446) (lf 2072701) (lf 2072701))) (node (node (lf 794653) (lf 927836086473162780) (lf 794653) (lf 794653)) (node (lf 140200551768223) (lf 1135020364117164086) (lf 140200551768223) (lf 140200551768223)) (node (lf 122609976598687) (lf 1022424880303865918) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162395) (lf 1153018272770555942) (lf 3162395) (lf 3162395))) (node (node (lf 15637815465) (lf 1135024762163740700) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1035940072535146572) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 6789194529629104635916) (lf 909387) (lf 909387)) (node (lf 3359055) (lf 7969840217733447778360) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 140752253812792) (lf 286731)) (node (lf 6862972516324592599178) (lf 139646433427484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1144031961552732246) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 8560136003903971360780) (lf 7315693645) (lf 7315693645))) (node (node (lf 112161729912970) (lf 86870478536732) (lf 1044956073788506192) (lf 112161729912970)) (node (lf 3288703017) (lf 1144008871808253996) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 1022425976594284558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 8191327224318187470862) (lf 2056439) (lf 2056439))) (node (node (lf 102265185853578) (lf 112159246516300) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150620029082) (lf 927837187193028654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191327264458147414166) (lf 1022421580829409328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358953183) (lf 1153022670011826202) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11342749859) (lf 1144009971319816220) (lf 11342749859) (lf 11342749859)) (node (lf 13356277955) (lf 126451891093558) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1044959922079203408) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 1153043561538371622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3359079) (lf 1153030368875036732) (lf 122887)) (node (lf 103915460059277) (lf 86867861487646) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 138546787582042) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 999920072951316492) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574581174406) (lf 113258757996572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1532083) (lf 927836087681400876) (lf 1532083) (lf 1532083)) (node (lf 14027448465) (lf 1022431474689376278) (lf 14027448465) (lf 14027448465)) (node (lf 8121147495) (lf 1153012774138593302) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 9060679776) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 8486529190285791756334) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002650) (lf 1022424879901212728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 1153040262198132762) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 102261024309276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 963872581281824826) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 140753059471464) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7231979457584931782704) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3424627) (lf 7969930293024530235454) (lf 1646737)) (node (lf 8707709976289488437388) (lf 963857188119035934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1144040757646000230) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 7010456380421731205134) (lf 17248936169) (lf 17248936169))) (node (node (lf 14026940557) (lf 139646432673797) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 1135001672419639340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810649) (lf 138003474497562) (lf 1810649) (lf 1810649)) (node (lf 13872496543863466164312) (lf 7674701301061115166742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 855771350710796430) (lf 963857187447488540) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148527) (lf 1144016568389681206) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701855) (lf 1022431477239513148) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 8191201135623248773156) (lf 3162383) (lf 3162383))) (node (node (lf 7046766629) (lf 113255738097692) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 9372080998813587701818) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 990876589812301836) (lf 15638257893) (lf 15638257893)) (node (lf 3227973) (lf 8560226095687728234544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 8560262135479863541828) (lf 13624270987)) (node (lf 105015240155279) (lf 6862972516317008347180) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 124809334849548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986469257216176) (lf 8191183109130111352846) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3825410071) (lf 1144001175831429150) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 1144009971319881774) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441748167) (lf 140752723410980) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690684) (lf 8560289131788860375062) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1335331) (lf 1026915279751708700) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 1035945568885194806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122609909481630) (lf 138003474792510) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490077) (lf 1153022670817132582) (lf 3490077) (lf 3490077))) (node (node (lf 3154485291) (lf 126450683035676) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 963883576398102606) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 7969786150348663422988) (lf 614443) (lf 614443)) (node (lf 3178833) (lf 7969849224932702535736) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7674701321951836094524) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 774706003366477854) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 1135024762163822678) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 8191210129628363997196) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370651179753903570950) (lf 95660598853639) (lf 999920078051590232) (lf 81605370651179753903570950)) (node (lf 97318524526737) (lf 837764094731173932) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092016033906830) (lf 1022439170734014478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056419) (lf 8560289127390813863950) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 1144027564110495822) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 963865985822670894) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1022435874480783408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358756543) (lf 990895282449776666) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15369314469) (lf 117653515976732) (lf 15369314469) (lf 15369314469)) (node (lf 14161633475) (lf 139646433427510) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1022439175700070488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 7969822198936891752496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3539303) (lf 1153035866433257532) (lf 1171591)) (node (lf 103915728511117) (lf 7600896314765679738910) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 1135032458745249888) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 1153049057351761932) (lf 8523735087) (lf 8523735087))) (node (node (lf 139279) (lf 9060483100) (lf 139279) (lf 139279)) (node (lf 1515699) (lf 963864884700430380) (lf 1515699) (lf 1515699)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044242358287) (lf 139646433230855) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 9298194936729743179822) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353229) (lf 124809335210040) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1153043560733065242) (lf 3547567) (lf 3547567))) (node (node (lf 783718705347707014) (lf 1135009369000722460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 102261024571450) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1152999579327774732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 990896383437815856) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 990910678028714046) (lf 1006739467)) (node (lf 34637904994319) (lf 1134993975838195742) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1022401787203895308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 6936723447322287325198) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422740499) (lf 783713205641134110) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 9298194935630231552044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 140754333941786) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 1153025968278323222) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 999903581552427150) (lf 1035914782559158300) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705567) (lf 112156629106742) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 124809335242812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 999920074561929252) (lf 3293455) (lf 3293455))) (node (node (lf 11342766245) (lf 113257751363612) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 963882478497087564) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 7969732107153134878732) (lf 15638241449) (lf 15638241449)) (node (lf 3162439) (lf 1153040263674527792) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1153035867104346182) (lf 1155085)) (node (lf 105015105904783) (lf 783720901215895596) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 140752723214348) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 990895281644470286) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 95666571755566) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 837765194242801710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881943) (lf 1022420480646676518) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224522429) (lf 990883187821690906) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013838499) (lf 1144008871808172060) (lf 12013838499) (lf 12013838499)) (node (lf 516157) (lf 125351037190198) (lf 516157) (lf 516157)) (node (lf 53332690018385) (lf 124809335308356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 1153024869840420902) (lf 3277089) (lf 3277089))) (node (node (lf 3959808043) (lf 125351037239324) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 113257751461966) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 6936804511016068513804) (lf 1941707) (lf 1941707)) (node (lf 3342673) (lf 7969885253729721565240) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 8560145037491505184828) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 783713200205316126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1144031961552978006) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 8560172032700990390284) (lf 1941677) (lf 1941677))) (node (node (lf 113811198713999) (lf 9060139036) (lf 1044957174105440350) (lf 113811198713999)) (node (lf 11879686313) (lf 9297996777246626889772) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412361) (lf 1022401787874983958) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 1279055281468424204) (lf 117656804851798) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 33539064438813) (lf 95665565417518) (lf 33539064438813) (lf 33539064438813)) (node (lf 66526963769417) (lf 1044959919931719728) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099734106302) (lf 8191210137324945391642) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30239724216359) (lf 126450682740764) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953832472922519257092) (lf 9298077849736501100602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062975421309026468) (lf 124809469722718) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260721) (lf 1153022671488221232) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3441003) (lf 999920076172542012) (lf 598033)) (node (lf 130304812884133) (lf 837756400163045406) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1144040757645852768) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 6789077437138304417806) (lf 1958095) (lf 1958095))) (node (node (lf 3288473613) (lf 126450682527749) (lf 3288473613) (lf 3288473613)) (node (lf 12685090981) (lf 9371909854331165917228) (lf 12685090981) (lf 12685090981)) (node (lf 1761491) (lf 1022408385213284378) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 990893083158052886) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218076311) (lf 1144040758250029158) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 9372080992216517935150) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034767) (lf 140754334187576) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 7969786163542802956324) (lf 3227913) (lf 3227913))) (node (node (lf 1035923583015338118) (lf 112156226453532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 1026922976333529146) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 990874390789013516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3449251) (lf 999920076306759742) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 86869472444446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1022418279878557708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919729) (lf 6936768483318561112078) (lf 17248919729) (lf 17248919729))) (node (node (lf 84022336846697872777953286) (lf 927828393717252126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655849) (lf 837765192095285294) (lf 3825655849) (lf 3825655849)) (node (lf 52232775720983) (lf 1022420480512458788) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 990906277297782806) (lf 1007675) (lf 1007675))) (node (node (lf 794655) (lf 783720896249823260) (lf 794655) (lf 794655)) (node (lf 96114251522628260181950494) (lf 113255738097718) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418591) (lf 1044959920737026108) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927))) (node (node (lf 11879653541) (lf 117654187327516) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 1035940071327137868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 7010510422517748121612) (lf 1007725) (lf 1007725)) (node (lf 3342663) (lf 1153043562209460272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 999920076843630662) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 918828887084285996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 1022407284896333838) (lf 122609573945487) (lf 122609573945487)) (node (lf 958515) (lf 990896381156114446) (lf 958515) (lf 958515))) (node (node (lf 32437539397651) (lf 1035923578652311559) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559979) (lf 9297996778346138517550) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 1022435873809694758) (lf 122609976631495) (lf 122609976631495)) (node (lf 1139548160517701820) (lf 7010555466210603302938) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8338730055520019054755) (lf 927837185984806940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 139646433181750) (lf 4094107697) (lf 4094107697)) (node (lf 1585320401457315920) (lf 1022431477910601798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 990899681301659686) (lf 3227941) (lf 3227941))) (node (node (lf 11611234467) (lf 139646433230876) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1035941170838765646) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 990893082486964236) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 990906279579484216) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 1153040264211398712) (lf 90119)) (node (lf 11745452171) (lf 1135033558256893980) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1144027563506466894) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 7969840193544191967244) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 94567664820362) (lf 126452897726469) (lf 8560262142076933308496) (lf 94567664820362)) (node (lf 8781505959233624260750) (lf 1035922479140749356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 1022420479036063758) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 990906276760911886) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 139647037456438) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 9371864819434403758126) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 846773493613166640) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544365527102) (lf 7969822186842263846938) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 1035923578652311580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 139646433230902) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 999920074696146982) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3391845) (lf 8191237177614407335996) (lf 303109)) (node (lf 97318390292621) (lf 837756396002263070) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 139646433230938) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 990910674673270796) (lf 16980484269) (lf 16980484269))) (node (node (lf 6420178585566483398790) (lf 112155286536199) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691405347) (lf 918828890037256236) (lf 3691405347) (lf 3691405347)) (node (lf 14027448525) (lf 1022421579084578838) (lf 14027448525) (lf 14027448525)) (node (lf 8389566565) (lf 6936723451720333836310) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375596059) (lf 126450683084805) (lf 6375596059) (lf 6375596059)) (node (lf 8389107741) (lf 95665565466670) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 846777891659677752) (lf 14564384969) (lf 14564384969)) (node (lf 17249059068) (lf 8191291202118238208026) (lf 17249059068) (lf 17249059068))) (node (node (lf 56628540203047) (lf 927843783054671900) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 9298086856935755857978) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1044959923018727518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 8191201142220318539824) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3482023) (lf 1153049060572987452) (lf 1384583)) (node (lf 8707655931444491223180) (lf 927828391100006430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 1144039658134372452) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718415) (lf 990874390923231246) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 138546786828293) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796951) (lf 1026915279752134700) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 1022424877887946778) (lf 1810643) (lf 1810643)) (node (lf 66528440164409) (lf 990895282181341206) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 122606218043535) (lf 837756396002066460) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 1026922976333217846) (lf 4228243487) (lf 4228243487)) (node (lf 53332690001951) (lf 891816086956720188) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 990893084097576996) (lf 3195149) (lf 3195149))) (node (node (lf 7046766631) (lf 1135019264605519900) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497987) (lf 9371972912422530613306) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738601) (lf 6936669403027247153164) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3375485) (lf 7969930296323065118788) (lf 13624254603)) (node (lf 105015240155303) (lf 1144001175227400222) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 1022425976460066828) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248690353) (lf 1153018271159943182) (lf 17248690353) (lf 17248690353))) (node (node (lf 14362534022) (lf 1026907585519583262) (lf 14362534022) (lf 14362534022)) (node (lf 11511308765289750265880) (lf 1035923578652377134) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511405016791359471638) (lf 124809335046180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756268) (lf 8191327228716233981974) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 794649) (lf 963864884028997660) (lf 794649) (lf 794649)) (node (lf 105015844126878) (lf 1144027563506122806) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202699579551) (lf 1022425979815510078) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195163) (lf 6936804525309719674918) (lf 3195163) (lf 3195163))) (node (node (lf 15637881001) (lf 1144031961552699420) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 1135019264605880396) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 6936768482219049484300) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 990895284463042616) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 8560289150480558047288) (lf 548875)) (node (lf 1417261) (lf 1144052852273938460) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1026938369496318038) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1153024868095590412) (lf 7315693613) (lf 7315693613))) (node (node (lf 112161729937549) (lf 94560953008133) (lf 140752254009424) (lf 112161729937549)) (node (lf 3288702993) (lf 7527109346167288709164) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 1022431474152505358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 1153040261392826382) (lf 2023651) (lf 2023651))) (node (node (lf 10604470410) (lf 963883579015348302) (lf 10604470410) (lf 10604470410)) (node (lf 9224227824150619963546) (lf 9371873826633658515502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571222) (lf 1022424879364341808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953151) (lf 7010609509406131847194) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11611185315) (lf 102258474139676) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1135033558256894006) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 140752723771472) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 6936804530807277813808) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3408231) (lf 7969930291925018607676) (lf 188423)) (node (lf 103915728511141) (lf 86869472100382) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 139646433427546) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 1044956069225103372) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574514024582) (lf 117656804573212) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 927836089292013612) (lf 1466531) (lf 1466531)) (node (lf 14027432137) (lf 1022435872735952918) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 6936768487716607623190) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112399) (lf 138546787385349) (lf 4228112399) (lf 4228112399)) (node (lf 16980091067) (lf 9298185929530488422446) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844702937114) (lf 1022425979412856888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326211) (lf 999920073890840602) (lf 3326211) (lf 3326211))) (node (node (lf 96218610196643) (lf 1026922976333217820) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369576645) (lf 8412679170193105797178) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288199) (lf 6493893502061884063756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 7305766433879904206896) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 3473779) (lf 990906279982137406) (lf 1646761)) (node (lf 1433647) (lf 963857189729648670) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9372081023002843512934) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927409) (lf 990876589946519566) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027202705) (lf 139646432673799) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1144008871808598060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777861) (lf 1022439171539320858) (lf 1777861) (lf 1777861)) (node (lf 13872496543863466164280) (lf 7969849206241004863510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999886538786652302) (lf 86867458637852) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148511) (lf 927853678659469366) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938767) (lf 972880880249536572) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 1153024869706203172) (lf 3211535) (lf 3211535))) (node (node (lf 3825606697) (lf 113256140750876) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 927853679867445324) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257865) (lf 8191048000041778364428) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 1153035865627951152) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476885643) (lf 3473789) (lf 1153040265016705092) (lf 11476885643)) (node (lf 131404458762415) (lf 7895990184446622285868) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 138003474382860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153052362329948336) (lf 1153022669206519822) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 5972893719) (lf 94564442800133) (lf 5972893719) (lf 5972893719)) (node (lf 32439015923739) (lf 7527109347266800336942) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748119) (lf 1022413883576811558) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 1153043560464629782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2617548835) (lf 1035922479140667420) (lf 2617548835) (lf 2617548835)) (node (lf 139650795946142) (lf 117655797940278) (lf 139650795946142) (lf 139650795946142)) (node (lf 139652943757470) (lf 1022425980218163268) (lf 139652943757470) (lf 139652943757470)) (node (lf 3178785) (lf 7010609516003201613862) (lf 3178785) (lf 3178785))) (node (node (lf 3020251171) (lf 8053800988) (lf 3020251171) (lf 3020251171)) (node (lf 7047028805) (lf 963883578008715342) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 990888684440387596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 990896383974686776) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 7969849227131725791292) (lf 1138823)) (node (lf 33538124849165) (lf 774706003769131038) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 1144031961552781398) (lf 6107521091) (lf 6107521091)) (node (lf 1941733) (lf 1153025967607234572) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590043142) (lf 95666571690012) (lf 1044956074325377112) (lf 81605370723245044590043142)) (node (lf 11879702701) (lf 837764095133827116) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1044959917650018318) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1153043559927758862) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 117656804655190) (lf 4093878299) (lf 4093878299)) (node (lf 4094124077) (lf 9298122879135705120814) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 124809335144496) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 8191201130125690634266) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15369347237) (lf 6040240156) (lf 15369347237) (lf 15369347237)) (node (lf 8338874188302428700867) (lf 7896125300132025040954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 990893084902883376) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3309929) (lf 990910677894496316) (lf 1237127)) (node (lf 130304812916909) (lf 7896044219945569435678) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082885) (lf 1144039658134208608) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 5682272792713718054926) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 125351036682245) (lf 3288473615) (lf 3288473615)) (node (lf 12685041829) (lf 8486466138791496826924) (lf 12685041829) (lf 12685041829)) (node (lf 6107619411) (lf 140752723296278) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6936804516513626652694) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696838159) (lf 139647037456480) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 9371981913024715604014) (lf 1564735) (lf 1564735)) (node (lf 16913244364) (lf 138003474743352) (lf 16913244364) (lf 16913244364)) (node (lf 3383707) (lf 1153049058291286042) (lf 3383707) (lf 3383707))) (node (node (lf 8486285992611741450374) (lf 1144016568389681180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 102262635184186) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 6124994649384040972300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 8191210149419573297200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 8191327250706466537534) (lf 1812045835)) (node (lf 34637770711055) (lf 1144001175227154462) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1022407284762116108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919785) (lf 990883187016384526) (lf 17248919785) (lf 17248919785))) (node (node (lf 5570224147) (lf 86870478733342) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 9371981911925203976236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721043) (lf 1022408385884373028) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 8560172038198548529174) (lf 1024123) (lf 1024123))) (node (node (lf 253981) (lf 86869471903772) (lf 253981) (lf 253981)) (node (lf 69823216672815) (lf 112158239719478) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909873183) (lf 138003474776124) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326223) (lf 1044956070835716132) (lf 3326223) (lf 3326223))) (node (node (lf 11879653543) (lf 1135020364117164060) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 112156629221452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 990882087370522636) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211591) (lf 999920075367235632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 990910678565584966) (lf 24740957921293)) (node (lf 105015105872015) (lf 9297942734051098345516) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945543) (lf 140754333827084) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007733) (lf 8191201123528620867598) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 837765192095219717) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 837765194645454894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 1022421580158320678) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 1153012774407028762) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476983971) (lf 95661135872028) (lf 11476983971) (lf 11476983971)) (node (lf 4228325425) (lf 126450683035702) (lf 4228325425) (lf 4228325425)) (node (lf 6510338137) (lf 1022439174357893188) (lf 6510338137) (lf 6510338137)) (node (lf 3326241) (lf 990896382766727206) (lf 3326241) (lf 3326241))) (node (node (lf 3959775267) (lf 126450683084828) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 1135020364117262414) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7010591487311040937996) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 990900782021263416) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1153025970828460092) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 6862972508620426952734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 125351037239386) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 990900779068473356) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 102258473926661) (lf 140752388325470) (lf 96217938911371)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 1022408384944848918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 6443188229) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1135002771931217966) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526963769369) (lf 140749300326448) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099733975230) (lf 1153025968546758682) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628540153895) (lf 8053506076) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 7896134307331279798330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 138003609256030) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 7010609521500759752752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3457387) (lf 1044956072446328892) (lf 598041)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 138546787582048) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958063) (lf 6936651389728249266190) (lf 1958063) (lf 1958063))) (node (node (lf 5435957261) (lf 126452897726492) (lf 5435957261) (lf 5435957261)) (node (lf 1548473) (lf 94564443177004) (lf 1548473) (lf 1548473)) (node (lf 1728707) (lf 1022413882771505178) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 8191183113528157863958) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014032031887) (lf 1144052852877934716) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 918836583665713206) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 855787289937690684) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 990888686051000356) (lf 3260681) (lf 3260681))) (node (node (lf 1384489) (lf 112156629106716) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1035930175722487866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 8559964867118130970636) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 990899681972748336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033385995) (lf 3473785) (lf 140752253861950) (lf 5033385995)) (node (lf 91277957943850287122137102) (lf 1134993975838244894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 846753702403866636) (lf 1695823) (lf 1695823)) (node (lf 15906513073) (lf 7010555459613533536270) (lf 15906513073) (lf 15906513073))) (node (node (lf 84023517438318590189256710) (lf 963857190736281630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655833) (lf 918829986595913774) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 8191291199919214952470) (lf 2072827) (lf 2072827))) (node (node (lf 237593) (lf 94561624227868) (lf 237593) (lf 237593)) (node (lf 105015911243935) (lf 113256140750902) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364353055) (lf 140750105632828) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277079) (lf 6936768496512700645414) (lf 3277079) (lf 3277079))) (node (node (lf 12416524453) (lf 1026938369496236060) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 112158239883340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 7969741114352389636108) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 1153049059767681072) (lf 3375437) (lf 3375437)))) (node (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 140752253927494) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 927836086473244716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 1022408384407977998) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 8191210130727875624974) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 1144009971924451374) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 9371783754641110941742) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631447) (lf 124809335062566) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 990888685379911706) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 963865983540641820) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 125351037239350) (lf 499769) (lf 499769)) (node (lf 827491) (lf 1022435875957178438) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 990906278371524646) (lf 3309861) (lf 3309861))) (node (node (lf 12550774955) (lf 125352379449372) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 113257751511118) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1153022669072302092) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 8191291218610912624696) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p40186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4856900873a9a7b34f41c18d2497e3485429d853d0a7e2fc290ad2151806153c60b52158aa215545f6521397e6156c6045211981a150c5fc4beb8a8a15245f551098dc24422892cc43184a154460a4747a24a1d1a3d2c85d0f49213642e884d0d15483e3a8880590aa2012906c76f0e9b218c3a6520b82d64826402920790aa1dca902c6b30c5a14442878539076a1c248ac85a4a4071ae4271913b0b4948064328746a3ff1d1c432875aa3fb00bc3ad80dea3f71dec39d51f98a4a1cfe021873f100d47ce8f9873ca3ef0fc4079857b0a4a12948fac80523e721543f851f18dc60cd28f7c035050d47b63a8877d90aa1df28f5c0c900a1204e35a8551096e14b440988230f6a21fc17a85e70e1147a60f8831f05e9479e14b91e58c7e0a0a8f1c2f50f6e14ca8f0c393071a134a8efc613064a1bb28eec2b122bd45be370864922dd476e36d82a50202433429687b78f6e1f1c40a51d98dc21afc320871ca3af1b741a8918ea3ab07c40fb8184a35746ac38e47fb90ba1fea8e9c8230fd547460678050a39f1f1c3db51cd8f4e20ce4238832a26f17bc89b87b2a2671b741a89132a3970a2c12e487590ea1eb4381c6d90e061a0c17851c9a1c2219a8e3c28904fd470636e8339226543de36e833d0202470417985ed21ed471625b853b0a55470e36e81010a8214ba8e0c33d216144f62c0913ca37f1acc3168700a37b0ef42d251579042455a8ddc61500f243628dcc4a7091d1d964318764a36f1cfc02147ab90321eaa8dac4b709c946ce37183610e4146c62d985d68e6f1cdc3c451af8c3619a28d6d1350e0146ae349830a907f20fc2f751a98c761c6a8d3c63f04fd4696360871aa3470ef484048698dae1ad438247318e6221a289ac6db10ea21e439b873110ce203489a85df0dd9453636d84130c2245328d0c2050c0d467e371820506c21924391869306254676410887122d2455a8cdc41b2333029424851978762114a8cac8771015455e36d852f0a5a17948ab47078db21c1a8c9c6330e0d464631d8720a1bb21a443587c08fcb43743f2518f8d6e1c12410c6d710ea21e439b873110ce20348c747338e6620828c7c52f0a5a177c33d86e6a31b18643034e15823238528c5c3492175462625f8022a30f1b8c1b187228a271b8c1b1863b0e45143628986910a19461631a86d90d6e0d5c38151838c7a12328c0c63d0c0d45fe31e8494a2fb108c2108022a2f71b6437391798f2e45de36c86b30c5a1c0a2d4c5810b5145d62c4864307aa1b0c2de51738836453a8b8c7250e3945be1b0871ca2db076c0ea859aa2d716242c681b690731cdc41c85ee907717bc12d883b10d61e428b4c7331025459e30891658aaa1b648b186e710ce1cdc4058875219d458e2aa84150c661b6433a867b0e02436c295516190d620328afc41f083a008a86dd0db10194576350839580e20e54011515b8662189c1225159a28221ea8abc6810e0145562c5858d0045454e35a855b0e011f8642387e0a2a3042c011514f8c5244528a6c8790e62203443a873710ce1b9c33d852aa2971b6438151498b0e187c2cd5147814a08141af82828f2f44bc43a47358e6a1e5a896c6d903da44b28a2c37d05a5450e3c9914190ba20c289fc1f504b542d685a85eea27b0ef42d4513b9066211c3fe512d86920a2c384912d04b544e62f78811226f211c41f51358db614ac33d86eaa2670a9417847018db21c02898c80b225f21dc4334795908e1e52896c795108e21f239fc8450e7d44ae1c683d884d700e42d6826b036d44a601c81d704ce06d2893c235010d44964328770a2470ab418551218c7e023c043861b00ce081c30344eb89d613cc350510f8b660ff488745b58b1216d4303511f82e2066288ec03b0722106c1eb511b8b0e162c1d9511983ae0754122511787ee0fe42294481890242a288ac6e303fe181a889c6430836181a886c1fb2219443e01c910ea22300e40ec8050a21f06e401083da89fb140c27e86a0a21b1914140510b80760ff402851098dc60daa883c5890dc21afc3505105810e0224881c6290489440617f810c8ef721943bd50ff83aa00e40b881b8a1fb099c87dc03903ae06ea3eac8630fa91bbe39b88670ddd43e636b87ad0f6a1cdc3998867102614b4297867b0bbe1bba87bc6890a6143d60ff824b048a0c4403190f381960222878c6df0c3e1bea877c40700a143b687486ef21d7219c39b87ad10920bc42f5868aa1d3176c2f0868b05e2439e426885d0f61439610f85ed086921063f185ef0e662102871c64b0929438643b87aca1bf432c2be50dd90ee206a86dc73110f1436624c840f0865435e1e78022a02b404c700842b2029087e30a821ea1ab0544136814e8b33161c2cc50d38eba21543a850d182fe0a2410d50cf8db218cc20a87010d0214aa3e2c7350f89433608082f8a19742b440d50c9832e431e2c383b10b39431636c87050e0e19d42ec86e8a18721e43d7c86b0f5d087e03c821ea18312642be50bf8db2202c40687370e62219c43c86e70bb21c0285ec74d10c61fb285dc6d90e0a21e4398880d0826185485c86850a5542e636c863503da1c0c85bc5ef10f242d6435883aa1671a8c30886e8a1631b6c08082f4a15f0a2c31a8349070a1c0c3df90ad90ee21d2855c73310fd42a61c883dea14f150c20783bd08d142960fa81f114e9) (ReplayFast.packedGroup 6 0x1c8294bc6110dcd4a5631083b10b314a4e89886ea90cb126443252918d464a3e308922f251b44c4373528ba3920bd2944c0c901594a1e3f48810a50b189437d52838c8e4692940c6250a6a1be293dc4f10a51496e399857ca45f12dc914c4130a55488624c908ea43704ac7255205882a14aa901c4130a5d47de28d86cca3d3191c38d47e78fce1fec27151e3818e02b28efc1ed106d476e1c683daa3ab170436651c586de41828dec6d9240946ae0a1810e80ff009403f518f8dba478a87ac6e321e945c636b90eca25b00d493d50e98b02480a867c34f23b5204e36e88128bbb177487450af8db242ba866c0c323ed42ae35c91bca14f1b848d5501d8c6a44b243bc555219d21ae36e90cc90cb18bc8534863887242aa3f5c5810fd5217636c925a90b71b8c91748558b024882429c6e12451214601c921a909f1b6480e4849804e4752423c6dd23d1211636d91c4907f1b5c8ef482d8dc245c2413c6d9231d0bd636e82f48b2315fc2c845a58b0216920c3c027030d06260138188830b009c0c2439f80520e7a1cec02907390e8601483a080f7009403d407d804a01f2070c02f01c1037e01780de81c700bc07140dd805e0372049c02d012502560168094812f00b404b41ab806206aa0d6c031035906a601881a8874700a41d1418b804e062a1e0c03307810f0e01983c2877f00cc1df43c580660f12382c6d90e09169e2c085a68f1721ac3c5482390d6209a3a1c8770e851fde43b882c8fe721dc3fb47a190ee1e82396c8450e591f3e42287ce8f0b21143c2474b908a1d2a3cec8450f391d4e42287528fb721143f947d9908a1f6a3e6c8550f991e0e42a87828ebb21543ae47c790aa1f623d4c7c70f511e3e3e3878e8fff208c3ff47e390461f8a3b6c8230ed920de423883e9053217442d47d390ba20a23dec7bd0fa520263de88088feb1ef43fa47dd8f7a1f7240cc819106d1e7e40c879e8f0f20643c3477f90321dfa395c8650e551f2e43287ca8ecf21943b3472990c61ca240bc863102d1e0643187808d17214c345484390a21a2a41ec84f0d151d0e424868a8bdf210c2f74741907a17ba021c74300851cee3a080428e731cec021472f8e72010a00ac72f00291cb639680148e571cac00a480d8ab20d5408082f30d121b6417a85ed0d06179c384887910d6203429951938db2464a178c6dd05e10be636e82f885e71b7417942f78dba0bda373c6d70dcd1bb636b86eca1671b5c85947098db21c22297c6db0a5d14ce36d85328a571b6c295452d8db614b2298c6db0a61164e2bf85928b2b15fc2ca526180764982931c03b24c5497e01a925ea4af187492b522d8dc248b2915c58924554936253924ca48f186c92351e783f6479a8c8c6e1232146a637091a8a36719248d951a58dc24692135c1d704d5449e0659126a2db161c8b6512b807644aa8adc1ff22b5451e3259146a2a718cc8a951238dc6448a240c03b0901447e0ea911ea21f076c88741b5807206d20dbc039036d06e601c81b8837b00e40de43db80760f6a1efc03b07bd0f6601d83d887af00ec1eb43dd80760f72854c03b21511c7e370871e8e3b1b8438e47218dc21c8238dc6e10e351c8e3708722837700e40dd43138dc60c4a0bec58d02f90e5e2c58396815700d405540af806a02ba2dec5890b79039e01b80e681d300dc07440ad806a02b2053c035014d02a601a80a881cb00dc072459b8b0e166a2ddc5890b7516e62c485b88b6f16242db430b8dc60c2a186c6e306190c3e371830e86231b8c188459d8b0e167237ec6df0df91bee36f86fa8df31b7c37c5265806a49928b5c03922d549fe10a82111bb549f630586a722f51ca63948014a4f7029c035927980da181a93bcfdf1faa1b2c7ce527587b6162c1c986a0a4e7180410582090d4249c62608022a4df40d42bd903aa4db18042ff807322a949ae7af8f8f059a3aba934cfeb07063eaa933d02b0b463dca855c47309651fae31685a688db1b64319846d0e1242ac3f55265819211d492f526388e249861c883d8a4bf01b4054525d8076143292dc6310d661c2292cc40f093211b292bc29f248949561c19010a13b3a041298f7a9eab42747aa858f20e1493e928924ea4a73c0408a8df2a4a3152429f8bf6a49f30042aa8c24892718f4249524d8c7a106c248524b802e043a924d24902ae05744fd524994be05944ac52478c7a129c33752458c7a12b433746ef8dae1bba921c3bd20f921d62c086310d76069c2d347ad8dae21d239bc7370f594906353860b0dd31b5c374478d908e1e3291fc3bd1b0548f60fa91c08dd71b5c375523b844a181a897c6390cd5407625b85510a5921d6374912f10e9404e809901c8fd3211c3f450138b1e404a91cc5510e011bbe37787aca2f31b5c8bc86e889db13b4350523783e20c5c8e052258516489291ac5fd0cdd48ce3ca87b2a1cf439c34552318382340290ad215008548be132826d062501fe021921500fd48b631d871ca45718e42dc52298ace46a2913d0e10f7d48960f6825a9017202c43b881b0af920c6418885d0fcd20ae423882aa4471b84371826d06d9488631685a48e7b215439e80428eef1fd40b587bd0eed487e25191f3a3e6010a8fdc04323f6061290ec82910ba21b290dc267036d4866400875990c61d62425c86b10961a2a903c16b240e1d7290bc04300f6)) (q (ReplayFast.packedGroup 6 0xc5433e86790cee19eca35833705e21ecc3da883722d218ac94e852b12fe14e48d2546b8d46262c352898521e20cbc4bc82bd12ee0b8419c8ff2a8d3146c368946785c225daa32c53f13014bde34f944325ee0c42864c6292191518e1d28396a8c321f443d882b28bf20a42c986cf257305fc95c545d8d260b12a2dc3b10c420b0c2ce5459832e188c122482390462162a2bd0ad229551561268249031e0804011545386421bb2588c5451621514618d86eca89f188c9a4544d906a1ea416c544b84ae06a2a24c061018a021c0449403014e511e20d864b28411d5e3ee875688bb17c42fd845688ab11742fa8454a88b114421f86068eef030c3bb849ea8870ac41048310a883168c0d5543f804a02fc397543d8bee181422c543b803a044aa1cc6170bad50de3ee8762a86b190439154338e761e7e3cf8290a8630d2419d8341169950be2bd909aa827504c3bc542d89ba293aa15c04f0a5150a606e80110351509e1fe83dca84b19241b28720a84717c42fd8458a84318a49b4541f87d21cf2a0ec5f50c0a0912a0dc6270df9506621d844b0c0d505e0e58027005e03b48db541588f602aa41ec8331079504e3c081aaa82307540da540f89f2039aa06cb2b0aaa2c6aa05c06301115026037810ea80f0b340b781aca80b015404a807d24021d3aa01c061018a02a2381d0ad21c21c0aa00c6dd0d0e20dc3d9887d0e051a1e33f868727ff452c9fed0c305e14fee03280cd01114fe693890d70a154e968be93a4a67b14fc99e53f7825203ac9ef80d30ea21d7406f53f5a36e010c3af87dd01c2004c1df53f387e215ec061921ea7e30da4052836aa5db15449764b118a7e2c429e3c63516354f169e293c6a7df2a5c1928bc2a7db1abc28d853b09c540be81c8579205d4fae2a28551183d4fa635286ab0d9e217c42b882b215a16449f3c5d922951d0e3a18856a7cb1af48b8c2a522e1487690e8590a7c71a0c17853e181a603729efc05b01294f7629a87269f7b0fc41f58fbca7b74f5431e84a70c364f329ecc3f11b194f5e6bf8cfd0b46365a9eac1e705d1488e063826d244644b22e5c73b1032172a9e9c04f05d14f4662085c1186d4f3e02582e8a79b4efc33653cb8d5a1a8c367885f10b220cc39885a50bb21ba29e4d3c515b24f1e18d8a9aa78b0c9418b8bc8a7873f442bd8fc8a7831acc8bb915910a94efe0f182e8a3b70fdc8ed53bd8d6645dc95993bb905221ea9dcc16f03094ede1188198a4eb00ec93a53b584da031c15053b3855a4c0e188930306194ec619493af8c261bb29d6c1ff061d4eae3cb86eca7530a2414053a78f2e1baa9d2c6430c0d4e8e031810ea74305fc10f539f80d2043a9cec0c5011d4e6e19782ad0df617dc1885399839a46da9cbc361040a45bc3498312a72b1a8c3755393861a0c3c34985fd0e394e461028312a71746dc9c5538f8d561c129c6c0f706214e2e4038522a713189c19886faa70f184437653858d021794295538390fe21c438387050bb219d43735381865e1bea9bfc6270df54df63559356a6e720548b491cf10fe4dca9bdc0f703d60c429bcc64326ef1b0c1ea85b6a6eb0d64413537386aa1c1c38285e70d060be29b8c6350e0d4dbe356884ca6db1784374536b83f609229b4c1fb0c0d4d9e08082f6a6cb19241b08722a6c713f4247536185c21b429afc3010d414d7620991c2a6b7436c2975359a2fa181a9abc6e70f2e1c129aac32101fe4ca29a9d27306214c8e38f87210d264c8a978c64325e14d462f4852aa69f16fc43a481381fe204a9a6c6a30dcd4a9630892a4a69742fc8ab5349832e166a9a3c1a704b54d168ac8874a6871b0c2dc53418d76069c43a91cda39a0b4a99fc2ad06194cf64108704a3bf18dc8ef533b84160c3a99cc34f054a040417c85ed23854cde41486d0a66b1d0c4335333859a1b42998c6a3252d4cbe3028248a65b036c35e91b4a6570a941795329a1f20bca993c41b0ad94c960ec81baa64717f41855321834e3dba8aec7130e1e457488a531f8bda14ca98ec28b07094c6e25e850aa6333ba426f907ca62f0e942695315864e1bb2989c2ff022108f611e8606a623065c311859ca61f0cbc37e530d862e07c417a530b8c96181a984c8290f614c1e0ff830aa60b0ab43505303840a0dba8f9c3f303a647cc2505301a2d221fc38252ed8d564bb297fc60b0d4e1b9a97ec06b015d4bee0ff9122a5f3082497bc20b23114bd60328086a5cf1aac97352f3831e0912978c3d509194bbe35f86410e354bb635192e8a5d7184c19286e8a5d342fc29585df0bca1b9c3cb8700a5cf0d2c38252e58dce176438052e3a15a14ac2f28700a5c30ed427152df8a2e1b3296ec7970dd14b6e32285b6a5b30e341eb52d7a52e126492dd25b10e14b5609084e4a5a71ba4968d1c905e54b3e32086bf07f610242db52cd897a134a965c1211da94b260ed81b4a58f21c437352c590fe46fa961d1610a554b061ce87bd00854afe3528590a57b1fdc42b43ad8c420eb42cc52bb840a0a1a95cc2db0589210e8b48842a56f01a405352b58e622162959c6a50b821b3a958c829101d4abe1418285040606e2956c4e30ff6203a955c20506154aa603480aea4ab49547ee52a7832e0b12952d1310dd14a8e30986e8a5431d6439751978c42465a94fc06901514a762098844a53719248d252998c92) (q (ReplayFast.packedGroup 6 0x125448b855b1225484e37f8bf12425530669d83831a4152fe14b83689967360c6ca84df196552f61a28b4488230a5c335439b8c1a0e6c2088434a97703ec5da54b980c64552a5bc15714b948fe20a852e8ab7156c91f54b58e4a46a2a59c339170552c62a8853f175952be5d58545176946c61fe91b0a95700bca558e4a8e7f1cfc29054ad8be217dc14154ab9932326c0198e8301ce52ac28051b183b646c23e7c7cf100d140628085090d4152ae0188e5b295605e4a5682e91cdd52b61c183791cce44a474054ab83ae076473383831cdd52a60ec81b8a94f032c0434f5f84ae3d7a9f6c4b727d9529615882090615526e2de92c90b6d519e2ce81e10b31519631083a70b3951867058f4d04263e9a9bdc0cb019e115a44bc65f0caa181a02cc989112e26344c1946500b225fc35a86770a3625744bb5337896e14ca4aec345104e0b8499b887a912f01644bf937b0cee18ec4c189770d7a250c8c383630d261a44347919113121c9428d82e113161b4444b885912ba1cc40ff830b062a1baa02cc0591305224e20d84a725e101664c482ad29362634a328059131619dc37186ab294a1cc444994610b7e519c371949b131a519415694a50e621aac02c898b0cee4b92a30d4a50e624cc44bd86ab0cee528c94a8987130a51848df54a590f246fca518986a9374dec31d86c1230e250a02cd37b00b226349c6c725234901664c48619065e1bec02c895d0c320cbc156898328ca1b6437194a328fa261c4bd89810b0218b48df84130c2a21f443c883722c207ac9c6852ea6f74deca52949d131551a60a18570a6f7526c4c686d928d225fc29c86e3055a528c4c385810c5a46fc43e887922c252944c58619065e262402c947d12ba25ec4c08615082614bc9bd8836a94b526c4c685390dc651a44bf82ad2946261c8df88790e6219dc44992eb12ba07fc891831102860dbaa30c60b0b825182a51c5890d865222a50c7530ed5526ea34897f0ace250ea4d8942a93b18649c05489897a1a82a34c5390cee526c4a19469131a0d8c2b48983130225f4a50898b0e4a5224a4e897713121fcc170851b10ae1b42a50c4b70cee48144079169105221c437589890d5e146c1bf86d0a93b12dc8ec8989130e0ef49f652a5a54a48baa38d2dd0e0151a635a94710a721c0443d882913061ad433b9469131151c6a4d89430a7219dc2ec85e528e252844c689811306262425b86b50a56203c8b4882910fe527438254a18a7219dc2b48725130225f44c5949f896e5262a38d49b128651c44c683630ad247644be862f130d51c629c8981291212dc2f29470a93b146c339c3790da119c633985f10ce14ba625b86b525d142ae2c090aaa93705744c154998dce44c490254978c8e15a48c354958d5e146ca49c6e729234ad4366548f8b4a1b341da85170a1552361ea948b81ca1452a44c6bd12ed521e95a86d08fef1fdc43354858a2e143aa41c3d50d86142a91cc6b5247152063118248a8ff103c234547d8a6a1bf29bbc063061d444e2c49112a6930e642c85217a39e22048a54897864a184c33b8897131a0d14975917910ce261c85690e1104e48dc4bc86e30d421b0c4bf85511301225e19286130cee1b8435086a90d8225fc4c482e10dd221b441486d10a36260a44ac1dd0541224e33b832d25d6257202cc6fd13061c944c686ab28de224c02c867728cd01664c685bf112a016430693491309225629a897a80b316fca3786ab041e260c02c8497093225f431e866d053a0a7c449887922c222544bf929d130122562df889726ee261c2e089850b320ebc0284893a8ca1c1202cc5bf0d56260c02c85e50c5618b4319898712fa224c382854526ee25fa449c5bf13062254449887d10f221fc3f091610e6610bc219839907de16644c285c728ca2604297857d00ae485a02cc5bf0d561b644c18895112651fca3e839907de16644c2857f0b8e51944c08701082621f443f883708661ccc02c857d242f147c0b49216a8fb51f4a3fc6ab0fbe42b4a37914aa8f71b3495ed2bd0b4951de8a585e705e1519e43d882928ce1b3a8d2c63b234951d641c8788a8db4eec8a54677930619dca3d546ba40a4b168b488710dd919de33b861f130a1a944c446778cee2622874c3bd21d119de962898d0cee489e39286f8a1e30b8419c9237244e0e1233bc6a5130a4b144c6867b0a6a25ec4c090f10dea0cbc199946b12f225742ce859b0c2a07c41cc85cd130e19dc3ef947d093225f4a368815239e48dc4bb546da4524a7429c928312fd19de20992c5131a19e433b867b232a20e4914929d0c5e14e44bf928312f943c63528985258a263439290f0a58b19eca3b94751316262435289850c3e5194a3689810b3648a42e69169258a261aa3ec42f08262602a3dd475131551dea3b897aa8f307c44ae5477a8ea262c31289890d4a51b48638984a8eb1a8c4c454738b7e4a52a36c6750cf61a8c352898b130a187c0cb895d28da25e419786fd0a6a26044bd853f082651c6295916910fe1c14a37c34512ed51b60f8833f13021a8c4c586a5130a187c33e86750cf614fc382887922c21ebc17883150dfa14ac29a841312f551ae351898b0d4a261433a867b250243c44bd832f1302104c4bc946b131a14fc19f93010a5551ae3528985032e2574351898b21e20cbc4bc81f113024a044bd84130c2a) (ReplayFast.packedGroup 6 0x5c4a0855ed88fa57ae06484b2abd318f420d95e78c36181aaf2c611082610baad1d5a30739578e360922ca60b1b8c98255e18c920d9438e50f1862e43c2aefc2af22f9577630d841b249a576e13295d9818e44b2aebc40f085d57562c585890d361a3c28595d387f20f6204bc0b50ea20d2404b50d3aac6034c8694285809a14a213ec2850bfa09f2ae8ca470ace2fb2ae7c61f0df9573689195cb8bee1bf2ae0d5c108a55726437882b0b29571e26f902cab8b018c04354718d4651c2ae1c083040201caae0c629010e1152adfc6170b355646173959101b956f602a95bca18f188486355bd816601f2addc22b0c0d56e61f791b6ab6f05bc0d455b5a8320222ad9c02907d646da3a3c74700f956c61fd8050ab5f016cab255ab822a015c01280c301d60484017872f0e7256ac3ac87652402037406f8109020e549403e84b7246e1edc91455ad8fba010aad5c0c30af200bc0969511a36e1dd40b5424d819a5442121c2430bee0932869d0d301b956a609080de8b5b16b431f81b68b2f165c2eb55a78b6206e2ad2c6170b31568e3e785208faf0f0c3eb83a0ab4316cc0dc559f87fa0f6aacec4090a51566e0df82e8ab331114259559780ae01f2acac6c10ac6555a903c0eb0242481c06f559383ce0142ac8c7ab0ec1563e02a958d81660252ac5c6170cd556261fd83d6ab0f01840628088ab0b05140745583a8060d7ca82558183c2442aabfc8ed00a155f63238720aaf71014294557980c64412a0fc033283d55de00b805085670acc350556d827a55b2abac38f076555ce0198389258155c60f385d6aadf01940338606aadb13d4074556b8b2e0ecaab4c46502620252ab3c257012555962318094aac704d49ef55618712168c1e0555f827e4adaa6ac61d29a955760628086aab712f428a447f88ea11fc303555987c60e241df839d0faf1f2c3eb55578c8e1c8aaaac6a30dd1554e2b193648e070cfc0f88702a507158c94144838666506a138c4830912181a132c26504e2181aaa8c13d01d1553e26f80de8443033421d80670115086610c85e1044148260b592090a41552e0b787870efe552aaa6c16f00621ce439d877b0f0e552e0c2828b0351552601883e90b461cec3c381acaa8f009c077802f07ea4e62aa2c01f0155550e0e0816f031155060f381df0b3500163ec91b7000a0efaa9fc0d301aa210c298553d896654ee30d845aaa7301ac13280aaaa6f0fdc24392d8a1df033c877553584d206dc00e80aaaa6700a41f691b6aa63016c049550faa1e046c08b8c54aa5f54a41bc8d40a1e70914879824aaa5b137c65a552b86f60dd4684552986fe0dd469555279b2e15dc6d3551780d245529fbc0b527ed544ea8494b8991f02d464753cda15a1c12918d5131af20fac6c64cebaa2e48c4675455b86664f342ad951caa430314a8fc061014d156e19993cd2a52156aa8dc69d0589156e2ad951f279a189c19986fb0dfa1804124951b2a4e1334a99551baa56543e662811518c1156e19986010c4e156ca87824b03ba0922a87c6270666156c02586fd2a3e17e4a0584492a1e0774336550f8c020a74122455b8c4e0ccc37e951b008a543c00b862706661bec37e86010d3a0924266924b02260c2c1b181430cce53fc2ad8936aa37189c19986fd2a3e4f3437d952d2a42032c266951b2a5e0dfc6ae8d5107ea54c2a90d52100a154be694811b18b95486a8f93cd0c4e0ccc37d86fd00920f84a90952d2a5e1334a8dd53306fe3574a8686672a3554ce69c8d332a1a199c2bd8d30aa5f54bc6ae8d29297254c607881d318c2009405d9155099a01a46a88c870d9600b4021880902ca1492a97d52d023654a41bf8c5caa531a74a94552d8c0252e4124552b8d3a046c08b8c552a5308c416255218d3a18041998311279a189c37d95212a4e34a4392829706ea0da469555278d3a180419983110c4e1bec392829706f20dfc1b48d40aa4b02eca91c05700f5548619993cd2a39547e9e6862706661bec331951daa3a34a41c08d04aa3b0dfc1c18d08aa3735342bd8d50a79b4f549e6551981920184a88c44901114f3631383330df617e4a8893ccaa2f07340e38cd6aa2b00a40138cdeaa270fcc1f78d70a3f705bc8fd55118c02199c1608244aa1f14d4a0553bba77645da634c0bb018631a2a86d4f713f1542e05a873d0ea202540918129025e3a72a84c017008a0222a83c031005a31faa82c0610155540ea818d1d03863402a81c1d1038e33baa80c3811ab9534e1fd94d2a9ff53fc6c385771b1553fe2bd85791b2953e605d805729f1126e24d873ea9fb037c90cd2190a4153ee4038524a9f301ec3a3c74702d5446e1ff911aa9ef161c2c489f70b8227d2a7ac6f51b4153ce6988d2d08563172a6dc1e529b553c607580dea9df02aca76c369029953ae019802f195553a6347869b0b12162c288850f08ee0f62a73cd930d9634d2a72cdad1b321b2c69d54e38812175aa70c09b0921537e2c4858d0371537620485d729b7079ca6354d99b1215ec6c954d78a7612dc29654d5853e19ba88dd2812235534e2c4858b09e20f6aa68cd990af6363aa67c3ff0765533614e81e70cd50e8e02187bd0745532e43c87af05e552f619f94bca993336c2c78d2ca98f34d41c18d16a98b033425954c38f021cba2adc68f0bf217fc34d8589006e00d401d892b0a2a)))) (q (q (ReplayFast.packedGroup 6 0x184c975828b03da5b2c437570d8b0218bc20a8836a6df16049b7570b8c2e19b4868d0d10b3545c618d833922e14c761a0931cae1318fc1b757078b9a513ab82c3831e055c0eaae848eae0307b414596b2960f55bc0464aab95560a2c5834433892e10cab7fc0791c120bfc70956fd85c258fc1c285bf051219b2876c31b0dae0ce415286bd21d95bee07f8530adf3040407c89f2adef0ab41894f97a9863e5ab7ac3f30e790c3e102835f061d5bce1569688ade34724975479d85221e743af56ef8c6e20dab76c17f04355bae01c803b0b795ba630282468f0b06a43c2875ea2e31ac48b8532186824c820dbc04f036d5b9e43686eaadcb0304a1956e3882610cab70c0a50925530e1bc8fb495f3036416b42a785aa0b5c1538031298606aa54cd20d02d51d1e02b80bb022a1d1a548ca9315324de45484af195e22bcc9bc8af8ad8b1604b6250e78dba0a9491b86bd21cd5b7e07f82f5867607d417a56dda46e4c24b1f56db86724caab6cc72d0ebd5b5e31c9602adab01e470456d38b0218bc41b48398c5e20e2b68c5312d9f17b417a56cd80c6044ab65c78d043917a62f4884cad9303fc52b56c786ca50d2b62c6b91099471e0cd91c70709450e12d91430b4d5b0e2df944eaccb0abcb3256c18c821afc2dc56bf863227c2b32c1fd2cc95af610181b302f95aee0cd85b8ad730c6418b8972ad6f106c22c56b58d8648aab59c0790c2a0872b58c615106d3b260f182a09cef063c1254e6d871e109271fce6d1d9204c471f4e6d825a04a473b4e3d9cda3afc0988e3cad5f07fc156832d06215ab619692fa9c771054299444f826238ea21ec43d089e181a9c8c361272137f678481151bf95aae2098530ad5355bc04456a79fc20e047c847a18f42215ab52d0f300c6092ab51c0cb011d572eae583109d8f39d40948ec6ad43007c087569f86be59e2b4ecde7022a3beab4dc0430fea127ab4cc03b07a6008ab4bc0cd2b8941e61de9078a57b4af4367569586f25a527fad0051d7613847fa569586f63e52b49c037006a0552b48c2b12c9a0c4ab47d15f08b15a362ef8530ad1720cc2d451998c964662b44c20506be0c4ab43c34b0ab21c12b42c41b0c364934aae8458a58748e425b8551258621e2b41c06301195a06038810eacff1874337567d83ea0a940d3967b85a6096c3ca87a6a5e707f49795679840a448ab3bc09b092559d631f82970c3a19ac12285bf02fe59c2b39c6b7215a43848a585e723811a0e920886721c242b4353860b25a60bd434185e7229559c630586a70b2559be307966d8516045410e566b8d561a8c3e087bf0e6242b49f386e8ac7f1ac4b1f566985d20b12b33c0230076590a1c9c0210726590ab32c18f02f9598e2ac80fb22ad598630e965f83fe0912b2ed64d2885596e30c86faacb30c6c0fa9241239247028e6c1a7239a595e2e08874acab0c6c374886721c20cfc35b91c10bce4b72b1cc8670bce58e2b29c1fb0c3a181ab28c55902021c1c38285e70bca1a048c7564f87fa0f5ab26c01d021d590600e81fd21e54dde046806526ed1e3e3c78872a5bb4b748a5562f863258baa9fc4bb2a7d4e962c493a4a7f315949fc53538dc64d4a8dec581237956ae36c964081c30f9c07055a387da568a04bc12f012d552e0e5954aaae70f8cab9559181da5642aa4c1c72a910016019800492bb1aac4ae546b8a7a51aa9f9c0f327e549ce3719272a42f1adc90b47cf87ce1f3a869c13521a51c0e18b8702a40f034c90354718d5651c2a58c0d32b5552bea5894aea9f30454a7c46878bc61a1a9e2c6e5278959161529644ac871904b21560187ea5802ad7c0b92b5d559605c9564aad302e4ab4556187de55822d6c1db0b59553e077954eaa6b031ca9a54cd8c3a5332a97c2db2a5d50160599404a883071ca2053758a9a4dd2959c6ad2565165e0f08596ac2f11f4b0b560f87fa583aae6c32f2b99570e20f95c2ab070314ac1556b880655aaad0c1db2b41554e3609552a77307049dc5525822a5492855c62f21554ede0ee93b68fd71acc3f5564b8d662152429c6c110a521460eb8850905b18ec416497980b225e2aaec0612ab954e60639538a95700b4a555505818a5412a1ac6bf28695926312947ca5b30fdc96c526387f2498a895c3f72255591e32580a5050d485e1a89217226559160f8835105e1590e35f949aac83160485b91769cdb04a40968e6cac7f0b84367563d852e4daab1dd1cf10e61baab1cd0e105e10eb62e983acac6f0ccc37d56358e4a4e22b19c5550a5d58c62ef852eac5f0cfc07f921705e958b625b918eac5714bcb14d0db0e11589e2ec85e127fd5896224866eac47078c02856218c8a16ea3e7c0ef0712137c1d087cf0a45587e27d80e6ac3b13bc073561b819a023ab0cc3f908ee0f722cbc4030b2d4fd626486a0a53f04e494f40e18066137c9fa800500061d7c0705617828e4a22b0ac5990331584e027804d0c7e0a820c3c1c70b1e05bc0c35611818e02aca9c9278ac1f16cc1ec560d819211f4b05c141253d582631e866d2c0f17d4248560581ea1cf2b01c61d0cd9580607a86cb0a49002601487cd0e7a00241ce55ff8196571285ed0bd093d57f62fe8605092957ee0668449281557e60919530abef17c42fe8244abeb032405550ef83ca43baaf9c07100de181aaf8c071084957be1578022a823) (q (ReplayFast.packedGroup 6 0xa440f5879b2266485c3ae8783239e18b455f88810356475c008855101bd4fae0528280a743191418a83510d620ccc4b58aad0c66452c43c87af265603fc55f4645862a0d4415286b128ee20a43d281f12c8a485c8e7862d1102475c17082d3033619142a2853f0aee059436985bf13b65ad44f64645862a0d4415286b128ee1e9447886a505c20b4c0cd9645239e22048eb90f1051214e43da91690f661e340f892170c5a18ac2f286190cf620a432293eb2df65dc43369379094e303c5e993a113b95dc62df85cd0da6145cbb856fb98425bec4fb57719862303c25e9482a7d723c43528619062a07c490b8351054a1ac4a3b87a505c20b4c0cd862b21e20a243229645239e22048eb82d50f661e34414855109ba1b4c2df866d094e27a49f58bd727434e842cd46458c6618b4bb88bfd17f617342cc83af075219141eb962091e30c54c0788f130271ac41a882a50d1651dc41487a527fe0b84b398eb92c7e0b5416987bf0a36071c06b838502ba53c4060879c91e3603c18a86b106a20a94345947710521e9419988f111de0b84b398eb92c7e0b5416987bf07ea071c26c80ef070a030439f580f862a59148e7888123ae0c541a882a50d6251dc414980f23ae0c543588351054a1a2ca3b88290f4a0b8475c963f05aa0fd426b80eb025a035ca7e5811a9460f5405295df21c5603e2bb8eb8886701e4219580d983e5bec4fa580b81fe5aaac04d6b10f6543062a490c0b00f0f5428a446d86a218cc2a492170bda11b2c02c3512656591407f8ac2b00718cc2aa8708acab0a941a896549e0737d408a8f02b00307ec14057ff8bea17ec33557fdab0e0a02322c6c30c8a16e2119c2230466181abfdc6390b75173e96c85ba879b173c3618639079a16daa2cc1eb05125162a40c1ff29015fe60ff82a0a5bb589c96e57f78c964da2bfac0ff14a55fce3cb92feafe30a9417c57ef8c3a19aabf6c40729895fae37782f0af9718e4be557e983360b4ab5dc6410d7e5aeabf3d6990b794e7e0a0939ea27316043189138a66b15fc99a92feafcb0f3c1cb57e3834e23eabf0c037006a05323eec3572efd00563ee8014afbf07c490b57dd834e1ec43d282d28133012c04c92aea6a321b4433884d232a4d42bedc7af0e624db417857d984fa076c95757cb8c2e5f2abebc40709654b560fd94588bc7475c96a887b0bc621329c0c32f224617dc9c056b18dba07c420796b0ad875b0c43a57d583b606eabe9c6352f0f213c86d9238a5ab1b6c380887b2f0e21e22aec55d25a94ffe1a9863503ea4ffabe8d5f302195f3e052864b2332181414157cd81220a1a2f4c5e90a655f2e2e6866aaddf1054b7757c9814a0552be3c5fd04915f1630e8246a7cf4f9c37357c3874e0e5a3f5c5c10fd55f0630e82489073160441c57bf8aa22932945d28b0dd554d60eb9534af7b161c88f82c4af775e3cbdd89acaceb07ecb3a57bb863627eabdcd03b208e1b2c7f557b78d821a82bdac6f51c55489e30c9226af674de460a57798c665d9abb6d76d2ef22f12bd8d6951fd95ebe31d8722a68f07b41459346af5b42b43c454018c66103ca005745a1ba5d12bd5c28b21e15ea606c850eaf4f0f54361864329355e961a2834915c95e8e1a4977eaf3718b4ad5578baf165e6abd0c3130d261c8abcfc6c326a520ee2c08631034e20eabcec6190df95e6e566832712d55e6631d9748af2f17349bc579587aa4de43308492af27029413e56edadda0b12bc8c55d18115e3e193831917854fbebab93eeaf1b3fcc37a8feeaf170c9419189faaf1307fcaf45787909a45849a857858c7a129c336468b8db21a2ab2ad6272ca94f369e68856af071544980884eaf030294926577f8c6a452a9e8d3d118795c0e25397032d6d5dc631a9770a8af515c433566f864607b4b37577d864e1baabbdc32713595de6bb6834b14755dde86d9204a8ef1ec4a3b468b8d0e1a2c42691cf28ef21eca3b46878bd61a1abbac34915ed291e52397750abe15645f95775984e155c601577382aa054403480aaaee318cc586576f826239e2bb6c33f067a29829d3c63506920c9c9d3914a948f29845298555148d5dae31f91a0aed315545d157678c260c9496e56538c7e594abb2c50f0a1a13041ec5763a01a0e0c7ec5761aa0a053abafc33b16555d760eb82a0aeb7160420a8838abbb57749235759a48e09b4926575786360c5c56657558a565d4e29c92ee8e3f159c38f57518b7e48ac61d5485a90a4c22ba7c3030c0d5a162539684ae9b055c4d6563b83ea58ec8e0574b8b9a19b2ba4c6c10ace461ab5bc61b094e5ada8cdc63b0ad2129c8cd5747aba2291c2b18a4caba3047c2b495d0ae8b0c9498e5743894e5d0620d8456ae7f4ad475c573da0aa0dec7e8573b829a1c540a75739a542037ab9bc3a726215cd61b297338ad2555ab8bc32f2e2d5cc61708998a6134c24b6d572fabe6044ab96d69929354bee1b192faae570b845a2572986624c1a984d3091d715c9e9b08ab2ae4b0d8495547438dba0a9435887431d715c8e32085b6a6d3189c2ad936890832104aeb5721892e124a9b0c6c10c924d82b8fc61f0b395c762b38722ae3715a4a1a571990be1b329b0c56726c15c5e1b09678ae2b1b0428557138c924d861b287229d731ac49b04e6b9c7a0d0c38a8e6b02523ae2b88c2e113455c3e0b88246ad97) (ReplayFast.packedGroup 6 0x55c18c8a5328ee59cc05287a50f7e1f7c169838503360a243ce910d0c0a2afc21991988f3314e42a6853f0a8a05944f6894f1302276c322c0a52f2916ae07e91d70a720d44358914b0c6617948bb82a505c216ac5fe89cf17e6484c18c829101fe12f436194770f6a1e948b482d50a62036433d94848b5714fc0b289cc834b1e6407e83510b5606948eb853903f21bfc1758727249e191480f83692eb214da322d757062e14fc56145e387ea1cfa2d5c1a501fa475c0fc86ff0e4e1e642d59757208116ae29f8ac3062e41020d2c799034a1ac407e87dd23ae1bfc3938537249e491c14b974b1651165641193ea834b1e6410786b101fa1f741a8917723ae1bfc393924f0b2a1a940d2853f0aa230ecb1b8c34834b30ac58f81a51851165637f872701fa475c0fc82eb0b2a14fcbdd90408b2b1e644f898331849069614b97ca81fb21e43d792370b2a16ac8b081f906a203f433d81a50522059455f41a592d65924322896281fb21ec4148eb92c7e0fd415286b106a21e9417082d510f21ebc91b81a502ae0c64995868b302603f426c94fc834b0a94358835110f61e9417082d510523ae4077963f0b7e0b4c0cd88790f5e48dc2ca85ab303a45840fc888f12d6592428d896312d2259c99c846d0a7e104c29796b5097612e408281a512dd172614083688b2b16ac313887922c221f441981f92c921bec17085950cf61a942f185c9301e270423689f48bc721e43d79161063244cca2c85ed02ca60322e4c9eb289e16fc2e6866313da4b5443a89808b2b21ec3d28351054a1ac417082d30336083c0fc85ab2c9221e43d788290dba58fcc0785bf123e0a442ca89f50afe4acc42689f7096e5ad44ee459586a221e43d78291054a1ac443d87a505c20b544148eb901de58fc1fa82d3038e16fc0cd981d22c221f441586dd0a7e4ce428d85e32c4212e425d810501be1d843ad875f0efe20649dc85c9256616544e196b513751656306859502d254ca2e4c1c7116e60542e4491f854a1ac41a8887b0f4a0b8416a88291d7203bcb1f83f505a6071c0cd981d11021f14c02891f13d20c649ff96e507096016b1f85bf1d720b84c09851b0632276c4f596b5256627b2b5fc63d0dbe1b0ca51937907aa16f415795df0ba25ddc0da45ab8b561e6618d8798a37b16fcb5a45ab90f21ebc91b85ab2d7260144b945ab90f61e941a882a50d620b84169819b10f21ebcb5f85ab0522280435291bc85230c6414851bd905258fc2df82e10d620a9436e8a010afe4acc4269821096e27922d5c2a50d620d4443d87a505c20b5406c882903f2513ca2c85bf06321b4c28b85ab13ca137c9e085cd140d16ae4659311289e16fc1d48623032e161c25e982f254e517434c95ef237a14441008a070b5655bc125582faa820ba2b5fd82f0d4a30a417081f92d7e516644087c510f21ebc1a8913328b20e12c17c87b105258fc2df944f10f620a475c963f07ea16fc3d28351054a1ac417082d303360b5443c87af246e1b74c17857f2566213406b983109b2279460a98338632604ac18c4d53042055c18c981329f960be5008165186960b60fe81b4b0570e341d944118c3a18fc208582981360342c13c63d091d609633d9228b0470ed4bfd5821ad6a281aa3fc49928fd5d2e8eb87dd0a7e2c7ab6cc6392e95069606f81a52db14d2633684530b7e4d229f3c85910ae1cc485693e6a5bf4a541d885bf25be134a9acc63d26b14d5e29f9356b03f43244fa54fd81de53f2c0ec031005e0b621d5c4d307560142c0ac1a50e5559060c79640b01f573cbfbc4d126215ece2a49192aeef1b7cbfb565186d2054ab1bc5cd2f6558aec0185552eed588617c85e70bda58aa9f5c6a50c1a164a9d4d8030aaa4d6a928c6272c6d1e7632593ea83f307e418a87992492603c18a8351054a1ac4b2894770f4a1e649ff81f9023e1e74c0a853f23ae21e444087af0f8a4cac89980ff03d60b844c582d3070a192c052819b27511e760fc980f062a0d4415286b12ca251dc41487fb0f4a1e649ff925123ae21e444087af0f8a4cac17082d505a60e1406981c302d205944f8898b2c421e74a7856218336146c9f686d3076a168c2df9621140d606e1708ff2b033045486c565183f20c541a886b1054a4ffca3b87990f4a2ca4170967305a61efc0cd838505125944600864b301e2b340fd93eb2491605e1fa873caca30c541a88633229621e43d7932b13f603fc612480d901a430cb285815862a0d4415286b128ee1e943cc93ff03f22c7c56182e12ce6192c05281fb05a61efc0cd93a90709603e0fc82eb041e0cd2bb8c2e105a959560fd863f052e09faa09d1cf11021ed48b484b70aa21c249d0c5e50a6523c628786c322551e6e31f82808f331ac435196548c8b25a4236c53f245106260b79413031107e6478867b062a0d4415286b128ee1e949ff86450f3607e431e833305c20b4c0cd96730f7e05741c2828902ca19dc4a080a5050207ac89992170f6a17944b491690a7e14aa148c0ff265507e63cd8645062a0d4415286b128ee1e949ff833305c259cc16a82d30f7e00bc0ae8385038603ac06081650522259444787990c6650cc3a69217093a07e4049846c8f37191418a8351054a1ac4a3b87a527fe4e8431e833312d629cc170967305aa0b4c0ab87bf0336285c1c280a50512070c07580c10502))) (q (ReplayFast.packedGroup 6 0x4dc2c2ec31b1365616e19089f8b0af615c593585995d20d4457d5857a30a2e0a9f1c7070e0a179c9f1585582ba2f02c29c5410aa6304a809d0131e91614614b836eb09f0d445c1584da30a2dba341c33f0d05612e2a9922ea3d315a48f45745ae8a4baac24d1312ef94bc69bc866125e1196632c8606b08f101c2eb58458c365ae2c0dc3453035610e31985550e0158a62a89629109d6106246983f87f60f6a946c6110d0219d49469228a70745349c1870522d21a0423652c7903a206c8b090ad08da1a0438248219042455c99e870722d219d42ec92c6b07b101cac9583b9d2e04a477758398f2e4baac1bc41325855c862be83b52e4160d625b854f293160ce2a7928eb0631cc497f5821882a18cc96158158d561c025dfc6190df126c64d88165177d604e29f852f21b6209ac07c52f066e4c02c06c66d0ce21864393426183ae05dc13081b4b00f0d2c4db51fb838247eaa14c75d0f0650a2c02c05501255ff611a95feafbb0cc4a0d57bd86f63fcabacc7270cd55d2e95a977cadbb106c2538452ad7f0ab437182052d3e0c44af9810eab730234b41820b0621210e36d929d096e210a8adc1ff0ab60cc430c86e322b643cc12595258ca655baa19c36f22454c2e1e886c4a6131cb43b58106a47f186cb44869d23ba5ae286cc205222524d62a9928e9267129c31e91ae919b08149854861896e153c90245e9adb2219a218c0ff08265b8c2bc852e843f03fc29e923e8313062410f816501fa283c98486a32eb1087e07e85ab13fa50cc62141898bd21a9443088cd01fa5d6c0b2861905c20ce407e82a50d6224cc49a8acf186e07c48789237051e0a3414587b30f621f843c688330f4a20a4169815f119e2f8c30a8079043e05fcaa18189229216743bd85bf07321ce436983e707e210c42d248cfa8b659222f4c861119a059443088cd01fa5d6c2f48c26919b03f41708339054a1ac44fe897521e248dc144828f05160a343d987b10f6a26343f087a5105245a431f82d502ba059c86c89f30cf6186435888cd250219ac4e485bf245215dc36948cd8d4a280c33d86b1119a034ca92945b119d5496b2488cfad562722466c6a5140619ec46788cd2b721bd4a929295218e16fc15e974b0da556e646788cd2c9254964e48615253a48a420994f10aee15e4217875f2b721b4a86cc16705c20a943588339246e1ec43d282d303360b5441490f1051a0a3c07e88cf119a1b74b6e8eb90b7e0fd428d91b713ce1d7cb5a94f11412035c9b7486181fa2184352952502ca436461b552594064366199980e90c303f4a9288610bd2059461345e982ca17a248fc14b06d5218607e89fd2a4a189c1708339054a1b743588483066614d4c0789f31392280c43082d303365e5486c891f1319549631382e1067203f415286dd0d620c5418c964913fa27244f9980f140615fc306886105a6066cbca898d03ea43648e697bd141143662bf82e10d6220a4426963f256612dc2df8a092d6a279a430c60d0826233c46688d1041e0b843d387a30f521f848b08861253a3ae4b1f92b313ce147c28e85c714125afc4ec853d21b214bc05d92152a495ef620988d1101e4a744f387410c6e5afc4ec57958c7e07ec14b97fd04915d664ba96f1141d50ce35182e102ae0ce415286b12e024db43d187c110b2607416a82d3070a58fc07581c302c20fd4bac976aa613083c07e85ab05c20ce415286b1119a233c50786a32e024db43d187c110b20b5416983852c7e03ac0e180c10b7e0fd4a19944f2cb2280a2f4c2e102ae0ce415286dd0d620a4407f87b10f6a4c243d2882922d2607416a82d32c7e03ac1fa81c702c25dac25b84dd0bd15daea7e80030e7d5d6e18c831712e95d6626c90eca1a3185cbe585cd21a14db618d936cade35bc491b5757882620daba5c6c90af6402c3308ffcae87146c75c5723896e43b2b80c6a31d7221649b6c7af0e624db48e056fba56a4902406c355101906260e08188adcb1a74bde56d98db65d6ab5cc6e32ed55a461919700ac6f0824b48562186365ae2974c53f25d1575e30b96d8aa9b161c982471f8d821c7aa85c61b2e854da636f9368a90b1c94b2d510ba216014401a8492a2bb1b8c8ae5479805a542aa3bc0272a9910c62f284308b2b17042ca92b2a8b3186c33553398b9a4a52995d773018e0552970c2a52fba48f289bc1f5226e48f296ac40509654b460fa9478a49f1afcb91510daaba476cba145eb901e205442691cf0bd60bda614c4a7091924a60bb81bc923f1ec491e48b784ce5d72420c6bf25de5c8c29c92e09047458442244e7806600bc2734819814a438a207c40f10811fde24c95d68fbf01e470947dd903a15f23d0d1c924791e6697f87f72cad19160fa82f08bc70c6c96886ea8b570c6418d8a0e88671b0cc0341f9852e0a020d2c7a105a503f635881f906a203f48eb91770fba06942d582e10a72452c2f285d9054a592430c86fb0f3210cc2a885590bc6191418c829101fe51dc3da87a5105245a416a85310cf612ec984963f0f3b0fd4a7e46459306254432289dc8bc703f48eb86b106a245dc3ee914b0bb2179429c85ab03f2069417096490c321bec3cc84330aa20a944fb8929124e0c6414880ff28ee59cc3da87a510521efc8b482d505a60e14b7d80eb0182070c33d93090bc658fa219c351054a308458d89e917ae) (q (ReplayFast.packedGroup 6 0x45a42198bc127fa2974080852f0a62614c33d8689066e4b4a9fed63927f9452e25b914aac7310cc5e0979f22d219eca2bd80b13f14ff6308843317820c6c374886721c24ff434484b71826159c36093612f5e2c9c19b8644a7fb18442198bc106361ba443390e12296304c9f2d36130ae2c9a8a5c4331782515c9f28b82a26716242c385d68d1710cc5e0868b0bc21764620831b242e2e0a345c4331782616c34550c5b0da219a345cc4108662f04c278c4108662f048a585e70c5a58e43198c3917fe2e0c15286b722661a2c8e786a710e6220461990c52f2e304c2a88c22a2973104c548867215a62948a547ad8f5a62b433e93fcb15b452c33a87acb15327e421994531781615e91e8b82af3f1ed44fc8c2308662f0418c80ff2db62e0ab8bd23717054e862198bc1067e4e82b27d16910fe20548e7833f27c552ce2de85b90722593aa2bc43329662f0212dc34d247a069c919825aa75350440da81d905893e460f081989bef0ac4104831288674ea46fb84332de537de593979f1bee2e0c1978f90a4fb55bc8934f9198821adc31a927d15965c5c61f914b1e0b21e4398883e9bef5e7c93e8acb164e0a2c9d484332e2e0d8c156832f062627e461f85fd0416615c6fb8b8327525d2460982df24fa2b2c30993a9184662b414581ed023e20fc43788670f1a4654b59821d10c22f7c3a38bff28ae525a6fbcf911e0a529c08a8df6b0af10cc9d48363055a0c4c10589f924fa2b2c593828b2e2e4f3c76480871dfa04546f4579f964e4ea4219979f06c64cfabcfcc410c6a2e0c35b98ad24fa2b2c14581ed2e2e0ab4bcf8c3f0c26452c857887d05b65bb63c696ecaf3f10cc156830d188218d49d48b8324fa2b2c14581ed2e2e24b4c2b887d0f2a096c0d38c392f3e62a2c56d27d15960c8c4fc44338866308ac29d8ad0d82614aba3c2c5296f076417447df9d9604a473c4433886631044fc94b7086631043ef8c3f2dff1c94a4e47df93f210cc62080f724fa2b2c37287df17be515cbd78539107e219c8ca852d315e14bc25b84152e8d515e93e8acb0c260c8c96286c1182612dc5c186bf18721b94b8b927d15962184296853117fe14e42a985ed14ba62d441f8b27249a21bc14581a701221e5412c47df884e5c5c93e8acb13f25a0c29b87de88671b6c93e8acb316214e42ac85550aa229745ff8c1313f210cca2b8bdf2d06185403c8413097a27e4496810b22aa5c5c93e8acb06465bfc18283011c015bfe5c1971724fa2b2c37186a10d8630e441d8b2706be0cbc955483b83da0a2c41d5457925a042c8aa86e3083618f4af484a70412435e86b848c886762c42ac8a5d13f21544609855517fe14e493e8acb187e0ca4219968513f25c5c93e8acb17be5a0cb7f4433987e5c5c93e8537083612f42198c390c5a1acca2b89f927622b2ac58c0f72e2e4e8443c9161316258cc5ff58b1ae2e4e8443c916101ee1b8c8ab852f187e104cc518bdf2c920bfc1818d6b2bd14e864138b82a47342b48ca84b70aa24e8491c571797060d1462098b1164e0d0c52e8c2324fa2b2c1569717272203dcc5acc3f26c2304c25b883f10ce465443096ab17fe466c5ef58b38e4a509289ec62f227962c61a08b82ac671054b1958af81f662b4297852d082a12dc5ff95951825615e1af9856b15b14e42ab955717fd629e29c91a530a549f6b56927d18820d8c9d4ca5d02ae27e293ed3a9125a1874196927d18465abc0ff86e32d4a063cc5385550ab22ffc52e810b22aa4d62c53c2ad0dc64ea493e8c2317be5abc07b98a70826603cb565301a60214ba9d4cc230c76310431c8c390d6618f45ff96ad066e5abc07b8415275149f6b5689f924fa3104a5bc363296d49f6c52927d187e156cc56527dad5a0cdcc5685890b0e30e493e8c32b15b5ab4b578c23066e03dc0ff86e32bd2453c5ff840d275162a66098c23065e1b8c15698a7096e1544c54916910fe27e4c558b272d3e52dac55c63506921c22c54c32f2c9248a45ef58a78d661ad461c94a31825629635b8b82b14714bc209853517bd58e6344867b0bce1764bf552dd8d121a0433d831b067e589c96e96390dd162860a8806902a9627e2d589b7064e2f32254c4a929c148465f89210b13b15e4826589ba3921912c4cc0f72d55625e1da93ecb12b14ec2a18b5c97ef14ec2a18bf69853106c614510383fe0cb488158938d5a1ac45c74e6f9cde04a47605891a48e15b2c47c15d147d623601891faa35f18ec8d7570186365c02c45c5c12155622619e86b1054a6212c43c10126ce1a24296588582425dc2c41c4b7020214cac40c6890a6561fe35783bd0c5e51ea8fbc6af23ed526e31c949ab0fb0ff41ec45a58c621692c34c57f30d158f630e963cb0f705cc10658798c16487497f548f8d5a523ab12c5fd0c3601948939624b0ef089ca535831b0622162c3ac6690cd6033c259575d9f86163c7a14bf9818e09a4bae454b8a962fe2c39c5bf076a493a219c64307aa10cc09c8494b0e31704b2547eb90de21b441988290fd60b24959586f96ba03f45d0547b8b8251ea9ddc345277658fabbcc3452ef161b68569184b0d717049e058438c6642d2971d19525c5436e86d9842b0cb1aac18d9864b0d3183c8ef58678e0a0d2c1a28944b0cb490443390ad067e1c12c31c31d1515618607e89a0b0bf0d1441353718692) (ReplayFast.packedGroup 6 0x1a42c482c521fe17e43008281050e62d42ad8bcd141e0d7c0ab8a688b9752e41938325131a58f44ba42df81ca634a03bc5890b1a093c0de807706d233dc9e885cb1a5501de47f96af11fe1a74300831100ee1624127832f05be172e1708c4c85bf16242c381a7188a313c353974515ad01de2c4869d0c0223fc18883150b0e01dc5048a030c620cb41978975141e4894c58879080ef23fcb578cbf0d3a180447f8311045e16242c6824f037a335c01393d119e20b7416f82e1062a0a242c38a651276311456886310d760cbc0f6922518921e4c3c8861322821e2c43a85a9043a0fa403b85ca94cb16242c681bd1a0633fc26898150cc6340247fc5890b1a093c0de93d111fe33c467b82ff06fe33d247fc24f0b1223fc0d398c314ca055c5044cbf849e4f442c48cef11fe32fcc61836f2db132fe2c48587034e3114300869d06220c54c6b8cbf065a0cbc56b8c4f14120454b6558d78b12069c14596af15ad33be2c4858d049e06f467785890b1a093c0de93d1070633c2c6ad4b9008a5712c69cca5059a33d2b3ec6bb0c620d34b3e4c4d989a2e540d38b3ab1a32834c67c9a3031226da9ecd3d907ea0fcc6c353d9a7b2365ac66c3e907ce365aae4c60b0d4e572497f58cb87de0fd46b958c98b121634a5455019ade163c67053d1aa024f442c3858902ca5a32c63c4cd0df95406a8082e8b183630cb445501a7aa078c68e82bf2a0124fea5c8310927b630449f48ff920e24f40d388fea9eb53d46ae58c59b5a35ec2c78cecb187042c8aa58c1864e2342c5fc143062128965768343144962f6300869d0b1a162c57688ff06722bfc8a88312b177032cabb8086b1731024c5b56cf8bf217cc335866f2982079cb6758b783ca44ca88dc66722354f462c3858927a162d62c3858d2e2d62c63989240b15b161c2c481e7315962be6308d4508563532c56c4030bad2cde3078b3d166e2cec192955531534ad495956cb8d4e5b2a63dcc9d025231eac53c1d722d56296026804b2265628e68b8ce7042631b2c3ecd0519b6084c62e586d8396073c66c4557882a155ac2dccf10b4634bac2bc4450765614e19296cab09f16242c584f907b5605666b858f19f160466a886cb1a515d662df85f30bf25d62be6c6010be6091c14b829d22d55e7e0508490af2f137465057538b12162cc3e422f8b0e1634117971783ba0662b77cce70b1e35d2b70cce11b0a163c6b756d99a560e0c68656cf880e44cab46ca0d1406170450456878bee17f433551eb880a47aa9d3c6a3274d58e63099554ac5f1e2c3c85607a11e15e484f55b1a13215ec84755ab9fb20dec82f548b8be2581aa2bc5410a5d20c6432883121554bb625b92eca0fb422c748846320f95136744846720e9504e848908108c63a5a9fec04927fa14a23eec53d09321f729fec6c1097a14523eec7dd27cb458439892290cf64a5a8dcc63d007600d420d91b8a3ab1ab48ea53ab8c6660529d0c0490a514b8632086bf2dd5472e0f691caa2970c94309834927565dfa28ac037007614528a2c867215a44f61a29176a1cf17049e550d18d26522a73fc089011e1874ab74e3b87020dec80f4c41859a06b261fc03b2b611ea631b82a506721af40d3868b105e20d43d787350f5248f48a2913e9873106c1d297e4986704ec0724c2383365f3212fc6db28d61a14b77425984be179c12c4c13a89a16a212dc63104b51eb631a87ac97ff18b40f886152b552f7e1979678978303dcbc34b278c260ca43744acb824639fa52ec4b71c7527e62e6859a925b0fe41ed44338866308a39bc67d0dd11a2e35c913c8bb71aec9704433886643442ed4433959610cc5e089f901fe1a2c61f979f22d2628cbce45db8bb631042aa8bff0ab2297429c8acb08662f044fc80ff06320cfc39b8c130d1630fc36f979f22d224b4b248bdf30161a2417991cf110245dcbd18c3930222c9a565d0e71872176c620868b187e0ccc56598a50e6e304c2198bc10bb6310419f89f901fe4c348e7888130062ffc9bc83d50d1630fc30c8c330df219849d096872f4614e452e96e1164d30ce39b8c132f2e30cc307864307aa1b0c2c48433178227e407f85db18821a2c61f86df2f3e1f8c8b4892d314614e42ac889314ba2f7c5c1841300f212f4a4495ef086a577c1cc8396a1cf10cc5e089f90bb631043458c3f0c5a1acc1998acb03e258ba868c5db314a31025c1c4230142125239bc5db18825e7c8b48433178227e419f85510d6a12dc18c80ff0a66504cb6745578aae14ba2edc68b187e1c942ed8acb0d16494461f45db8d1630fc2ed841317be4a043458725187d176e8a5868b187e1c949f28a5d08662f0418b81f121ce15fc2c085db170630cc61c92370e6e43429f2c43317820c5c0f8868b187e040419e872527ca10cc5e085810d0a30e4ba9918ea7cb1a2c61f90e714ba4f9491350e78d1630fc39284331782214c6098b83096e439a9f2c68b187e1c94bcf916908662f0408098a73145452ebcf916908662f0433d914b28ae2f7a8a5c68b187e43de392928085df12dc36e96c505de5b62345d0f714ba1a2c9fe8bdf08662f0418d96390dd6452c4338c1321c24f92b1cc43317821a9c61990c9159620fc43390e12e2d43de2198bc106365e7c8b4810121ee473c43986eb0dda19ecb4646ef8dde0bda9fec4331782616c30884132f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x35ccc6586cb1af634b45c582c119be54540e693dd002214dc2ad86f51a8a313c63284d50ad6117c9f98c4698cb03cc39f80b10176023c6324c4f8af6311e6b886670702343a49fcd7b0e4e35d42ad86f50b223514300869d118a25c418b8c83136624fc6324907862e26aa2c8c55b0b223194c6a8907198d2cde224961a8b23046c2c84907822e16466238d44802335d426680111aee15dc6b943c9806a545a008c4cd1ae600446bb868f0d36164426a850f0a2a5754285847b079245546458b370a6a241c2569576920f156cb0d8c650166009401681bf01e61cfc4838d7903ce43bc33094c0966f133434d868f1aee00442c8850b2baa11ec92685368b2335cc2c3892d1ade136c4ee8c0f166e305429b8449189e2ad42c8817f2b9116462c38c0f0c161a9c2c48c110c0217cc12583150b221ba2627c587181e182c353858918222c9c2c8c86f105616442e08432966f27742ad85352c362cdc632492d8b12162c4964b37956a01e45e940119aee32740088cc7024e313c65480eb166e1d8c4048c81197d313e6bb8011198e049c64e803722aa313c0308c65022a31e465fc4cd1ae531e66b880c301e6482c6404c4f806e45540298c9d1ae235dc2fc85ff191612442329569139e1d44266815f100a32046b94011993a35c46bb84cd1ae603cc63c8c8110021d343ac8011006e545c8aa8c8b00a655a2008cd77189e1a3c34d8ca90a1e0044a784c9d9ae215e46bb4011922e2934a5c95170022319259bc0d3166e037a641c217042a337cc5a8d0e990335c41f8852118f335dc2fc85ff0b12162c26a8b3709b632a46b7803701d20f7cbcf9154989f04b40988ca9191600dca8b4c4d83ae09a48b54c478dea35ea5e6c05500f52f1e136955e971700c4c648cf8966f13542c4858b09ba13846b9983f1add2b4601881c70e71241e1f098cb07d2613c6b743b984765572008cc8b016601d4016811f0022241c5c5813b028632a46bb80eb166e1d443c183b915a233e259bc0550b12162cab4958d1ae2117c23395d31add0ee6012877d07722cdc69643b98eba1a3c34e86950b12071416681ad0e7a038c1f084d5077249d46b74b8b998e034c654803724d92cde15f8d450582337c10b93b89663071416681a895a363246228d2d0706343a483c5f90c02241c512c287188a0a0a483cc8b1aca241c02a80b3023e28943a88783002216242c681bd19f22b4465482d1035207140e08d2d0582337a568cc8b1aca241c03a803724da00dc6b2868f0bf204f4391807731860cfc54fc34515b9241e2c4858d049e095c4834a258b1216340499567049e241e0de8cf88f2702d40608c8086e354a4a978d2885bf04840918c7880ef0b7c03b834106e201dc19b98bd14490dc603b83370bf218042c4837121fe09fc14b98b486e34f443c98077066e17e43008371052e09fc3c8975916610dc69e8869d058a1e4c03b83370bf218041b88039188a0a0ca8b831306690dc69e8869d058a1e4c03b83370bf2180413f8287006a0dc247fc343067229023c9c79305be01dc47f82c906ee340c6228d2091ff1e4c9e88d3a8f27156c16f8077066e4f442c385890f2623fc19789b1178e2a7c1a1834114822bfc48382c30c0216245688c450cc6591c69c985b22565322568c5f90c022b4414149078f26156c47f832f05be0b845e548ff85be01dc19b93d10c021a74185834115fe17e4300869d2dca0b14c5a827e8f2701dc19c82df85be01dc19b85f90c0223fc622879315da0a1c4838297316a2cdc9e8951a966f1a741b8d51710b60cd216fc8ff27a20b7c3318d3b06f201da16fc2df00ee4f4469c837129ea36b216fc5891722161c16f8b8a91ff16245c88587171601dc9e888ff05be2cc669c83771a3923fe03b83370bf218043c8827f15da1e4e4838077066e180434e9431068e0c4cc618a3280ef01dc4d18165170d0b7e2e08b9480ef23fc16f879300ee2cdc5984077979a2cc4622807727a234ec68182e1059a311c59d4c498bfe17cc9bd84572aee449a623ccb714d20392622c5890b1a075c0dc4a6994d200e42fc860106be47bc5344bcd8f261c9a5d4c6a72de12cde14b833496631e4c9e8872729812b46aae987c94d31a74c604a658bf217cc335498dadf25b244ad493d82021504994493b83e25faa47fc07711fe1e4c49d82e1167524ee53c85871662162459b48ff91fe0cb416f48ff80ee1e4c59e85871662182c35382df062a2bfc15292d3131a03fc59047938f260b84506816508651e4e16f832f27a217e42c385f31a561e4c47f8d390cd619a4117911b29922f1c0c48c4691ff1e4c197879106d24f442fc85ff0c0223fc64182810cca62dc69883fd091e34bc2318ba90312301a47fc26d29811e4e37a93d11a691e462c4858d0b57076c0dc42df8b5635043c993d10d3a18041888d290f22162416298c321fe0b7a3c9c793194a4f44694879106d604ec0a2951d0d3a161c2c682c5276e49b23c9d3d11a521a742c482cd19ea43fc1624791806e00e4c69478b993e32d42d18caa8b9732f464e82cd198116ae9e8869d058a161c2c685ab008e06642ad893c8b571a7403b86010b960c442d586e5313d16ae34e860100ee172c18893d1058a16ac5e6855b316a54722e5c5cb0f1616aebad855b0b551e2e34e86010f162bfc18598c306dd1e2e9e8869d22aa) (q (ReplayFast.packedGroup 6 0x161c2c48c55013e318418889b105da318c13681452b0a585c2858c7123d6049c0ee8a630b1e315a04fd0cd190602ec3c980b518a2313462c8c690cca31cc63e8c670b4600442c38589045e315c2c7809f028a056c531409f98aa1a3c2fc86010d3a161c2c48c63062604944d88a63028e027c3918c811659320e6418bc7191d320e3c980b5178e199c64c4c7d88f62b4262ec011073254042d19814978f00d4030915495a316242c595d292730e241df47858f0a03723c9c0c101861e4c6b88d1300c2093468b407f87d246da008c011099e01fa487c0c7178d221608a92068f171ce490085248eef031cb054525822a565a1b9d8c919f501fe00884d100fe059403f8373004a02ec08a811b1b26332c6aa80f307920afc6498d35005a14946d083f50d96074c8fc452580fe149408d8d55057e1994a63437386e631b203fc52500fe19846d1407f8a4a0dcc2c4858d00fe012c06781b915a101fe44280f30b0e162c008852507fe0ecc21383730b1216343c58d7118ba06e40df8c6d1a2e1ddca7491db1ade53ac03f83c9121d1dde1b985250b0e162c00883ff0766221462e8c6d0b1243fc696858d037206fc0de878b1ae203cc21390cd01ca014c04f807d12721dda62ec78b06e62b46636950306e635c444280f30b0e162c008852507fe0ecc2138589004a2b423c5c88506e6161c2c48c4518ba00dc01d8591117e22ec457878b1a42137c2e18c7d18cd3176008852507fe161c2c583b306e631746368c7d988a221407985870b16004429283ff0766109c2c4802501762b4656894e923b635bc67d8739240201f4ade805719260f246654ad18176009407990cd00a601f49008da119fe0fd456847778eee485262ec69b037e0eaa03fc0250b0e01fc39e820f04261d2488f9597197524e62c3858b07fe0ecc2c48033005a32a4646477787ea1ddc64b490f804a161c39e807f0e92083c10995bd223e31f23bbc5870b1600441ff83b3084e16246b783f5225611dc22f87771b4d221629288850cca34540088383315a34ca442c0110a4a0ffc2c3858b0766109c1b98c6b017631749008885004a365c4878d6f27ae33f449c8ad098bb01f4ade805719220f24664493998d618042f985891a620afc160824b1aa2339410b896e921f14941b98c6b110a365c6bf80bb004a161c2c5801107fe0ecc213869b007224e464880c90792332402b807d0e92243c1d54939817600942c4858d2b7a1d240dc890f837e0764698941e910b161c2c5801107fe0ecc2138589225633bc23b845f192236543bbc131280914966c98d890022161c2c585f306e617fc22c83b307ee0f84a6c80f30a4a14844038777018631b40128d81006646dc0e981cd1a6a0b0467347778022161c2c585f30bfe11641d984031b4114966c480110b0e162c2f983730bfe11641d983f708060f840278da10a4a074c69a85890b1a0b040dc8cea8a4b13543bb8525004a34b416082c318ba0dfc630477781ce53aa292c0f3018653648db88070a4a1ddc442950f057e539a442d4d929ed1dde6c084d509be136c6ce955119610dce0088c8306e6030c6c443739af2004464185f90bfe1ddc1e48c4f297200ec2c89509091e109c1b98c971a42331c48743738076313c6b293d929b20dcc44287f5101212946c38d7d195a221e26f8520910b00ac2c388870b8217144428042910f00ac2c385891272221c2e3804286e717e49ec94d90be619b46278d650b0e16349db83728eef360c15f877718ff332c08b8d548eef17cc6c182bf0dfa0b040088c831af24f64a6c85f90cda32f43bb80f31b251dde2fc85f30022320c33680cb0d3a180415f83110dfa0b04671916b18fe0184ac3955d084e0a5c0539505023e117c3bb8d8898ff31f463f911b190d45ae0f194de997b078c34e8601062216242c68cc919763314079911b037232f288dc027006247ec19283171369433601b91549b0735e40088c830bf21a742c385f30b1a19b49db82c5046a5a8c6d0842729ce36248668d9286e7364c6738373196135ee1f8849f23ea14826bcc0110806536c8994d77824656ba6bac047226535ce0908cf89ae3030405d8c5a9adf63346bf83f51b09359607980eb195d351626f873e99f700cc0188cfa9a6303cc0788d329a5b009c0128c5699c700b40088589024634a40b5824f0ede1dd43a693df08be44ac69691b7004e338cad78ce09a5b06fc8b58cea9a53048c54c95f8991f030c6474d219b2e54b46c24d0f932a03f44d445cb93c6302c5b78bb101fe172a67cc0d329f933d62fc85f30cd933be23d912a99bf17e42f9866899af17cc2fc8669316e19ba663cd8d08c63612660c8a3118a03f444e4cbf88be15245234ca9894e44aa4e8c9d3195227423aac7870ea932ce1f3960499570c7c3744ca98b82275264ec7150ae1322e30586a722f1320e2c3858b07fe615a640c35300ed2fae5f5921297172e2c6c584631b0531e6353987898cb32cc63284db09ba32aa632cd7f09c232ba627c0372971311e37a8536971711942338d7c927f0fecc2745918d1e1a6c01b803b0a210dceaa394fa802335ec1b980110e2a35941ba83791a8a0afc6964373927e01dc5c58d750b22311c6bd85870b1a156c7c88cdf0b7e198c37a8d0f1a8a08444b6837d06e64fa22c8cd750b22311e3938d7a971735d42668d79127e) (ReplayFast.packedGroup 6 0xc44a21869d26b147ce08a96e28f0b030c36886cd122a47ca049c0d3026a0422006c53f2a021c1438391692709002e0e194290ea2024c005800d0f0954a606984dd2b514c8e1b19322953302cc54c9348aa3f0c6491e551782a24fc40a7551583ba0b12a81c3f908f657aa17cc2a501fe0be2179c68905e5540629f887f271e209c0b2899e9db703fc76d54fb81fe53da8c6c6df0c724632a7bc31b05ea473c6bc88730cf61baaa7ac5771fa9538625694e0a9d355bc04554e78b6243fa872c6150f1a1f8403c90e4a9bf1b6cbab54db8752008aa6cc41d072d38760108e19a3120e5a6fcc025005238746fc86cb1c3138be70f8de10b4638ba8acc3452c5513a6855915922a50b3e16784e8a2631bb48988860924f188c0ff832d2d5e065c86496a4917b249c0b288bc821b050408654c9837606f4027802107b11f9e35c83bd0c5e153c20a84b70fce11a2a61c6e3022135160778d44a9831874a2a54b38c6a4f72a4fc9790516258aa4ace0f04263d3aa46c63b2e1151eec2c835706a62d223f5c60b0d4a4bfc3f5917aa8ef1b84bdb54378d320ac40ff9358a3a310148e8521b825e486aa0fc53b293d50561a29812996700cc65950d18d3e43429f9c02731194fa6352987ea58f14fc96353dd8d6a58a29c1c53f27054f663589770a7af1874bca53298d4e4ca2945c63d251520662b28818919b1b8c4664cab8c2632aa65fc6ff197d23fe1a288fea7a317eca5944a9883612a2996c5532659468606491a092730f8c49c4f41855a3d02211c1db2b4d028e21180a2a7330c94b1c5373838256da65ec72519794d4605a95f889831304bf24c39898230e29a4c0b330094cd630d9348a6670724a3b51ababe646aa994c6d726694aee36d93508abb1ad42ae528b88365c0a8e6c6bb23994a1e36d953ea4eb1b0ca4651718d4645c290ac3832985484e1a2967281c303bc0704d17880e49ea148c0292ae5002619c8290800f10ac004874900fa001c0078d16a41708c4aff519388561492862c3791fd53b6e190928a8abf431494b435b806a00ec2af84930ade0d6c76d816511193b6e0ae835a9cb33bac0948e92921b232c4549331118923b677581351d2521760918e468e1304049b991c286b73b6c2af88ed006a00ec24985391242243431e848f20fa24ac20988e50e1223ec1ad885d10f2458472c852e8e1341f449586b30c5a104c4728911066e1c2443d88790f4a4584297852b08661a24c428902a0fb1b0cb754edba372157a72cc0fb116923b6476893702b22342491c5f10bea123a48ac0f301e21b422afc571122a157c49188e51242244c20a907d232621ec43c882922c2396401d803702523b6c2318ede9cb32484472803b007200d401b8e591c920484299867b0d0212dc48b850d0a2e10cc9998902a0fb00d401b812f02563922491c55f20fa057446e49158ae224dc49189150a7a41f601d803520f9100e20183b10bad481e94e928710c947ee4999247094e186c20d863d0b161624008959f0732123ca85937b2a3e47e614b955ca26724cc92381e5094e18f420d848d2bba0ff48994d699266491c0f284a70c3618f420d96b708a6032c1cc801122e65ae41504c638022318c2158d68a25f478c24595d881531744897406ba4ca02b405484b300d618fcaf351f588be32fc523853d14ad1e2e012878a9a5302d469451ef87120f8c1d0473b804a02fc39d41ad82de550c2e081aca3d704c40b551dd804a02cc39751a188f602a28bcd263112d45ae2439402a2ab586c04482392add446e37182ad2945432e1de93ec8c970294325835f2575206632586c307aa16f440c81b322f9149605d85249cc709541298f769caf398c72b82511cf941e634c91dd2341412600f81129e830cb41624e6987065ef26d3c0c92829365e31482010106091a6c9c0690225360e349869f0a2a5f940114d7f804e4e626bec0ef01bd028e10380a300e535e63da91cf22d221cc2988d718bbe1bb26b7c20504fd35461c08e6904a63d9a69ac2910f6e5aaa699c03700a134b68278e130856412268bc02908560fac9604d15a47a47248594d13ad221e34437938699fb181422b4cfb936216fcb604cef896e14c2672cfab1be6085c7a145db8672176a12dc1f504b5338e3578842998f069c3454cbd8c3218ec33547ad86a607d43d64cbb81ce0552656c53f2c9e11b2654d64f043d32661449146992f1a9c94b4c9199061e5c9984c8fa182432c9d54c8d868a0b841c24c838a924eaa640c2151e8131f630b859c98d312dca354c67a38617b4c434c59854a0d0c18d86a32fb6178c3d1988898af150c83c4c558d46525249dc6131275314e352947a922300e401a86050bf60a1a2afcc530ab2157c4884c5391ba155447043f787ee60aa0dbc0ab003e0074035806d0b6a06dc1ec4c5181920fe423d954507b131361a5833d15fd2cb626186a094c714fc4d54793844e4bd2176c15d1359056e2248536816311dc568409f8d1e1a6c28883f929d100f601e80b1002202ec05a8793190631a46288665189a31cc62c8c7d18ce0e242d1809f18a60f2462a80d30242056c1e1943729e1056e63e8c6700220e642ff84e109be31c4635847d080a1334a9e409f8176320c05a8c51006a545c64180bb0f2602d46288c4d18b231a43328c7318fa319c2d1803500221a3c34d86010d3a))) (q (ReplayFast.packedGroup 6 0x265c006853f2a024b1cbca887d10f645a48e989450f2a20a4914929d0cf626547bc89d313264304a3f92590a2e0ed4048850b0a2205248f3897729364ffc4ce838106fe44fc2d186ce93a70abc34e86930d3245f49ac856504025d642658d8292fb274c43a897c90ab186442a83a7105a0abc15682a30e4a46f466089f912be26644cf81f1062e1aac17891cf1102320c8bb87051326267429c854522fa4bc44ca49f9855a0e9c8de8cc1055e0a8c0c486b712e210cc18b923713f25f7c9ff91cf138a18cc4c4888122be27548eb9375094e14e48cc8956a42f14fc4ed51bd934645260c48a0c9ef318d4316863312ee267440c899293f30ab466083a7105a07c418b8615246e485ca0091cf0c5a27544408a052bbe475c29c854525e2278a311c82d10f600344f743a7855a0e9c4da86190576188c4db872510ab0ae437d4623855a263c4d983a7136a0b844d686b1105a1a7c34982a30c4621f443d88330f4a20a49ec82d301b2066c7bc85170a3626a428883b510aa26bc35292b32c7e46f44d848558c3227e48a489b10b7e21527bcc2e10d623ae436986a50b7e45244d743a7855a0e9c4d64cfb874a008a1d3c2ad105a263c1d389b70c4621e4398887b105220fc97f8961135e513c2df89b30d4658fa311c6b72efe209c9ba89790a8a251c95889a8874f188cbdf836512f20ab415789ad26521c4c4c788a3105a1a74151869913661a8c1708cfb2f3e21b44b0929725fe18744d289af22be4c4430383a71ef14ca634991a9055a26b4c0982ad2e6e269c4d68623131e1a4c26a85432f6e4ca406d89472bc225e44d5886128ca60144b057b781d205248d45329855a263c35e89ab096e26b437282a326523bac4d78537252a43242df89610c2631544d95737855a0abc4d686230c8e228caef898f105a1a74151869913661a8c170979f12c2594c30e89790c0e08040118cfb10da4a5c97f89a52e6e26ba67dc2e10d621e9441482d32c7e066c0d38cfaaf3f5d144bc83652f3d3de610095ee8c470ab44d6862312f20ab44d5898f105a0abcbdb86470c82269c4d881bd0a7a069c7bc87111ef55ede15689ab0c4625e434987232fe22584bdb89a7300a2184c09c9a90ace5e7ac02c979131e20448b4883310e24bfc4d7944f0b7e21d42e689b0af6f0ab434987230ad25edabf8c539135651944d385692f3d519630981ed0dae105431b9465106e204443792050cf64baaa32c6850cf25262311c2ad1356263c34982a30c925efcb999361134e26a44d684150d7a12dc4229329102245a44d787e110e2188c41f89608c470ab445193110c46065c1cc9465134a18443fb57bf855a26b4156979eaf6f26b4bcfc15d128d4ac69b08a63136d20b615697b7131e5e7c349833706820d144bc89b72e6a4d8441689a7135626a44d689b3136a146c3518eb925622182bdbd79f0d260a8cbdb97e52e264d8429c98052fe20ce44cf89952f7e265ac02c6932f6e0cdc41657f58672267abf8c33913415f9619c833b12ed43a631790e8a8cb0abc34e869922be519430382072bdd5f6e8af8456af7f1a8c25b86af25765752bdbc3392f6d5ef629b9708af6f0cfc4d1579faf3e0cf419c8944af3f0ab44a38343131d4ab625b92ad10c14c7e35f882c8e6f0c7c0f886130e6e0bc2858c101232a438498f90b0af2b15042098708af234a8406e50798d3a41e2bbac21d280a09729a2d34523095dc6219816512ad5d7e3929250aeb312f49fc817b0d415d5e1f88cf8ae131a7c26957038bfe17e424756f987ea03cc2bb873eadcb00ec1fe9592ab3303341ff9598a41303cc90456e3819200d4c1e56cb81d603cc27256c98d7a268ab39c1790371393e09081291c9d37c62f986f8948326345204abd8dfe2af46f88abeac8f27742a889e8ac732c4c2a88b1a957b2af429f854515652af6562853b157958b60a68151014a15aa794c57b1e51442eb3b910aa9773cd46ecc0f912a25fd451d40f981f252ec4d640f981f204044f44a4b949637645308c170aa6309ab14d0070af64002a30c03903b60142a17c1f12fe137c62a88ab49bb33764bc88a529bb31564bdf4c81a8c2320410882171be132066408dd8a12350bc848486b854a07c4435562786ae25e2b05c217181b163c4b64a578426381a528cb5f06a2300a525ca4b0a9a151c2a08c0c9497292c52b853b14a1292e2a2853f149558162bc85772111374e0148027004a374a1a9c3532ebe2f121a9d77506a60d4457255f98d6e0b4aaf5c0ff2c652fc629d80ff082658b2218d16908612fae5f88bea997f14fc2aa8aac948b32fc29f854d1489579eabb8112a4233a8c0948e5097d72fac9088c26886301e430a8430abbb09d49328606abb321d44b755cb9f220b12563c2ad065e572a410c5df0cf614aa1aac3550a9a0404410496d92da2b1aaeac6a306361baa4b6c16512d9574e24b85bf235d56f62098532ab6f0cbcbce538d8ac64e32adac6a109a6517e1cc80108fa71a943e9945eab4f45b40da5597868a1adc18d82a52427484cb13886728a150562099414813b12b414d809d124619ba962c611258a4a72ac6c5cd2b49561623b856aaae70524072555180ae0464083554583f660b2a9fc1e303be090aa9ec6190c761c94334552f819a08aca96d56f2b69221e07783e7110d50a6355853f0e01323e2a48c8ea70b) (q (ReplayFast.packedGroup 6 0x367ca244295ac3e053a149c29505260142a00c037029e223290bd21713fa50044f35217ac8e500490b58d3932e03f44d557719c5a045479757619aae045c66655dda82206f415782c4a20b00740bb9104a89b634c093812d1d414ade06492b6a82738c408a8f32a0e721548478eeb213e41fc83984612ee14aa6a1297609c9704c40968e4a9dc70ba4934481d903a5134a094e899dc63a228f6c0bb00f94006aee912c9d6702f405f8fce92fb25f44c9418ba3da062a732c13f255136be0608dae889f39942278eb29f03101422a4ee39dc63e041669000aaeb10041fb9575091d342638c8d08b1d740341bc905eb1d302d405d8db4b1cf58844b08325136963960bb81b4b1c718a41168606b1bf637c7ef4c7b86f23e7216fc2df18f5638631482489d8303ac0788ec0b1bf3d942d18fc4b1bb5514a0882469d133f3c7c090011dc663747444edd9f923b7405b8e86801702dc00558dd816e03b400558db85a20b347f94ead9daa3ab41648ec091db23b4799573784da478a934d73724d20dfc7ce58d9a082045c7994edd9dba3f22965d2cb1e3e04ac75252cb824a4b2ac42c2352d45486e90d8e5302523a92c3cd75d1fbd486e09181211c95393e90d8f0090bb61e4727885c9cc748cc89f4e579cc6395cc428fb4b1af5bdc19a58d39e5e048477458cdb19a25043098958b19b255c4a8894d18aa2562805d64d2496043c8be900ab197115c29b4fe79fce0e0c7d24ffd8836189422c4edd9dba3ff47bf8e8730fb03b4c3e408b80c6022a67ec5f719f9632620f8072b1830ab4adc582db05a382408a8f14b05b045cc1658bd86320c9c1918a9cb163628408981508b7b16f4b218179220d62b610580aab11b17cc2ff8452b11317cc2ff845a99f7457c67d8e18a1835294860588785fe0cd2512c6011449621612b8f60af6f1b84bdb972eb0ff0dd41bc8fe696db1abc35886ad16d961f6166800a9bcb379c1bf8de49c8b00bc72258799c9e3a82c2ec37b1fdd48ee11b923ab0b70c641938a3eb0b305940ab8a3ab0af03c4148584f85722cb2c16c11b1b9960ae1c18df49cc7398c72b5825a9a65c0aae0c083010a5702c0ac2c3048d075e0eb9672b027055c0b288e4b00b17cc300824aafe3089c11c8606af8f17cc3008248af7f0aec59657b786c6043a997c5f5265d5e7e028924b230e044abacc5f12f8d5ba6c2e8a0aab770d8c0aa46d58dc25cba11ec3fb07b908a6114823c8da718a422c46758da619d436a4fb787060de47db527b91fe289c19f8a329d6f3adc7f082d11ecd08fe11f95ba9ebb17d4b744e199c32008a722c0331c893c9e0df81bb1eb937ae07580f11d7934760608dea9a130c143504cd989260fec7934c5b8022090c62d8d091a3a582c66c500b80d212427f1c3fb24f53e4ebac900a8f3310cc5118a5f145a1e6452d4edfaa4215a4a824e9f9d3e04840938ede9c7300bc71c4e37826238da2c7c58f1fc60e047c94f278c8e1244249842107b53a7e793812d1d3d3aa60178ea89cc303047304fc1a86a19249574fa1824204ac0968f1c9c8339041f583f31f81163e1bf83831f410e8e013858f07de0e8a754c03300623aa271cc031005a38e2805cf47039a402abacc1cb03a63d5ab02ce6702523ad290dc1211d693f4e2bc857b1fa5424690d8e8102523b52841d60521213f3606197589f773c046f991931f8539067e683ef1f752cc60b78b309b07360c720812f025638da5d4ca1714be28ec52c8ba9145941d6841909307d241d2841c3f307ca420a6f5c0bb018637aabcad17d21c536c605d80c3016a36c2732c129025a3992bb8c4e12ab15d6605a8e889cc302d40618e609b5f02ec05a8daea43b4904353921cae6f0a241c092688c831b8432095f32ccd49e610392790501425e36190fea11b42342bd9096adeb048cac756dd842625b2722c02d1c8956be1098c0c9a8b00bc6a2553183921cfa03fc03300fd526e28280e8a92b186cb6e54018a8a14ec4f952c180524b029ffc6e10e4d4dd629f854926e9152e2a0854aa6eb61bc5fa535b8dc215ba99dc7150e4d4cb62f985ff08ad4ca623195af0eaf1d5c49c52f1817e1cbc39e874d0e92563c24c807c9f3705140724f6ba8ee1c9a7b1c2bb0d413d767b18f5d03a2070c7b54f5d9ec63d740e38f9a9ec707140e981cf1ec54b1e7b681c31f394ac68be8570a4ff5a8c04386212add496627f80e8a3af074cb7a51d384d246660eb81b4a1834cec0114f798a364cb2741c6c30a21392629f935b28510b8e17182d501de1b42720ce9d025239326c1c12502460484720400b84a6002a672c1230242049c72449f984ea4bf24e9ca1702ca2502461c25505a2002a460cbfd17462c342ed8b5e90ab423c718842b20e5207e73384631f892076a09846508c23a0a405c1cb039e3d0a003c3eb000d1c26672927f2929188e24c853d0afa207c40e882922c2609436842d98a7a146c4058860834721549288483074e1c948de89f9031210cc31187a51182230c35b82ad1982189c416869f0d260a8c29a89ef138a104c29f9501258e5054384916923a6040c082977124524a7425c89e313a6275431990c128fe496428b83e701e6148c0b483b5100214443ea874d0e5203641e1953103460b624fcc3a710aa49442418627105a0abc34f8693054622744cc8725133e46f435585351322) (ReplayFast.packedGroup 6 0x3d2c52b8fa29d0f3a1c7455155a2aa5fc4cb1d2f52831658684c8eeb09be41fa743c57b1d0d3f467eb85771fa1657e71685771c4d657634884d29c63046c718595bb2b64172687cd0f13c53cf635a86b713293756066940a842f06cc14342159bf636ec1668dde842308446f682171e79084610a82111ba9656e2bb90549c5f009471788bcb2b303340455525aa4a529acabd37d136565561ff83f9072d32d63098cb4b2a7181cab7987ab0c30764c7257bb936a6184505570da0aa15ec827537d8d464df2748c5f70501382635286ce9aab5c3470485f30dfa3a44bc58d549d235c34704869d0be61bf43008d552f760c4474898c314963672b86ce090be61bf4b868d54b29b1ad435b8b6a9c135e7470453cd86fe0dd49e686d0aef76524bbd4737867e21a443c87af0e621cdac73c61128e162f6c5e98e682e743fc0b9827d0419422e81b857b2061421684585770af24212c28d7fb0d895e2625884af00a153e63289952a9d30774b0a51eb83fa008a845d08b0af642528eed0990aee427a81fc4a72bd25adc2fe82272cfd3e561bf8f949c133824ca54e918ade47ac2b54e099c125e2cca68e092f1240fc5f5856b212a427c0798375070241747eb9851023e15ac5f5861d041e1b8c1ba838120ba3f5c1af8653053e584473f8e911c5a53e408d8a9913d227f4a5989dca07f65340ff97890dc6460430e86e303fe4e14b52818f22f93826bc4994d0dc65c3481b80f30af615dc8189041207a199c33086510cb615bc2b5847d23d63e9481f94e9023e117c73a81d107ea3824ac7874d23b9654e32d94e9819a53a28f5c6e303fe18748f5938502864c1abc4d94d2f121c9cca957898dc614e45f597892d09654e6b4856b213d6546b5781432d596536ca6970d3295653e011990925e55c36393909906ea15ec2bb905f211e427cac2856f0ad641fc0a181490296117c77584df2e19652618d9948b29b5eecca5c7272081652618c89faa95f52bc5e25913b2262f0aca3c95312ae17044aa4b9d974e12645ce594581924b5290ac6512429460630e9180b28715e482e59418bea17ec3374ce180220e8c1488ce0b27f365c67d59118c7a129cc889246b27b5574046961b00ce1242c9dc537326255749265939976a64de0c48b72b26b032421c9845015564ce6668c6f822a31bac98c5370996542ac97c56522fa5382c96c08319f564ae5e28189170d634ec6989eeb25350643375861b0c2283ac89d9131885649e5f18079159d649607e8a2cb24764844fe5769aed22ed2c90c99901fa26b2c8fcb5f0aaa2dcac8ec4590ca2181ac2ec01118da628c21586671b1101ae064806a8443088490ac65b0c0d47fe7758f331c6203ac069852523fe037a7cbd21530ba3e5a831c3e907de418ac8dc63f2fb219aa442cc43110a30da2e8c409080a19b22dbc6390ba216da723ce47025604a473e4e479da204bc72352af84fa18fc0d981af255d646620484050ce13e062008f80b22f00441f783e31b0964562e89378b22703f45c25911abb6123ac87c34515c92ffe2098bfeb21b0a6414d8050b2170cd4c84c29d053e0142c83c28b04b5208637688210dd5456635b9158b20b185441d590382aa0bfc0a752dd887219ba6b8d2dd067e14fc006964f10f214ac3988d70b203508c33657858c365e12c7fc33b0c8960ee1e78c2890ef458c3758867232a42b443b4d8da5c6206a668c879001932d6305896c98e700441cc92311b1a31cc66894b11969497e92f8264ae1b3a4c77593f71e6509be20f80aa84c7098c13786069dd363fc77481291d2142765858b0c9cb7427412882551cb50f0e1c483e3078556a60bd8022a4230fac9f94e378faa0f0a672cce5242204b471b4cb981a656a264dccd519724fdc64d54378a9a6402725ce4b307547d684f812d1dd515362a689fd0ab227a22a6c5410a9a27ca524c95712b6251c07e8944948f47d45238a45149147ae34e9436817f02d48f54007817e001a629c6ad18a5577699295dca43b1b6cb8648858c164872435c0bb11090d3e1a7886ab04b01c408954e18c7a5382a94c0f32a51027631f809c821b01a408655a981d656a28eec02d23b9501e0e094068d070c6c34157c3b04a63ba512c5f9144946362c4918ca2bb1074be14c298c7a30a2260c42109810c16182915caed703bcbb541ad838e06b23c5c0bb0f1535461c18d5098cf1504633483b868220eab96c6c32e595f9e36197e6b203253c4ad853f12a163fe09681311c8d63f608a8c6c8a97291c522854ab1f70d0419d8a26989b0d1c6265071aade41c2c7cc32f0221601e19e9806b1ef5a4c01158f585fe0da2c79c0c101863f22c78c97112c203f44af571d8d825c72aadc5650d825ccc0a2955a9cd33ee475a82cb1f3931ee7348c7b1f7153262d994c8b1df17fc2fc8490b1c71594249535f89e613ec0aa4b0f8dc64d7a180c6e30602630c3504b0b961e152429f8b0a961f2c8429e8b0eaeef5ddcc7189d90a7e2732c71c53d0a9227cabbbc9fd139e15544f4409380b6024aa3dc37720bd41c6c718086979718140be917c9677422c716842b20e10d36a3d8b3b17960d345ca4b3ba8f62cea7f8ccc111a13ede7db8f9906f63fc2a90d4032a42561caae841b2eed63b61cc801104f609d421e58418b1616242ff85f93081591e5f18bd70aa22f4a6cfcd9d2ee2)))) (q (q (ReplayFast.packedGroup 6 0x21c75d9445087a186c03384528563028c3708285274250ac219851701ee25741b198c3021618ec59d81410ad25ab4ae2978b259e0ac41028287037260dcabd84cf099a115461a8f548563028c59d856912ba0d8c9d096ad259e08f4219942b05d2042c1428517054217a40dd977319f60824158817d032230d2bb9c5371f2d2cee051895d06c650ac17480e7050a48fc59d993b2f920a847cb4b3ba8564e8414280a312ba039c07b8363247e5e2cae2863b0e4210cca1a810b31861b8428b9773040a2cecc1b8c35182a2dac6088c0f272a0b84c544c35af86300461d93e9186960de01086170322181c8638424af871a8cbbe886f10da20cc4148eb916fe2d7cc458b80967708f4bc5851719f606e429b92d504fe198c32e86071cda5694b0a8b3b306e3d56be18c1496772cec7aa8bdab06f5f0cac4d58918495f0e351939510da21c4414876d1d720474542807916a948fe1b196ac92bb028c4ae814306ca04fc91f92cfa59e14a291fc51708664124a1d80f7307e48fcabd8492a47f590cbc78a25247d590e60a8bad2e022daa512d2db33162894ac4c54f18014b6e5da854f17452896b6d998b096e35e24aec0a30c764124a1d86e12856145c4ae8539028215a4ac4923f144a4b6c0dc82872ba317dcb9752db8c76476435f92db0cae1b5291fd78f2c864d54593998d06722daa593cb4506822bda4aec0e73142044a341c2e10bb517a6ae88c09182a2c4c55a8c110d462c9c0f686130bd1028e21980a313fa2774341861912ba648c19786fd061e48fa4aec6830c32028c4ee89fd086603dc90b89e912ba26b4b5ec32f261e5a7c91fd837192b18d44c1495d867e4e3c43c9161109d1a0e05189fd0866145c4fd86a3242e25744cc40a381463254051868332f5028e34198c7247e517cca586df050a4e84a1583330542028c052957b099e130c16182b92f8630fc35096bd1fd1517e30c86df310a449c11a85352502019c333952528be114a91fd979050a4e84a159885046a0cd491f82a0b18f1a0ccc898c70c320cc4cca8619050a65a2cc8c683318e1864cc89995b33e652acc8d8c70c320a14cc89969b2d2023acc8d8c70c321b7c142855b332265a629a9968b323561c73f863d0c7e15acb28597b8e4e65b4cc8978eb2f31c9c266941297171a8ca4893948d072e2c64a8682aff30814bfc4683b2f21a0c5c58727332a65ecc9899999c624102ccac285285657141188f4185d23d02cbccb8b192a631e3939994ad1f1c9c771468397161a0c64ac619318d2e2eccc832f28766664cce99790c324e8426686f90cce5a3c30c86f90ca6199ccbc86df171632540a097c32e5d325630c86df30825cba5c5d0490dbe15ac5f59589099e2cec089972f179e01a45c58c94ad7b5af4362599db3321864ccf99990c321334cb48285333a050c5f584cd0866502c96a84cf1676658acd0c63f2a096676ccc8619333a667e31e85d0b33b15ac5f582bf1f6d666ea5e992ab3331a0c39382ff332a5ff4cbd9931332f0afcc755995b23214a2cc9c4392429652e2b58beb32e91a0e266978f0d060cd4ca546838e4e1874abd84cf0d06567442ac5f508a51a0e39380f7050a502cabd84cf10aa4c445f18b9917c21a0c5ed5969aaf6133ccb484528ba31744294597b8ad665eacc7d99301fa644ccc78b72b3272eb45e192ed17696646b57978a9f033e04294598fa5da2daa9aad35513ba273c4cc89ad13061ea44fb5355af1e4d545d68ba3168a2ed44d886bd32cd4d56cc68c09182a4d545b5598db31612dc07f852d102a473cb6dc2f52db5662e5b98b1b18421ea45f958378a6a27a4c1b89beb3130a8cc7f4e219e4a045471059878c7e0a5cb3f598597a65a4458958ab98121ad4c55598386624eb2cbecbad173248bc5da513590f244d4398997ca9970cfca658706b1572f5c55f8b1b31565eb4b485981853a579acbfc6b5235a48e42ec886726293ff629a8ffcb2fb490460f56dbadb62b92cbdcbeb32e565e6bfe80cb2c92502acbbd1b92a1165d62669770b2e7133484f50c5a18a407a69bc3831a6d65c692089f4b2df2fac822596d899a4102cb5c209056205f234fc69f320165a6ace9694a6ab0a949aa587d816e61f22fac5f50bf619a2cb3c3bd25593d267a48f9e9fd345f470c4f999f323fa41c18fa6b1f7048ca0252238c32488a803d05b06f2401a996c1c5039e3d9250fc01107324cb250ed8fb143e0ce450e5901a5f20c4abe3d7c71ec6090ab6ec69d0d3656d2a91ca9b0a362a4a1bac38106ea3ed2809c2c1048538962bd8e249e93404c7a496dd1c01175618b95228ba717542e98050b057015c02d8db4af6315dc79a56958bea17ec336511da5b24474a9d4c4d989a49eaac5c61b3201558e253863d2b16533a245c48b2bb553e6bd8969507063eca7ccc38106fe3e62728d65329f12b2e72881251595394678e812f1ca13a8eab18fa11d4604cc74e5705aeb2580a77dc5f70bfa19b271dce3b1f560dd47dc4de59bca0e04c154ef9ae0a3bec1bf8ef8ae0b0e04b825563824a048476954a181265284ab14e85818602d474255bd981e307cade8bdaa62f462498b8022ac7358e459555bd896e56f2906d20d27bd6596c1b8be0b2c72e645f180fd16a94556c9184329e97033c8aa4ebb819a658cb0d4e8b92e2146c4b34a5781e203ac75d42118422) (q (ReplayFast.packedGroup 6 0x1c1c30c96bc8e0f04748aa42b1823a27a415882ad13fa277435a870712d61e2443390ad24725e8c07b968913051e264fd8737a73210ca383c11d13d20ac44ee89fd0e0e0cb439b891119291cde5e096ae856304744fd89dd13fa26b4158896b242e1cda158c11d135a27ec4ee89fd242e27a4ca4833f2c9e21a49178879137e1cc48649970823b0ac43c4876d0f12047460b82b118862974567861306520ab46138a692d122cac21987270d4644c4c298c0300ea24cca8585bf07320ec44424a69823a305c158878914ba309c25b8c43159e01dc49b80f7021629a4296916908662af6438939894d31b8c29c8beb2bd24934104955d00460e94a854a5d823a310c3c48077182e0ac4b57892701ee30dc613860b0d4e0c9c3748867232a33bc430840d180618f48a74789823a0ac4051878914ba2b3cc938323293a0cbcc60969f1c0e2cac219828b1bce198c70686cb277e37d252ec11d05621e2430c8be3182e0cc437d915b184e12dcb57817f0662309c0ff8b87086624dc07b810b2d5620444158833124e5a7c0c78c371656504401193eb2cae16fc8928c3c8f1304745f18c170562310c3c48acf0652309c25b82ad14ba5a246898b2a94bb310c567832917c603dcb5588fba2d221c49c34789823a24dc15880a30a6e0cb46aa4707814614dc47d411d85620474383876d865e5922383c11d329a0ac415686e30e0e2974bc5878914d20814c2296892bd2103407b876d157a30548a98c24957b184cb21997f17e618cca3884328edb1db455a47898f12452c55e8c25165212dc0f6828b2f4621f443c878d22c214ac2ef821d022a4f1a55ec613262a5d544334a5db29a5ab4ca889272d5e0cdc07b813f0e0a493443c9161109e0c9c89a484f982a309452e8c008f132b3455f8a730c6a46b2383c11d329a0ac429c8beb2f024934a5996ad027e5aba08ed94d05620ab408e832f2d3e326455e98ab0e0e2ad45e9918b16251c1ec559755096e1e2442780f706220c340f583370e0a21e48b0922916022a941918706909f213cbc391690bce18d443f8a7316021c14191837b2d652af655e96472c7259bcb484c99865e10cc30c969f055a1b8c2ad81ff2d5a249cb5790f5066e03dc085817f031e504464c870510fa21e4415883322c256f485e884f12422f5c58d8b7300464facb2b85bf18424496bfd8391231942f6604920317a532665f5963926b218d448b93dd1241047615880a3329a0ab429b88fb2f1652bcb4480f72d06047464c8c15156a30248ce93ae99330d7c3b690bd0bce18cc892923932fe1e245f08c99180144965eb8079297a384a3b6cacd32fe2afa08ec0a3056214dc47d82ad329a5e2ca57968901ee449455e9647275e01e4438876d023952bea5998ab22965d54a5788670bb218d498a8b28a297305455a914b162552ce8928abd229658e247dd6ad2d5e0cb419b835f01ee355448b8921296623ea8a9c4b70a6645a443f915330be2d7ab36c0791c5b38cc71686f51c151c1e31a83490e0e21f443c878d22c25eb442784b7258648a42ef966d1549622e25b886124522f3abd6d98515692446534835f308a5294488915eaeab1ad485687010c6a2c6c25b92e2a78f4f1c43393af16525f4c61253c78d6a42b491c93c70e0142f635a8701295e21e46128731275d02e605c90bd27bd59bebd697a299333264b59562fa0763b2c26e9044a97b0d145b954af8aa246b4cb2545bad2258bc9a3481396aa2f74c838aa485635d541588bc5175a52bc5da84b70c32622cb248315086659bc31f945b177a1a945a294bd102621ec43c8881105245843e296fd0a56129cc50566f8a6a59245e286b515ee18d4bd1887d0f1a120ca2d8a97177a59bcbc358a1882a2e8ac45c2b1295e65f48b4887f10272f14c2f8b4485630ac418c843301fa2dcc5b594bd102517ae36e85eab0832c6c5898b0d01fe2972c1fc4b73015443630d924d221a30a29a7c833269d5b7634796dc854f1374153564b87520e5cad283b50b7e592abe4c6110c162e6499c8bbcaeab5d5415857c38b7e05fcadf5755b31e10cab21cbed10ee30229aad2410dd2184c4b64a25957e2f5c8648c1e856364ac21940a38a2e10cc05182b113ba1abc512836313d23d5415880a3144a145c21989fb0d460d8c4cc8eb910b21cc49cc92cfad5a25aa512c4330562277435780a30a2e26b45128619244e1c9437d8535062a27a44df8999096e104c7aa8365130648f417087b50bb645a4baa89f69eab1c9498f919113ee14e42b49967139d289615889ad0866145c51289fa986b51cc4fa4b27ae462662512d70113310ac615880a3099a489a4aecbb5168a2bdc5cc8a9713621b6cc8242b181460a14a1582b112ba0d8c31d96f70bee5fe42e8495d8562028c14284330a2e257419b8365164e0cd49678a250ad264ecb42808f30592c9e051895d0c760ac4370861d164e15a461a99312af660b4c20959d309e1c3c3344c35850a14a41fd84051852610473f4b278146257428b843306ca0cdc9678a25af1e590c9aa92db331603fc512495d8562028c3708285186a257419a8529080a100459d8539164e3d54266982c9eab023c89084cd311930d62b48b3b81ce05424aec0a30c3a18ec158895d0a722c9c14b85d0964f145c21996432f1e028c9679355331a2c9a4aec63b02a2587c39145e9811e) (ReplayFast.packedGroup 6 0x1c9430c95e11332260c4f486fb062a48f43db886085af06cc4fd81b313ba10cc4f486a3164d085e1b289830f5226620d9c11d03665bfc10b42d5868218c4a2d42b1872257c210bc1b3023a1c9430c82b10ad24bbca1284330df60c5410b8bb525022e64209975f12b9085e5e087b522d20b5416b84b716d60b8410b42d78e4a602cbaf928110262c0216acc2116e61a0c58d42b1823a06cc39282b1175a2e8c5da8789082a4a04cbe88110f1a1fa441982d513620ef431790ab08d216fc24b953c85ab1c949408b99263e0d9457b96912ebe2a5a158c11d03661c94158831908660b545b58c0905c2002407f9281042e1ed4a1291690a7242f216ac11d036610cc15887250dc20b541b294252bc214e434782d7096e03fc2968811102a473c00492810ddd0b5e5f98c2116e618bc940858117ae0b5c55f9809246d0b5e14b91e72caa594cac390ff1eb90b565b68319178222143da916914ba218417088c085631c9498f92ef06ca14e418c8bc10f6a45a494082b1181203fc85e42b18e4a4bbc29c831917821ed48b4984125021ecc3c6988b17ae5a44baf8abe8367047405181b305aa30ec15883630866135ca4b86930b520b5c18a85b48b53525c348856906c655f48cd80a5228e14dc33384d323b6124a16bcb8518762ca417082d70f864c742d442d78c620d043ca82d68b535ab456644d7970a04741b18c25182a1ae431d8869180210541de862f09ae2ca410285eb10221fa4419846f184616a22f5cc01184a218460a44d78c5e0d040d3868b106a1cd416bd6ad268e2b32158d78f05aa2f0c0d98c3b182a04740518c2501fe2e14152843305ae15a400482e10f6a0ac48b484d685af305461284b70d7221a4600884f077a204440785eb10661fec85586c909c50b5608e82d50d260b5c18a978f06c616d6983978a85af047421986a303661c1c1b186eb10de21b441485b501460b5408e84330d461c1c16b856906c655f43758867232a21bc3c6886d036618ec4888a25233e02948a380f70cce33bc2068490944b12dc41484330d46289475c96ad221a1a4429b84d301ce476c98c84dd09b63b62512c4330d4618ec5728a25150a614cb48807516aa2c36a8591db1851289634781ff22e65e84c4c8b54922320a408e8569086618ec4908c2116e60b84b1f92b30b7e307cad295bf23b62e0c0c894da85af0474383836308661a8c0d986eb10de21b44338829232a0b5c2dacc1116d60b84b1f92b30b7e303c30b95a50b364a541cc817f17a64394b568ab485af20a435182d70b6a297443082e11d7258fc5fe92b309b616fc5fd86172b4a166c94a92d921fe14dc7fb82bd24cd22166108b7317e6244458d83bd0c5e069cb4587b28e0f10cc35186eb10ce438444280a3023a10cc35186eb10da20a443381b30e0e15a431d8a2513622d14b95963f256616fc5de9295289e14dc5cc8335327a5b5454b4a258ad246548708bc109af02948cd83650a6e479c19a903d203240dc26b833916e6602c5aa470788661a8c0d986eb10ce46548708707110b2eb4604800916d51c1e35182d70b6a12dc52e90ed0f111bbe4198b8116be2d542c0862f0d165ac40cd965515090b5608e82d506c629a408e82d508661a8c31d91870a72525c0d985b5181230445b58bed2efa0b844368867105246549599205181e12d4aa645b58d460b5cbbe886d10ce20a48ca886114ba622c5fe82e12c7e4acc58642d798422dcc5f983bd05c24f2c2da85bf0b8214dc60f86172b4a166c96c902b057a3fda16ac11d03665e3c21986a316da1bbcb999735066e0b549ca886f10da219c41987a510523264b9589b1168a2bdc36881a70c620b5c26f85a88ddf0474bc784330d461bbc6138bac8ddf0474bc781b308661a8c44297130a721c1c60b86ef216649049cc8a24910b1a8cbbe8885182e1e22442d98d0e0d1bbec2486ee8e0f2ed45d184b7309248122dacc2117e60ef49e585c10b7e221216acbad181253ec5894217975a30442ed8b128367047431d85890d7e4b8421981b3170a0b8416a8363292e461c15693052d5a640497c8acd2f1603dc0858141109e462440a87c5263a085c59442d583663054051811d08661abc5c282e1184a12dc2c4863b0dc22f0c19c82a5001203fc69a87b10f6a2f843d291690c360b54427972f0ad24f6c78584dd1e0d06ce08e84330d7e4b842c4863b0dc21a8c2da8363292e461c29c82ad260a5ab425a978b320212fc97c80f70216008cc1b935510da219c41491950a5a1a8c5b98abf2c7e0b8430997450b7e1c1c0d996c094bb2dac4308b5e8b6b10cc351978f0dd6047421986bf2f1e2974b9983372e6a1a8c2c4863b0dc221b4433887310521f1464c8bad2e562d1457b86af070a4c743678289152e16fc30e96032f0a493cb60972f095a14dc23885b530c239fc6fe4c99a1c246544888c9581fe0bce17996d094bb1a8c35f8a5d184f1bac60bc6a310da219c3d2919521c22f04b8985390dde30245b9833921da0a94b8084d927b12f0648880ff2db51bbe07f96310ddd29765d68bb52f922972586d47317f529a6b56978a94bb60d45d146ef8dd2219c8ca80ff0a5e14b42f686890ddd213e434884e92232c6c91e8b72910b4a5460f4869ab1230523c4d2db17591c1e5898b1b22622c32158cbc3165230ec2ed8b84823b04744fe89dd0562))) (q (ReplayFast.packedGroup 6 0x3746a85841b23b66442635d0270a6d1e266e88788943718ec31e857091db23b47c44a19999204546354a139426286c50880fd14311b4e2fd86d309a21172819c23901964d6cb5493272fe140be365938aa04f542c26896b6a04749cc1894c11a2a24302128c25118214086355946d0da1230eb4397c48fd72b945948b2516561fac59140b7816e230a7adc1cb03a63d6a611d04918460f62786c2d11ed932a65a48b7919522d8a6e8c117023637426ffcf0d022a37fa808c35f040a4792801ceb7029a0da431f841132525fb4b3f4ff7818656ca185d8bf06153fbe14f99809ea707fc97a4eb7ab0e491ccd099289d4f3a9c75b8ec3059a3dba712ce25022a3ca21d1cf5320d60e8c8494fe189a2609422b4bf58a9214fc5fa4fad9f5a3f3a6c8cd910af6366a12ec63504b92b4e5448a9b14ea096c5694c238c321b7c31c8c229cb7396c7dc8f6504ae399a7dac931122616a449b4fb1a03e5ee41a64faf8a9214fcc374fad9f8a399c7e193291e013e367c681b49dfb17dc91a41e983d25e2272fcfaf1f623bf472f93291f5930be4b68a85159e2b343f58ac8980f30bc29e8c069f3f3e7c3374f078c3a3c1a7cfc6710c725f52783cf0731ba3e3605481bc9f133bac7c4900d1fb261f47494ea594f22a340d38ad69b833a9408a8dc098ef335408a8c769f070f9c1f690649eef3cb408a8e2a9ee31b7c2ad8f1381963c4a252c4a50fe2201439e8521004e3d127afc2970ab65842753ceb705960b247534f55a3f254127a6c6df01965a8c2ad8e7e9e271e4cb544f0782ee5c3a1d1c1cd07453b7630c86df1e0d3a1e7438edc9e2307fcbe04ee5a13a2c2ca064e87a7863a1c2bd8ee51f0661f48014f0ba5925b5c0de4f078ca23c0e066952c9df3174c94a4eef8c361b8c20f820b32393b663288eba9bcf0da47c7837b1fc135ee2158d7a9b87370c6f34ed18c0a082c70c4dc59e06045c08d8dc49d8b4da488a83689d2f3154640c6ef069a50c457fcaed03122bfa606c03709fe141c28294d92b521a8212ad0431e9a409c6408c0c84a3094412a4c559fc231547cf4e7d84fa5954aae4d139f3e3ea46898fa2970740bc2bb8b829ce71b8cba7445588aa457cae04e71805e5daa72ecfb51cfa3fbc768987d1eed395678d8e27822a384a706cf2b1c0f04547134e0587e20f9483b44ed89ee13b26face051bea421c1f790669c0b0fc4702426fa25609bc22b804d24c132660de81bb003a012c055427199323c4a137d74104de115a106c0ab041a09c2702c3eb07e641b26fac3ed07ea41a2677ccef1f4537bebea817c9bcf0fb48104dc9b23e2e1a6e1c3f107d6408a69ac3f12a61344e365834c99df3f947628e7330fa3dc264cc1151c0d31567388ec330fa3dba12ac2551ca930ee61a81170236372261ace05022a3c42613c171220930562ad8c148ddf0cfc3774ad18af65d5a50fcad1143d2fce5f98ef8984b14f4a324c238b125cba60fc4cd0a1d305ea52943a982b07fc3139759265e181a608cf5f1cb9303e26884568f27032c3c994449813407c7f583771f552ff62b5996e97f705940d94bf3822a37925f6c75f01b92f862f6884497830134044483983e21b7441c4b838af640ca411d1f718aa21642ef8822970316fc1da924f13611a0620a8e48847b08f43404b6b8dea3cba5aac363292e1a4cb944b27a47a47249ca4b1b896e14ec95d4b139c4e5ed47034b018d46524254fc0a523cd29a67c690111d2e61f477740b988c602e252ec2891f2d289677f81151bdd257608b811b1b8521a617088689027104c30a858103da18c440949118c7a5574926993c9183160431894de910b0b847f547c38d6a1f0a434c34107091a161a4834515c51a068f083de8cff07b420a86db0cfe1a0434290b7300519fe20a86db240a58ac408867f23bd213e19393948d170d0431893468c5f436cb19446f8c5e0ef43f4883308de308c345484d857e31ea3ced63f0f3a4f6241ad3af272a4e1c5534813a8ea5a42364c63301fe10542aa86c88f871aac35b8b6e8f53124c1fe85f48e6b03fc39a47899c1e045478c4735867234d210bc339042d1c1e35186cc8ddf0d2454f42178d46085a364c3190bd7593cc4094ca8b6b0c9c43b45a9a7561e5c9ca44d98d565dfa26bc2892fdd0e46345882f22c22182177c3192dbd0b3e88b83dc842f0a941679700823b473c4399450814704740d989dd042e15a417789ad06c655f439281b313ba047410b82ef135a0d8c219971b1332028c4fd86a30b52260c1709745259d0bbe4cc856905de10cc17087250c324bbca1286fb13ee260c18a85da85df266415289fb08665c043518339059f43b49b684d90f464f6210bc11d042e5bfc0d989cf13ba047410b89e9082a153c17789f7077a0d8c21984b70db627ec3518a69254a26fc4cc82e1059e4f2c3058c3485df0d8c21986af13d212dc36d88b50b121afc98f89fb14d21a8c94889bf267227d42bf924110da219c4269195054614cc07b82d7b2024c12167c3bd0d721ba4437886d10661fecb6282cf0d15085e0d989cf13ba04744d686dd05ae27dc35c821708660bbc4cc89e9054a12dc4308f551022203c419936f0d9242aa177c43313f61a8cca489e90a9e4a944df82ef0c26182cc0f896a85df153c20a84b70d4655544368867232a0bbc29942d7823a06cc4ee86bf05ae) (q (ReplayFast.packedGroup 6 0x216c112833508ba35a4aae94130daa131c9658719260935a6072885b08ba08946b4921b1d321b526b4c0e5057e216c22e8225066a0ab49c8921b0daa0234c42808f003a082c02581b506264414494c719098e4c1236ac0e5057e216c22e8225066a0ab49c894131bfe131c2669305220e1c64c6b86d512520b2242dc85b0ade35a42b882b909fa189420d99109ad3089422e885b065e15bc6b486f701ca0ae426684fd05860afc29c84d12912528c2b886a91c12391caae8b37310a6504c134e4786d6604c2b890071ba603cc7c18e2508fa117c1b584ab095a01440df8e81189a6434c8d4e099bb216a263bc48518ed35a65df885a98ef18f423e95db0cdd216e11283350ade31dc0b2885a98ef141c27f930490b735a41128335055a31dc22e83150a720b0c42d8a6114be28b4863913530bd216e90d92cb05fa0dbc42d827b20fd35a629b8c77844a0cd4156845d0ade135427584fd18ee35a42b84c7781ca3c34621d5b118ed117629c80f70572454c72381430e3e11741979281291230de35481650b5310cc8989963327264ac209930088bb391c8a982bf0572050c2b2871f027a050408f84fd09d6135416182250a720cd40859997098e14dc3508e8309a21aa48a8833506060c548c5845d1b6205948638e4508663ed46178cfb02fa186c83f866921f616fcc8683e11daa30dc1a28b850b522d7a61bcb87188630dc17093af256a382276acff31daa416c172976aa3170c0c21c889718f5454e5fd8e46a0a7414c2bd905aa2a35ff463d4e47a74663e411298871c8e0894c439996a2970594898d99b0865326e0a193128d2f117c9ad84d50d2e1a342888487193544960a6955d04813a16837907b1d0a615a6dad21b1b691966327865891db504c476808f011a586c0258481003a528c0dc4f0dac36504a756cead05963c3288bd0ed0c363f82889c2cb1dd5441672c8f88a16f18f42b54481890206ca843ca29145941fe30d92dd0c0d41ae28380e69e77074c0e281cb1e75400eb0c83dd07fa3bea7bdc5fd0c06574272ac5fd0bee17426f0c6050bfa180c2b893630add1b565168a29200d131608a8de0846f13d42e84225866608dc39386e10c760894262822d216d13161128333046e1c9c31d861d065a1c3436a86e1267639543038537083e107426297e12bde131c3504e55844a0ccc11b87270c761874196870d0daa1b8499d81fd040214dc26297e12312364615c86a0898b0ae43509489098a542c2b64d3d943a360c01b949b19f5089619982372676089452ec2350da70afc7cb4225866608dc393863b0c3a0cb438686d50dc24cec161984f044a091c33382970da6159c0d98e210af63832369c0e5225e360c50e8e54844b0ccc11b87270c76187419686d5057e4cec112824194ba289211bc237048208d411686d30dc23bdc83546d39ef60ccc11b822d048208d4196907f210e0afc15c84c7099a1b4c69e85650d42141c80146d38a6e11240d98d910a6e15ac36986a0a10f3dec1998237046a421a83fc237065a5b327f7d42b05d13dee11b8235057e5d8a63bcf3320fe426477583e71ae51b4e88986c489030a14ad8423798ee08dc7bd86d30dc20cb419982b9098e1a8488394770e321c5c073923b090214dc20d93270872107c7f0814d2fc25844134966519f531de7bd86d30dc20afc15c84c718ed3dee19686d3181e504a63bcf7b0d41303e370863b0c3a5cba606c5370c52303a461c4fd2b091b4e196833311860a5c60682b92826089414f861d1fde31dc876853718d61b4c263856b0c0e1a8420f850729dd43b644b90db887214da7f7c333065a230c14b8c0d28260db4723cc6b20853036461861d065a0ccc60685371fc212bc7f746998d325cba606c8c3044a0a5c30e8333065a0c5415f810d057230340a198ea981b14e4a61836d0ade0394b4097d1212213ac72348c3a1da436c30e8333065a504c16182471eba230c30181fd03f63bf410084070a6e491c25884412bea0da40a697e100a2386460680a92c3143b686d8333210e504a86dd0db109b050c42650db865a0442789c6191e2619ba860c6190c763a6458350bd94362c1a85bd4450a6d394e99692c6825f193432b956e824b04bc0928e52a13b186c37199290cde07fc75d50938e4e636277bc63b32513a6631d861b1d7649f43374de38cde59fc30d96829b731b8cb4b8dd503fe50626dbcc75022a334a6dad2531b6a37fa517c6ab274d0b2651782cb059236dc08a8e98945f299c1668ddd022a3bca4aec95d2d3928a6517851b1451299e6dc81151d3928ce51986b10d6e299a519ca2f0d5628ca6e0ce350d8936d66e08db530fa3bdc08a8de2a10f15c49238536a0eb1b8cbfc865d0c0d3cb639399989c8f225cad894231c8d36161488ce11b09388e08d8e229d8713f483a4e73888e10e47394e478866391c5218a5f14c218d4c734e479c8e288a74dce9b1d853ca67948f2ca0ef007400b820126b141b6c3f90189dbb4fec76e506b8c3a18ecb5480cd29a93dee38c8c7a9e1f3decc6d8ed48e231c4436a4e9b8256049474d4ec39d860484787506988925312833c1db31c9419633894390cdd1e663cc8a589b6b394c08a8db494af03cc52b4f378cc211dcbfd4e359df616bcc134dcb9c6a045479b427184e2046c08b8dcaa08715b4af185709d033c7c740982b28f1) (ReplayFast.packedGroup 6 0x27c16b83c98e4a4cec7cb409f85ae058c34785f90bfe1a6c2f9922d0792027c3348cd7317207941fe851129a206cc201855b276a609c2b6440382c617e42f9866919ae01340f282d70806114411a97fd066a4e5c150445180220e642ff85f33195027e0b183c9045e163434782d7245a1624428845b007a17e42f9866519d6114c2ad832f1be22cdc26694e5013e24b4a7584510ad257840a1848b1c8d114e0b183c90cca08bc2c6868f05ae48b42c4885108b6100c26694e5013e24b42e48453090a0cb459b45c9a9d633ac01e814306c614dc245c5cb084e3384690448582c61a3c16b922d08a60bfc6db4453866a10441b344039b46058a1e4d6cf02c50b5e15f816305ae01dc00883990bf217fc30085f3188a100c3938667065e1bd42299885091612941e48143050e1212252d8fd1995122e1b5816508665db463199628807058c16b868f0bf21a6c2f984030cd2335cc5c83fd0a2253440d985732e0647ecac383c91b6d100e0b182d7188a08bc332840288a304446db440380220e642c38cb71a76340cc628165059a2dfa16bc2bf02c65b3c39386f5065e01dc2fc860105ae60342018791091609fc228448b8bf218040a585c8880701dc2fc860106d61e4424542d782c65b3c39386f5065e156c03b869505ae100cb6e448b84fe12163778d6a85af058cb6787270ab60cbc37a866105ae116c2fc86010b1216340a5836905020b0c6d081b9090a027c5fd4485837e012c01e94d3285653ac2b292d5084e338222dc0eb01e2328216bc0770bf218042c4858d06d60b5c201809f0ae611f414186ef037a056472e44038bf21804201828308a31bbcb6c440380220e642ff85f32aba11f422d994485af5db4b6c4241827a0442112c63b20c9058e11281630dbe47c20b1c22502c61144201803505ae090438687150e4a0cd4c6b82ad24e5090616b8225080655742288163062a14e439386f5065e1bcc15f82b91bfa13ac48f8485028e159412086630cce194c5fc95390592181c20685eb211a383436584a4890b247c2b8955d09090b5e201803508a2058c11286d30e1a1c5424586f5066a0ab416b448b82c61b4c38a82250806114415f848b028e15a439298d72a724492245c1630da61144112840305720afc38a86d50de655742b68485890a122c12046d5aaba0cd4c6b93910bee44bc12046d3844a100c22881630e4e1bd419782bf2aba15bc0a3814b036637f42b5962d08fa026c1208663054250acb86908d069a1b2c706459d86b615c450d859d2ade13f41e795ee8b3b15c450d928b160d100e2ce8163097a100c156832f1ed5100e2ce845102c6089419a86f50de61b4c37b86d51db2549415c84eb2912528c9668507029a0da4890863f00962c1c201866c8def12f415c94768dab15c476c90bd143630e4cbb95e92ade57bc6f046d382c6089419a86f30dea167425e84d508a20c5429c82bf05720b0c6fe84eb09fa5224a5194770a0e03c472286d30cc6199c6d886d50aca05341b490fd04c63cec20685eb1c4238148468e0d1c5e40ba2f5c433327264acb9582e101fe2d7c31985ea8dab0dac6c186d524f65c3236acd6908651b4e6fe83831449167622881630b3a0ab4197933b0e4e18ecb7b870d272218149829901008e00dc01c80452fc215b483a8d8311aa46e46238e568b3b2fec0b18225066a1c942b7445182c611443698035028201a436a832f0b3a593493846d5821a1b4e22880f702c614e425e859d0dea0cbc37987110da6047c09e943b057e0ae4b6684eb0d42528cb9786a90ca2194ca11863f037a3a1c2d446d382c6114425e98f90b3b089419a87270e1a2c3a22ec6532e5d1146228832f02c61bcc38890b72e5d11465fd8225066a058c18198870ada58dc92595e926b214dc32e86d282c7089422e86d502c600d40a5955d1d061c7ca098e17057213f4228832f229512966548b9488a30cd4c6b8df709a23b421d1c33531ae0ab4b4498ac82c7058c1d1850709fe36421d1c0e702c7058c36a8e830aca159c26a94ab0b3a109c22e814d023e089494084bd066a4c1415682fd06be446c2798503057e0b0c86386f708a22cdc226843f094a3ca4b1480f10f361fac32c8fcd0af60e8a3f5cf9f0af63a223cdce8f20de4224994907a894b1354a558433185e1fac1458fad019619641508ec3037e3f3476083a3094a0b8474289010e7d1bde26a92cd2b32310a0b1c45d0572504c26682bf1bfe03c47bb8e8309fa0b0c36a85650ace1354a55859d029a089418a8539250212f4a5184d1066a53646e98f8305fa0d7cc6486f702c63c34bea8db521da389237bc4331f6a1b2c0118def1b95167622e86d5029a08942ce83630e323a0419a459d88ba1b540a682250a723a0c476832f057213ac27e859d011a6214047801d00ca012ca5181b90f360da22cec2c3057e0cbc26a94ab282637fc42d8f770dee03c435486c309a20da46e9859d1f063a640b18f0d0c7e38943328ed49e1b372c7ad902e9dab36d4335840703b6175a74cc4330b525cac07f993891db0cd429b82ad28260afcc4288ec9d072fec36a4e8185721a8426392269c8f19940679875009e0a8242dc2b929111b5636a885b044a430442d845d28260afc15c8dff098e1a8438c83791c2f3c7c08a8e169ad30b8451646d590b6089419a82ad0daa1b04a4446d581ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c1b58d8304c20a5ca0d8a1d04a1098697a8a1b0bd108de0b180732ec20434a24823706da3134bce8d8304a31c9cc2d901e846f15bca24863f046e0d6c1289121009615c42ce85f712460a0427e83d52ce5094630e92f32562594a11bc63f019a3aec73f94470ae1058e086807300c6058c156823702860c2cca893770bee17f47a996972bfe19b40228073294a0ab4371918919f64c1427e85af0d8908de9d1810c82c75b34086c073021a60b416b9485098e1b840b182370a6e186c26882510e1a4cec33386a12fc2115c157915e84a304340398788846f01cc16b948504a20abc349810d00e6058c16b982d098e4efc6e284cd04e2134431d86e1046e48b4333865d04c2144429b803b2fb50986039982d04c24c9c29b42618c0e576c1308d830592421a128c10d00e60b5cc1684c70dc2094216bc16300e60434c1687890cc6197416b82ad2d5e510c9df82c503ba1344b0a42d780e604343c48727305a058c3338c3b0a721334b2493bf04e206e66e2857b08b9058e039810d305a06e4156830d125206e40868073055a0c34c16895d06221b8c26687890e4e4c0c0a58daf288608149d4820b0c0a13442639649260a0b5c26a84fd0aca38640248047008a12cc17493a91c7209c46e280f302c50b5e30282d70ad506e6039810d305a06e41809485098e14dc37087890e1a5f1c7b198bd218e3a6c201834d82ca2ea2180c10d03720c0403987890e4e0ba40f381bf056a52dc9e9982d0dbe133413884d1098e592435084a509aa13f4754834d023e0534af68d1d187637d42bd91312ed6299a1a6c30100e61e24393861905d255040f382c1296e404c50d8571301a11f46c1827d14260c8c1a644a58ade15ac362814d090e5fea180c0731b8a1e24393982d0a721334b24827102ca11720dcc073021a06e4039810d305a1e2439386df0c320c041b58369279e4f4c17494b7029618fc02381e724f20a0477d860504061344b248e1908ee12ca0b1c37d02c5117621986c71d310c06086807317e50946350870d0f1108de03981b98e2a1e22086c073046e06e460b810d0dc218eca4285370c36094426882412e5e0c041569123277e33f4162866529d1094608686e10c7606e411b8073290a14dc30d95f3182e131c63584d104825cbc982856722461afc3868605200638640238ee2821b01cc11b81b9182e09040868251021613442639305277e448c30296ad055a1b8c162971703ba5634bfc86c5008a13f470c425180e63dec22e82512c921c9cc5e8d63222d094629b861904a111760898017304a187412883d9181a1b7c22e925087b30a74bc442518a6e1bec36f845c821b01cc11b81b90482305c08686e3055a448c085860504a20ba4268804703ce38644618efa84a301cc11b810d224618140dc8c17273e090480882ad27525ab408f825102ca042c15686e3036613f41ec802324e213441cb43d9864623ca128cc551d4e09440b28ae4821b01cc11b81b9273e133460b80f70a723dec82481132f82479400b84a50ad6043415a82c1279e4f4c9d484d1098e564c63e96b507b2144435481650b510d367a482510dde2bfc1a645a9a26216a47a4964931790436120811f099a305c07b810d009e134426385cb317a308cb248c370a21172e6f38e9725925044ad28d1306ee3d22086c16501ee10ccc9586ab021a16a2252c63d18d61b7c30c972e85af1b1479b8dc0837301cc0dc82d70807159c5fd4301b2a2303a16bc073046e09060889409224508de11b81432986286c8d586190c3614da11bc07303721c54ccc41b9af3a3cb20b1c1cf04e2370c0b188830e7d058e2bd8c34821b186c0898fe1002e5e2204fc051079a06e2039c09f02c6043411b945f065e17fc3008241219a01cc0a380e4846f04340b1855b013e17e42f982d7046e1bd459b866e846f1a5411b96dc85af058c04f8237021a0cbc2fc85ff0c0217cc16b86f50cd619bc20390cd250257b41208072821b027c0b186010602043411a97fd080504360b18301013e00441cc85ff0c0217cc08690cd0916632c33384a500e6635c1369616894b04f429b8c9b2a16410a245c0370bfe642460684af0a6d0c0604f81630bf218042f9823705ae0c04627845331ae2cdc99d866e88a7433404185368603027c0b186010602114c201d57331ad0c0604f813d01c90b5e34a96dc846f17e42f98236821b1a3c34d869d0d2a1294ab695b4813f0afc16b816300220e6434785ff0d36180434e86950be6027c392933b080608bc333810d065a0c4cbfe84570a6e055cada848b0ace4e84180448b93a661740b28a42821b058c201822f05ae027c392933b188a198c3338011073217fc2f98335046a0a5c22b8c4700220e64675923108b600f401485890b16129408695070e5e1d340ab848b0ad2159c1ef81131b02362464980532ac9122e50e8d6a8807058c16b809f0e4a4cec00883990bf217fc300869d0be6100c336879109160cb418998d508ae5dca2e4c0491ae9122e30085f904fe3e5c2288edf090a5b34b9d44858c0217e413f81110909100e16b809f0e4a4cec0b1845b007a00442fc86010d3a1624330840309160cb41898b372c1a14dc1418427094e287c79382911ace34bc1bb8d10891718042f983350a6e1124c0a448585be28746958ca719ee3434c3e8c8888a718042f998148807) (q (ReplayFast.packedGroup 6 0x16ba229c27f19e90a762fc85f30dea19aa13fc0b10e2217cc37d93d5069906e6a5c845081635b3c058933b0b5102c626685f30bf209fc33680b12d9e01cc00882bf1a620b0c32781b9007a311c2138d8484ff5b3c330829d0cc2180499d872704fe635a14ec011073217fc2f98c472972115a13fc2bf058601cc2fc86010d3a17cc123829d08a60c4c3c8827f1dbe053424247118dea5b3a2d4d52b0b523432363c2c10d8d1bde9df82c48b17616c2c546d39b3233b4681803d01e64fca2c5c9590636251a11bcd61022e334a0b1cd65007a108400880290b16198c15f8c4502c61b4c39e8c730ee649b411b86f7023e05aa37bc03d002200a430085870b12651c37b845f243e3a7a37bd1e32e6e0a5cc6b42379aca00f400880290086202450c82370e7e5804bcb458b884217e42f982bf0cda1a6c347850f1aca00f400880290b12162c161959f037253ac632872f0e7e1d646578cb9199107060088d8f18ea070400346f3863e24ea36ac6010b0e17cc12398a312d91b4e36981d3038e33c2369cd39038a3402363d8050d2f00442c38d611b5a31d4b058cec85bf047c07482de8cb3161c2c48039117e317445d464f80220e642c380332dc222e22d7c5af18b50a76a5c829d29fe22d22f5c011073217fc2f98457137e4fbcc5745cb94020c6c4d745af870200442c38c6119ba56bc6ae45a9aa560e046a0459d8ada0d8c2b544a597d636a2240c14901d111766628ca5024200441cc98af18c21d1c66241c199da070468141b9837261b40e48cda884300441f583ed1b0d100e160951c879336742bc8d8886db00441cc84cd311a544a1adc1e105890d3634e85870b1a156c37a95ca86031a3c34d8301219a03a4030850b31de5d4a180d4ff0d1e17e42ff869b0b12162c287959f091a3194a018ce514990b26af3830b24950a76c6a93a332a25b3211bcccf022a31c20dcd86d1a09058e018802f193d043611f9952811b023404180e50ace039a046c08300e602340a4813d267e020c046813d00e608dc0b18083011a04f40a4803700e60a74065810d09ea14142839489055e0ad40dc861b2c92457c67d992d00ca54948908659317a3ec20dcc0cb2d4639fcc8486550c9e06e4268840a853b020c0468149006e01cc14e9649021a141428384ff29123d8c15782b5327e62f43938c08853b020c0b1808d028e04f40a4811f00e6043426a85050a0e522415a81b909a214dc30c86fb059205948988e5f07065a9a0dcd79d2125058e041808d027a01cc11b8083011a04f4039982d098e134401b81630372186c813856b0a0a141ca6c86a12bde107c22b86670f1106e60b180730106023409e982d099a09c42638539021a141c29b86a10c321bec15a8667037230ea111c18f04464d620b1c083011a04f4039895d305a131c08685070d420ad4097c3831b8904360738082811b0394041c073021a023431d8163025e020c15696af06220c34adc80650e2a529c84e412f821a02340b18073290a18ec37085690ace06cc097861b2ade0a74a5382511eaa089cb9d8f03235e5674ad8429d821a0234039948502c6159c097861b0dc20a7401a8edf2aba4bcc8af9652853b0234370810d0c7601cca4281630ace04bc30d956f2e7619bc77b82611d761114a9792f31caa4c5cb8480472cd104be31d86e12b0e39fc29b973b019a1202041c10d011a058c03994850c761b84a2480830196094473f861b2ade529c14b90330d8252241b382af1a7a360cc2d901881070234370829d01061b0415a948881070a74041808d021a18ec097861b0cda15b4cbb93d3279e564a097c29d011a1b84086863b025d0a76041808d0dc20434a24816300e6521431d92690e2a360cc2d906d0a6e10fca228efb053a594cbec95d706990a768338a1d18a9020e04686e10c76043475d80cd1cfe1114988941903f612bc253808300e6187497982610ada1b0496694892e5a0c0415a80470bae0f24a2c416380e618ecb668db902c61c3438a93052d5a448cae2804525f1058e31d8de32bfe482c14e8f40811b04340398163011a1b8c15696af062256e42fe80651d76529c77e82d7ac921c9a046c16300e6023411bc6df0e4e358c08b8cd4811b058c046810d05ae094431e82370c7e5414a76408d85ae08dc0b1810d00e6023430d964908921c9c3378efd0c7e3adca76408d85ae08dc0b1810d00e6561c0a6808d097a14dc30c86fb06d20b2431f980d160e3b14c00941d29ce3d8a097d3cf1cfd023616b82370366058c0869587029a542403984cd06d218fc73f8261301a01341ad8727025e195c046994f0ad610849b4435b84c249bcb3f8f1331790b5e0b18237021a0b5c2b2835b01963d540a694bf22420da21adc237021a0b5c2b2807306da186c1ad80352a0a0314aae8061029639f46138301262d0d6e0b1823700e60db4b24835b02990db611b810d02c601ccac3814d2f3a0d6e99d98d8860301cc9798fe3099e13ac15d941d048a019470c42d780e60b5c6aa84cf050a15ac31e94951cfd0b5ecbb856a84a3032c3c98e7e846f058c0868073046e1b8c15696af062251242fe86051d7615bc2b884fd304d08de0b1823704a21b7c2b88727099a1a5a128c163021a01cc29c944906d6360c519927b04a259240b28e0885931944130c0cd089239fa11bc163021a01ccbb09449046e) (ReplayFast.packedGroup 6 0xace00382b28be7001c44b4501800e14022f5c0072911179e00394488b93001ca1045bb800e51122d7c00728310c1600383048b53001c89645a7800e453a27ec00709f913ae00384ea8b23001c88a458d800e46aa2c4c0070c0d161e00386a08ab703dcb79454f81f6155a285c351134112969d78ad2891b0ab4811448b90ae1e12242c34928dd11764c880fd1389116e1a8962688a71aac35b899e88a317dc2fe8668889f0ea40cc4431800e1b84684442193420c54b7e4403851621a44d143d98c2618444b143c9a94a30421b9c6ad05ca17143674371a7b233e475c436d8ab21aac35190bf2cc502e630e81ff01710d3630e81fb052e6054b1e4343851a5be2180c34327b10b8e0cd85ba85bf03ec520419f833e169a167d16f00b10b268f18007018e497a14ec33f131d049e75181271f423a72098c13102662b2a098cacb024e04c4726427fad5e630211bce3f089e0df471e422fa3323e3210ed1991e1507a685482ce83835adc88e41bdaac619c20dcc045325d02c600f80b083170454c7d4183863635c20b1d5772f3d056e01692f082471ac417140f98fc610c205cc6e3270902c600d8e1c80ef0f9c6a2403d806a5002015c54f25590046c908432800f01dc34a80072dba4e8426a85c90076645c01b803d007200ac0038011005232c467f8d811b4203ac0e383890b4638dc397407780ee001c0088029073200f405c8da107de02c4213988d31121014abd80cd297213540288ccb037e03e4658802f01d64a8465c40f989aa001c00884f5127e43346ce8d8100c255642338c928163001c03b80b91b4202c4202815b024603e20adc0070cce368a07cc00700ee02e46d080f90582531a091c03d000e00441cc80cd1baa5314ac3961b00a2332c22f8c93041e06fc0c9812327be5bbc0c58ce681f3001c00883992dde1b52058c077000e362405c8da10022161c2c480f90792534c6c0815b093210ac636836d2b0e02c4b8189d082b700441c480071b1236841f7803d0bf217cc1ce866d0f961f343f787490942117c2318c930eee561c665919318d903e60038d891b4200442fc85f32a1a19b407c842b18da0db4c428c7e81f310cc2c3858917b617045ee40b9800e161c2c498b929b902c6003807318fd01de34a96dd000f133403b855b000e03e40228017010e02e40584077800e01dc07cc5c9007600dc347869b0b0e162428a93a118ca247448b891912361704a93407781f2001c00b8077049a02e207cc0070b0e162446588c5117622fc05886a325fe1ab42e08517292102e60038045008e0124300869d00e60b24a8740b18b22172401d80370b0e162445788c5117622fc2e08d2080ef133403b80070b9217e42f985910cda02c499d93bf06e102c601a803b2e06011c0248011073216240398c49045e22bc45f88b5115a22a432c883080ef001c2e48cde800f02e4003855b316a01dc34e82c5277e02e2003c0b10172199c03b80f9099a02e400394ff08664efc0ad978b302235720adc0b9277e17fc2c3858d02b64edc606415b80ee546a058c07701f2133400385f30df6337c0ad86c7016101de05c82bf01f2133400380770cce02c6a7280b1086501de15f80f9099a001c34785f90d36161c2c494ff0866539437a87270e4601dc19a9887230e4d94072850f02c62f1c16f879880ef02e415f80f9000e1334a7f843329ca1bd403b40f9899a02e4003868f0bf217fc34d86630cca62dc38d83fd0a16123425240b9817206f437a855b03062cdc07c81b8837b03e4532418399ea03e626680b90be603e437d86610b0e00f4003868f296a156c2c68f91314a004401485f90bfe1a6ca7f834d2dca0dcc285848d01462fac0748d1b1b1636546748d6518ca34d207cc711017303e40c180b90373100c30085f30492161c2d741838172299439382c30d1e17e400380f9057e17cc33686010b121634123833526ca06f40f48536817303e405c96ce81f313340ad85f90be619b400394ff29721a3c34d83010146142cba98bc731dd02e63308450816336a42bb8d98800f070405881b9099a02e4003818301f262d426680f90b0e16349db86670b125394502963d314e262468181a7133d07060dc80b101721a740e082c5316a156c1ec8536838306e40588667058206e405c800703822cdc34b41c1858202e4c0294b9046d06e605c80b1030606e42ad98b52a3506e605c80070306337c99d837083074efc05840b9816201cc00382bf0172133411780f98cce00441cc858729ca63144ff40b9800e17e42f980b90dea19a205cc007016202e422885f90c0217ccbfe86692676635a05cc0b100ef08d422840078162198c2f980070df662dc1fe866531721084300869d29a206e4188807727de35346a48cc50172543c2f540b9ad4655742138c8701f202e203bc6010d3a0c442f986fb29a2108403b98052a1e122c16089fb08b65dec22e40778b0e16349db8297314e083c36940078162199433198b900220e6403994d108660afc003945f0a6a26fcb9894f2800f02c4c5c80730cca161c33194d1057e34c44fa83150b7e0a2429c8011037227ec305924110de20ac3c69671038225ac0c18077043a001c6c740778b0e27d430584330bce07b40f89471130626b49cb8076838308bc3328663046a5f340e040b1816209fc14e855b08a62cdca8e85870582))) (q (ReplayFast.packedGroup 6 0x11347e1987907120e7c3e887c90f0e1f54a209561049e117ca82881e80633f3c0f381bd03be3d0c025804f22223d947ec81bf0096502c780803101e61dee2668fd48063030c01380310e5e1d346bb8c6c830f3e740458fcf0186079c27881bd03be3d0c013804b009e44447b28031037e1e0c39c877b1fb231542688fdf1e863f0c0c3820f011d31567ce81df03ce13c47ec8fdf18aa1134bae4c559f3a079c27881bd03be3d0c013804b009e44447b2803101163f3c06181bf0f061ce43bd95428f0703ac0798c54811713c4027808b20d23f62045cf9d09e21e0c08f845f03be079c7e181bd1e86009c025804f22223d940188fdf037e491c31e94cd011631d49ce8f011cce4f7c3a887c70e7a558407580f31f8a31566438eb48f07566431e8c54837b3f7c1f983ef07d23f3c7e18fc52b320e340de44f19f3a077c7a180270096013c8888f650062079c7ef8df30f06327c6578ca51fba05240a1814b1d6a3c047338cb107e60fd41f783e91f9e3f547e18fc509e23192658c0bb037e012c027872f29621e2c3a68fcf084e5bd422f84b2995f37cc08d82bf1f55329608f81bf1f3a079c7ef804b009e44447b2803103be3d0c0138df3017632ba3c1cdf30176077c7a180270096013c8888f6502de00c40f38fdf037e047c7dc87831cce329475a814702723f749298caf992603cc1fa85772a21329608f81bf0096013c88881e703be3d0c7b2816f004e37cc7dc87831cce02ec7ef80eb05a232947ea95470ebe038c5938ca989ba3c04653c1411fb932960758df30176079c7ef804b009e44447b281df037e3d0c0138031099e3f0c1f787390ef6061c15f870899433f542678fc2993f03cc649cfd5191313347ec4c87a81e3f523c1c0bb1eca00c47ef805504ae559c3a88783289606ac16898df1d6a503c7ea80f3302d31fe05a920d017d31de203946080ff074c03f4c75817602d46f9939d1ccd31ceac385c92ab931c60a8814f2a0a09d413d85ae98db561c7334c6588ee4b6262dd61f18b5318663096051d6a04b47ee939f1c9d318e1f883e507d63f547e28fc3090e13c496c4c61823e039262ec0eb01ca3ad262dc4ef0b0d315669280cd088a1b1a59bc24d166e41a4627c61d14251ea625587a89777071c0ad4a4797763fd22a5c54b148d31362bd9004989315e42bb8ffa988738cc2bb8e2a97b327145ab8c49188621e43d7800917b1312629f8bd89887617c5ab4bd5a12a01cc81b4bd38d6e4d5a5d4c36f291a0a025a8c61b083618f492385f911da529a2eac1190baa5542593c0d305a203720adc055005a02ec012815b2a212c0634a810e954f18c40d391428f1f651cc66421b8c264a8c3c7821a95432c049cc49bb806e49724c5c4bd0da926262b380a2930f103438849858dba44da41cc4150c2620e44338caa8d9315942b382eb031264e4c958b5f0d9200424c1caa9154e29f410b8a8e92f319241b28b5112f22f524c0cbd302ca26ea4bfc31b164d25e619c897892f71734b5d497986361a8c17086b12de20a949b68aa10f461f040fd91c705a525de97e8ba9015d250e43987c510de1e3410d92b90709210e4c4867712f206244bb484186364a4c2954677930226244c1894312fe146c4c589770d7a25e41528677096e310c940897b10864a742bf8581101e26144c387fb0b9a2102621c943160d262e62189439286159c36097af1286214c4a183370ace1b044bc8977054a19dc39289891316311e9b69701097a31163d185172f524f62621c725160d30ee25b8553216130e6c5e8d62986f194c2c447558eaa4d2261acf3d2d92279a520c11f148130be30d88f32669309e10091ea8887110c21b85889847053c0a8836501552eee26f84dd1ff12636351949285bf26344db82df1775124631e8490844b64641124133936e0ce44d141279d4604cc0934c11877a00aa33fc6330cfd303e30e8590981b5c5c37b4c0981ee4c025e3d17d21ad2a8e309861115452ea6036858888bb11744d24b95862a1bea596c9ab13de06244cb4b0f81ee4c0a583c98b12fe25e433b89772e46260257fc0692be92b4e4ab894d042e2512565d6a12be10d361a6833494cf12f4b8a4a65aff217ca520c0e919c9287e06c93d8800f001c7394a1d800e31da50cc0071db9284e003907684c3001c1304251800e09424e8c0071e051a660038698927f001c6e84223800e088a041c007010524ee0039992925b001c83a408d800e0232276c00709d90836003820c8f27001c3c94929800e3bba491c0071db1247e00398368bd3001c2f4491d800e488a48dc0071ca124660038f62922f001c81f4901800e3d2a479c0072a4923b600397f091ab001c75d48cd800e4852461c007230122e60039934821b001c0864263800e098a110c0070441225e003984e9107001c838485b800e5aa2428c007200120c6003923a8fdf001c58347eb800e5eda11fc007047d08a600382288fc7001cbdf4641800e19023cdc00724fd1e66003972e8f23001c8bc443d800e10f23bbc00711991c4600398448467001c119406b800e01aa36ac00728ed1b4e0038b2c8d8f001c73f46a1800e5afa34ec00726b11a6e00391728d2f001cb5c4695800e57ca347c007288d196600396528c9f001c9fa4607800e5842300c0072bd117fe00393048bf3001cab7447f800e11fa132c00704c9) (q (ReplayFast.packedGroup 6 0x1c7cb5791308127024c0168e67028e3f742bb8139006a00c408f80c900a20f841fc8fc509b648247ec951924a5024e0168e67018602ec7e78df300c209347ec407d85d231ea016cc8901263c040168fdd028638ec0498f01005a21347ee402d9faa03cc0168577017e1dcc402807d07e204f203ec02d1faa03cc2bb80bf0ee620143b892010ede1d340498f011fb202d408f8d231a3e3f3cafd8df300aa01f403d8a992b1e18540f68637081e0fb409ec521012f1354051402d81263c0408f8fd9005a3ad409d813d1f723f746448fd50aee06cc26a80971f9e57ec6578c7a812f15dc079846507e214844008805102e025c2b0402d805a09ec7ce402d81d63f640498f01016a00b408f815b099a3f540c58fcf2bf637cc08d8fab0586202c0ce875f01c606860b284d503650676a99839e831703ac08f857b07e206cc26a921901c5056e16d80d9059a39a47b281431fba3f642668fd50aee06cc286843324ee56848d884d102e231f2049c09101ee056c0a78093030f045c04ac0731f55024e0ad8eb50476093c02d80b50062047c04987690ed61d743a98cb9015202540de845f09aa00c416d82cd24d23d9416181b51e860084a0b83e1076e0b1a049c0f70122056c0a785391d6a034c07581a1066e016c05a802d023e024c083818b02d6061c9fb93df21a61af425b8751054a09ec7ce926906fe0b7416184f11e85061e08f815b1d6a03ac05a818b02d6034c02d8107006206f411d863702b63ad406980f70122053c0d08337016a047c69282db030e0dfc934875f05720b0c7a1880b282e12747e7819d2b2214747ea84eb2af506760fa82cd1cc647020c5c23b02b63ad4069805b023e041c0fa80eb03420cdc05a802d0ede1dd43a68759012a32e40548637054a061c35e86371f3a59ec160819d004e3d0a0c3c0a9054a062c1bf913f246619120adc15b034202d47ec81491fba047c26684d11faa3f0c073857707da1354904415b834202d40168fd902b612240c384cd09a23d0c7ce81b31faa03c47e18027039613541f6873e84af0ae42c341a181ee02440a9814d04763ee412b8f65049e00c40738567036a37dc640419d89aa117c0ce81a1236e1cb41f083b7070e0b1e1eb8fc4847708ec07b8091029e09ec7ce837f1f5601cc13d8f9d26a21d3c1bf8fab0586202c7a1823b1d6a047c3a8875d01520b1c65c86bd01ee02440a68337029e14e406980eb0ece016c05a802d1a52024c08384b709e31df401388490e7a0bc428c87b11faa1fec26784e307c63f0a13dc03105d108ee9a8874d0ede349411d814901ce3f7426a827b1f3a0ad423c8fd501e615dc05f8489857e045c7d54479ac3a587c2c3427b99261d343b780f10ea2201407b8d250aee3f6405f852124a60f841f88b371f9d08ee07b809102a631ec8358d25056a039c27f8586837b0ba47ce418b859a02a20c3c149099a53d47ee415b822e0b0c7d540a981d64f82045c4dd0aea5d5a018cc891faa00c478081bf023e06f409d8143027e3ad47ee8fd91cce13742bb84d1016a3f0c1f68e70806302a40458031006711247ec4031806652ac01880f10152022c0df8fcf02b63f3c2bd8c9282b7028c26a8fd9089a042426688071faa3ef42904033806202a4045803305b6012c692955d0c52061c0ad95050912220c9344187887e3f620adc03105b634942e4827b18f50426224844d1f9e3fdc7e140a98116109c07b803105b6047c6f980570152494c07885250e8e1d243a2875d0eca31ec0a2814b1d6a3f7406994f10a760422054ce67295637cc045842701ee00cc01881bf009e047c078925303161d1c3c5845f093a3f3c30d80a922560f747e1885307de0fb4bbb8fdf1faa345c7ee408b81ee00cc018804b009e047c692808b2956399c078815b09660a4422f847724a63f7463f85771925056e05a80f101ee06fc025804f1f9e061c0ad823b08be4f7c3a8873d00523f641cfc4d11f85056e6f9925302b508ee7e780f100b6023c044801f07ae135411d8eb50a0a13e47ee8fd5210655a49078520847702d406994f10ebe0dfca0b8fab04763d0a148d4c508f21b1a0c3c3eb07e23282045c0332a063f3cac38df3006206fc0258047023e061c2bc8fdd028e022a0c3d58701ee494c07895031be63acc0128fcf0e8e05ac459842b0ee6475c7e18fdf0ba60fda045ceb518c652c2019c2911e02022c7e2803105b606fc025804f023e13c46f992531fb21e0c73380331f9e0f94a5881871d6900ce08f804f009606fc0188fc501160a4478084f11be6494c7ec87831cce00ccaf68fdd103e0f9c1cf481f8176009407895110aee1dea3c1c0bb004a03c440f87831f9d207e1f2815a8f0700cc259845f27be1d4439e8cb3073d13c67ec808b0a6e022c0259251011d0a467ec808b1f8a012ca058290873f0f8c7ea84cb1f850a466f982911fba050c0de42918176009401881bf023e06f409f8e6708ce563c3a88cb30ef506f601882db18f5061e0a28c7a81173f640458df3084e3f1401881bf01e202ec0c38fcf08820a447e14187817600947e28033023e0f943c5943f1e021d340c3969b2b1e15e46538e66830f3f1440f8461194d022e2138fc5006211242268fcf1f8603c406181bf052100c6025804f1f3a44440ef81e71eca3d0c7ef816f09e206f40458fcf030e3f1401884271fb2) (ReplayFast.packedGroup 6 0x56e392843313fa6484049815b13d206740d19302833b27f418a86f5101a2b1c4d6415b8e4a024c219811101ee27a44fe854d0d5656dc29a89bf0826056c98041878dbe186434e415b86b226620a3cd9f1481050619793b2826f039467240d59e2e046c6e780e50bce339205bcbd700f22afa04bc15701250256c4d86e8812725440498a61012a285c1918097086628b417086b101aa28ec09b8a5f27321a8c437886d2e8a20a451186cf06c216fca1a8a5b0b822964adf95a5252a02da09bc0d51476024c5308097012a285c4a8872525024bbc8d98a531486296c51181098db6204a06aca2d0126298404b8433012a285c4a892370f6a473c8b488732732297c3929281234a294c521983f1499025e0468950812b024c53089510866294c04b86c1145a293425b80951476085c39a8a5f21ee290a04ac09314c2025c04a870f2d5902569c48094812f294c4a8808d086618740498a610c761b84a5a871b0e46297c19b86a3064e4e54436886710e620a487087c5145a0024b7e8a3b0cce07fc4e8832d2f81025652f8951011a10cc351977d10e61f144368829064e024c530863b23220cdc51682e12c7e0e142df84d68127024c2198095324a28ea04ac92714b207fc37184330c3a1bfc4728a2d012a297cbee9389066214d41708a4322b659740bf859514b618e404b829726d64f5c4e885f92c0646242d885fe812f0dbcb564095812a288cbf99184812b254419386ff248221bc41586e5065a1c9cb3a409392a2285c0498a3b08661aac06a8a5f06521a8c951886d10ce21cc3d28829215a1f1404a8a59012e28b417083451d7258fcc2f8c8d122a0fd42e3828f1916238c52d911b054e293204bca1712a20ca435180972545025650b895101aa297c19484330d464a8c43390ad0212025451141098c2e285c4a880d514be0ca421986a30dfe4a8c436882910de1f84309809314761a5c2068727021217d4ad29295092e0e642178a42821316fcb1f8a2c81ab10cc50b8109026e035451141378d562544bd1887d119e1e34b488a428213024c51d8a1712a20c8c3558a590c1e035451181ed05165e8c857887d05b60ab419796ec81ab024c51d86190c7e0cbc35040b7873205fc8728a42812f219c8568095a30a28b2049d925086500ce0518950806304dc05b402d8576193a009cfd90ef6004c018802d18c2255a009c03118c200b44a8851b005a00c4630894d097a25447ec857b1f9e00cc71d8fab002634940728eb50126034c65c875b24021d9c04a8df3166e4f4c934409581761752049cfd9066e14e40168f012bf64e7c0888df31cce10c44a7895b28d228cc980845f08265012019c031002600b462e8c61006637cc01280bb12a2222c07289570a36147475a809301c632e478082bf193639a2049c02d18ba1d7c8db82e5057e3e72019c0310a2e31840168d2512a2255c2bd8fcf1fb22cdc20382bf24ed00c600980311be6046c04a4031802600c40c38f00806300b49d14013805a3f7400984d509ba03a475a40139fba15dc28b802d18c2293400980310a19004e1da8c611fba15dc0168a4d0a2e31746918d1f1fb200c475a8433098e13442878fc30d521b0436183ed14c2296c29094fd1006004c06a80d70f960e84c3886a5107900c6072802d9a4a047c0168e6701263ad401780eb19123f540188df3004a02ec0198fcf012e3c0403481411fb23f742bb84dd0212540c6d384470872110431f8fc30b120fb413992090a4232bc4038e53236d04266448fd501263ad40168e67012e3c040a08fdd09ba15dc0188df30176047c7e2850d07ce06cc9044097805a399c0198fcf019200c46f980bb028e48046448fd501263ad4075802f023e034c29284272a063f141f384df2a9e21ac3af85771fba052c23e8e3b2fae3f7c6bf82c31e8500ce0188147240232247ea80931d6a00b4733811f00663c047dd8ad10116135426f8fdd2a6e3f12019cc891faa0fc42bd80311be602ec0498eb5005a399c08f81411fba13749048caf0316056c7ce403199123f540188fcf0af6025a018c02d1cce00c46448fd501263ad426f8fc50066540a04bc097006300b4733958719123f540498eb5023e00c47808ad100663f3a018c0310ec620243af8c891faa024c75a80eb005e00b473381411fb23f74084857700821482018c02d1cce03140498eb5006206740de8cb91f7239a41688f011eca0afc16095792a8a55720a3c0931d6a00b4733875b028e03140db823b19723c04a0582c11b26440caae423b8eb606747dc80931d6a06f41688f65028e1dc46448fd501d600b4733811f1a4a135426e84df1fba3f14243950504e609e411d8fcf018615ec0d9816a847716bca8141bd99123f540498eb501d600b4733811f015232a407141b78eb631ec0cecc891faa024c75a802d1cce04fc0a58f012a523f720a3c75b0ee232247ea80931d6a03ac0168e67023e37cc05d81471f3a0674929814102b63f740dac4dd01c506766448fd501263ad4075802d1cce047c0b58c7b0aee052c7ee41479be602ec3b88c891faa024c75a80eb005a399c08f8caf02d615dc7ee814b057e38ea05fc0c92a0611ec30d81b6812732240168e67028e3f7409c8f01023e3f54079857701263f3c05f8df30e8e3f64215839e817f3f540168e67028e3f742bb81451f72051409c80a32aba)))) (q (q (ReplayFast.packedGroup 6 0x5944cb89950a36086a16dcb4915d22dbc5ab8b79133e07d45f8417981f22bac06d86c102f215a407c8b7117262e1428d8b7b043714eccb9909a82f31c3c07c86c101362d2c2b48b9316e22e1428d833b16f614ec82e84cd20ad036e0bb856901f2191c37091872aae52d45c2833716962bac5c99893171e2d6436e81f50b0218c406d8b890d4a170430681790e82104c5bd4179a28220a42d291f70d9a0ed45b885172635036e5758b5916962e1410d81790b0e185c5758b4b03ea2414157869d01b62a2c18b86150c8a1ecc4608b7a81b7036c9884179969612f40bc421b854617ac0bccb7116f6104c4228815239e0bbc4d041778c8e1afc0bb86170b9a16e4a08859a82ef15a4977872501f205dc5ac8b8517262e242bf86a516f605e41e6991507aa4de4330910a82f303e45b8929d19c6203c15183ca82ef15a4977872501f2224c5b88c2907a20ed492680a1170a2e4c97095ef26722e245bd93ed0fe61a9442b82da81f315a437281770136086c07c8add15d20c6c3518ae502f22b7c61496e7076a2b843fd93ed15c505e610d86e502ee03e45728ae101362b7418d92c515c503e610d86e501360d94052919b23ce03e49e28b6f16ae10cc9628b7881f3086c05186e506ca02948f38569284a5cd435f919b0436026c3238179168211c44bc8a81091221c45b480f9132905e605291e702f20c6c35180a523ce1224436886710e21fec41491950e6647dc22385bf23ce1224437878d15062ddc55181f10b822dd4adf970b21fe199c13e417994f60c940bc8b4289131a8c95190b314f9086e9b086e502ee026c56e936115d21a8c18d9595066e23d436086e12baa219c87085eb0546577c17886f303d6230c5354177813605dc10d8b430ad21b0425e85152b2a0cdc32386e10bd60a8caef8b790d460c6c04a86090c22184c2c48b53150660ec613421b89122d2424e821b272912762b48b490d82191c370886d105221bc41986a3097a145412785eb02b6577c4d88631291e16fc2e08b470c2e4a542c48b3f03d618444604489ab2a0cdc0fa86c10dc20c6ca7b80ff133e4e5443390e105e20a8c2f541778136086c0bb447186362d02223c51b0a764fb4422857d076a103424b918282f32d245a09395258a21b459f87fb312e30a20bbc447013605dc0b2898e82ef111c0bb8569049e191c37094f701fe267c4ca86a3272a1abc28d8b1b0a764b1425b886d17160a8c4208991105216fc16d840d161a4434476978482ef111c04d817702f1086e18d8327131d05e65bc8b4316d22ddc3518b6d03ea0c6c28d8b8b0b7e17045ba821b289e2a0a0bbc44701362d0c5b4831b16f21a8c0bb85bf0b9a47dcb7d8b7482ef15a45bc809b16860c6ca1a83370d7e48ac0cd817702f2182430e948b2aaa2a0c048886f05161e5412c4179888e15a404d824f168605dc35f922b28222de4351831b16d250d4323859b0cda2dd4894924102f221b41e5c82905b505de127856902ee4bba16dc56925de1afc970809b0c8e1abc28d91f70da216fc16d922b249e50441e582c5066a642c30e81770cd9111e04d84330d462d140fa833b133210c676d8b7282ef1afc2b486e10cc2196c915924f07a211c423d88cd02ee039c320814e84370c941458aa12f86086a1b8c63106e10a9e19c82a50636002407f82a6873f106c1cf442f8a764252215c6a51401103eaf78586876f18a40fe8588873f18a42c4437586421e84a2943718d76069c6094359874e17aa17cca0705f230aa1abc9ef29ae278a04dc6472e92028c0b283570136210a1abc39f06e1026e32397490ad20d8c1ab839f01465ab41ec8537049e026c1ba8f970dda219c8ca8fef32b60d044cb8995253a264204dc39f0ad20d8cabe85370c8e5d2405196ad0cce0d64842809b28560a821d4c53b25210e7e1b196ad0ad25c6c323974922190d5e1b196ad0ad2191cb8d9749221a0d5c4f886db06c65ab44b9971b140e26844e384130c2a20ec02c8371a28e02941acc56906c655f4b8d86472e92199c051853719b242121abc6472e922fea17dc8fb30950b1e3d9887d27c50a9e2f1867b1af109ee28684bd11e24b3213cc10126ba1edca17427382ca025a11dc15d02ae00420dec34b169902e605c8571036e262a05cc56301720234008815d149106de04681a281b70ea461340b98282489c0a094850282262c37a82fb2bc500460db80b924a225ac0088033135a27744cc80db054a48dc3d887a5060210ca0dbc0b92939004605c8011012606744fe834b250226fc4f49437082610cc355930101ee4e6c6ec419d8346262a008c0b910a602e44fe949d002102e639289fd017200420add17526f20abc96440b9837a1c944fe815b014606dc4218999230a21e48b0887b10521e9443e8795033a59244df89e908260d5c31a84d5023e10cc17080b901ee14c433d868909761e7481040b9933222d405c944312d65e9c34589f6837b1c944fe815b014606dc4218999230a21e48b0887b10521e940ce9649137e27a420983570d6e135408f89cf2eee10cc17091590a5e458c36786d10d120fd41b841b782b61c944fe819d036e27dc35981bd139e08ec18780f70c5e27a211dc72522a906f60ad80a30e4a27f40ce88b5002202942b2835f294a0f241e79794836f056c05186df0d8612f40d18586833b0cbc37a922722a9) (q (ReplayFast.packedGroup 6 0x24430e8a130d1e191c20d83b70ad230a411f839f045a05dc476978507fa16fc25383b503d646e42d380db292a4c44ab882c528ba1334aab93f9066e028c5c1800902f35ba419383191791002600482e11f32163c2ba86748013216439886b102f2213c42c87af10be20cc0bd85a515fa002458f417b85f226c20bcc8590e621ebc42f88331086172c1d3887525fe0be20bbc3d12ccd056e2e696c0812315a432386e1012212a48cd924d0c36180461480a102ee1c9404d820d02f6056c9ed809082ef02442b48173a5de05e20add87b066a0b12048c09102e6056c18a948482e705dc048415b8506056c2b4809102e6036c323872525de1c841b18bfb13660b844d8801321fa4efc7b681a710850a0e0b980db05061afc1e5843302ca11621e5c0db0672056c0b982e101460e143e087af247a11c2141c569296a02420add38d012305cc06d86e10136024414193610d820f349e482e102b60f2a1e6c2830d824d8406d8091067215a404d8173079a122424e91cf21c221cc3df838505c2129224ec339246e48f424e44898506122494143cd85064a0c9b0809102e6036c1e6848987aa4de4330955b31c50f361e690f11672096c62544598cee111e12d8a04879b29dc12d8ad487970c6c18b8a772cfa2b52141c28301b6024419c82a5013605cc1e582e121e21164c5e8259070a29dc3e087af31fd0f2e14180db0122026c9e48433214a47048e7887302ca0f2c41f8a0a8797024406d809b27920a0c85291c1239e21cc22c938715b10a0e2b483650911024604d80db050602441e6844715260f2c05144478ad2036c04d828301220f3422386a305c205cc192974504b20cdc2448af307962bda223cb9707962e621e6c28301221a8c06d82e1013605ccaca9361066e0f345779745151d0f3617098bd04b30e1486e90b281230a0c36b809b02e6036c9e28a9b17362edc3098413079a4a0caca9361066e2bec41a883b10de26c43ca917507aa4de40cd866104b20244c7143cd81362ec496280a287971a8c1e5851b1d722164398939921661162141c09b178605944da427da53a1b6c20981ed2271081ea158285054105ce1e6971b2b2a0b6c04d828901b609f40b98a9d15b22aec56a8acd06720b8428d820714ee62f42ed42078ad25c6caca80a52f263f0495794a928563fb20b9c27d0ad20f34abe971b2b2a0b6c04d828901b6191c370828b088e2f0c5d98afd1792146c05282832f263f04be782e1255e18141038173295250ac48d8f45042637ea223c5692aae1aa4aca80db054a48dc19c87b10f6a1e948b4844705c20b4c0cd9793165211c60b28842888f306c5f38433253a30b213ec0db088e0c94265844705160c941e682db01360a24238971b136215a4aca80db0c8e2bcc5d880a5050652b413e8fc105c257f48b683b521ce2eba238c5692e36565406d864708e22bec244c0a5197511c64d882e10d464e6443688292c7e4acc75c85bf0a362bdc5de80a5050652b42cd820702e5111e1e6959505b6026c06d8459088e2a6c5498a970d460bbe28d82ee88b3260c4c0444781b60ce418d82a50ad20f34aab86a92b2a0a2422382e11a2a1a8c10b936d14de1e8c05297e904f9111e18d83cd2b2a2ae421992c515810f3616d809b01b60cdc1b283cd088e11c426b898309120a9410b90a508b20bc2244c0db09aa2a6c35184892165135e2388447079a0d9419b82db013615a406d845f09ae2a6c5498a6d151e1ac417086a321661b0443687a510523ae4b1f85170b7e12f4548850f034e2be226bc471088e0f341b280db09ae260455c8d1514dd135e2388447079a0d9419b856901b61b0424e8459247912761528a750d46311a238c447079a0d9416d809b01b60a2c146828f08e21274265d237239e21cc9d7449d81b6117c5778afb11f223dc35882e10d464e64437886d10ce2bdc3f08829232a3ae4b1f891507ea16fc2bd857700862bc457a87bd2566579491484b9074111c61458447079a0d9416d809b01b613542388afb0d464e64244c86d10523ae428d80a288e348dc22cd1cf10e620d2223c365066e0b6c04d80db088e0a2c57e8b0516720a9491b81f10c2a1ac417087b10f6a473c3d2882922d20b4c9ec80d908b22c5c58f809b15fa60fc42144598336026c57e86dd0ad21b0425e9175163e143c59a84130a2e16042f785a10ce9111e1e68365066e0b6c04d80db153a29dc56c8aa9054a48f435882e10f621ed42ed87a522d22b54169819b158645d4566929d15750f3616d809b31790f2e26a93c9064a0c6c3518983152e548c177d73f252d056e0ad85ea85b715a406d86470e4a521497787212506509418a836301460594421828b12c225c4341896e81f31afc2de40db8ad2036ca1280f905b61c945c242db8ad2036ca1287250ad2036c052936101f22e4c5b8919b16b22dec10dc51b0a764a7440791950ff6206cb9093ec82ef15a4c5940db81f215a432386e102ee036c20d84a70c36493461481790e4a026c5c78b8504365654360814505b6115c22c84bd0996143a16dcaeb0c622e4c1da810d218e12f45c4850f0a2e314a10dcaeb171e18c45c98c29076a186c20d8b0d16e2043428d8c53218e2e220bcd24d0836191c37089330e42491c94181e5276a23b458640db8ad2036c36081790e4a52143238721066e0d8c18a80a305b6) (ReplayFast.packedGroup 6 0xe64f182e11329006e30d863b0cde19a40f28035065a00ec01e80a313ba00cc01c9191264e006a01ec2ad131500ee30d863b0cde19a40f28035065a00ec1b18093007202348d2403b80e6464201cc6e105fa0bfc9da860101d216746724035802e0ab430d863b0dc200e401a88530d822c049a94039802e18ec30d866b0cde101c2589593002e0ab416281e12f1100d600b82ad2e4a18ec30d803528865abc188822f181a18149df815b058a0774150978926f6165c3344035806a186c31d86e1006f1a543f540358c76429c9c9806f245a1a44a5291d92d5a464415686e1006e15a401a403780de5ab4a5394a5055a186c49f8035802e30341d683dd22ba008a00dc6e10c76186c2c4820b09aa0bf48c891d90036449c49f856c8037464426a9890803303fc433919521c20bca00bc459008a011c01d80190092579c00b810f007a006c3728039006a00dc0518921064e16d448991b90c9615948ba85373206021c7b9403d807a116449b403b806a00dc0fc803b012633940418018807707e401e801b0032011401a8037008e0124089803b066e020c672957f11ae23ac35180fd22f6236430996af11a500ee0fc8035006e360c46b8047008a012401e957f003200ec04188eb01fa23640b190d10a1a0c4c7a995fd148a65d20b1c8eb007200dc02488df0a52151428d83751dce0b447c24113803607e401e8045007600e401a8037008e012410d8d832afe23a446b97fb022618e483e86b711d616fc47388df0c16058a10dc019003607e401e8045007600e401a8037008e012419b808319ca28ccabf88e911d65fec31c907d0d4616fc46f93e723ed021e49597e3120500f621293fd13764b8401d8035006e12740a78ce5007a024c47488eb0a36315c46e80870436238224ec045002e00d401b80470092043cadd95e6891306cc049445982ca006200dc019003605944984425811a006200dc01930260114023801b0092579c0fc43cd8c7616220fcc019006a00dc046814e8037186400c803b003600d401b83cd065e4c3ca4e94850106053cb498307099a592426389bb0bfe1b148c681f9092657c21e6c32f290a005c0878140879736342be403d806a00dc01e43b7a1be1c021bac03b006e412c76984df20ad0be635a978283f300ec01c86612ff5044e01d80390225058e28d898c82271734bfd4087a372236a01ec14f19ca237a00cc2f911960dd400c937f00320be44658039006a1c947f881ff007a18fc0fc403d913a0be4465837500321c947f881ff11a222d431381130dbe011400b801b10860dbc31a811f2c92022445490f31162092420994152586194c11980f7115e10942b2803c8033011c174801902c622741ba8113008a00d401b804724d20a844628ff105c20d7c737888c8033011c17c88cb06ea0ba40b18ff10c32234436c8045002e021c448889d0032068c1db96690cc2193433181992c921a842c78de50b9a22a442188bf0c2a10a441d43b785f2232c00c8047058a06641c6d5cf0c3e13442cc4163913a044c0228035006e011c02488c505d20b841c687150e261c3c735816300790e361ba82f92cb6232a1bac2f911960dd4199889086eb22741ba838d1146044c91b87b30f2a0edc9708365117e1a2c42143b79fe20e3617c832f11950dd60898017220200dc446803519ca044c1ba88d10e2a486a1bac2f911960cbc660411386ea005c0898035006e360cbf0888c86eb0dd444696932fc203dc45888c5071a234435583b70c5e22b21dbc0390c96159442197d3115d0e7e3198680871b4b842b38569117e22d445788ad0d72146c6084375806a00dc1ba8d8285f30e7c01a803705f20edc44642f985f2234445a839f006a00dc1c6814f2d2622fc07b83370d664cf445843b7a49633921cfc6e5116a14e417c88d1071a22fc8df88790e6224348dc88ad11624594305861311764324448438d85f2234431c88c520fa1a8c45792e911610dd608f924a85f30e34372837505f222bc01a80372b76231444e821711450e3637288b506ea4b8445f82f9115e1ae42b488b1115a0ef4462851b00550dd6446924b006a00dc1ba42f9802e00d401b82f9111a043c1bacd8324364cec67242f9802e047cbcc8567022600f2141c6130f5a210a12dd25b0dd908fe20a867d0d1214f4420422d8a7a48120bcd76f208905de9bc840922ea076c36186432dd612f402881772cee49d20bbd3790d86190cb75840922ea076c256805082e702441b28a9e823b15a4a1281730136002406d817702f208b442189c5141626cc308811d247908b632380db012215a40b9809b284a05dc0bc92830012028c1168b3916062c549628b1c845b08b45f28c4b136218441ba422d845a2e6c5d88bc9258a2eda116c25b2a3e0a243d9934f2fdd05de9418bfb01b615a40b9809b284a191c390871b0d26024494180090dc20b84421861d24ae216c19b8177041a08b42ed81a7134a26d412c82891e0e3db2116c9e1140e085c4d8417790860c54aee8177054a083495385cb239a0c6c503420da99a0ba20bdc53723b905de18a89a51362069c7b694cd2cd205fc0cb85950b9505cebaf8090801315a4004872502e500262b48c2923721b843238091073e0024a85838d184d00262b48c292372024420d86470dc20e7c30e8a13045a23b4bc283fd00120e34ca740098dc2))) (q (ReplayFast.packedGroup 6 0x4f6409191fc8a3b01bc2e444f1928e103c4ac895712fe25121b9c40f0dc20dcc32380930a3a106c28f84f1122e491c2538b51106264c493744f1881e25644a0883f10ce43842788947246e2512278c4f106e6024c2078959129e158c4a6883f10ce4654a6b80f7108a17942f6886f0f2a1e3430986470a3a147c213845f272e2514421834105165dd228fc9590b160c9434d89408a3b13c41b98093081e25642b1894d129e14e44a492c5251e162c19286a71282249c4a944698d46208a1b9c40f12b20dcc2df89570d4611a4b1f894488d3103c4ac89570d4611a442c873125fe4bac28cc95321922502234c3730b7e252c2788539081e25644a480930a6e253c91093e5251a199442c801312ae1a8c1c186ce86e7252c1b9894908d225344ab8515881e2564351851488d3103c4ac8373129218444a580930a6e253c4ab87dd2662145c43787e10fee0e6496643738a32252c2788539081e2564213929512a61a9c3058093129e255c97f841510de21b443894990fd220a439984b90c7651648d7922d092e15f428e851f02d20dcc92796c1076a099c234863710850dce4ab89530d4e222c4aa994706e64b0463c451992961b0435f8957129a255428c8949252a254c9f4851b01251466207895912ae1a8c360894d0a2b60cc4a744f1a34a253427892ef12aa14944a583bd0a2a420485191db0a31149620789590dc244cc4a48957234a25342789291129d1466ad299468a2b25344aa894b284e468a278c4f1234a2532278c94f09b714ec049440f881e2514360894d01261c949408949129e4a7440a91cf293a5d7c4a392371281103e04987250c761c7438d83370a72596c9408315193625244a780b9129a4a744078815232a20a48e7881b12ae5d7c28d89410afa125ca4e953d128e16fc0f882f10cfa47da00bc017081d061e00b818689af005c61344cb802e2f1a1e4c0170791088e00b8222813f005c04f44c9802e3be222ac01708a912be00b8fe88953005c34f44a5802e174a24ec0172c45123600b931688b3005cc96442b802e3552212c0172f11101e00b99088527005c14943df802e2f2a1d5c0171c310e8e00b8cfa872b005ca6d4393802e41e21bbc01723a10dd600b881886bb005ca604305802e60f217fc0172b250bce00b83aa85a3005c34e42cb802e577a15ec0172bdd08f600b90ee845f005ca2a4221802e4be210dc01725ed084e00b93a483f3005c9a941e1802e49c20eec017060906c600b927282b7005c1ca4083802e45f2037c01722bd014600b91888047005c0114045802e014201ac6e1003600d438a870d0bfe186c022806f002e4be430080a30ad901be00b801b006a023430d87150e1a17fc02284b52d5a14e4392863b0dc24be425f869f224618042c480f70d2a008c18a840d123e01bc0d8815b03ba4cdc041916912ca2af44eb41dd932e25a44f893990d465cfa041c6af266e203c3fd882921964fb404183b5249e16fc8fb87070855056e4f789ff1416056c4b841b19d16146c4f789ff1416056e4ea860f18d101be4ed89e500de272a041ca0713da01be65a946a808b005c31d86e12f322c042464035855a1b8401a85eb002e18ec01a91870c364d943708045279e16a492693d30bfe01bc1c983d70b6e0142037c61b0bfe4c9400b82ad25f216248af817d057a5972024cfd31f8d0116024803526ca18ec8c3801b0e4a1b840418045002e17fc30d842725f212fc300858922be25dc1ef841f123e5934b2e8ce52d5e1e3c67280931c8a225c26484c7058637ac84286610cce08847c98fd132be5dc403790630f1615dc7954045802e020c024803526ca18ec39185ff230e186c3708393008a18042c48977083e4f448c487eb036259746728897098e024cbc49084808b005c0224083806a0ab437085ea80df3d5c10989d2809300d431d9187055a1b842f580e8807705944ca4035802e012401a801b0e1e5ab435f86c1221a00ec156861b05d618ec37086ff01ce1334268806f00425294104963707be0afc161811f02fa020c336840b321a43ea041d7d50cc6093c0ad8a570106021c1ae87bb0eba038cc4a8a4706ee058e7e98fca82b7020c04382cb022731246268ffe810f021c82b857b20a1021e2bb989c8107020c1bc8ecf1d9a15d4769408398923afa037c0170c36011c3c985f90cda509c67d4049806a00ec00d870f0d82186c31d86e10146024cb1b80e7008e049ca0485ba808f005c26897da806b006c38796ad0d7e1b04886803b0c761b8411e8035050a011c7a9943c808f17a47c040358c3600d42c496f7083e043c84280a28077006c35f86c10d221b8425384af07ba00ec00b8441087224ec1cb804584160824011403b895e1b0435f84a707ba1a4431d86e1006a110cabd84d2806b005c105820919f5006e30d863b0dc200d400d803b0e3646448d282fd0b12110c21c957b32b900ee01a832d0dc218ec00d88d50962129c30d842700760d8c17e82ff10a21c642c485ff0b3a10e492c84d510ba47fa01dc01b095e12c42538035065a527431d86e12bc648b434880450a52039c01d8303000e110c26940458036578c253856c80770e8c0a6401b855a1b8400d803b09d6469201dc01b0c76186cace866880370ab44c580350036420c30d863b0dc200ec1b182fd264e162201dc03500360afcb14837920a5) (q (ReplayFast.packedGroup 6 0x71c1888aab0d8a0b0410584cb08d60c8c14580791c162c2c595446b951a2b3c5628adb1d4a2ac4170853d1ed105fe02c828b2d5e25d2084c30f02fe11ac30c94432b4e521419b86fd0436592415696af0bfe071c18886a903d6181410584d12b4a56342df86c505820eac284849b09b62df45768a8d16b604245c844dba4d60c8c56b8aa714f1126e02c89a3154e2822235c6190dfa596c33184d12b4905fe0bf83d1a8860ab4b578c0c82ff521430c86fd2886086cb2482ad2d5e17fc13f83110c0a082c1cc817f1f22066477d804f009612cc4ae84d1141a268c4e48a030756008c170859507a228221ccc20b0c0a0ab430c86fd290a592416293cf27a60bfc2688efb0756008c259837389824c2a180c27307510bb620d8776838f1344b8f412385da11ac1808123174e05ccc474123824611ac176849b17660c041cc851b09b6071c1b9815d13625b1c51f449b88d6126a26dc46b06020bb426d8bb326c228fc2a08bb889b7151c2a18a3f02e62e9a0e3c1230e4a071c24dd36105da623c18041c782460bb418081c70ad21c94c4741c782460bb41cc830108d6071c5d9446b8e4a048a1ccc72517910d661ac89a88603048c176872517850bb61768301175a4d84ba680928603057418093610c2228f4998886f10da219c3f087a5105246541cc85390ac611aa1ccd361147a1a8c36086e12f5e289c19b8eb90a2e12f42f5850f0546287a180c2ed09360e641768bb1266221b441486a3168258fc2df82e110de1f84308836502e650d4180449b85da2eac2098bb12662219c8ca886f0fc2184429c852f09362e7cc0c89a889370bb40b9839982ba28da176c2ed02ca0bb41cc89a702e60ea60ae81f687330bb428889b285db26b426a813582ae1222091c12307320bb4a128365093614e48ec81351362262428d948500e6269c1b9c49910ca1f942be42ed826a048c176809302ca0dca176c3a9011a0bb21d4c6490dc24a64a4284db26260ea467244db8c32247428c866e87531354074439987522e941cc849b8ad250921d4c45f093504d609183a909b62ee409a8ba1176a1446351851b0b5d0ea626d8135024614442cc83a9174516663519833024514462d88bc289b704d424dcba5176e048c26a8433240e26c435f92ef2bc215b209ac13502e60e66c2a8a3c826b0e6409a8bc287330e640b981230d464a4449a84da873305cc51c8157135504d6091813502e60444213853709aa3ccc0748eeb024228fc1d48a38826b048c28d84d5084e04d4a128539038e1a8c96b92911741071e2d88bb8826b14dc2b691dd050a4b54b034123824604d49b0929b0b32623c5e1413582462ecc4d4813500e6521209ac9a9284a6162091c12308662ec49b0815d1479048e30886490d460e649b086c125064a6c38e8539066e14444858909168a2ed4b95809317464a5c3588413293212f4437886d10ce1a243f487a51052465416981232c7e3ae42ab81c707ea126c09a45118c224cc443788670fc246540ae846b947228d420984990a5e47cc0fb43998d462d045d6933105c221b4414963f0b7e0e6451b815713510e66998886d105221bc3f08611284a0d942b491d906032e7c4d887f725660e64ad28bae826b3ae4180851701b204d428883b508d516c62138b9d05b22e9a2d7c54325ad169e34484e48b431a8ca4392ea8b3b1e5c97345998ace044405c447188e22bda2c5d3bf28b915860fe8e7683af577487f81fb048a44640eb96688a6314fc2aa8bce8a4b650c828451f8b1e15eca7c451d89320b6228cc0c910a1145631d8c0e89e318fcb3c82ad040a1b8c30e8c0f052e58f4b2f92f30106056cac18587212e0a020bbc3d502ed103e2fe85f7019216a20fbc40f06e625640f9895b03ee219c856985f128912a61b79982881f07cca1b4373812607cc52481f312b625141b98949028203dca0a894e86e707cc3b68a4883ef07dc41f894083ef07dc4a4861106e651444a3437383ee25244938c9712a507de41f92ff0a3107ce0f98373081e2564192858b09e225020f9c373081e25640fb8941095207cc19b871512ae4e6443390e10a2a19dc9b28947128a07c415282f08a2b07dc4a0840f12b2255c9cc88730f8a0a2c43489448953024c0fb8941081e25643608957129a2514351851b2e7e4a8a0f9c1f32aae158c2548955081e25640fb89410c26024c4a786ed10da1fec4a68957319a61cc9f644a983e6555c2b1894d129e103c4ac81f71282184c376886d096e1b5c25496c50d46255a254c1f32aae158c4a6840f12b207dc4a08613129e1bb429c8867232a12dc29684a9054a2512254c0f7128e12a42ff41f38126103c4ac81f71282184c36b88891116252c28a89552f5e14e44a7946b082a1bb433d84b9097621bc43388392da646540f981ef261214ba28ad435129607dc4a0840f12b2255c9cc886f0fc21454207895912ae1a8c0fb8941006a147228ac40f12b21a8c29c809303ee250430986e11292145496b87f7129a145c1cc97bd0bd514764a396f1128907de1b981f709e35ab438996ad2d5e1b8430e803683ef251c278884303ee103c4ac86c115a507de4ab86e103ee161c25a840f12b245c44a241f7929e192420789590dc2222444582a3055e20b44a2851d129218444ab93950d46085c8b8886d2fd64b4c25c84bb0f4a20a402e81f70e56) (ReplayFast.packedGroup 6 0xd82029c23d1a0e102409e8ca300a60bfca308d2730fa33ca029c5850b02033462f805319e6094c3aa81aa80a712b4b0780212b4100fe09e8ca30fa21f243c3874d007e0f8402083eb07de0f8c6a58d5b1a8e014c6838055019203346428c5f02524d24ac7824f04a6117ca648cf280ab04f465185850b020bfca308d27188233ca029c03f07de356c1f586651a9500fe18c80290f921ef40298cc30f96200c3b8805518be018c6a9824d007e030c6a5403f80c600fc1268d4b0af6016c08f93a280ab1f2c4018771027a328c01f80bb00aa3564096857700b5015609e8ca3005e00fc3de80290176010c3e4805319861f343a487cb10061dc49cf8c850252015402d857b1a96357c0b2807b051a199c683405b8a4205ac26a848880a71d6409e8ca3005e00fc2c2858319720484069952909aa137c3948d591a8e014c02d8057190a317c24380c5280602ac0a58d3f164e33cc134910f1a0e356c06081d1008504f61ae8d430b0616042bf80e709aa04f46ac84f50a0a353c6a383ed0fad04f609e85770633353c2668d52827b03941ae8d4307fe353c1f6803f06321f2c401813c87ff039c1ae8d430b0616042bf84d509f2351c1f187d687a7033402243618706349a1aec4d11aa50d1e1ff80cf1a650c662c1857f074100fe0758ca301e6353c01f85830b0215fc073940f09aa133c6a387d71a850ace0c08093024f039409342598d825eba0fac4bd01ca307a0c0c08d002103e6019803d8126055c0084033a6c200cc57293610ace1b04a5a979908662ca4bd78af70d465c0425e8337054a4db462240338022159c36086e100665e6401e81f5067652d421985eb054666243d887a5105203e45c286a3086103e625e833b05c21ac49ec85db05a603640cd850f0a2e5c04ba88674807b4d842b386c10dc22d14a5a843317861a8c17084bd0bd65d1415182af152e0ae45a282e106821b04370803d136257748e681a726823d9c5de85bf056656fa01ec61d168a0b8431d86e101f25cb41e982010bf216241ae841f051209645cc403380220c541938319290a0c545e192fb2f15004600881810066047c01e8843068e10cc351836113fa50dc39392e7082221ec2df88292c7e26621b0c03d10860d1c26d83612d59136e4cc8033135a060462c8432868f00cc08f818112d60d1c4fe9437086613662ce9398868f00f44218347135a08144b589e9006606041b096f7086603dc9cc8867232a13644ee95530aae273a26cc9e9007a210c01981810aa64a4499b8987137d0d1e4b589e90066060419e8101108e473c4398736807b136c4d68033068e00f44fe8635030210cc35186ab2ece25ac0ff84d900221c9c371824f023e27a4a1b914d137e18042b891c4807b136c4d6818108661a8c01e89dd0066060401a89bf126a27a201ec4db007a26b226dc18109b610ca1cad5a503220e52019c093006614242b289cf0a7226244fe818108664eac43c87310d9226b4ca8939912d5142601981810a1227f428c89990d6e0d1421986a3223627dc31693bb2ece16fc2e0896b289e27d228cd1550a1300cc04981810d825e64b898433135a210c26dc97f133112a6049849b82ca07da236c543082a12dc420446bae1a050c8424293852607ec31498e1048a02141e8c19300890ece09784a8871758fc4d14373a6c207da16dc62105d909e61a2899e83e7275c9bc8a06830300444fd40998a361a8c35784d501320c549ca886d10523ae44d140998dca1a8c04c989f064a25d44938a032e2260c436840998dca1c9c81d89a31fde221202fc9dd13522654152833900be279418d8d0f13ce276c49e81f313c60a9419c86a312fe1ac417096f126da19dc4b387a306ca5fa4b2a405f93c6343c4f389a900be0dcc421405f9a1e279c39289a9132a4a044ed898113ba017cbaf896680bf0ce430c863b0e4a083c13c90f103e60a2416d95e106ca32f433797d70d7e026200ac60f0d4a0c5c19f81f10c5a17048bb979b0e064f0443c838b104a1ebc95f8593261a0bc449c818100be0aac00a438d8a6a18f4253841b1ffa517c99a4373aebe259c145899521e2278a187c6470d3509fe197969e83df0cccb2441b9874a135a02ec05d03de4c220d4c553310505fe0d487870e7504be19780588213007c49483b280b34cfc30c965b290a0c3ca219649066e04240bf95a703720a2409780590022114cbbf887f0e6609fc2e695d72d6a125c50c92170afa52041458e8a84ff04240dc812f061e0044b24827f066e114c02c977f10f2458443d87a505d60a2cb57949f12d2257c4b8846d05c2069c34495f884ff06e4097830f00b20a2cb57896e825f05fc30c86fd2c9209fc0e382c1025d06e60bf86190dfa596cb2481b904fe1344ad2866312b906e630c9443061e05fc08483370dfa521410d964900b2004422986352efe21f43f48833055a17fc188860504161344ad2958d0b7e1b142528023075606e4b2583b52eee25f4a3f89c282ff0f4430c86fd290a510c10d9649055a5abc2ff846b0622082c1cc8efb0332013c02584b309a212bc1b98022821352141879443043659240848289071a05fc15696af0bfe09fc18883990332077c5f9446ba886086c15696af0bfe0c447c88398871b0424a4286190dfa0c3ca21821b2cb65924ad3838d0c9a19842e6817f011a0ab4b5785ff04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6cc169771289a015471080570aee122202bcf9b0a1a0fe423d84d51c0e03d4637806b023e051416180570a1a5d9402d80d301be167c3b087870252501c05f84c480ef003c703982d00f63e6c039805500ee3884045850d0d8611ec89592632a75022e03d8f9b001e381cc1680732ee2513403b80551c4212248ee870f094e2faa03bc07b1f36015c0698dfd001e381c07a9771289a015426e80df1c421d8ca81880902d615dc443405580ae5dc4a26808a801f37f4637982d00f6225c2678f9b00ae034c0768077001e03bc0b5838907c655ec26a84f3289a037c3ad875f0f961f6402a83bf084e117cca240ef880a13dc0e09502801f31bcc16889701de05ac27b800e81df01ec637982d112e3e6c02b8dfd01de1354270977102961c642b740ef9c42133c03b80ed005e60b40618cb90ebe03bcad9416b822a387a096d54b144904a6127827716621312077c1cb0586016a059c3f10ebe030c8db407bb05a0afc6fe83791c4d01de08a8e1a80b704546eb4057822a36f2018c6550d8e10ec480400f87f614a2002c15702ba0042001c16b0006003c81440038a2e000c0598031000a3b2c07583ed00ee3eac065805b00f63fac02b96e5060a40b493784df071235ccad18f19084e502a02bd047039a015a059c0c3016a40d473c847d044d01ee01880cb1ac6074c0e581c5208e3d3c7ba823102e209ac3cd911e80ef030402d81cf00f63faa02dc5170062000c0028ecb01d600bc6b195330ebe016c93790412bf63c6459b80d302420fe4aa7902c80b7001476580eb005e54cc403877507da00a403b805b205a047c8b587de80f7072402bc2c11e9d00c600180051d9603ac0178e0f0176410426684d1207640a41f6812924de00c478c878901a6048402b80b301de004c1c18feb025a40b4aa7875b0ebe4804a99828d00f504b6009961908ee0fe409681d10386411c2d98f74825b001476580eb005e1e2c21393cf096503be0599041099a04a4937903b09a240a41f68e0f0176000c0028ecb01d600bc06780ef09be40b423b83f90cca0f5c24e84b3208e0e1c7f5842703a64b02077c0b31c1e00c478c8057000a3b2c09080d30f1232e43ad8767020e0bac02f40b39c1e00c478c80051d964104266903b09a240a41f680bb01d600bc26a8cb90ebe1d8ca998809037e148c17280ee80634104266812924de1344814903b1c1e000c0028ecb1ac64e7c73c87df025a00c40bc81f70286407c1bd8fab019e1994059902d07f213f443184b30c3619542f983090f3100c60028ecb01d600c2096c0051d9611dcae3812c806300147658bfd0ada050c80f8c1723b2586481680b30cca16ac00980311ee905e60b28128825b117c23b958f0eae40b2094c181000741140c8996d000a58bc81d8ecb208a04b4075802f1ac6024c051850d2082000c81a83f909a22cdc8148e0f00520fb405d85211002201c3ac91b70252038a001c0051d9641140968093207658bc00880eb005e062c06183f10a42200440387591afa000c8db8129837e0b74077c2e91fd5001600281ab014603a2002d96d207603cc26a80ef208a15dc007902907da148440387db025200141299034800b05e4002902d1ac60fe4066829102f265b40078449259905e6077904532da40ec2bb80f309aa003c81483ed0a4220043a68005205a04a470780bb1af640d40bc847b0192273c94f878882f304a40778e7902f2563a09ed9990021003e2689040800b65b481d80f301de41142bb84d502520f9c290880110061f549008939077e40a40078265206a04f40028432827b109c22284411c1e66648f6400584ca40d426a996d20760f9c09480f301de41142bb852110021f541df8387127240a41e2880705fe001406080bb016a3eac707813d1cf10bfe0df85c5068e411c009956b03923d3a132c4d5025265b481d83e701e603bc82285770a42201c3ed82538186128a11cc40500d504a6cb68128844f358c06080bb016a3eac7078e792b0e541421d844b04c904a607380ef01ca41146b18129206a1184232902d1cf214040a282b5218904a607381ab1ac604a48168501056a10ccbdc866524d104a60d5801101ca03bc8228d6308ce39e40a281390f1204a471d41ab81de41140c8c57702d74104266903a81df05ac0778481203e0dec9df8faa82d713fc2838d6301de0ad42c340ef81ca052486240bd81a600bc09080c32f2102ce07784df2052411c1f48025005e02f47d5816b23de1f3c3e487bd0faa0f0c49c859f0b46171422f8f750166010a0b5c02f208e40a426f80ef07d200940b587d51002148c2e380bb0e5d05ae05e8fab07d200941e189390b3e168c2e085c308be3dd49c580b3aa6a02cc73c40bd87d2009405e81d10e721cbc9c587cb0faa47bc2e083c2827b4e746b18227047211fc14b95048253561caae86290876089c23f82652a0902aeadf94ce81031b8c36f8335187101561c483e30739014e02985350c420ec4a3390c70836131c1d6950b094e18f4488955d091e1324c5d8081248a064415d8023079e4ffc2c3870d0d89014e1d8949480830084227403f807e0d746a1403f807e01046a7857f0b060fb41d040418afe160c01f80411ab60fbc1d040418afe160c01f83a100820fac1f18d4b1a8e04f46518053024204a40968cc3190a58346ac4053847a341c0298c852dc6) (q (ReplayFast.packedGroup 6 0x25cc01f89a08323470c3db9366807f105401f81f723861edc1a7403fa6c2210c31b8985066a00fa05ec181034246f40d0819100220714309831f033e017c25b853b03921a8c9ca86af08d2146c0e0886d10ce4aec12d88ab0ff620a48ca82a507e646d436894d701d60b9405e41c980be004463489d4833f067c0fb81f1063e184c9b08843039230944ea41c9a6c2210c35193952c7621bc12f8992838b06840c8801112e225940e081b512cd07063518469283e16fc94a8cb4836b257c0bb936112fe210a0d6c373108506ae3098c68834306440c08961136e269c4d980110a7a184c351941f28ca017c4219361075106460c08011032206844db89b301221a8c0fb92eb10da1fec1d3898b131e3de402f41a18302064422f8011084e0c7c0cf81f7012228349ca809910de279c41984bd0aca031c50480530d5a5a345018c792ab21694bc08842833f07c418f8541020243e463382f722d219f44388caa832325d40c5c09102ed061637186350c5a18cc42189ed139a186c86c4181830201dc0c2895f0316210c4cb861322ca263c37182050c02264a0c5c011132e18d44cf86a3307250a20c2c01103021adc0c298f112d225c429f86a3217e455c07b861b0316081431f82ed07262594188831510ed062e421845b230a2f4c43e8cb510664a5499c85bf2bb1061635b81810c260614421845b230a21e439892ff25d619e435190b913de27fc20a89d52672014a0c2c1810c2601dc1a28011031614fc0c2995683171bfc4f7937d0a725ddcbc09436830b14fc8b28bd326fa1a9c4ea82db13fd060603b80110a6a26d44f886e30a7e0604006887b110220a43e28185040a282c355861b0c7e1c443008393081a10e44eb930122c603dc2108310830b14d403b89730302210c50586350a6a26d44f88011118e232407789e5134214d44f88011001a21ec414887d106606140c588752236281a0c5c53513e20044006887b105214fc2df86cb252a280430792b30cfe07ca0c2d11b140e4d1407885bf252a2802077c6ab001a21f441995010ffe14fc25b982105f24b0c28d93ed0832105c27283b707ca03ac06980c30aba041c3b487c70eba1cf41e080dd0b8a03ba0c0c535030214d4505833700ee26d437189f10022081430d863f0c020e4c4eb831301ee0e7a0c0c45b134101de008853500ee27c44b98181030a003443c87af2c8a26820c2c53500ee142a0c0c5352c4101de175853500ee62f40bcc351054a1adc909407782f200441758535132e14fc1aa81f71326257c03b8283275e05fc433805f215a0dd48df899c82ff1ad425b92e310ce1bb42ec85df258505e629a9597132e0bac03b8876823b47a435f811c82ef0ea400840978066025a0b7c65d04c505b67c1906f07c641ea045c0ad0c7a16a203bc077011505ae35b977882972e54c5e412d8c4e3dc2059c6df0165029e62880a6825319744794121894e22e2018c0cf006103c635291d481df1aec0cf40ed8dc63052071c41d28c500ce01980a281c3180c20740a9824202a206fcb550135031e0bb9482817f090c12a40bb8c0a38d2059c6271ebd029ea82826e8117263c4d0831f12bd01ee1d784a52b4901de03b832130c501de53d8329169501ae82f91132019010e7568f0e805f4bd42f4400f801e5574021802f14b9013e15e85ea8087003caae802f275a010c2f395210dc233346b68d5705be0d2cc2d4043801e557401793ad2b0e18a403097610086013c0a8806b00ee1924639841d00464bcc134966480ef003caae8483212501ae76f8c80809f5574062958701ce12f402782932a0a5654640404f809e149c17940439e36045c80c402f801e5574ac38061018a01ac0a581452d5e015c1b4800f2b0e010caae862904da09d401782450582045c7f3402f801e010c03595870296051403b80a518e263b413682772aba083c1dc802f00f63ac41c182bf1d7901eec7980eb00f63cfc7e492111f7d01ee03d93b9057e0e0c7a3407b8ef21d640d08cb8805f3ce47b08eab1efa3e1c7bf81c9018200bc07595b30af21d7c05184d5197101de007955d2ec208d415f8d371a3101ae88485e680b7133c2864043801e01840629587199a179c0a581450086015e0048c228087003c66685e7028a052caae96af2b0e0da4a8b827731da31c4b328454801f003c021811f305a0b0c15f8ef11e1203c402b8f9b1d42059405183831dfe504c26a81cb00b6038c3b087870f561dfc173806b1dea06b43318f3080d7031c8e988b702da083c0c2405b85c210ca02bc00f305a0afc78483791e35010e021800f305a0afc78483831dfe031c13480a7003a474a021c00f305a0afc78482c31de2373405d8ccd01ca3a84075802f004a3bd4166816f00ae3cac44b805b08be010c792847d08f63cbca268f2309c255240718f310ec208f4096404380860fac2678f208087072c05d802500864fcc3fa816500f2127a02dc16f1d420b340e580bb01d600bc02d8f2500d60f941f58f231e4213dc96c405b999a08e202bcea11dea0b340e58dcd017603ac017802500b601dc7929289049e4dcc3c0872f07c2015a03bc16f03960fc4035c17f2666093c8f18efe80b7373405d8ea101d600bc012845f01c23c8c23d84871e4a3cbca2680b30369015e666806a80ab15dc049400fb05a0afcc16807300ee37f40078e0700f6) (ReplayFast.packedGroup 6 0xb3ca4f828b12ce25cc4b8929112d1061e37182ad0b0e086c11091230c7600dc8d4858d0cbe004a01bc63b0cb600da021c2ad1316010a0b8c2ad181e056c08dc18f2e8e5992021c11b055a010c18886e302e217ccb3097c103260334212940a82e305c408d8927055a010c1889123010217ec038820d058a064c278836f027606440c794112fce611a0b8c11b0c3a010c37186510cce2744be0411b855a010c188912301021b8c08d84ad096205c44669469056230cc28641718236033c025949d2d1d046e0c3811b02e2020415680430622039489186e32946498c286847328d105c637180430be60ab41889123010252341b780e50b1206640e481d502e259a208dc187293a0ab4021831122460204371830b02765a5c28694a307f21e440018215008a5e2c0ef91dd18861c2429b811b0309061e15680430622448c04086e3119a061c185813b0a1a446c93141878dc6010c15683110cb6233439386fd12762b2c255804503aa0f7c0c681868087010c102836f0086090499f41b1847612a2021c5fd0dc607fc11388d507920ab40d8872704aa5a1c127842505d214dcccc804284ab0ab406781e32ff106c6105820903c21814caa82ad036207fc2fb949d0dfa199c33082530732010402584b309a21302020c0412c29094e2fb947c844f0ab410281ff060e094c1628227025e1c9c9344253a77e17dc2fe82e903ce19ac15681df036208241cc87268333583403491a10a1905c615683112246099c0b890ff2f9613c40cc4191a8220dbc9a1830b032108f637182d103b3082c0114191a4c61432058cb11032102060408405055a1b8c05881d9008a0334abd84cf09d6316c276898b1e2208e411e83108473181410582090755076615686e303b21814105820904720912127c1e706b5091626783aa83b30ab420281d9131614a20ecc08128660ab40ea80b101021b8c31f82052e4a0a0498180e524ca583432c823c83ab07640ea82c4847b1334b4b979d0e4e000c71891f503ed02c60f1837681030ab4371808122460f2430284cf016208e6276957a810308e4183840501021874203965f0492064c1e9408184721334183823d2af60d8cb4f82ad0dc6528caee979d02fa1c9c1608080847b08e426786e3055a130c266810b027604fc1b1969f023e4ea4011957b09da1304a6c979d25aa1c9c9e780cf1f1108e620282ad0dc60c44a2186050416133c1d584ed0a51078e0f19514846b420c0514215855a0b141af8081844e49a2021c003317a0ab416282152d3e089c421808122464cfca52820b008604e402885871cb6108cb434227819e2252021c003317a0ab4162941100862684192895e842b000cc5e82ad03ee03941138215224659e40709090844f0c4490d820501c1085600198bd060e0204b4085f324d107ce2f3921a83a71c9cc5e800283a30cd4001413382660d1414e41cf908612141a089a2839b009401381cd1bb60b0c00181cf11de0c8c00841cf804e00940e68ddb05860aec0e78029254e494449295c9125d07360e781cd004e00a400881d11ea2074c0019885089a3d620e9c315058a0ab44848321063a24bc92888ee83a3032c905823105860aec97a96a300060c4494293ee839f009c01482c11ea20b040e741cd804e00a40e68f51039f13447ac41cd858649a20e5c86d10f64b920e4c5f11d21002e52b8cef023608546f68dbb1b66002c6ef41c5a01e3f6c7768f8b30fa3a52095ceeb1cb204ac487905e836b186c200840910a9068630d8456833f1b841e64137823e04da0c8cb210a762c62098c13102a607da0c2c19112ea05ac01f922712e606144b2819f218e25c400881c112ce12f415d86d4830b18ec37096852d6e06142b18715025200bc00882851d165cf20cfc03f032225d4913897312da1a9c65a816b12ca0044a0f896712e200d40da8960832306444b6819f119e25ca0cfc03f032225b41d8949512ca25c4355933912de4a542df816b033e1a8c9d584e910f6259c41484bd25bd067e29c85552d0a25920c8d8f1007e06444b29495074a5adc31e841b0c361b8c2c485f90412008a0c8c1910c6625c40b5803f002250a443c873125fe25cc56398f0832303dc319816b082a25c47248010830b2d44b5b417593660c7c505416b82ea27cc4f7896902d6129c01f841b232e27ac30796850a72061418a83252c9227c20c2c4a70836465c4f5861b032226ac987818528e227c20c8c6a530ca0cfc4f882c72c9220ac1c6416b92d227340ba89f30c6605ac4f89649062a0cbc4d597df132d05ae4b489cd02ea27cc4f786a302d6265a0bac969007e489c4f889ef2732219c8708174807f00fc4b4853513e227bc35192eb10ce43840c089f302eb265c91b8035135502f604881f6807f02f40c0803f02ea25d450685350d464bac436882910e61f14393832503221c442018842832310e42fa85bf071505d629a8181141e02f601a803f8302004429a80bd141e00fc02f8a0b0d5e146c0ba81f70122275c4308c110056203c50383b510524ce49278a010b7e1a948fb41758a7612dc4da897303e2433c4d0403f8a6a02f40c08a0f007e275c0489248807f14d4c5e8415097a14d405e89b512e607c40c08a0f0dc2004401f86090c1e280431d83b1252a431c36a817505460adc0378191000616240fb866119fa4d84086403f936a))) (q (ReplayFast.packedGroup 6 0x219caaa85e10bbe463a005c2bd058900061da9649293a1bc409f813b02160d8c19b969f055a1b7c26a94a309da577401b800b124e590487a83f70046064c1e382c10bae00b40388df51e4e0594000400b806e1b7c15684ed2c9204fcb41800b009603440389668801704ec03d96492d06134409f80371b625a7c15686df2946577471c84ed09aa047c04982c514ae00b403895811bf2002c72080851e4e1cfa049c13b00f65924b4184d1027e527401b8db12d3e0ab436f94a32bba38e427684d5076a1bc416096e51d920ba40e38dd31c8219b40df862b02ca59241b183372d3e10cc049815f01c21cfc6298211159101ee1448037027e04ec1b183372d3e0ab408f86df2c925a0c068816508661224a5184cd0a1a0ed40c3807b038d061e049828b01c22b3cc358ac882f70454716417196d63cd20b7d04931ed02e62b785650171050e90e887d237d04f62198a8501fa2a5a08ccf1d1c2a406a087cef31ede04646ee410988662fd460340cf9b924dd45be853d16cd032629f98d281372dfc0b2899a810b2e0c089800b0d9607142ba8e2280d3193432b85888003398471c811f14ae024c2c78f9900d2148439f8e71100200a4000874d2ad2390a034ccef1aa23e52031c4d1006e0ab411c9123186614349cf830b193a5a0450d848e805b0ab44c5808105ae0ab41608071005a018c2688085019213040348311288617dc11e4069806e01c403198c1055a262c160843301361b8ca5190ff010201a431e836f301a04fcc14958131c501a6183969f00d2043a064d8c117a2275455780791bc9021601b807100c6630415682c1005a10cc04d833709a2117c0648c33010903261888efb04725604068853700b227e204dc0370a3d021615684330dc617ac01b808504720c1c2818086810b117c2198081006e0ab4891809b0a1a0c2c64e4063805a10cc03882c109a21b8c15694a30bd600dc49381ff2d5e064cbe0818f00c6008c064808508b20f1c02240c980c6502c02685d72d2a0eac04dc503019d01c6160802d09a21b8c15694a321fe17ac354898b09aa020401b865d0cc6194c128809b2b4a16248918311081a01c419b890f1866163408786a10e4e38e46d88a570a1a59241da82b108be088c06480cf82260dfc5c140c9823e37d421980111bf2024c070857f0192033c31885c118a63b5c6df8d7b1dc103864b68b7f18620b545ed40c98afe1a9406480cf0c624af49e082e1170d033e5648c3d17ba185485c40c98d4a15fc2e085c718424a1cb9c409396562c94c358b22805b020401b82ad0dc600b4966898b2946024c87f85970136448c1888c3300d2032432e930f0e4d0326064813f021d03265d481432c1209ea034c6e300d2042c038948d06de05bc140407b832a01ec022409b83fe026a049c6e3055a17ac966858b055a0b1401b808b27a64f3cadf8efb22460c44abc8c332b1604241fb850d0616043a016c081006e0ab4371802d01260b14adf9669296e4f3c07381e31df6448c188817d2af2562c064864f07ee1c3cc2840c99df6134c028806902165234140836f0e2a42140c34093805a020401b82ad0856521431d97250192134c10d822102e2039c891933b06c6421480580932f16399476340c9855a00dc371864f0e1e5ab4891809b8416082477d83952e2d00b60408037055a1b8c3268657011600b4269821b04421a54891810f066e11ac051408b858a079cb34402d8dc6165c01686bf085502061568037010219c41278ee2810302042668081293a00dc15686e3011613ac00196070a4e101cbc5408b8116020415681e3006e1b8c142959d0a52130cbfc8c3f0bea06d42c391232816243cc13809b2c0e04f204dc30b0e3215ca045c081055a00dc37183112886181410584512b3a13b41224081806e0ab404095b10022022cb578311305a082ca53408b806e0204ad88011055a078cccc920b2cd1020615681e301020b04b344081806e527415682c5010218740c78231008e14da040c037293a000cbc59083011a015601f853680870c2c2b74037855a1b8c0408043006e0104a4e8055019e078c53290db0855015602080030702004a020c0370102010c020842b00aa0ab41858209041615ac23b84d1095d015601b80430ade010632d86610cce010c0408041013603a40458f99046e0324070838100aa3f92070c0810086199c3308041013603a432d808b1f3208dc0648f8f01c2024a064c38306fe3abc7d18fa90d9650b2045c6e324ca032434b808a81c315dc7ca409b806e010c020866701463e640b2921680830b0401b8081008610ac3938667055a1b8c02084c70b0e026c104839881370ab437188cd279e4f4ca5b83df0965010601b8081008610ac39386e304a624ea01bc03702f61c3c891820b0c0a529499f96ad0e1a196c33082ad2e4a1afc3488035290a010c04d80e1008212acafe96a107b5010601199550966012c02096688137026c57f8cba82f700dc15697250d7e577401a948502f60d8c04d932322464cfc57f8537011a095472b884282f700dc1569725006a5214021808101d205ec95b818d0e3209020c6c53723ba061e774809282f7010c01b80e9055a5c9401a948501020c34188871901c233940bd8092806f1b8c15680350b0e086c1109123008618ec0b89725006e46a429c9959290a061c29b999905d6) (q (ReplayFast.packedGroup 6 0x4c080812f136e5d6c7d386f51fad0136011802b141a03dc026814105bd01361af98ce80571c94008802b00870d941d4402b8082007430c814b1086010c0488bbf096e004400e804b007e00ac4b289a72f56264a015c51b0d5e12dc31b822d05b200ac408849908c61e548e58962809726cc4cf897113aa07c48e087b70459010e0208366804712dc008853b003a14b440a91cf0046010c4ba930d136d010e25b80110a7614b440a91cf10220074080809106ca210c3ca86db003a1864392814b05ea25844c789a70d16105431b89b130d248944bd89ae8047008c020c3630201008e008853b096e14b40118843101e20a43fd87a510221e5400e897513461af43458a090c72283428d93ed05c23ae41da86750cfa16fc17182d280470d7c1d4401d809e00440f7801d0c4e1b7c01195872ebe010402189f313de276c28d848306664944b208a19191e068c4e697f7189e18f404480511e9a6034026804b0b0e175c05d82128087013c008975f0082104c00e8c35242e07bc011958700ea01a494e804322d2283443f95012f460cdc8f3884280d3279c02f96af2d5a03dcc07404389060ccc0d197f70022104c00e9217096e4a7428d8811101e45a48ca87e10ff621fc40d93ed09ce13942be83e501d6030c24c80431406617c4cd4043905218343e9839b01e210d42e383c1005256b2020c01d009e30d490b801103de26044e288a7139222944de851b096e120cc1092e30796215cbfb87850d4a2702011d75f003a013c90b806901ee07bc31386df01060ccc92880412092008caf884d7186e0922020c04f03460cccb1e848324a2007461a9217002201a407b820f0dca1b7c17581ff01da046cb948041053e194c11983372abe13342068db100862e0c19587b90e96021c28d89db2602279a043ce8d179a38a2041c04f003a278c4f78a0d04f20be2034c01d010614e4baf856f0ad601a4011c01d009e017c61a801103de120c199963d10865fdc596845f096e021c4e288a7139222944e0851b0045021e25b922922d221fcbd198d081070ccc080975f2c7a01a400e8369167501a61988058809f00740b280a3012e12242b78a4b0106051c027808300d200740b280a3012e292c2b784890dbe0354b1e83b31bb1020e034801d02ca028c31386df02220cc49c48f110ca62c02034c01d02ca028c04b856f03de561c9d1801d026e1222027c3310dea52ea013c5430321008e1e586a525c6122a00fc363260d007602786270666008c9288725003a1b7c00f8c4f045e0b243298695004d013e19980232c7a4944392801d06de5ab40888083009e12b40344083815e009a027c01d0666008cb1e92510e4a189c2b0836f2d5a044431e80b90995008e00e833309061b7c25e804f189e18f4126812d2c06008c2c3808b0d86064c0cb822b0bae16ec5e0402383460234011404f803a5484928872506664e8c013c54b0ae205041b581bd02623c7408b901a80471a4c0fa401da4a20ccc24186270dbe007401180270b124da410081fd0e4a013c08688ed04c23bec04586990346019ca82808d2ca1019e2b284ca809f00749288333009e1594a70806700d3199c25583d10485019e00e804f0aca1b7c31380270b1207f410084ca809f1b7c00e802726d2008c928872506d20ccc033804f00d213cc046801101064f4c9e7953f0089020ea2e82330a3d01a60338627003a1b7c013858903fa08040f081b70b0d013e03386df0c4e0074013858903fa08040f092510cce013c928801d004e4da431386df0b120804afa80230e4a0da428387990299019e36f8627003a009c2c481fd04024da401192510e4a0da403395f502de054a033c6df0c4e0074013858903fa4da401192510e4a0ccc10e80690f321b0c1b48c8102a213ec03380870021019e1b48c8100cd01a636f8627003a009c2c481fd040207849b4802324a21c941b48c8106661e642c381a32e5a019e08781190212033c7728189034e26c2027c3330dbe5f1a013c5fd0046007492883330dbe009c392865911862334034865306d25c14afb950502a6053428384ff1231009e01183330bfa007492886df119a01a432996cd2e09008e00e92510666120c31386df2c6a5ab40ff96af32a21644038810b0082230c034865300460784b82853528164f3c268839700025ddc7cc401da4a20ccc241801d2d5e01c4041806f05621334031401d890614d4199801d00e2189c36181d70d8217ec928848327ae0da426884cd01066094013932f2b0e05348359650804f1b0433184070cce02cc20585032ca1007630283330c4e1b7c00e8067049612f448c401d8c4e1b7c199801d0c0a013c0f0841d0b0e0aec879401d80420074027402582ce05a4344867d09ca138c368807f0706009c0128219111d01fe33e82ab23ee1b4406e807f0ebd07264ec8a09077a279a0e3cb9b17b22fa20dec8ff24f60cf40de41c584b21c9a0dfcdf703b20c4a0dac3372b560de49df900c83335ab40ee96ae832b0c6c3d7873131fe19f437541918a7a302a0c6c3512c8a430c41341878b0218b4a6f40df81be024209fcfaf2ed1046e31397dd066207fc29a96a4820309cc0bb40e18ce20ff42d981db2c1e419401085ac81a31ae46084093b17a0742042c14f21aa181a03dc31b0d461b742ee90eb2aa901c6157811a805b040418d85531876) (ReplayFast.packedGroup 6 0x3f4067404f8dbe00540d884bd177e0cbc024801d2d0a545c15c82c304ae003c23c850132ba45fcc71838f0cc202aa025c023009501360248619003a1b7caae96830fde18fcb28404b802a04d400e8acf0056186400a8b8732564c3c88d8535187a2f8c16a827304fe2caa024c08d002900ae219802382ca005602480110046005400e802b05d663c2015c04b0046005400e8961009e00ac4af404b802a00744b44023802a00744ba4015802a007402489a30046189401f930f229226da011c049002a1b7c01189e7134627cc36d80111392104c30a81a32946283450481891076012c4db404980460674b7f805e802b0044011801500be276c197964913022654015d41501ee04bc1d440158022005401582eb062e03240c6402b802a1b7c0d186ff0056528c0088049135627b48bb887d0f2a1a2c025c84304fe0ea2024c0490dbe068c37f802b08a6004429f870510fa1e5400a94a30c32012c197964913861a2c421827f0d2e05042068c0880971bfc01589b31362117417088cf277a26ba024c6df03461bfc0158453002214fc382887b0f4a21f4a809169002a528c30a9229282a1a2425c84bb01ee60741d4811f025e227c4d8805d030d00560d184530dfe00ac00889970a7e00544c7832f2c92264485d841310864c0413f8b0e802b004436f89970a7e068ca51899d133e226c44c86ff0056008c0f88bff1322233c4cd860f02860052021c34516dd00960b185770091008e0118043004a0dec00940438e4a00ac011402580460094015402f88de1ff4865402b866e073c5ef8132804b1c9401184d5003a009431f86390c7a18ecb09884317d615ac1ee834903924202012c61900460cdc008801d005e19a424b80432322009401580910096013419c89ab05b2269a026c99705b2264a025d7f51365010e0118337270204ca017c023066e00bc421833b06824e044c7402f8cca0794011833700220094017813323b2175ca7193d306f258a2017c29b094900ae30c83370dbe410c0fb8111143a0492012c023066e4e02011c02f09aa485c008802b13e6008c02190610ade047c00e896913de00949c089aa808700ac01789f30d6a004426a9217003a25a401189ef0a36010c025805102ee09fc08f80251355012e00e896913e605ac4de8615050a023c00892170e0a21fc399887d0db2012c421828b03da18d46858de9106e10a42be404b8c3218fc2e840438056007401789f313de004428d86b509aa485c38288790f5e21ec3fd89690046415c2b5856f08be010c7d9828f0516210c13f80a5135639ec18b81f105e24c34a5085a6808700bc26a921700460044015801d13e627bc28d90570ade047c35a870510fa1e544b486df051204a433186671c22416482683f3004a26ac13f832f2246210c0f581670c6a09745dd9224804b146c35a870510f21ebc43d88290ff621f43c6831703e2063401282f0805f00ac011801109aa1c94a4289ef0a36265c82d82e11fde5e32015c01100461864021851b00561be4266905a8057010c008851b0056008c00e8725005e1bd402584cd202d012e18b975b2a0245a494e804e805f010c01587250312004428d84b70a76008c26a801d0dbe5e7418a804b0ad615bc31e804d20aa0a1401796b700d2198c02880a513224a746568d2d1022413c70989752aea1e3421681f12e1501a630c959d0cd9013639284d50022008c29d80430a36012c2b584ab20aa1354294404ba0ae55ec2924043805612dc008853b0db6135400e8971062e07c40218c35141a1a1c1638705195a20ac43c89c50f5e0bc433e9281007e233c4ff860f0096275420a98428097007436f96b70c7a129c20d8c2e808700744b881f1062e0bac008899f0096433c05e402b805626cc00e802b12c20134421828b113e2284011801109aa146c02189b70e4a416c0288012809b00ac44f88a1002226cc0269227008626da026c011005626cc44f88a1003a010c4db8123007e2692021d50101de45a42f28844805712dc008853b0046068cae69381065e4aac18687252246529442180f70c0a082c29697d3101e28343fd93ed076a13441d540238086008c008802b2a0245a4adb8be10099013e0c28962809b010c02683152f390136021802300560044a8091690d6a1514382887d0f1a040408f88790f5e21ec41487ff003a013c03491c105e201344cf406980224a7436c801d136626949f683b52516269c20a8633119e42d42bf89ae809f008c008802b2a0245a42ef8844809b146c01240438056004401185452a0245a425b852b0832218417c8101023e1ad438288790f5e4a743ff8043236a0f2c27183e501a600440b4801d09421fc43f6875d0eca02a408382eb246e63c2021c0f70dfe004400e851b025e071c03b89b2805700744b480230022151435a870510f21ebc43e879513de00ac421828b11021f1443d88290ff6010c4348996808700744b480110a8a1ad480e819b0a36265c1bf93cd0d1619d433d89ed0b7e608c271402b803a25a40bb835f120e0d7c4d5899703e24702011c02313e627bc00e89690022010c421828b02020d8c4d590f1132d008e00884d50a76008c015804d141a146c027856f01ee04bc1b4404f802200744ba88430516013c0d1805100d2426c37a8667210901a681c81e306fe0ba48024051803a081a027c0f7003a)))) (q (q (ReplayFast.packedGroup 6 0x2b417480131c9629a203ac03b003600ac28b801f0d7e1aa406f806b00ea03545bb8b7916ba2a8428893e90b7e026c5a940d58c2603545b18b6115424a442df85c1169e026e94a809a81ab12dc06894990d462e3203ac0ff01fa024c25b92070fce43a4ae9807480771b0400d802b0e1a0a14385803b01563fbc387942b003e3edc41f892d10ce10348ca884502ca265a055c01b003e151c29d8a2b00d7007c06f98948077006c0b280c28037010400d402fae965d0a00dc165006a007c00d80ab005e0f6437392b52e85006e03580ab003600bc01d816513de1afc502801f0d8214ec94789c5061e18a40f4924313a900ee0b280ab005e1afc3608693140a25c4975886f10ce1e548ca868b108600ec9c840ab805e007c3518041006a05944b889c5064a4b144f7408f9fde4022020c0412d5901ae01a805c807703dc1ab401b80761c3400d805c80771c3438c86c100763fbc073806a80771c3400f86bf0d8265748ed80e732c100be08780df011e1c6438b8539003e1afc01d80d500e60c0c05580eb0172033c05b8415005d03563868080815701cc07580b9019e02dc4218cc72276432a01dc08f0e321a4c9c8830d062601cc0ff801f0d7e00d405c80cf0192210c01d80b281530b84075408f803e023c2a3853b0152037c091408f803e1b04093870f021e023c28d803500ba417484a8fef06f24022047c0df003e1afc04780ab01aa481c01a80dc824f46441b1810e8077185413e401f803e1b0401cc1350021007e360801f02ca02f200fc03b0d26049c01c801f020100e60a48693024e5c94360814b064a20fc43987c50071052e360896682931afc34981272e4a577436083270292000c0a5870f156e4c8453741278d820c54196814d006a20d443987c502ca00e6093896700724c720a6c03502ca1a4cb9283150d8220d4436882927221afc35489e313c200e435192b302ba1b3c4ef81f70b7e569430b8091021639b434b414b907e21bc3c687e10d8200d44c0969123762c240488157144100ee360803a82935ab4196870f0005051e2088014828718e430b95a50b365044b5a85ce82832e640b289a4827f12dc116880f0ff611a49f690cb1701005e2b386c10dc212f42f5801705960f3caad849481e704240014099813a026450640b59dd604fc26a811f213206d482f813b028a52ac7498433039a02d407983f107ea423c850866500260e0c1c0900d057e000a079c0f324121cfcc6c82e5057e403209fd1dd029206d482f413d820e013c5c140018002071202ac00100a904de0008174826300040e9412f80025eea096c0010699049e0008b06824b0004635412380022fda08dc0013225046600098d6822f0004c43410f80024922086c001118d04260008726820f000419a40ff80022e3a07ec00116f503c60008b1e81df000459a40ed800228c2075c001141503760008be681ab000460240d38002306a067c00113e103260008972818700044d040bd8002279205dc001136902e60008a06816f00044eb40b38002271a057c001119102ae0008c2c8153000452a409d8002283a04bc00115d5024e0008b64811f0004625408980022e4a043c0011671020e0008c0080f30004594407780022cf203ac00116b101a60008a7680cb000459740638002280202ec0010a6d016608f812680a312ac248404f800262f2026cefd00ca61da025c00f10b90126542802b80022a2c024802910ce46540158a82809300044af8327151500ae0258a7f009218ec4af802b0a9e087c508974914f5012e4af80490122055c508404995062a340248a1100022a2c544836d12bd01260008a8d0a7e2a2c0248a81097a2a2435186ab039620a40258a7f22ca459c6418cb514fa21e496f87312efa0602025c001097a2a2c2b280c7150e46fc43c914d0e6229f497f805312d901260008a8d15162a0c9768a8880572a0c0008a81151614ec0248a7d005629fc0e08a88809300045459291151100ae048815d142100a69d793951511008e1968080803b1bdc12140158126000600a800102ca025a000c01502ca008c31e80150362186402786fd0df601240d9801d006e0164266810b00c6019c00094a4803b00540d881b309aa013c015804b2c92012400e8023122218f430c86fd0dbe04f4c9c9963064601e40b0815f099a13445898e030f3200a41f68dc70a4203fc403890b2e5646dcacd8dc48047013cb24802b0092012c0d880150d56008c034832300ba0134028966d32c5017600a802b00961aac0d88619009e1bf4024805d099a008c034832309a21bec00e827f006e630409780632f4a00047009015203614c405b4069803a04f455f8a85155a04bc65f8415068a3022027c04f00d20cbc36f86190c7a1e62034c32f009e5b34027832f0096012401586190dbe01a402882bf0f3218fc32998f51f6d01a600a832f062a012c024802b003a4a040288e2d02ca04f403c9962809f00540d8832f062a012c024802b009e1bd429a8069009a0ae415f82c3099a37fc7bb86cb1b9601d4028817b02e101d600a81b10096012436f95170a0201d40a98e17014a1bba03ac36927e2027487198e318ee0f7a034c1b100bb2fec00a404f836200545fd801503620cbc02580490056186400e86df097a013c0289771009a095caae82952ca24b3431f843d0bf2080c2464051827e) (q (ReplayFast.packedGroup 6 0x1463d4805080d712fc071406384ae5f1a02fc11d255101662b280c6800300040a8863b2e3a039a000d19100b20004074405980b20544254405580aa4b32029c0050a2501260028363245900f631e80a100cd00ee1a2887b11021e943e295f9070a066c14491a6807300ac00f8cd0805b00f40168273095200ac01c8541003e21e44ba834b001900be2ff8106805b00ec01784a900560c0455a82fb154a00b401a8a96805b00bc25b833d005a10ca01dc30101f100be024896900722b040178a9512fe085cb938a70805f2b043518abf2f3200bc559403992d2055c50a402b80560c94193831b062a00ec00883a700a625a44b889632662219c8ca929d12ce017c002979903f200e40fb405f805600ec193801100a60c944b18969062a25d408093832d3e073a029c31500865abc00285ff00e2056c28a403981ee00e201dc02b007600d4021c109004500ee1928327030900ae1938016805315440bf401b8c3a196c09e40178022014c00d8017016e010c37080eb007601ac02f86c10056033c29e80630a2e12f42f580c305460abc01497af14ce143c1da80d927b21e9c3f4815d03ee4d8409d8145108618dc1b8947f017202ccae19698805300a40214063802203ac06186c10dc21ac417086230bd602cc1578629219201bc03186a51d72217c31d819f0cb220cc10088432cae5cb405c406b8022014c00d8017016e010c075803b0a361abc2a1806b017201d403186a500f616fcb60819b01860a9419c82e1034a5d0a03dc01b01d6004403a80630d4a15fc00b80b70a861abc28d80af021a00ec36e86cd10b2215c8b087f3019e105425b93ed266e46d40d4874310960eec081810505521cb4b658bec80eb006c0758017016e014c28d854300d65c1c05c406b8d5e4fa4031944f0b7e42ac87488330cf65c6200bc0430316010c370806b03ee313c00d80eb0086036c17080090ad2191c03a801700bd01d602e80cf002203ac26a851b00ea14ec04740758022033c02e842e80d7047c00d810e8087006c097402b86760cf40d640298036159c087401b8022006c021803b141a060c4f7401b8752006c014829703f600ec18d811f02e60d949b091a700be066c03a89d5133e27bcb9192c50d4e27144ff933907222812014c02906ce00aa021c03b0312010c4d140298076210c00d811f00f600a4b2c89ff2e0e01aa03dc33b0636267c06d8993132e08fcc4d939480eb1a8c014899308da265a015c02b108501ae0ca882f0052596450296c313fd00ae31d803b00360ea408f971d00be00ac0ca88590ff2047c18d92c500d600a4b2c89c5219227fa035c53b023e267c06d816706361a8c28d86af272a4fb423691b5163605a4455807e805727bc0148996803700ac008801b00f6024a015c10700760c6c008801b0266022200dc1070262041c01d831b00f6210c1b38075023e0244035802912e20a2c00d802a80530b8410b8028812700ec421833b020e0c6c044c055203101ee00a810700760c6c008807b00aa4064080936106f661fc7d286671fde422a03dc3650201014e027810701e6004400a803b00aa014c080836502e64d8480c805f0672030c02489970356264a029c05501e6210cbf28075203248f438a91cf00a621cc064939512e101d6421833b25a2030c024899f0c260a2caaa86a3012a0a8c4a1406b80d603acbd580c880d748f48e78873196a5964aaa89fe80a70a2c02a8011207a3e942bc86672061010e0c18996807700444d983a9008601ac029803b136e02ec06d800905de2692021c03b008626da035c0bb0d4626ca029c9b3134e26ac01d89b7017604fc021c05f0d821b841ac403b817626cc355803b134e01ac64889a4807726cc05d8043134a4cc443390ad14c626cc35580bb0d461bfc9c78701237e18d44d8884300a6017c03a92e9007501d64d9851b0d5602ec351933110da20a4339405386ea601c0fb403b828200ec0b54043935614fc05d8043135e1a9c97f92e910ce017c85691bf13620f544d9803b00aa4a2a021d3390086014a035c0bb134e18cc2a4870110f21cc44d5916325d62584021c9b3007700ec43c87310176432497f89ae8077320c4d386ff094e26aca14863510860424cc340398826515a015c2eb133e04dc223402793c610cc01d8043004e5a7c03980390055009e01d8b150056034c021803b247e037c55c8bef1816009ca32404398162dbc06982a7176100ee2198159149d00e600293648057034c60e802b17620c840bc8b6e8057034c01588790e624bfc9d88c19124e2ae2015c2ad183a034cc268b152d1203dc60587c300864cf2014d7010d621a8c18d8339054a4db4b78807b0f461f049ec82d3070a035c6be816903861d84b1d879e803f45843988820803717340a140058d8200e400f86bf003600a4002802b03ee267406f899701a2264a015c01b007600a4002804100560c040358075062a00d402e8bd480eb007c35f808901be01ac03a832901fe03f40688092811328ac076853b065201d2014c01b008200ac00f86c10a36267c04483290052219c8ca8b790a362184a6b8b6301f6036c514407580061c3481c403b808202ac01d80750d82026c074828528561afc3708fef015a1c6424d92cb2122583450e82250c36017409540ada3660a8492a409b8d8203a4142942b0d7e15b48d981bb0542) (ReplayFast.packedGroup 6 0x2c276800d03b606bcbff8244801b042403e400b811a0014286827b01c20484a81400982420172002c165003100060808005056a002c00084c70b0e17fc37080268003002c04684d1000a0ad416082bf0d1a4efc9e9808b00122cdc01b801d02621e24387800080135a543388efb00ba0684084863b0b750016005808d099a017430d84c7000a17fc00486e10c7600cc2c38257055e01bc0068113027a2e0c02388ed00490036005805d000a131c00486e11232431c12b808d2352133401985ff09a2199c01f866100c609c40278577017d002600584c7000a17fc0468109004e006412b8011007e1e22002c0090d261a34005805d0c3602342668109000a00fc21f8b51009a08d40088589002e10cc31f8313001a560c0a78501103a300c5178082800b002408486930d1a002c268805d011a13340928f770f1237fc161800501ea374c00a84d52946003cb28814f02a663a4a5582fd0a0263240b683a302fa43f4bea880b205e372a007c68d0d26528c00282c30c36002c64c80a7003e01ac2868439001e05140148118802b3ddc0d98c43022a5ec2004c6930d1a002c02e808d0c76262c01a800901ce62c40a7870f06ca017c3c4802b0029003e26b810705fa06fa005c00b01ce023401681008017002c0848101011a003c0a780d9016a0a5401c400b80761b84005801b10a612a407281f280370404073800b0076023402f400b80760234080800b01ce5cecac380c500c2015a005c08d020200cc370803b26c21b04021801b0da60abc018800b2e7600f4a82400b80760234021810100661b84360801b00621b4c157807500161f8c267863b2e3a135408f8053028a13e4024804f00c9012631d86e10c3a50742fc82448063040436086e10da60abc03a800b0fc618ec491865b019a50742fc86c700ae13e4122401b8202014c31d86e10076421400d8031124603342fc92f3091a1b1a021c2b9131500ee01d80e5009612a201dd82d001e64cc15c8073029e03640738479016a262c0844039b1b2369444b402d801e053a015c629010a01b4afa80690452365a014c61d0be6091a013c08d0212006402184cd1b49007e2688cfd02fa011a00cc01f0866046cc95801f004e0cfc00c402788661a8c00f801702824a5c4368829168a157c23881092c7e16fc0a34017802e007e0198100802f10cc08d8017178a2ed400f836d095228bc2da84712f022e8a00fc43306da122425485650b6a2e8a00bc017066e0066219811b064264dc00c9394802f10cc08d8321002e4e54433919521c2007c64a9936803f10cc08d832101461b249ca8867232a0d4cbc08a5103122e1caf58b72802f04441594011a1061334b034005ade604b2001c177002e000c0678003000a02740088079019214fc00f884305164dc444087c5018603ac0848c8d062a020200fc00300220ab4b44835f01ee030cb3c8315040a000c002809d0a7e0d14c2f94152a0202cc8b48711081a14cc34480a900750016001810f000a005c01a8003016602f4067801101be03ac28e80b6800b05dcbcc8016800704040088003002e008c00f400380061bfc002801700463cf401389670d464e6443390ad2f46485c4ed88430ab64d2a00fc0030a8a00ac0148969107e219c856985f132d001600184d5000a005c00f811f005a265c011845313de01244b4402d805a005c002802312d100b600f8005000600b41a286b7107e219c85697a3227a5ecc42189ed06ea2732016c005132d007e2548017000a000c37f8023005a27bc2a684d8800b12f400180110a7e00140158039003e21dc1a28879132646fc02c899c80930d14309802b0d464d34170966b10da16841c280c1105248241fa963e800b000c2298017004600b400184a90ab23c14c3340038202005c00180351346186c008802b021202640118a0d13ce25d435193950d620b8443697450b4220a442185172c7e1a5c2df8055086e17d2001c0110056005c001810900a65e6406f80050a7265442ff883507b212d44339195009226044de8c691371012691489db139a14444f74003802e01244d1802b0006005c0248a0d05c20afc02040798046005a005c0cb0ca61974094885b0bf223b4118841d001501de00a8117010101d615a86d2804b0df4012402d805a0322036c06d00de063c7ae406d88ae06e42c4406980da11d4afa404180ba4032011c0230c3a0cb402092f303320422020c02303fe0cb4891829700820d8c084404183fe0cb4891804106dd019678a9025205640c49948e74808736ac2bb8d9a807f112402e40398a7e00e2006c843001a01c40b28b2a801b1bfc084808110860034c8786ff066e042401f80430d461aac03986850a7e4d2c07b96f7007e1a8c35588430d0a14fc9a5909f00ba589408a8e3280870d14574400d8086210c156803f0dc6019453a861315d2003405194a3262a4514599400d807e20fc43390ad001a2c72032c843008601940b28a7280cb00fc421939910ce42b49c786a30c2645ec015966b0dfe00fc03280b1014501969cc886d10521a8c01584d522362b9c47e88bd191a58fc75c81610685010e37f8042807f00fc03496ad06c6010a01fc03f00c901c6046805280cb2fec421403faf32042403c8097010e0b8403b820f01e214fcc2f887b223620a407792b300ca185c038805d02ca00fa038d82f2019))) (q (ReplayFast.packedGroup 3 0x42403b8081011a055400384ef26be00ba003c273000a01c4084800100ee02340aa80d9001e1b8c156850101020afc00680070caa31ea007c05d0169001e002800106061b8c2218007259900360468493001d002e002800104e601c40848081060601dc04682ad0dc618fc005829b053200340aa8287008a027c174850100a2008423c800f0be61094af8400f811a0424841881d08662d7cc0d8c02801b002c14c829b000257fc002827300e204240408303011a0ab43718139014a2fe4006850d04f6446c3c8805d0c360b0c00f400d8a4e0112005c63f000200141398071021201dc08582ad0dc640446b791470272) (q (ReplayFast.packedGroup 2 0x44abd800923b9001e002800104e601c40848077011a042c005800702720034286911b1b4e0014040800102160b0c15f8c7b21f64caccb5863d00cd0036003955d000209cc09c800b000a01c40848081060601dc04682ad0dc613b426682bf00b641cc03485f32a76004ca3d8040800f0004002827300e2) (ReplayFast.packedGroup 1 0x600140118005000209cc0388109011a01dc0038cbb04e60014038800701460004084808d0216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40186 : (runProg 6 (evenMask 217) (s40186,get4 s40186 0) p40186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s40186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7722 u64 64),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),(R Z4892 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z5736 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6839,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z258,Z3886,(R Z7831 u64 64),Z258⟩,⟨Z1178,(R Z5093 u91 91),Z1178,Z1178⟩,⟨Z2014,Z6054,Z2014,Z2014⟩,⟨(R u57 Z2921 57),(R Z7008 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z615,(R (R Z4341 u91 91) u112 112),Z615,Z615⟩,⟨Z1479,(R Z5251 u112 112),Z1479,Z1479⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨(R Z3232 u64 64),(R Z7342 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z871,(R (R Z4776 u78 78) u109 109),Z871,Z871⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5489 u91 91) u112 112),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7622 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7742,(R u65 Z33 65)⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨(R u117 Z1909 117),(R (R Z5818 u109 109) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z6870 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z322,(R Z3995 u78 78),(R (R Z7851 u46 46) u64 64),Z322⟩,⟨(R Z1229 u96 96),Z5129,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2053 u56 56),Z6190,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7184 u46 46),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4624 u109 109) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1510,(R Z5291 u109 109),Z1510,Z1510⟩,⟨(R Z2264 u42 42),(R Z6490 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3261,(R Z7373 u46 46),Z3261,Z3261⟩⟩,⟨⟨Z928,(R (R Z4811 u78 78) u91 91),Z928,Z928⟩,⟨(R Z1736 u42 42),(R Z5534 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2620,(R Z6694 u46 46),Z2620,Z2620⟩,⟨Z3572,Z7646,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3808,(R (R Z7765 u46 46) u64 64),(R u4 Z157 4)⟩,⟨Z1122,Z4978,Z1122,Z1122⟩,⟨Z1961,(R (R Z5851 u112 112) u124 124),Z1961,Z1961⟩,⟨(R u117 Z2843 117),Z6908,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4037 u78 78) u124 124),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5169 u109 109) u124 124),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2123 121),Z6250,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z7247 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z746,(R Z4733 u78 78),Z746,Z746⟩,⟨(R u32 Z1558 32),(R Z5422 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2405,Z6534,Z2405,Z2405⟩,⟨Z3357,Z7509,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z973 4),(R Z4843 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R (R Z5569 u112 112) u124 124),Z1788,Z1788⟩,⟨Z2668,(R Z6763 u64 64),Z2668,Z2668⟩,⟨Z3615,Z7665,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3864,(R Z7795 u64 64),(R u65 Z202 65)⟩,⟨Z1156,(R Z5041 u112 112),Z1156,Z1156⟩,⟨Z1982,Z5990,Z1982,Z1982⟩,⟨(R u120 Z2902 120),Z6976,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z517,(R Z4092 u109 109),Z517,Z517⟩,⟨(R u32 Z1401 32),(R Z5213 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2207,Z6374,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7281,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4754 u78 78),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1594,(R Z5459 u91 91),Z1594,Z1594⟩,⟨Z2426,(R Z6566 u64 64),Z2426,Z2426⟩,⟨Z3428,(R Z7574 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4871 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5691 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6814 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,Z7688,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R Z7727 u46 46),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R Z4897 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R Z5789 u109 109) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6844 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z3973 u78 78),(R Z7836 u64 64),(R (R Z276 u66 66) u78 78)⟩,⟨Z1182,(R (R Z5099 u91 91) u124 124),Z1182,Z1182⟩,⟨Z2022,Z6066,Z2022,Z2022⟩,⟨(R u57 Z2928 57),(R Z7026 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z621,(R Z4393 u112 112),Z621,Z621⟩,⟨Z1490,Z5259,Z1490,Z1490⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨Z3237,(R Z7349 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4781 u78 78) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u1 Z1663 1),(R Z5497 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R (R Z7629 u46 46) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R Z7747 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,(R Z4957 u91 91),Z1107,Z1107⟩,⟨Z1928,(R Z5826 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2789 117),Z6875,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z329,(R Z4004 u78 78),Z329,Z329⟩,⟨(R u57 Z1253 57),Z5136,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2060,Z6202,Z2060,Z2060⟩,⟨Z2999,Z7220,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z710 16),(R Z4655 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1520,(R Z5296 u112 112),Z1520,Z1520⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6494,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3317,(R Z7387 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z938,(R Z4817 u78 78),Z938,Z938⟩,⟨(R u106 Z1746 106),Z5541,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R Z6706 u64 64),Z2639,Z2639⟩,⟨Z3579,Z7650,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R Z7772 u46 46),(R u68 Z163 68)⟩,⟨Z1126,Z5011,Z1126,Z1126⟩,⟨Z1965,Z5862,Z1965,Z1965⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4043 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,(R Z5173 u112 112),Z1346,Z1346⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6274,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3066,Z7254,Z3066,Z3066⟩⟩,⟨⟨Z750,(R Z4739 u78 78),Z750,Z750⟩,⟨(R u32 Z1562 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2409,Z6542,Z2409,Z2409⟩,⟨Z3375,Z7522,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z982 4),(R Z4848 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1796,(R Z5584 u124 124),Z1796,Z1796⟩,⟨(R Z2689 u56 56),Z6773,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3632,(R Z7674 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3874,Z7806,(R u65 Z212 65)⟩,⟨Z1161,Z5056,Z1161,Z1161⟩,⟨Z1998,Z6006,Z1998,Z1998⟩,⟨(R u120 Z2906 120),Z6982,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4104,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R Z5219 u91 91) u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2215,Z6390,Z2215,Z2215⟩,⟨(R Z3180 u64 64),(R Z7287 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4760 u78 78) u109 109),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5473 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2447,Z6578,Z2447,Z2447⟩,⟨Z3445,Z7585,Z3445,Z3445⟩⟩,⟨⟨Z1018,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1018,Z1018⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6820,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,Z7694,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7731 u64 64),(R u1 Z15 1)⟩,⟨Z1087,(R Z4906 u91 91),Z1087,Z1087⟩,⟨(R u53 Z1877 53),(R Z5797 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6851,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,(R Z3980 u78 78),(R Z7841 u64 64),Z281⟩,⟨(R Z1205 u56 56),Z5104,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2027,Z6082,Z2027,Z2027⟩,⟨(R u121 Z2937 121),(R Z7031 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z648 u73 73) u78 78) u109 109),(R Z4524 u109 109),(R (R (R Z648 u73 73) u78 78) u109 109),(R (R (R Z648 u73 73) u78 78) u109 109)⟩,⟨Z1498,(R Z5277 u109 109),Z1498,Z1498⟩,⟨Z2239,Z6466,Z2239,Z2239⟩,⟨Z3245,Z7356,Z3245,Z3245⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4801 u78 78) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u65 Z1698 65),(R Z5502 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R Z6672 u64 64),Z2581,Z2581⟩,⟨Z3538,Z7634,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R Z7755 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z4964 u91 91),Z1114,Z1114⟩,⟨Z1947,(R Z5838 u112 112),Z1947,Z1947⟩,⟨(R u53 Z2819 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R (R Z4020 u78 78) u109 109),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5147,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),(R Z6218 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3003 57),(R Z7234 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4668 u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1535,Z5302,Z1535,Z1535⟩,⟨(R Z2320 u46 46),Z6510,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3331,(R Z7393 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z947,(R Z4821 u78 78),Z947,Z947⟩,⟨(R u106 Z1755 106),(R Z5556 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2648,Z6725,Z2648,Z2648⟩,⟨Z3593,Z7654,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3840,Z7784,(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1134,Z5028,Z1134,Z1134⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨(R u120 Z2893 120),Z6929,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4048 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6286,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3075 u64 64),(R Z7261 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4744 u78 78) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1566,(R Z5445 u91 91),Z1566,Z1566⟩,⟨Z2413,Z6550,Z2413,Z2413⟩,⟨Z3385,(R Z7545 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z989 4),(R Z4853 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,(R Z5660 u124 124),Z1803,Z1803⟩,⟨(R u120 Z2699 120),(R Z6778 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3639,(R Z7678 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3878,(R Z7812 u46 46),(R u65 Z219 65)⟩,⟨Z1165,(R Z5065 u109 109),Z1165,Z1165⟩,⟨Z2004,Z6018,Z2004,Z2004⟩,⟨(R u120 Z2910 120),Z6992,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4163 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1469,Z5224,Z1469,Z1469⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨Z3198,(R Z7316 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4765 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1607 32),(R Z5479 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6606,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3470,Z7592,Z3470,Z3470⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4881 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z5724,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z6826,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7702,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7737 u46 46),(R u65 Z26 65)⟩,⟨Z1097,(R Z4918 u124 124),Z1097,Z1097⟩,⟨(R u53 Z1891 53),(R Z5804 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6858,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z315,(R (R Z3989 u78 78) u91 91),(R (R Z7845 u46 46) u64 64),Z315⟩,⟨(R u120 Z1215 120),Z5110,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2032,(R Z6098 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2941 121),Z7175,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4600,Z660,Z660⟩,⟨(R u32 Z1503 32),Z5284,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2247,(R Z6480 u46 46),Z2247,Z2247⟩,⟨Z3256,(R Z7361 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z913 u66 66),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1712,(R Z5525 u112 112),Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z6686 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3545,Z7640,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,Z7760,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R Z4971 u109 109),Z1118,Z1118⟩,⟨Z1952,(R (R Z5844 u112 112) u124 124),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6904,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4027 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R Z5162 u124 124),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u57 Z2100 57),(R Z6232 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7239,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u32 Z1554 32),(R Z5310 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3351,(R Z7497 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z967 u91 91),(R Z4838 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,(R Z5564 u109 109),Z1773,Z1773⟩,⟨Z2661,Z6755,Z2661,Z2661⟩,⟨Z3602,(R Z7659 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3859,Z7789,(R u1 Z181 1)⟩,⟨Z1150,(R Z5036 u112 112),Z1150,Z1150⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨(R u120 Z2898 120),Z6968,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z493,Z4068,Z493,Z493⟩,⟨Z1367,(R Z5190 u124 124),Z1367,Z1367⟩,⟨Z2193,Z6354,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 Z762 16),(R Z4749 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1572,(R Z5452 u91 91),Z1572,Z1572⟩,⟨Z2417,Z6557,Z2417,Z2417⟩,⟨Z3422,(R (R Z7563 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4858 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,(R (R Z5684 u109 109) u124 124),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6803,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3645,(R (R Z7684 u46 46) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z248,Z3882,Z7824,Z248⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨Z2009,Z6034,Z2009,Z2009⟩,⟨(R u57 Z2916 57),(R Z7000 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z602,Z4199,Z602,Z602⟩,⟨Z1473,Z5230,Z1473,Z1473⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨(R Z3205 u122 122),Z7332,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4770 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u16 Z2463 16),Z6622,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3488,Z7602,Z3488,Z3488⟩⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R Z5731 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6831,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,Z7715,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R Z7723 u46 46),(R u1 Z5 1)⟩,⟨(R u117 Z1062 117),(R Z4893 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z5737 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6840,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,(R Z3946 u112 112),(R Z7832 u64 64),Z264⟩,⟨Z1179,(R (R Z5094 u91 91) u109 109),Z1179,Z1179⟩,⟨Z2016,Z6058,Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R Z7021 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z618,(R (R Z4344 u91 91) u112 112),Z618,Z618⟩,⟨Z1481,(R Z5255 u124 124),Z1481,Z1481⟩,⟨Z2232,(R Z6446 u64 64),Z2232,Z2232⟩,⟨(R Z3233 u64 64),Z7343,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z877,(R (R Z4777 u78 78) u112 112),Z877,Z877⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6642,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3501,(R Z7623 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3763,Z7743,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1103,(R Z4930 u112 112),Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6872,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z323,(R Z3996 u78 78),(R Z7852 u64 64),Z323⟩,⟨Z1235,(R Z5130 u109 109),Z1235,Z1235⟩,⟨(R Z2055 u56 56),Z6193,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),Z7185,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4648 u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1514 32),(R Z5292 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2266 u42 42),(R Z6491 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3263,(R Z7379 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z930,(R (R Z4812 u78 78) u91 91),Z930,Z930⟩,⟨(R Z1738 u42 42),(R Z5535 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,(R (R Z6698 u46 46) u64 64),Z2623,Z2623⟩,⟨Z3574,Z7647,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,Z7766,(R u4 Z158 4)⟩,⟨Z1123,(R Z4995 u112 112),Z1123,Z1123⟩,⟨Z1962,(R Z5852 u112 112),Z1962,Z1962⟩,⟨(R u117 Z2844 117),Z6909,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4039 u78 78) u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u90 (R u74 Z1331 74) 90),(R Z5170 u109 109),(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6253,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z3039 121),Z7248,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z747,(R Z4734 u78 78),Z747,Z747⟩,⟨(R u32 Z1559 32),(R (R Z5423 u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2406,Z6537,Z2406,Z2406⟩,⟨Z3359,(R Z7511 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z976 4),(R Z4844 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5570 u112 112),Z1789,Z1789⟩,⟨Z2670,Z6767,Z2670,Z2670⟩,⟨Z3617,(R Z7666 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3866,(R Z7799 u46 46),(R u65 Z206 65)⟩,⟨Z1157,Z5042,Z1157,Z1157⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨(R u120 Z2903 120),(R Z6978 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z518,(R Z4093 u112 112),Z518,Z518⟩,⟨Z1404,(R (R Z5214 u91 91) u109 109),Z1404,Z1404⟩,⟨Z2210,Z6378,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 Z773 16),(R Z4756 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1595,(R (R Z5461 u91 91) u124 124),Z1595,Z1595⟩,⟨Z2444,(R Z6568 u64 64),Z2444,Z2444⟩,⟨Z3430,Z7576,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R Z5692 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z6817 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,Z7691,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7728 u46 46),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,(R (R Z5793 u109 109) u124 124),Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z6845,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u66 66),(R Z3975 u78 78),(R Z7837 u46 46),(R Z277 u66 66)⟩,⟨(R u32 Z1184 32),(R Z5100 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2023,Z6070,Z2023,Z2023⟩,⟨(R u57 Z2929 57),(R Z7027 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,(R Z4395 u112 112),Z639,Z639⟩,⟨Z1495,(R Z5260 u109 109),Z1495,Z1495⟩,⟨Z2236,Z6457,Z2236,Z2236⟩,⟨Z3242,Z7350,Z3242,Z3242⟩⟩,⟨⟨(R Z890 u26 26),(R Z4782 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u1 Z1672 1),(R Z5498 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6662,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3528,Z7630,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7750 u46 46),Z88⟩,⟨Z1108,(R (R Z4958 u91 91) u109 109),Z1108,Z1108⟩,⟨Z1937,(R Z5830 u109 109),Z1937,Z1937⟩,⟨Z2806,(R Z6877 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z330,(R Z4005 u78 78),Z330,Z330⟩,⟨(R u57 Z1254 57),Z5137,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2062 120),Z6206,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3000 57),(R Z7223 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4656 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1525 u26 26),(R Z5297 u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2316 u46 46),Z6498,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,(R Z7388 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z940,(R (R Z4818 u78 78) u109 109),Z940,Z940⟩,⟨(R u106 Z1749 106),(R Z5551 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,(R Z6708 u64 64),Z2645,Z2645⟩,⟨Z3586,(R Z7651 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,Z7779,(R u68 Z169 68)⟩,⟨Z1127,(R Z5021 u109 109),Z1127,Z1127⟩,⟨Z1966,(R Z5866 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2848 117),(R Z6916 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4044 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,(R (R Z5175 u112 112) u124 124),Z1347,Z1347⟩,⟨(R u106 Z2173 106),(R Z6278 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3072,(R Z7256 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z751,(R Z4740 u78 78),Z751,Z751⟩,⟨(R u32 Z1563 32),(R Z5429 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2410,Z6545,Z2410,Z2410⟩,⟨Z3376,Z7526,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z984 4),(R Z4850 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1797,(R Z5585 u124 124),Z1797,Z1797⟩,⟨(R Z2692 u56 56),Z6774,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3633,Z7675,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3875,(R Z7807 u64 64),(R u65 Z213 65)⟩,⟨Z1162,(R Z5058 u91 91),Z1162,Z1162⟩,⟨Z1999,Z6010,Z1999,Z1999⟩,⟨(R u120 Z2907 120),Z6983,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4112 u124 124),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨Z2216,Z6394,Z2216,Z2216⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4761 u78 78) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5474 u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6586 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3446,Z7586,Z3446,Z3446⟩⟩,⟨⟨Z1023,(R (R Z4877 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5717 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,(R Z7696 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z7733,(R u1 Z16 1)⟩,⟨Z1088,Z4907,Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R (R Z5799 u112 112) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z6852 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z302,(R Z3981 u78 78),(R Z7842 u64 64),Z302⟩,⟨Z1209,Z5106,Z1209,Z1209⟩,⟨Z2028,(R Z6086 u46 46),Z2028,Z2028⟩,⟨(R u121 Z2938 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z650 u73 73) u78 78) u109 109),(R Z4528 u112 112),(R (R (R Z650 u73 73) u78 78) u109 109),(R (R (R Z650 u73 73) u78 78) u109 109)⟩,⟨Z1499,(R Z5278 u112 112),Z1499,Z1499⟩,⟨Z2240,Z6470,Z2240,Z2240⟩,⟨Z3246,Z7357,Z3246,Z3246⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4802 u78 78) u91 91),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u65 Z1700 65),(R (R Z5506 u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z6674 u46 46),Z2582,Z2582⟩,⟨Z3539,Z7637,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,Z7756,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R Z4965 u91 91),Z1115,Z1115⟩,⟨(R Z1948 u46 46),(R (R Z5840 u112 112) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6882 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4023 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1316 90),(R Z5157 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2078 u112 112),Z6222,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3010 57),Z7235,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z715 16),(R Z4669 u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u90 Z1544 90),(R Z5304 u124 124),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2321,Z6514,Z2321,Z2321⟩,⟨Z3337,(R (R Z7394 u46 46) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z956,(R (R Z4823 u78 78) u124 124),Z956,Z956⟩,⟨(R Z1761 u66 66),Z5557,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2649,Z6726,Z2649,Z2649⟩,⟨Z3594,Z7655,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,Z3841,(R Z7786 u64 64),Z175⟩,⟨Z1135,(R (R Z5029 u109 109) u112 112),Z1135,Z1135⟩,⟨Z1971,Z5962,Z1971,Z1971⟩,⟨(R u120 Z2894 120),(R Z6931 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z5184 u124 124),Z1363,Z1363⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6290 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3077 u64 64),Z7262,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4745 u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1568,(R (R Z5446 u91 91) u109 109),Z1568,Z1568⟩,⟨Z2414,(R Z6553 u46 46),Z2414,Z2414⟩,⟨Z3386,(R Z7556 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z990 4),(R Z4854 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R Z5673 u112 112),Z1805,Z1805⟩,⟨(R u120 Z2704 120),Z6798,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3641,Z7679,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z225,Z3879,(R (R Z7814 u46 46) u64 64),Z225⟩,⟨Z1167,(R Z5066 u112 112),Z1167,Z1167⟩,⟨Z2005,Z6022,Z2005,Z2005⟩,⟨(R u120 Z2911 120),Z6996,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4164 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1470,Z5226,Z1470,Z1470⟩,⟨Z2221,Z6409,Z2221,Z2221⟩,⟨Z3199,Z7323,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z843 65),(R Z4766 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1608 32),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2452 u112 112),Z6610,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3471,(R Z7593 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z4882 u78 78) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1837 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z6828 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,(R Z7704 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z7738,(R u65 Z27 65)⟩,⟨Z1098,Z4920,Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R Z5814 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6859 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z316,(R (R Z3991 u78 78) u91 91),(R Z7847 u64 64),Z316⟩,⟨(R u120 Z1218 120),(R Z5112 u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2034,(R Z6100 u64 64),Z2034,Z2034⟩,⟨(R u121 Z2942 121),Z7178,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z666 16),Z4604,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u32 Z1504 32),(R (R Z5285 u109 109) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2248,Z6482,Z2248,Z2248⟩,⟨Z3258,(R Z7366 u46 46),Z3258,Z3258⟩⟩,⟨⟨Z917,(R (R Z4807 u78 78) u91 91),Z917,Z917⟩,⟨Z1718,(R Z5529 u124 124),Z1718,Z1718⟩,⟨(R Z2608 u122 122),(R Z6688 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R Z7762 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z4972 u112 112),Z1119,Z1119⟩,⟨Z1954,(R Z5845 u112 112),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6905,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4028 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5163,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u57 Z2102 57),Z6238,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),Z7243,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z743,Z4691,Z743,Z743⟩,⟨(R u32 Z1555 32),(R Z5311 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2402,(R Z6530 u64 64),Z2402,Z2402⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩,⟨⟨(R Z968 u91 91),(R Z4840 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1776,(R Z5565 u109 109),Z1776,Z1776⟩,⟨Z2662,Z6759,Z2662,Z2662⟩,⟨Z3609,Z7661,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3860,(R Z7790 u64 64),(R u1 Z186 1)⟩,⟨Z1151,(R Z5037 u112 112),Z1151,Z1151⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u120 Z2899 120),(R Z6970 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,⟨Z1394,(R Z5191 u124 124),Z1394,Z1394⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7275,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4750 u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1573,(R Z5453 u91 91),Z1573,Z1573⟩,⟨Z2418,Z6561,Z2418,Z2418⟩,⟨Z3424,(R Z7566 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,(R Z5687 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2722 53),(R Z6805 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3647,Z7685,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z249,Z3883,(R Z7826 u64 64),Z249⟩,⟨Z1175,(R Z5088 u91 91),Z1175,Z1175⟩,⟨Z2010,Z6038,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7004,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z603,(R Z4228 u112 112),Z603,Z603⟩,⟨Z1474,(R Z5232 u124 124),Z1474,Z1474⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,⟨(R Z3206 u122 122),Z7333,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4772 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5486 u91 91) u109 109),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u16 Z2472 16),(R Z6626 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3489,(R Z7604 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R Z5732 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6834,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,Z7718,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7724,(R u1 Z7 1)⟩,⟨(R u117 Z1064 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R Z5750 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6842,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,Z3950,(R Z7833 u46 46),Z270⟩,⟨Z1180,(R (R Z5095 u91 91) u112 112),Z1180,Z1180⟩,⟨Z2018,Z6061,Z2018,Z2018⟩,⟨(R u57 Z2926 57),Z7022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R Z4364 u91 91),Z619,Z619⟩,⟨Z1485,Z5256,Z1485,Z1485⟩,⟨Z2233,Z6450,Z2233,Z2233⟩,⟨(R Z3234 u64 64),Z7344,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4778 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5492 u91 91) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6646,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3503,Z7624,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R Z7744 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,Z4936,Z1104,Z1104⟩,⟨(R Z1919 u109 109),(R (R Z5821 u109 109) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2787 117),(R Z6873 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,(R Z4001 u78 78),Z327,Z327⟩,⟨(R u57 Z1248 57),(R Z5131 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2056 u56 56),Z6194,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2948 57),(R Z7187 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4649 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1515 32),(R Z5293 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2268 u42 42),(R Z6492 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u120 Z3292 120),(R Z7384 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z932,(R Z4814 u78 78),Z932,Z932⟩,⟨(R u106 Z1743 106),(R Z5539 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R (R Z6700 u46 46) u64 64),Z2634,Z2634⟩,⟨Z3575,(R Z7648 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7767 u64 64),(R u68 Z160 68)⟩,⟨Z1124,(R Z5004 u109 109),Z1124,Z1124⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z6910,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4040 u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5171 u109 109),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u106 Z2167 106),Z6254,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7252,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z748,(R (R Z4736 u78 78) u91 91),Z748,Z748⟩,⟨(R u32 Z1560 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2407,Z6538,Z2407,Z2407⟩,⟨Z3372,Z7517,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4846 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R Z5571 u112 112),Z1790,Z1790⟩,⟨Z2675,Z6768,Z2675,Z2675⟩,⟨Z3619,(R Z7672 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3868,(R Z7802 u64 64),(R u65 Z207 65)⟩,⟨Z1158,Z5050,Z1158,Z1158⟩,⟨Z1986,Z5998,Z1986,Z1986⟩,⟨(R u120 Z2904 120),Z6979,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z4096 u112 112),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨(R u32 Z1412 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨Z3158,(R Z7283 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4757 u78 78),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1599,(R Z5462 u91 91),Z1599,Z1599⟩,⟨Z2445,Z6570,Z2445,Z2445⟩,⟨Z3441,(R Z7577 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4874 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R Z5699 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6818,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3680,Z7692,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R (R Z7729 u46 46) u64 64),(R u1 Z13 1)⟩,⟨Z1070,(R (R Z4902 u78 78) u124 124),Z1070,Z1070⟩,⟨Z1871,(R Z5795 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6846,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z3976 u78 78),(R Z7838 u46 46),(R (R Z279 u66 66) u78 78)⟩,⟨(R u32 Z1193 32),(R Z5101 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2024,Z6074,Z2024,Z2024⟩,⟨(R u121 Z2935 121),Z7028,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z4488 u112 112),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1496,(R Z5261 u112 112),Z1496,Z1496⟩,⟨Z2237,Z6458,Z2237,Z2237⟩,⟨Z3243,(R Z7352 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u90 Z892 90),(R Z4783 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u65 Z1689 65),(R (R Z5500 u91 91) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6666,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7631 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,(R Z7753 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R (R Z4959 u91 91) u112 112),Z1110,Z1110⟩,⟨Z1940,(R (R Z5835 u109 109) u124 124),Z1940,Z1940⟩,⟨(R u53 Z2817 53),(R Z6878 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z332,(R Z4008 u78 78),Z332,Z332⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5141 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u120 Z2066 120),Z6210,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3001 57),(R Z7226 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z712 16),(R (R Z4664 u112 112) u124 124),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u90 Z1531 90),Z5298,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2318 u46 46),Z6502,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,(R Z7391 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z941,(R (R Z4819 u78 78) u112 112),Z941,Z941⟩,⟨Z1750,(R Z5552 u112 112),Z1750,Z1750⟩,⟨Z2646,(R Z6710 u64 64),Z2646,Z2646⟩,⟨Z3589,Z7652,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,Z7782,(R u68 Z170 68)⟩,⟨Z1128,(R Z5022 u112 112),Z1128,Z1128⟩,⟨Z1968,(R Z5867 u124 124),Z1968,Z1968⟩,⟨(R u120 Z2890 120),Z6923,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4045 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R Z5176 u112 112),Z1349,Z1349⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6280 u46 46),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4742 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1564,(R Z5430 u91 91),Z1564,Z1564⟩,⟨Z2411,Z6546,Z2411,Z2411⟩,⟨Z3382,Z7528,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4851 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,Z5586,Z1799,Z1799⟩,⟨(R u120 Z2693 120),(R Z6775 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3635,Z7676,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3876,Z7810,(R u65 Z214 65)⟩,⟨Z1163,Z5059,Z1163,Z1163⟩,⟨Z2001,(R Z6014 u46 46),Z2001,Z2001⟩,⟨(R u120 Z2908 120),Z6989,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4120,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R Z5221 u91 91),Z1450,Z1450⟩,⟨Z2217,(R Z6398 u64 64),Z2217,Z2217⟩,⟨(R (R Z3182 u46 46) u64 64),Z7290,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z811,(R Z4762 u78 78),Z811,Z811⟩,⟨(R Z1603 u96 96),(R Z5476 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6588 u46 46),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3456,(R Z7587 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z5718 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6824,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3689,Z7700,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7735,(R u1 Z18 1)⟩,⟨Z1090,(R Z4913 u109 109),Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R Z5800 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6853,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z303,(R Z3983 u78 78),(R Z7843 u46 46),Z303⟩,⟨Z1211,(R Z5107 u109 109),Z1211,Z1211⟩,⟨Z2029,Z6090,Z2029,Z2029⟩,⟨(R u121 Z2939 121),Z7034,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z654 16),Z4552,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1500,(R Z5282 u124 124),Z1500,Z1500⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨Z3247,(R Z7358 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4804 u78 78) u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u65 Z1703 65),(R (R Z5507 u91 91) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6678,Z2585,Z2585⟩,⟨Z3540,Z7638,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3792,(R Z7758 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,Z4968,Z1116,Z1116⟩,⟨(R Z1949 u46 46),(R Z5841 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6883 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4024 u78 78) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5158 u112 112),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z716,(R Z4671 u112 112),Z716,Z716⟩,⟨(R (R Z1550 u78 78) u96 96),Z5305,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),(R Z6518 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3339,(R Z7396 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z964 u91 91),(R Z4824 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R (R Z5559 u109 109) u112 112),Z1765,Z1765⟩,⟨Z2658,(R Z6730 u64 64),Z2658,Z2658⟩,⟨Z3595,(R Z7656 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R Z7787 u46 46),(R u1 Z176 1)⟩,⟨Z1137,(R Z5034 u109 109),Z1137,Z1137⟩,⟨Z1972,Z5966,Z1972,Z1972⟩,⟨(R u120 Z2895 120),Z6961,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4056,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1364,Z5185,Z1364,Z1364⟩,⟨Z2189,(R Z6292 u64 64),Z2189,Z2189⟩,⟨(R Z3078 u64 64),(R Z7264 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4746 u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1569,(R (R Z5447 u91 91) u112 112),Z1569,Z1569⟩,⟨Z2415,(R Z6554 u46 46),Z2415,Z2415⟩,⟨Z3388,(R Z7561 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4856 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,(R Z5677 u124 124),Z1808,Z1808⟩,⟨(R u120 Z2705 120),Z6801,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3642,(R Z7681 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z228,Z3880,(R Z7822 u64 64),Z228⟩,⟨Z1169,(R Z5070 u124 124),Z1169,Z1169⟩,⟨Z2007,(R Z6026 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z6997 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4196 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,(R Z5227 u109 109),Z1471,Z1471⟩,⟨Z2222,Z6410,Z2222,Z2222⟩,⟨Z3200,(R Z7328 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z845 65),(R Z4767 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5482 u91 91) u109 109),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2459,(R Z6614 u46 46),Z2459,Z2459⟩,⟨Z3472,(R Z7596 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R (R Z5729 u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6829,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3696,Z7713,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,Z7739,(R u65 Z29 65)⟩,⟨Z1100,(R Z4922 u91 91),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R Z5815 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6861,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z317,(R (R Z3992 u78 78) u91 91),(R Z7849 u46 46),Z317⟩,⟨(R u120 Z1221 120),Z5113,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2035,Z6170,Z2035,Z2035⟩,⟨(R u121 Z2943 121),Z7179,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4612 u124 124),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨Z1508,(R (R Z5289 u109 109) u124 124),Z1508,Z1508⟩,⟨Z2259,Z6486,Z2259,Z2259⟩,⟨Z3259,Z7367,Z3259,Z3259⟩⟩,⟨⟨Z922,(R (R Z4808 u78 78) u91 91),Z922,Z922⟩,⟨(R Z1734 u42 42),Z5530,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2611 u122 122),(R Z6690 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3548,(R Z7642 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,(R Z7763 u46 46),(R u4 Z154 4)⟩,⟨Z1120,(R Z4976 u124 124),Z1120,Z1120⟩,⟨Z1957,(R Z5846 u112 112),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6906,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4029 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1325 90),Z5164,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6242,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3015 57),(R Z7244 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z744,Z4708,Z744,Z744⟩,⟨(R u32 Z1556 32),Z5312,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2403,(R Z6532 u64 64),Z2403,Z2403⟩,⟨Z3353,Z7507,Z3353,Z3353⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4841 u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1782,(R Z5566 u112 112),Z1782,Z1782⟩,⟨Z2665,(R Z6760 u46 46),Z2665,Z2665⟩,⟨Z3613,Z7662,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3861,(R Z7791 u46 46),(R u1 Z192 1)⟩,⟨Z1153,(R (R Z5039 u112 112) u124 124),Z1153,Z1153⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u120 Z2900 120),Z6972,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z514,Z4080,Z514,Z514⟩,⟨(R u32 Z1399 32),(R Z5208 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2196,Z6362,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7279 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4751 u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1579,(R (R Z5456 u91 91) u109 109),Z1579,Z1579⟩,⟨Z2420,Z6562,Z2420,Z2420⟩,⟨Z3425,Z7567,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,(R Z5688 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z6809,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3651,(R Z7686 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z250,Z3884,(R Z7827 u46 46),Z250⟩,⟨Z1176,(R Z5090 u91 91),Z1176,Z1176⟩,⟨Z2012,Z6046,Z2012,Z2012⟩,⟨(R u57 Z2918 57),(R Z7005 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z605,Z4235,Z605,Z605⟩,⟨Z1475,Z5233,Z1475,Z1475⟩,⟨Z2226,Z6430,Z2226,Z2226⟩,⟨(R Z3209 u122 122),Z7334,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z859,(R Z4773 u78 78),Z859,Z859⟩,⟨(R u32 Z1617 32),(R (R Z5487 u91 91) u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6630,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,(R Z7608 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5733 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z6835 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R Z7719 u46 46),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),(R Z4896 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z5751 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6843,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3954,Z7835,(R (R Z275 u66 66) u78 78)⟩,⟨Z1181,(R Z5097 u91 91),Z1181,Z1181⟩,⟨Z2021,Z6062,Z2021,Z2021⟩,⟨(R u57 Z2927 57),(R Z7023 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z620,(R Z4368 u91 91),Z620,Z620⟩,⟨Z1487,Z5257,Z1487,Z1487⟩,⟨Z2234,Z6453,Z2234,Z2234⟩,⟨(R Z3235 u64 64),Z7348,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z887,(R Z4779 u78 78),Z887,Z887⟩,⟨Z1659,(R (R Z5493 u91 91) u112 112),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,(R Z7627 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,Z7745,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R Z4952 u91 91),Z1105,Z1105⟩,⟨Z1924,(R (R Z5822 u109 109) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z6874 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z328,(R Z4003 u78 78),Z328,Z328⟩,⟨(R u57 Z1250 57),(R Z5135 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2059 120),Z6198,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2951 57),Z7217,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4653 u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1516 32),(R (R Z5295 u112 112) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u106 Z2270 106),Z6493,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7385,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z935,(R Z4815 u78 78),Z935,Z935⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨Z2635,Z6702,Z2635,Z2635⟩,⟨Z3577,Z7649,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R Z7768 u64 64),(R u68 Z162 68)⟩,⟨Z1125,(R Z5005 u112 112),Z1125,Z1125⟩,⟨Z1964,(R Z5861 u124 124),Z1964,Z1964⟩,⟨(R u117 Z2846 117),(R Z6913 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4041 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1344,(R Z5172 u112 112),Z1344,Z1344⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6262,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3062,(R Z7253 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z749,(R Z4737 u78 78),Z749,Z749⟩,⟨(R u32 Z1561 32),(R Z5425 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2408,Z6541,Z2408,Z2408⟩,⟨Z3373,(R Z7518 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z980 4),(R Z4847 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1793,Z5576,Z1793,Z1793⟩,⟨Z2681,Z6769,Z2681,Z2681⟩,⟨Z3620,Z7673,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3873,Z7803,(R u65 Z208 65)⟩,⟨Z1160,(R Z5055 u124 124),Z1160,Z1160⟩,⟨Z1995,Z6002,Z1995,Z1995⟩,⟨(R u120 Z2905 120),(R Z6981 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z4100,(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨(R Z1418 u26 26),(R Z5217 u91 91),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2213,(R Z6386 u46 46),Z2213,Z2213⟩,⟨(R (R Z3179 u46 46) u64 64),Z7284,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4759 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5463 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2446,Z6574,Z2446,Z2446⟩,⟨Z3443,Z7578,Z3443,Z3443⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4875 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z5705 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6819,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,(R Z7693 u46 46),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z7730,(R u1 Z14 1)⟩,⟨Z1076,(R Z4903 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R Z5796 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z6847 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z3977 u78 78),(R (R Z7839 u46 46) u64 64),(R (R Z280 u66 66) u78 78)⟩,⟨(R u32 Z1196 32),Z5103,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2026,Z6078,Z2026,Z2026⟩,⟨(R u121 Z2936 121),(R Z7030 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u109 109),Z4520,(R (R (R Z647 u73 73) u78 78) u109 109),(R (R (R Z647 u73 73) u78 78) u109 109)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨Z2238,Z6462,Z2238,Z2238⟩,⟨Z3244,Z7353,Z3244,Z3244⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4799 u78 78) u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1692 65),(R Z5501 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6670 u64 64),Z2576,Z2576⟩,⟨Z3534,Z7633,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,Z7754,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R (R Z4963 u91 91) u124 124),Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R (R Z5836 u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6879 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z333,(R Z4016 u78 78),Z333,Z333⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5145 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2068 120),Z6214,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3002 57),Z7228,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4665 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u90 Z1533 90),Z5301,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2319 u46 46),Z6506,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3327,(R Z7392 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z944,(R Z4820 u78 78),Z944,Z944⟩,⟨(R u106 Z1752 106),Z5553,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2647,Z6719,Z2647,Z2647⟩,⟨Z3591,Z7653,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,(R Z7783 u46 46),(R u68 Z173 68)⟩,⟨Z1129,(R Z5026 u124 124),Z1129,Z1129⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u120 Z2892 120),(R Z6928 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4047 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1355,(R Z5177 u112 112),Z1355,Z1355⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6282,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R Z3074 u64 64),Z7260,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4743 u78 78) u109 109),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1565,(R Z5443 u91 91),Z1565,Z1565⟩,⟨Z2412,Z6549,Z2412,Z2412⟩,⟨Z3384,(R Z7530 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4852 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,(R Z5656 u112 112),Z1802,Z1802⟩,⟨(R u120 Z2698 120),Z6776,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3637,(R Z7677 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3877,(R Z7811 u64 64),(R u65 Z218 65)⟩,⟨Z1164,Z5064,Z1164,Z1164⟩,⟨Z2003,(R Z6016 u46 46),Z2003,Z2003⟩,⟨(R u120 Z2909 120),(R Z6991 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4161 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1464,Z5223,Z1464,Z1464⟩,⟨Z2219,Z6402,Z2219,Z2219⟩,⟨(R Z3183 u46 46),(R Z7291 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4763 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5478 u91 91) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6602,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3469,Z7588,Z3469,Z3469⟩⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),(R Z5722 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R Z6825 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,(R Z7701 u46 46),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,Z7736,(R u65 Z24 65)⟩,⟨Z1093,(R Z4914 u112 112),Z1093,Z1093⟩,⟨(R u53 Z1888 53),(R Z5801 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6855 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z306,(R Z3984 u78 78),(R Z7844 u46 46),Z306⟩,⟨(R u120 Z1212 120),(R Z5108 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z7035 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4596 u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1502 32),Z5283,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2242,(R Z6478 u46 46),Z2242,Z2242⟩,⟨Z3254,Z7359,Z3254,Z3254⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1706,Z5523,Z1706,Z1706⟩,⟨Z2602,Z6682,Z2602,Z2602⟩,⟨Z3543,(R Z7639 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R Z7759 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,Z4970,Z1117,Z1117⟩,⟨Z1951,(R Z5842 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2822 53),Z6901,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4025 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1319 90),Z5160,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u57 Z2095 57),(R Z6230 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z7238,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z722,(R Z4672 u112 112),Z722,Z722⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6520 u46 46),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3341,(R Z7397 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z966,(R Z4825 u78 78),Z966,Z966⟩,⟨Z1770,(R (R Z5563 u109 109) u124 124),Z1770,Z1770⟩,⟨Z2660,Z6751,Z2660,Z2660⟩,⟨Z3596,Z7657,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3858,Z7788,(R u1 Z180 1)⟩,⟨Z1146,(R Z5035 u109 109),Z1146,Z1146⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u120 Z2896 120),(R Z6967 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4064 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨Z2190,Z6350,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7270,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R Z4748 u78 78) u124 124),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1571,(R (R Z5451 u91 91) u124 124),Z1571,Z1571⟩,⟨Z2416,(R Z6556 u46 46),Z2416,Z2416⟩,⟨Z3390,(R Z7562 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4857 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,(R (R Z5680 u109 109) u112 112),Z1813,Z1813⟩,⟨(R Z2716 u124 124),(R Z6802 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3644,(R Z7682 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z242,Z3881,(R Z7823 u46 46),Z242⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z2008,(R Z6028 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2915 57),Z6998,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z599,Z4197,Z599,Z599⟩,⟨Z1472,(R Z5228 u112 112),Z1472,Z1472⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,⟨Z3204,(R Z7331 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4769 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u16 Z2461 16),Z6618,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3475,(R Z7601 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z4884 u78 78) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z5730 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6830,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R Z7714 u46 46),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7740 u64 64),(R u65 Z30 65)⟩,⟨Z1101,Z4923,Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R (R Z5817 u109 109) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z6865 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z321,(R Z3993 u78 78),(R (R Z7850 u46 46) u64 64),Z321⟩,⟨(R u120 Z1224 120),Z5114,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z7182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,(R (R Z4621 u109 109) u112 112),Z705,Z705⟩,⟨Z1509,(R Z5290 u109 109),Z1509,Z1509⟩,⟨Z2261,(R Z6489 u64 64),Z2261,Z2261⟩,⟨Z3260,(R Z7369 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z926,(R (R (R Z4810 u78 78) u91 91) u124 124),Z926,Z926⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨Z2613,(R Z6692 u46 46),Z2613,Z2613⟩,⟨Z3550,Z7643,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,(R Z7764 u46 46),(R u4 Z156 4)⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨Z1959,(R (R Z5850 u112 112) u124 124),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6907,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4032 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 (R u74 Z1326 74) 90),(R (R Z5165 u109 109) u112 112),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6246,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3036 121),Z7245,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z745,Z4732,Z745,Z745⟩,⟨(R u32 Z1557 32),(R Z5419 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2404,Z6533,Z2404,Z2404⟩,⟨Z3355,(R Z7508 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z970,(R (R Z4842 u78 78) u112 112),Z970,Z970⟩,⟨Z1787,(R Z5567 u112 112),Z1787,Z1787⟩,⟨Z2666,Z6762,Z2666,Z2666⟩,⟨Z3614,(R Z7663 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3862,(R (R Z7793 u46 46) u64 64),(R u1 Z193 1)⟩,⟨Z1154,(R Z5040 u112 112),Z1154,Z1154⟩,⟨Z1977,Z5989,Z1977,Z1977⟩,⟨(R u120 Z2901 120),Z6973,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,⟨(R u32 Z1400 32),(R Z5210 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7280,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4753 u78 78) u91 91),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1593,(R (R Z5457 u91 91) u112 112),Z1593,Z1593⟩,⟨Z2421,(R Z6565 u64 64),Z2421,Z2421⟩,⟨Z3427,Z7568,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4870 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R (R Z5690 u112 112) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z6813,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,(R Z7687 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z254,Z3885,(R (R Z7829 u46 46) u64 64),Z254⟩,⟨Z1177,(R Z5091 u91 91),Z1177,Z1177⟩,⟨Z2013,Z6050,Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z7006,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,Z4252,Z609,Z609⟩,⟨Z1476,Z5234,Z1476,Z1476⟩,⟨Z2228,(R Z6434 u46 46),Z2228,Z2228⟩,⟨Z3211,(R Z7339 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z864,(R Z4775 u78 78),Z864,Z864⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z5488 u91 91) u112 112),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6634,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7619 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6838 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,Z7720,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40186 ok40186)
