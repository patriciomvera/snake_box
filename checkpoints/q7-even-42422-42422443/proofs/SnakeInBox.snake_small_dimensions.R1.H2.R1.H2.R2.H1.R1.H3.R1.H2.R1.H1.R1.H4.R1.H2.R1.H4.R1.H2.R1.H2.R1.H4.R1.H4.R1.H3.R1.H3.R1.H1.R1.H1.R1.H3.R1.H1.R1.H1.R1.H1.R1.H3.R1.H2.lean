import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 140749300285488) (lf 90117)) (node (lf 7046766629) (lf 126451354222620) (lf 7046766629) (lf 7046766629)) (node (lf 99739700883462732043010058) (lf 15436021862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 1044953869060997208) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379454317793767374980) (lf 139648580960263) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 10604118106) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 9298122896727891165262) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1153022669206519822) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 113258624057422) (lf 10403111059) (lf 10403111059)) (node (lf 12416614552) (lf 1026916380605972526) (lf 12416614552) (lf 12416614552)) (node (lf 103972048137830297584074776) (lf 139646433362016) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 855766398881218582) (lf 3178761) (lf 3178761))) (node (node (lf 1279055281468424212) (lf 98963563118620) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 13624729795) (lf 12482986042) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 137999044821018) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 1044938478381236284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3375485) (lf 7674701321951836094524) (lf 1138823)) (node (lf 3959808043) (lf 927840489888661556) (lf 3959808043) (lf 3959808043)) (node (lf 13758980237) (lf 927843785336537146) (lf 13758980237) (lf 13758980237)) (node (lf 1144045712428351662) (lf 675616916227932172) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887580933094851559428) (lf 98962489376773) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703057) (lf 810743596478529582) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 963886876006727764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466033208) (lf 792721505279934484) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 954846693886673028) (lf 126452897726554) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 7600896326860307644468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1736908) (lf 1022424876948422668) (lf 1736908) (lf 1736908)) (node (lf 3178773) (lf 855771900465889306) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802154638) (lf 927843783054671900) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125908377247941) (lf 13691191372) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 17181925536) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 118757993988184) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 98959536390151) (lf 1153040264614051902) (lf 1220741)) (node (lf 12685025445) (lf 1294456) (lf 12685025445) (lf 12685025445)) (node (lf 114912858300559) (lf 1026922976333479994) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 6936804511016068513804) (lf 679987) (lf 679987))) (node (node (lf 113811198828687) (lf 1089632) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 837765194645454894) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1135024762163773526) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050869) (lf 7674638249566820237332) (lf 17249050869) (lf 17249050869))) (node (node (lf 1253401) (lf 138547391594592) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 927840485727911988) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 1022431474152505358) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 8560226083593100328986) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 963883575726948380) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 125358553464916) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 1022424879901212728) (lf 811051) (lf 811051)) (node (lf 3440987) (lf 1153018272770555942) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598057) (lf 102265185689658) (lf 140751447769168) (lf 598057)) (node (lf 1433647) (lf 113260301844558) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9371873843126332932172) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056518695862450) (lf 1153003977508569102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 102263507779642) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 963865983809404974) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 138546787385434) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118619886) (lf 747685509140365334) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14564139161) (lf 113260301500444) (lf 14564139161) (lf 14564139161)) (node (lf 139650795946142) (lf 1144013269855060020) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705812644005) (lf 140754333892628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522869) (lf 936845490254381104) (lf 3522869) (lf 3522869))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 917594) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 1044959921273897028) (lf 1663147) (lf 1663147)) (node (lf 3359079) (lf 7969840213335401267248) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 7969840217733447778360) (lf 286727)) (node (lf 11342766245) (lf 139646433361948) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 17046683760) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 127558583386206) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 927837185984806917) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 125354929586272) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586579) (lf 1144027563506221134) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 1153029266276384782) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1144027564110495822) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 112162266251316) (lf 1531963) (lf 1531963)) (node (lf 977398781112287384) (lf 9371981942711529554020) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 891795195900248086) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282395) (lf 13825064988) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 12483166266) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 124805711134758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 104464342827070) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1153029269363392572) (lf 1204363)) (node (lf 1532075) (lf 98966650617908) (lf 1532075) (lf 1532075)) (node (lf 14027432077) (lf 954865381624414266) (lf 14027432077) (lf 14027432077)) (node (lf 13577312605488510795824) (lf 846764700271607820) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 98964972961844) (lf 13758472331) (lf 13758472331)) (node (lf 97318457376912) (lf 116559910174766) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916693) (lf 1144030862041104468) (lf 14295916693) (lf 14295916693)) (node (lf 1040507) (lf 882793497827508244) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 9060614234) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 837768493180338228) (lf 1548349) (lf 1548349)) (node (lf 16913170636) (lf 124803965763596) (lf 16913170636) (lf 16913170636)) (node (lf 3326229) (lf 1044923084815794202) (lf 3326229) (lf 3326229))) (node (node (lf 10805821592) (lf 102262098051100) (lf 10805821592) (lf 10805821592)) (node (lf 8412670172895966150788) (lf 117661569302606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 1022424878559035428) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424597) (lf 140753058922600) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 125351036682245) (lf 140750642462788) (lf 188423)) (node (lf 15906349233) (lf 963872585442574394) (lf 15906349233) (lf 15906349233)) (node (lf 113813078204559) (lf 102262098362426) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 1153024868095590412) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581174406) (lf 917511) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025196665124454420) (lf 918829989548884014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 1135024762163822678) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980484285) (lf 1153022669609173012) (lf 16980484285) (lf 16980484285))) (node (node (lf 3825410069) (lf 125353252028516) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 954862083089530932) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 140754333843470) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 1153049058291286042) (lf 3309861) (lf 3309861))) (node (node (lf 10773132748219717271556) (lf 1035941170838618140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 138552693194836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 1022425979681292348) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 1153024869840420902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 10604290138) (lf 140753058463838) (lf 1384583)) (node (lf 34637904994343) (lf 116558836531284) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 1144026463994642508) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131093) (lf 891800696679612430) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027071633) (lf 112156629106693) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 9298122879135705120814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1144039658134208602) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148555360443678910) (lf 140748227002390) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10404368996933625331722) (lf 126454441230364) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4094107697) (lf 8486529193584326639668) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229092) (lf 1022425977131155478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 140749300826160) (lf 3391803) (lf 3391803))) (node (node (lf 783718705347707014) (lf 6443188252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 15301640288) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 1022435875957178438) (lf 8389533805) (lf 8389533805)) (node (lf 3539303) (lf 7969849220534656024624) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 1153030368606601272) (lf 548875)) (node (lf 11879653541) (lf 11678236718) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 7600977394952135344186) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 140754334580840) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 95666438078510) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 125354929750116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1026933972255146062) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 972855591146553358) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 117656670437462) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 12080332852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311240331416) (lf 1135033558256975974) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244301) (lf 972859989193064470) (lf 3244301) (lf 3244301))) (node (node (lf 87421577519247) (lf 786460) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 113263388508236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 124807321747518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 1044942876427747396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1153035866433257532) (lf 1597587)) (node (lf 12550758563) (lf 13825720398) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 9371900854828492554298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 972865489838211084) (lf 958563) (lf 958563))) (node (node (lf 9961448974183116652550) (lf 12483354682) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 125356003328046) (lf 12148170915) (lf 12148170915)) (node (lf 134704738771141) (lf 1035944470581657684) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089211) (lf 87970863104020) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 138547391594586) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 9371783757939645825076) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001999) (lf 1022399588314824718) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 1153018271965249562) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 112156226453532) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 126457662455886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541313192) (lf 1022425978204897318) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424599) (lf 8560118002699601379364) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 8926461980) (lf 1153035867104346182) (lf 1237127)) (node (lf 15906152589) (lf 102265185566778) (lf 15906152589) (lf 15906152589)) (node (lf 8781587041621250719886) (lf 1026922977675739194) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 1153035863212032012) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 16912523388) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 927837187193028654) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 117655798153302) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 1153029266679037972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 138547391594608) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 9371900851529957670964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 1022420479438716948) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 828753601639153702) (lf 3309863) (lf 3309863))) (node (node (lf 12148056227) (lf 1144027563506122780) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 126458199326806) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 140752723607612) (lf 1958115) (lf 1958115)) (node (lf 3473761) (lf 1153040263003439142) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384581) (lf 126454441500774) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 117658348109910) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 954876378753957966) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 140748226936846) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 112159112495180) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1135002771931217966) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 139646433427546) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 1153012774138593302) (lf 17249059068) (lf 17249059068))) (node (node (lf 86871821664394) (lf 12080021532) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926021652528) (lf 1035926878395613236) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892455) (lf 140752723296278) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 972878685319921720) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 139646433181724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 16912449632) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 114355853836368) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 7969930285327948841008) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 95668115734574) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 9371864826031473524794) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 6789068428839538032652) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 918833288956182580) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 138549069316216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 113257751642190) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654554501334) (lf 720658413683654676) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 99516071190675) (lf 117655797940231) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648923) (lf 12080578612) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844702937114) (lf 138546787582064) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 1153049058022850582) (lf 3211535) (lf 3211535))) (node (node (lf 7010483411371519295630) (lf 983068) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747289283) (lf 13690994764) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 124809066578008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 140750777221190) (lf 3457357) (lf 3457357)))) (node (node (node (lf 172037) (lf 3506559) (lf 140750105591868) (lf 172037)) (node (lf 11879669901) (lf 1294432) (lf 11879669901) (lf 11879669901)) (node (lf 52232238784527) (lf 963872582892437562) (lf 52232238784527) (lf 52232238784527)) (node (lf 974931) (lf 1153011673955860492) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 14228168788) (lf 96217938927759) (lf 96217938927759)) (node (lf 837768498751226002) (lf 138550143057966) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443416725) (lf 1026938369496268886) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050675347516) (lf 7231862348601457147924) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7895918115861830975622) (lf 7516979205) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 918833287546896436) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 1022413881966198798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 846761398649716762) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 112157702848540) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 139651802185806) (lf 127007486189767) (lf 127007486189767)) (node (lf 892971) (lf 1022425978875985968) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 140748494979108) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335879) (lf 1294341) (lf 1153049061244076102) (lf 335879)) (node (lf 1062946280492531852) (lf 1026932875830526028) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 720657313769357326) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 927843786880041018) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 7896161322331974303790) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1144031961552978006) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 1153040261795479572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393365) (lf 139646903238776) (lf 12416393365) (lf 12416393365)) (node (lf 140200551768223) (lf 963869284357554228) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 1022435872601735188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 140748629737510) (lf 3309873) (lf 3309873))) (node (node (lf 15369412773) (lf 116556286296092) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 139652339056726) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787)) (node (lf 3391845) (lf 828759094768107568) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646737) (lf 10604290168) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 117658348355670) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912791199888) (lf 8412679181188222074958) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980549861) (lf 1153012773601722382) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 113258758094926) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1135002771931267118) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 1144039658134208608) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 828744801116946454) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 98962086723612) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 112162668904506) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 855787294031331388) (lf 3440961) (lf 3440961))) (node (node (lf 3825541159) (lf 1035953265466703900) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 15301804132) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 140751447810128) (lf 16980484301) (lf 16980484301)) (node (lf 3408241) (lf 972874282844225584) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 1153049059767681072) (lf 155653)) (node (lf 3825606697) (lf 126451891093532) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 139653412798566) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 140751984681048) (lf 8523751535) (lf 8523751535))) (node (node (lf 1138699) (lf 139648581034110) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 10604183642) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 9371909873022863589454) (lf 6107603027) (lf 6107603027)) (node (lf 16443416757) (lf 846754801579950094) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 113258758275150) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 1035923579323858990) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 138546787582048) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 1153025968278323222) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281468424204) (lf 98964099989532) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14161600707) (lf 12483035194) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 140752723329050) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 140750106132540) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3391869) (lf 7969849227131725791292) (lf 1204359)) (node (lf 3154468875) (lf 954862087652933684) (lf 3154468875) (lf 3154468875)) (node (lf 14027432133) (lf 927843785873408058) (lf 14027432133) (lf 14027432133)) (node (lf 62129454063665) (lf 720660612170072076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 1026919680013271092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 102266258800686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564368595) (lf 963886876543598676) (lf 14564368595) (lf 14564368595)) (node (lf 13872496543862660726840) (lf 828750302298963988) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 954862087049461892) (lf 7516930053) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 7822257255745224917044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2064596) (lf 1022425976460066828) (lf 2064596) (lf 2064596)) (node (lf 3195157) (lf 936836693758705690) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 954865381221548060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1022413883442593828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 1044953871544025176) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 1089564) (lf 140750239809598) (lf 1351813)) (node (lf 11879620749) (lf 16912728188) (lf 11879620749) (lf 11879620749)) (node (lf 131405666967751) (lf 102262098313274) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 1153022669072302092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 786439) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 7600977388355065577518) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 1144031961552732246) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050861) (lf 1153018271562596372) (lf 17249050861) (lf 17249050861))) (node (node (lf 1677910037) (lf 1035953267547095140) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 927840486801653812) (lf 16980091067) (lf 16980091067)) (node (lf 193520556818520) (lf 124804099981326) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195173) (lf 1153035864151556122) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 113255738097692) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 126458065109076) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 1044959920468590648) (lf 614443) (lf 614443)) (node (lf 3473755) (lf 8560118003799113007142) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869320014184452) (lf 113260301951054) (lf 1153049061915164752) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 1135020366399242318) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 963882477960216652) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 8559982882616152113166) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 102263507845178) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 963865984212058158) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 139646433230938) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445881521099734106302) (lf 792721505414152214) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 117658348077084) (lf 1269787) (lf 1269787)) (node (lf 4228358201) (lf 98963563479092) (lf 4228358201) (lf 4228358201)) (node (lf 128108474179749) (lf 124805308399638) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 972874287273410608) (lf 3277113) (lf 3277113))) (node (node (lf 10847144904496058220550) (lf 117655261069340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 983130) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 140752723673156) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408231) (lf 846773493277622320) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 846777891324133432) (lf 548871)) (node (lf 11879653543) (lf 138546787581980) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 16912449656) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 17181728862) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 927837185984806919) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 138549069316192) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1026933971449806926) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 1153030365788028942) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1026937269984591879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 113261777895476) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311374647448) (lf 1144039658134306916) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 14227767324) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042021443) (lf 12483231802) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 124806382223408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 1044939577892864062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1153030368875036732) (lf 1335435)) (node (lf 1400971) (lf 98966650683444) (lf 1400971) (lf 1400971)) (node (lf 130306155323533) (lf 954865382027067450) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488242360368) (lf 855771899526365196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758505101) (lf 98964099989511) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 14564368581) (lf 116555749523540) (lf 14564368581) (lf 14564368581)) (node (lf 1007707) (lf 891800697082265620) (lf 1007707) (lf 1007707))) (node (node (lf 1252047977019793414) (lf 8926462042) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094124085) (lf 837768494254080052) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 140752723214348) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 140748227035162) (lf 3162391) (lf 3162391))) (node (node (lf 10805821584) (lf 102262634922012) (lf 10805821584) (lf 10805821584)) (node (lf 1630279) (lf 13825163342) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 1044959919126413348) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490133) (lf 6789194542823244169252) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 125351036682247) (lf 1153049061109858372) (lf 319495)) (node (lf 15906250893) (lf 102265185321018) (lf 15906250893) (lf 15906250893)) (node (lf 131405532684431) (lf 1135009369001033786) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 1153025967607234572) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1106032) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 7822347324439237607470) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641372183) (lf 1144031961552781398) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345131196) (lf 7674692292762348781588) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972893717) (lf 125352379449351) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 954862083492184116) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 124805308383252) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 792723705108496420) (lf 3162407) (lf 3162407))) (node (node (lf 10773348921001831055364) (lf 113257214492700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489772093574) (lf 139652204838996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 972880880249536572) (lf 2056429) (lf 2056429)) (node (lf 3375457) (lf 1153025969352065062) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646727) (lf 10604306522) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 116558836662356) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 9371981929517390020684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 936836692953399310) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 112159112298572) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 95663954804782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8053981274) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 738672808569372694) (lf 17249059068) (lf 17249059068))) (node (node (lf 102815008776339) (lf 139648580960284) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441185969646010416) (lf 1026919678603984948) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8707908163813707907236) (lf 1022435872735952918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 846777895753318456) (lf 3440955) (lf 3440955))) (node (node (lf 8486285992611741450374) (lf 125351037190172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 15435874400) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 124807858077766) (lf 7584194637) (lf 7584194637)) (node (lf 3260777) (lf 1153025970023153712) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 936849883871707192) (lf 286739)) (node (lf 12416524453) (lf 927837191353778222) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 918836584605384762) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 720654015100207116) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 95666572296238) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 126454441377894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1026933972792016974) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 1153040261392826382) (lf 17114783975) (lf 17114783975))) (node (node (lf 83417800140907063963435012) (lf 1026938371710943318) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178115550791936065562) (lf 12080382004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 1144040757645934694) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 1153040261929697302) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031895) (lf 15301640220) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 124807724400708) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 140750643003460) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 3408255) (lf 972880879913992252) (lf 1597603)) (node (lf 12550758539) (lf 14228373588) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 963872580879171642) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 87970326233100) (lf 958547) (lf 958547))) (node (node (lf 9961593089371192508422) (lf 13691297868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 116556286525524) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 1044923084413141012) (lf 2056379) (lf 2056379))) (node (node (lf 118208171548823) (lf 125351037239301) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860085) (lf 7600977391653600460852) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1022401787338113038) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 6936804518712649908250) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 112156629106716) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 13825343566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108407095464) (lf 140752723427366) (lf 128108407095464) (lf 128108407095464)) (node (lf 3178841) (lf 1153024869706203172) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 8053293063) (lf 972886377472131142) (lf 1368199)) (node (lf 15906349197) (lf 1135009371282964538) (lf 15906349197) (lf 15906349197)) (node (lf 1071971074416656526) (lf 1135009369001164858) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023603) (lf 1153040261258608652) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 17046741118) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 927837188803641390) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 1135024762163953750) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 936830092662407188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 139647037456496) (lf 12416393367) (lf 12416393367)) (node (lf 105015911243935) (lf 963869282344288308) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 891803996422455334) (lf 3326247) (lf 3326247))) (node (node (lf 15369281699) (lf 963886874261880860) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 14362214486) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 140754334220348) (lf 2056431) (lf 2056431)) (node (lf 3490145) (lf 140748629196838) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646725) (lf 10604290160) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 117658348159062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912791199944) (lf 9371900865823608832078) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852564565) (lf 1153011674090078222) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111379) (lf 963883578881130574) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 1144009971320176686) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 1144052852273938522) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105598) (lf 792716004097916950) (lf 2105598) (lf 2105598))) (node (node (lf 102265185853586) (lf 918833285130780700) (lf 102265185853586) (lf 102265185853586)) (node (lf 175925887434800) (lf 98964100481076) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731273252903) (lf 124805308432410) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 101165807943736) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 7516979228) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 17046683744) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 124808529166416) (lf 16980484325) (lf 16980484325)) (node (lf 3539307) (lf 936845485825196080) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1153040264211398712) (lf 1138821)) (node (lf 15637881001) (lf 95668115800110) (lf 15637881001) (lf 15637881001)) (node (lf 14027432139) (lf 7822347331036307374138) (lf 14027432139) (lf 14027432139)) (node (lf 17114718415) (lf 7231790286609372577804) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 927840488210939956) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 139648580960376) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1135020364117442638) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 1153003977911222292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117108257235091) (lf 1144031962157006934) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 124807724097604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 792721505682587674) (lf 3244303) (lf 3244303))) (node (node (lf 720663361889681550) (lf 16912449564) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 15235022942) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408207) (lf 114359947477072) (lf 3408207) (lf 3408207)))) (node (node (node (lf 303109) (lf 3539327) (lf 1153049060572987452) (lf 303109)) (node (lf 12684976293) (lf 15302115428) (lf 12684976293) (lf 12684976293)) (node (lf 52232104501263) (lf 9298122885732774887482) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899))) (node (node (lf 113810124972175) (lf 14362386518) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1035945568885227606) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756220) (lf 1153011674492731412) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963853893275631750) (lf 8926396512) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107741) (lf 918833288083767348) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451407) (lf 1022421578547707918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 1153024869035114522) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 112158239719452) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 117661971955796) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 140752723509296) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 6789194543922755797030) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598023) (lf 1294469) (lf 972891875030270032) (lf 598023)) (node (lf 1062952877965000844) (lf 113260301598798) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 53331750412365) (lf 7896134317226884448332) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1153002877996924942) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 954865384510095418) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 8412670156396781273134) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 125351037239386) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 140747421237268) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 139646433427463) (lf 14563877013) (lf 14563877013)) (node (lf 105015844126878) (lf 9371909858729212428340) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 124804502634516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 828759099197292592) (lf 3375413) (lf 3375413))) (node (node (lf 8412526037914533249156) (lf 117653784674332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 786522) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 1022431477776384068) (lf 1859755) (lf 1859755)) (node (lf 3424613) (lf 8560118009296671146032) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384601) (lf 10604306552) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 1144031963700510806) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791167120) (lf 8486466157483194499150) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549845) (lf 6936768483318561112078) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 113256140750853) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1144009971320225838) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865689) (lf 126451354222688) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 1153022669743390742) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 98962489376796) (lf 33537051025429) (lf 33537051025429)) (node (lf 13356277955) (lf 113262180548666) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1130517866014703642) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473729) (lf 936852087324147772) (lf 3473729) (lf 3473729))) (node (node (lf 7046766631) (lf 125351842578460) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 138553766936676) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 140752723771472) (lf 2072813) (lf 2072813)) (node (lf 3441009) (lf 8560262124484747264048) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 7010609525898806263864) (lf 90119)) (node (lf 7046832169) (lf 8053981212) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 983152) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 140752723837016) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 11678031918) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 138549069316186) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 113256140849230) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1153024868229808142) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 113258624122958) (lf 14161207443) (lf 14161207443)) (node (lf 12416516248) (lf 1035923579860729902) (lf 12416516248) (lf 12416516248)) (node (lf 119311441764505) (lf 1144052852273938528) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 882787996645490710) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 12482723868) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161633475) (lf 125356808634426) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 140754333941786) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260741) (lf 936853186835775550) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 3416479) (lf 855787289602146364) (lf 1335431)) (node (lf 1433771) (lf 963869286907691060) (lf 1433771) (lf 1433771)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 6789095450437302304780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 1026919677798285319) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 112161863598126) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 116554675732564) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496542763149099064) (lf 846764700808478740) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 954862087250813060) (lf 8926396506) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224218816401005428890) (lf 7896044232040197341236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2064588) (lf 1022431474018287628) (lf 2064588) (lf 2064588)) (node (lf 3227925) (lf 972865490777735194) (lf 3227925) (lf 3227925))) (node (node (lf 88521290481808) (lf 963872580610506780) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 139651667968076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375445) (lf 140751985180760) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1613957) (lf 1105948) (lf 1153049060707205182) (lf 1613957)) (node (lf 15906250917) (lf 17046945918) (lf 15906250917) (lf 15906250917)) (node (lf 114912858267791) (lf 102262635184186) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 7674692288364302270476) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 15301910628) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 7896125293534955274286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 1026938369496318038) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249050813) (lf 6936804515414115024916) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825410071) (lf 125353251962980) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 927840487338524724) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 1044959917650018318) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 1153040262198132762) (lf 3227941) (lf 3227941))) (node (node (lf 8338730055520019054755) (lf 113256140750876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 14227996756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 140752723574840) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490139) (lf 1153022670817132582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187975) (lf 113260301967438) (lf 140751984640088) (lf 1187975)) (node (lf 34637904994347) (lf 1144027565653999694) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 1026932871938179148) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389599349) (lf 792721504877281294) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 1135009369605242938) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 8486466139891008454702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1035953265466703962) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619838) (lf 828750302433181718) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738724379) (lf 10603937820) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228358193) (lf 1135006070466150452) (lf 4228358193) (lf 4228358193)) (node (lf 134705543946405) (lf 1022420479572934678) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 96767761432624) (lf 3309881) (lf 3309881))) (node (node (lf 10847144907794660253702) (lf 117655797940252) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 16912449626) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 140754334285892) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 8560136023695180660784) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 1153024871048380472) (lf 155659)) (node (lf 12416524455) (lf 139646433427484) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 17046683768) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 17181925470) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 963865986829303854) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 139648580960352) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916739) (lf 113257214640206) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 8560226076996030562318) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 116557159006292) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 116560312827956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 977398781112287384) (lf 1135032458745413732) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178765) (lf 936831192174034966) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282391) (lf 14362001436) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042054213) (lf 138550948364346) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 124806919094328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 140750240350270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7969930291925018607676) (lf 1597579)) (node (lf 11745452195) (lf 12483543098) (lf 11745452195) (lf 11745452195)) (node (lf 13758931085) (lf 954865383100809274) (lf 13758931085) (lf 13758931085)) (node (lf 13577312604388730732592) (lf 882793497290637324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918813498284261508) (lf 1144013270325116980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 11677679662) (lf 3959857203) (lf 3959857203)) (node (lf 16443449557) (lf 8486529211176512684116) (lf 16443449557) (lf 16443449557)) (node (lf 1007675) (lf 936836693356052500) (lf 1007675) (lf 1007675))) (node (node (lf 1252047976952643590) (lf 8053800967) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4094124061) (lf 837768494790950964) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034767) (lf 140754333827084) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 6936768489915630878746) (lf 3211543) (lf 3211543))) (node (node (lf 88521290481808) (lf 1144016568389681180) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 13825212494) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 140752723410980) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539285) (lf 6936768495413189017636) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 8926396444) (lf 936857580453101638) (lf 581639)) (node (lf 12684927117) (lf 102265185370170) (lf 12684927117) (lf 12684927117)) (node (lf 1071971074416656582) (lf 1144016568389992506) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056439) (lf 1153029266142167052) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 1089656) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 7896134300734210031662) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 9371972927815693402198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 846758100114833428) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 126452763590758) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 8412670159695316156468) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 1022407285298987028) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 828752502127525924) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 113257751363612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 14362034262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 1022435875286089788) (lf 1941707) (lf 1941707)) (node (lf 3408225) (lf 1153035864956862502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187973) (lf 10604290144) (lf 1187973) (lf 1187973)) (node (lf 61026184060967) (lf 116558836727892) (lf 61026184060967) (lf 61026184060967)) (node (lf 101553901283135817486237712) (lf 1144026463994773580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 87970460450830) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674638256168252850316) (lf 1026932874152804428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 95665028546606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 138546787516506) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 1153011674626949142) (lf 17249059068) (lf 17249059068))) (node (node (lf 102815008776331) (lf 11677319196) (lf 102815008776331) (lf 102815008776331)) (node (lf 175926021685304) (lf 1026919679140855860) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003056068993060733092) (lf 124804636852246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 855785095008075832) (lf 3473723) (lf 3473723))) (node (node (lf 1035920284480454790) (lf 7516930076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 917600) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029)) (node (lf 3359083) (lf 1153029268558086192) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 1153035866164822072) (lf 548883)) (node (lf 15637749925) (lf 95668115554350) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 918836585008037946) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 720657313635139596) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 12080685108) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1144040759793533030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 963886882651390098) (lf 1035941171509903438) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114783959) (lf 140747018584078) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 117656670568534) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559987) (lf 126455917625396) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844703002698) (lf 1135033558257041510) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 1044917583902130198) (lf 3326221) (lf 3326221))) (node (node (lf 105014032031887) (lf 15435874332) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 124807858618438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195211) (lf 936857584882286662) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 8560262131081817030716) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 14362591318) (lf 11879669925) (lf 11879669925)) (node (lf 52232238784583) (lf 963872581281824826) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 140748226920460) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 13825515598) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 11677859886) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771093) (lf 1144030862041284692) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 140748226986004) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 125353251864672) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860061) (lf 918833286070501428) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701903) (lf 124805308334094) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 1153022670011826202) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 1026932871938015260) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 13825409102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 1153029267752779812) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 139646903238684) (lf 1153040265150922822) (lf 1630343)) (node (lf 846773498378748044) (lf 927853684028194892) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074416623758) (lf 1144016568390123578) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056419) (lf 140746884366348) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 17046683655) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 9298086850338686091310) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1144031961552912470) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 1153035863748902932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 138547391594616) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 963869282746941492) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 936839992696242214) (lf 3408175) (lf 3408175))) (node (node (lf 12148088997) (lf 1026937269984591900) (lf 12148088997) (lf 12148088997)) (node (lf 5973286983) (lf 14362280022) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 1022424880303865918) (lf 1958091) (lf 1958091)) (node (lf 3514795) (lf 6936804530807277813808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 10604118023) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 1035945572643422294) (lf 105015240155307) (lf 105015240155307)) (node (lf 941365585509941392) (lf 963883575995449422) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 6936723447322287325198) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422724115) (lf 963883579015348302) (lf 3422724115) (lf 3422724115)) (node (lf 3825639449) (lf 95665028595758) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332425) (lf 1035953265466703968) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105596) (lf 1153018271696814102) (lf 2105596) (lf 2105596))) (node (node (lf 102265185853578) (lf 927840484519739420) (lf 102265185853578) (lf 102265185853578)) (node (lf 1597507) (lf 1135006070466281524) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1022424877887946778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 1044936279357980728) (lf 3375425) (lf 3375425))) (node (node (lf 2751782949) (lf 138546787385372) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 126459138850916) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 138002668699728) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 8560226095687728234544) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 140749837156408) (lf 1204357)) (node (lf 8560118009301034123428) (lf 12080889908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 927843784262795322) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1153002877862707212) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 927840488345157684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1144052854421438588) (lf 7583703087) (lf 7583703087)) (node (lf 12544308436063486623812) (lf 1144027563506401358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 720660612706942996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136283283) (lf 8926265434) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 139650057355316) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1022395190134030348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 828750302701617178) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802187414) (lf 17046683676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 117111747322053) (lf 126457528238156) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 127558583844968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440975) (lf 1044949473497514064) (lf 3440975) (lf 3440975)))) (node (node (node (lf 565253) (lf 116557158711303) (lf 1153035866567475262) (lf 565253)) (node (lf 11476967565) (lf 15436333158) (lf 11476967565) (lf 11476967565)) (node (lf 100949364644900102929465414) (lf 9371909862027747311674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 113811198713999) (lf 1089626) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538930286629) (lf 7527109347266800336942) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 117655261102166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065690684) (lf 6789194534027151147028) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191877664902) (lf 8053850119) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810909) (lf 9371864822732938641460) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418639) (lf 1022424877082640398) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375389) (lf 8560181047596826542106) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 1135019264605519900) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 14227816532) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 140754334122032) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 6936768496512700645414) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 1294343) (lf 1153040265822011472) (lf 598033)) (node (lf 1062952877562298508) (lf 113260301647950) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843434573) (lf 8412643151291691417676) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 6124994650483552600078) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 102261024309253) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 954858786567913518) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 7516979290) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 1153049057888632852) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416458905) (lf 1294364) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 98962489688116) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 846773497706807344) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 117654187327516) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 15301640282) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 1022435875822960708) (lf 2056395) (lf 2056395)) (node (lf 3457381) (lf 1153022671488221232) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646745) (lf 138549069406332) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 10603987034) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912656949392) (lf 963883577471844430) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549813) (lf 7674638246268285353998) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 113258623926350) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 8486529190285791756334) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 126451891093600) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 846759199626461206) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 1026919677798285340) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624713411) (lf 116560715481146) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1022435873004388378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 972880884343177276) (lf 3522881) (lf 3522881))) (node (node (lf 3288670245) (lf 125352379449372) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 139653278580836) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 124809066037336) (lf 1941709) (lf 1941709)) (node (lf 3457393) (lf 1153040263674527792) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 7674692312553558081592) (lf 155655)) (node (lf 7046897705) (lf 138546787516444) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 16912449648) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 140754334449752) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 11678048302) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 139648580960346) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586627) (lf 113257214591054) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 1153025967741452302) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 113257751363591) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 102266661453876) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374647496) (lf 9298194966416557129828) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 1153029266813255702) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615247) (lf 13690830876) (lf 88521357615247) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 126456320278586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 124805576917028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 972881983854805054) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1153025970828460092) (lf 1597575)) (node (lf 1400995) (lf 98966650437684) (lf 1400995) (lf 1400995)) (node (lf 15906513101) (lf 7896161328929044070458) (lf 15906513101) (lf 15906513101)) (node (lf 13577312605488510992432) (lf 792721504743063564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797112474236461060) (lf 98964972896308) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702673) (lf 113261375242286) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530389) (lf 116556286345300) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 855771900063236116) (lf 1024123) (lf 1024123))) (node (node (lf 1252013892092182534) (lf 7516930055) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227823600260169882) (lf 837768492777685044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913170636) (lf 1022435872064864268) (lf 16913170636) (lf 16913170636)) (node (lf 3277077) (lf 87971265757210) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 102260621656092) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670170696942895236) (lf 116562057658446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 1022420480512458788) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 17181179998) (lf 3391829) (lf 3391829)))) (node (node (node (lf 122887) (lf 102263507337244) (lf 1153035866970128452) (lf 122887)) (node (lf 12685025421) (lf 927843788423544890) (lf 12685025421) (lf 12685025421)) (node (lf 131405666967695) (lf 1144016568389943354) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 846753702068322316) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 1089648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 918829987938271278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 117655261151318) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549821) (lf 8560117993903508357140) (lf 16980549821) (lf 16980549821))) (node (node (lf 5972893719) (lf 125351842578439) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 7896161325630509187124) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 140752723230734) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260709) (lf 140747823890458) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 1026933971449659420) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 14228062292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 1022424880169648188) (lf 1958125) (lf 1958125)) (node (lf 3539291) (lf 846767995719483430) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253511) (lf 116558836834388) (lf 1153049062452035672) (lf 1253511)) (node (lf 26941189349391) (lf 963886879093735508) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 1135019264605683788) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131109) (lf 846764700405825550) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879587985) (lf 927853682350473292) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 963865985822670894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 125351842578522) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153061709118554302) (lf 87970997321750) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10404224881745549475850) (lf 10603986972) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228325425) (lf 1144013269855109172) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1022424877619511318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 1044931881311469616) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 17046683738) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 1022431477910601798) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 1153024870511509552) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 1153025970560024632) (lf 286731)) (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 139654889193596) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 140753059471464) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 1026916381478387758) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1035953269224816740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 1144027563506270286) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 116556286296071) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550665754) (lf 117659824472116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374549144) (lf 1144039658134372452) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 1153035863883120662) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282383) (lf 737308) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 139650460008506) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 124807187529788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 936856485370658884) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3359103) (lf 936852082894962748) (lf 1335443)) (node (lf 12550791339) (lf 13691502668) (lf 12550791339) (lf 12550791339)) (node (lf 15906480269) (lf 954865383637680186) (lf 15906480269) (lf 15906480269)) (node (lf 974965) (lf 936836692819181580) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 12483338298) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 11677728814) (lf 12550840499) (lf 12550840499)) (node (lf 14564368533) (lf 1026937271326900308) (lf 14564368533) (lf 14564368533)) (node (lf 2072827) (lf 972865490375082004) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301523) (lf 9060679770) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107771) (lf 9297996781644673400884) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701915) (lf 1022398488803180558) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7674638252865355120666) (lf 3227927) (lf 3227927))) (node (node (lf 10805772432) (lf 927853678659469340) (lf 10805772432) (lf 10805772432)) (node (lf 98530627489893313900199942) (lf 125358150811726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 1022424878693253158) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 8560081973902582349860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171591) (lf 8053293061) (lf 8560226107782356140102) (lf 1171591)) (node (lf 15906349221) (lf 102265185501242) (lf 15906349221) (lf 15906349221)) (node (lf 936862535504150670) (lf 1026922977138868282) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023651) (lf 936825694615896076) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 983047) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 927837186790375470) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1035945570093285462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 1153024868632461332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 126452763656294) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 954862085102796852) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 1022418280415428628) (lf 1892579) (lf 1892579)) (node (lf 3260711) (lf 140748495519780) (lf 3260711) (lf 3260711))) (node (node (lf 10773348927599102173188) (lf 1135020364117164060) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1646665) (lf 14362083414) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 138001326522428) (lf 1941675) (lf 1941675)) (node (lf 3440993) (lf 972868785286086694) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253509) (lf 125354929856612) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 1144030864188883028) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858317001) (lf 7896161339924160348238) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566549) (lf 1044923084010487822) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 112157702848519) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 95665565417518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 139646433362010) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059068) (lf 747680007824130070) (lf 17249059068) (lf 17249059068))) (node (node (lf 837756402512576650) (lf 927837185984806940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926021685296) (lf 1035926877858742324) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074083391570215076) (lf 137998776385558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 936849888300892216) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583082487942) (lf 8053800988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 983136) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 140754334302278) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 1153030368069730352) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 972878680890736696) (lf 548899)) (node (lf 12416589993) (lf 1035923582410866734) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 918836586081779770) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 837768495663366196) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 139648580960368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1035941172046774350) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1153049057485979662) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 117656670634070) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559963) (lf 12080513076) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002650) (lf 1144040757646000230) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 140747555454998) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 917532) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943860034904068) (lf 13690945612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 124808529707088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391821) (lf 108862389338182) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106501) (lf 3473791) (lf 1153040264479834172) (lf 106501)) (node (lf 12685025451) (lf 1294426) (lf 12685025451) (lf 12685025451)) (node (lf 44535523106831) (lf 963872582355566650) (lf 44535523106831) (lf 44535523106831)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934074886) (lf 13825531982) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824083) (lf 11677925422) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 117654187360342) (lf 14295802005) (lf 14295802005)) (node (lf 1711436586065756268) (lf 6493992585651732906004) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 125351037239303) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074909) (lf 918833286473154612) (lf 4094074909) (lf 4094074909)) (node (lf 52232909938767) (lf 1022408384407977998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 7674692296060883664922) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 1035940071326973980) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 138552290541646) (lf 118211393167559) (lf 118211393167559)) (node (lf 893003) (lf 1022424879364341808) (lf 893003) (lf 893003)) (node (lf 3227993) (lf 1153035864822644772) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 95668115922990) (lf 140750776680518) (lf 204807)) (node (lf 1062952877965000868) (lf 112160790020172) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1071970524325265550) (lf 1135009369001230394) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 927843786745823290) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 9371873826633658515502) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1135024762164019286) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 972858889681436692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780629) (lf 139646433427461) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866527) (lf 963869283820683316) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1022431474555158548) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 1044926383753330726) (lf 3457327) (lf 3457327))) (node (node (lf 15369314469) (lf 116555749425180) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 138552827412566) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1130517868430622782) (lf 1958059) (lf 1958059)) (node (lf 3375461) (lf 7969822198936891752496) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384593) (lf 10604306544) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 117658348290134) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 963883576398102606) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 7305658328797149446158) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812127763) (lf 113258623877198) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 95665565466670) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 125351842578528) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 6936804516513626652694) (lf 3260675) (lf 3260675))) (node (node (lf 102264984453258) (lf 954862082686615580) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 1144013269855240244) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 140749837697080) (lf 3408193) (lf 3408193))) (node (node (lf 3288670247) (lf 139646433230876) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 15301738596) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 1044959922079203408) (lf 1941733) (lf 1941733)) (node (lf 3375473) (lf 1153035865627951152) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1153049060304551992) (lf 1335429)) (node (lf 3154468899) (lf 837768497341087796) (lf 3154468899) (lf 3154468899)) (node (lf 13758980293) (lf 8412643141396086767674) (lf 13758980293) (lf 13758980293)) (node (lf 16040714415) (lf 720658413146783756) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 954862082686615559) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 98967723868206) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 963886874530332756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164280) (lf 6789095454835348815892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810731505810817156) (lf 125353251864666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 7527109350565335220276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980287693) (lf 124805308317708) (lf 16980287693) (lf 16980287693)) (node (lf 3326223) (lf 846764701211131930) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187406) (lf 918836583665713180) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907840344261) (lf 13691125836) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 17181728928) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457359) (lf 140751448309840) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 8926461959) (lf 8560262132181328658494) (lf 1155205)) (node (lf 12684976269) (lf 1294448) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929465358) (lf 102261024571450) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 1153018271025725452) (lf 811059) (lf 811059))) (node (node (lf 113810124955787) (lf 1106010) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538930286613) (lf 7822257252446690033710) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 117655797973078) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 6936768486617095995412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191810515078) (lf 138546787385349) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685107381) (lf 7896134304032744914996) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 1022425976594284558) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 936833391197290522) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 954876376337989660) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 14227865684) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 8560081975002093977638) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598041) (lf 1294471) (lf 1044949469739335760) (lf 598041)) (node (lf 1062952877964951692) (lf 113260301779022) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843434569) (lf 927853681478058060) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 675618015739559950) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 9371900848231422787630) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 8053850202) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204310388927) (lf 720660612841160726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14563942553) (lf 112160789856284) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044446) (lf 98963563429940) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644037) (lf 140752723279892) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424565) (lf 855780696961564720) (lf 3424565) (lf 3424565))) (node (node (lf 10846892702916925472774) (lf 1026938369496236060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 15435874394) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 124807723860036) (lf 2056363) (lf 2056363)) (node (lf 3506533) (lf 7674692308155511570480) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646761) (lf 139648581017726) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 126454441230426) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 963883578008715342) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 1153018271159943182) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 1026933973664432206) (lf 14161191059) (lf 14161191059)) (node (lf 12416614568) (lf 1026916380069101614) (lf 12416614568) (lf 12416614568)) (node (lf 103972048106303450790821912) (lf 8053981280) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3383707) (lf 1153024868766679062) (lf 3383707) (lf 3383707))) (node (node (lf 33537050976269) (lf 1035926877187244060) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 117660227125306) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 124804905287706) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 103364831199292) (lf 3547567) (lf 3547567))) (node (node (lf 3825541157) (lf 1144039658134208540) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 15435956326) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 1044959922616074328) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 1044931877553291312) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p30756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41aa8d3c1791ae51aee35386baa0ef088483b51a59d6a05e471a51a3846e178a8d0ceb51c6a05e4795519f85823d3a86dc4850a72145a368c6b921b61b423cfc7ff0f3d38a629c86ce8ecf38a40bc8f1e8d7f1afc3b344d189a21982162c2ad0589467615c8660a3134624031519b80c646240535199a11e1dd23f2c041008a12f427585408f7b1ef441887cb0a811f763f288150f391c5e3ff87dc8167011c40e87170165465e02380b28e0b20343828062a2ef45dc031517b80c645ec0e451958fb62054413519384f207aa8c8c4d70341463e3d9872b903a1caa8c6c7e70f85201e41288070c85462e26388f48f6b1ed4391c81f0e4546263878702999703c40944c83999614ac296852f1905332e8c48c8f0a6e332a8c4c5390a7631da642cc850a7a32da644ccc30a62322263ac5330a6a31d28c3c155026d34166828ce10a723322404c8151012190a3aec8250eb91ede40687b6a30b207438b470f903e1c3a8c1c15f2303039c040517f81d202028bec70f103e1cb265cc52f197145ee3a187028e0f018c38387b8a2ef45dc38251798f6e45de40687a2a2eb013c14c4745901a1d128b9c0df01011f160b0808082eb1a3c29c84850a2e1f143ea876f10720c442df86d682e705d40148172a2e341ac33785b70d6d45be18887710a3945b607481ad22d701f423d5169856e0ad488347718ee21dfc3e351678d621a4c30a86e2a2cb1514846d08d0f791b56355852f069a1b528b1c0e703591ec640a87b0a2c3411c2ab8fb6a1331ab40b29098a2bf1dfc3b8482f87e613823f3c7ff0fcd1b4641787670d521b4431d830ca2bb1f342a1515ba11e20828acc4850a5614528abc7cb0a89455635986cb0c960c7a8a9c8250f99454634686090d9d43f61d685748fa71f4c87e514f842e0c1a8a6c3f101011cde40e8736a2971c1c0315149842a16c23b2c7c90ec9451e24284cea28b1acc1aa86e6a287160c2d751418c06444289fc6ff0d9d44f630186ce8fe31fc42e250e18d2a1b8237cc6f910451efe22e86288dff1aac41788330dfe1be441087bf21c216dc35e50ed8d560ff42f890eca277030422951118d561f4c88890fca273122c27151378d6608bc1aa861d063e194c37451358eea0dba888c7bd0d9e1bfc3179110a26720c43de50fd8d56146428b85bd21f944c635486d4a25f01e403e81a6a25b1f342a2512b83523e9a894c823104a1dda3e9c6a7105e20cc37f86f910421efc89446fb8df61f4a894c5190a2e16dc31986b68a17040409f45078a0e01f42855127891a123c01a44e78d660d5c37444e189ce194427051258816102401a51238d521adc87291218d521a3430486d0a23f08642d745798a9615e288ec54f0c2e0f0c34b8590a237100c8785119841e08242b451178a9e154c0f547ed8dfe1fb42e251158b8a208441887eca2271bec3e2511190421ada887c5f1221b14ec354910b0d6e208437f87bd105e420a885c53b07fe183c354862f0c661b3c23c8514a21320943df5107880e101401a447988f21efa882c03102e10e16330809b070a042401a5103868617ec12b510184f20aa287fc5950aed43f631c86cea1f715442a98034a1f31a3c29e86ce8f331ffc3cc50f78c4e43d641188250ff143ce0d587f6a1e317f485e50ef87fa1aa4876c8330df21efc41786ff10421adc3198514a1d71aa436850e98a9a19e42f98568a1cf030411783530529439686d882ea1c720543f2430186021712870c6ab0a2a18cc35d42678b72170c3148267087d1b3e35486cea1bf088414e8272a1bb1ef486dc83110411d5e3ff8756a1b307a430c81eca1af014c0f48619213d1c1e3fa8706a1ab0dec1e3427d80a615f413e81ea85df010c10481b903b50b96172864b05dd434e07381ae81ff03fc07e8660a1a30abc18f50cf8ca6197c26f50cda19a3d6c1038f66a19b080c1028f74a1970f8c1ef8f9ca1930f541ef8f94a18f01040ac8080a18b160c1f590ac8b0f153c2c385e2a18708542d750c18a9a15441d24f918416082412b4f8f9f1e3e441ec8f9c9f1f0f841ee8f8ea17f08141008f5b04863d3285ec6b30452178a85dc6170806178a855c225215542b602990aca17308141008f4aa16f014c1068080a16b03ec08f50b386b618741af50b1801e00040ff81c8a15f03ec0ac811ea15b07b401983c8a157186414950a980aa0fac04050a79f52188c7cf50a58a9e1ac43498660a14703ec16d811e8e87207c3a1509f8412427a850c15d0359427e02981b903d94276029820b03dd426e03183af0e021e2e40e878a8d7f1bfc41086bea1330c4c320851aa12f1abc2f986790d9542561fa8080a12703e409150918c3e115a847c8310ecd423641887ca88f31be4419447388e601e423c508b877a00d2844c45b0a89421e0ce827f0335159e2a68566a10b1cbc406871aa1071aa430783ff0d9e18e428a483b90761df61b786fd8dfa1df2840c1ab0f9541fe0ec907d8a9a0e842b7507b8d521b4c36a862f0b6a1ae2839c30f0c6a41ca83cc8330ed320943b45077855a0c3283ac2ff1eed41ce18885b90d7141c61f885b08fdf1aa43de87bf0dfe1be441088330d6e16d43674301904a1fba17fc30100f60bfa837c4f30d1641b633582f70d4141ae35584830a2906ae418882e835306a403a81aa8b5714c41fd83ad087916a62d4807f0b55) (ReplayFast.packedGroup 6 0x495e18b8172a4ab1a54374424f849e178a929c151026d49463918700a49f0764926c5f70add492e03a8510a493187c2f152478d1e13b436990810a854916114831ea4870abc33051778d6a1bd2236d17708d9490688988390da548b6343922ca47f17b433686b6a47b08542b7523b8452434291cc2310466449a409c483102548de1e1844ca46348c42a1437f86fe0e8a91ac6930c2a1b82916c6650fdf1fbc28a85b70b7a1adc87286ce902719bc40987ef0a2a20cc916523389e6150a918c7cd0f961be40d586b70b6a1b3a917c1ab0a2a48b62de86cea45700ac15c52298b260eac2c55227a226145a912d0e50d71488e17b901aa4430dec1e2521f8d72456c187521d8c2a1a4c1f483f70b15486e10781e8a433442428a521787221dcc03152158faa203a909c22f053147a62f991e8a423024c061520f8df22042906c2130609482e01883c6a41305842885207843616b2902c2d705fd480e33385970d3d480610d85b0a2bb13b4409915ca3ff1ea43e051fd8e061d440ef422d852a0a5c11681eca3f713343d887c0a3f3056408f51f7845e0c7a8fac54d074212f48f9c0ff023d42662f79098a3e3076417351efa1ba1ae2409d1090df2204a8f6c12923d71cac37b51e98cf2159a8f3c09301894796080816ea3c70ff43f051e18c3a43828efc61d0dcd47768468542a3b712743efc7ab0fbd47662f886b6a3af17d433f83a10acd475686e86ba8b57116c2d551d38cca47462f8916f239f437435b51cda2b60c428dec61b21c1466e2799064a32713dc2a0517181d2069a8b7c48522b30ff428a50fd8a3e0e9a877c3ff0a29436e33484f70d3942fe06d8080a147138426f8493026d42661c78558a10708642d850778c361b823cec79d0f621332227c5d5089d3f467e8857320a941ce1bd83c8999713bc34e4831806e466a412c6ad22dd099e3098266903f013c8e6481d8a9a46f240ac3fd213105d6356817490271a9c8b8480d8d4e41ca405c69121f920162f490ee8fff081c85f47fd8a76420a2d5c60b0b551fd635690768fe7012466547f180a6464a3f5c6a921b51f8635591588fb7056485143118d5a0c422acc5490ab1044e01c81128aeb152c2ba41cb8076072a0e6c03b0399072601d81c8872700f41c94391807a0e421cac03d0729029601b80a4814300dc05040a3806e028a053c037014d04a60248128825b0124096412b809204aa093c049024d045e01c81168163011c05840b5808e02d205bc047016d078602581e083c7012c0f141df8096077a1cbc03d072d073e01d81ce83cb012c0f24115807204521d8c04d07610ece02683b2875f01341d743b5809a0ed2369c6a90da515de2a585768f2f20943cb47a7904a1e9a3ecc8250fb11c2641887088fab20c43f047af90621eba00cc7f500311e163fa87848e9f1fd43a747478fea1d1a389c7f50e251e463fa87ea8e3b1fd438e478f8fea1e423c1c80d0f051d36406874c8e5f20343974725901a1c923bfc80d0f1d1d863bf87608f571f543d5473f8faa1cfa3e4c7ff0fe11eee3ff87fc8f532054409475f902a1d7a3cac8150f511e2640a87da8ee71dcc3c447938ee61eea3c0c7730f251d663e487588ea31f243a847498f921d22200c81f08011d2e40f87808e1720743a546439016190a384c8050c8517163f985c488031e5420040638e16018a381c70900c51c0638180628def1c0403140198dee006287fc6010a9643fa186c6ad06190c3e356830e86271ab418946b78d4e1ada35ec6a70d791b5e35486d68a331aac28c451d8d56147228ac6ab0a29145e35585168a371aac28d455b8a92156a2aec5490ab9470602a91c0a30f01448c351458c3a4512870c6b121c109f6105827ca1af082486b50d980a6436288cc54d2231435602a90d4a20708a488150e78c3e439a285c0510a1543e630790f8a1a31acc86850af808242ba862c20f218942d602090b483d3014c0f441eb80a607aa0f6c05303d907c602981f0879301541e443cd80aa0f321e3c055078d0f1602a83c4879701541e546e58d621b92371c6b10dc51b9e35886e68dc31ac437046e98d621ba20f7c05303dd0c9e3598326815b00fc05641c58aa607121c3c551070d048e020812282430104090411f8082047a063c04f018d16462a78590a1270104849413980a204e209dc051027504fe028813e827b014409e40c9809e0322061c04f0185031602780c4826f014409b4125808204922b4c54d0ad115b62a6856c8b1f153c2c7458d8a9e16322c5c54f0b15076e02181da874b01141d243a3808a0e8a1d4c04507510e9e02283a6863f1acc18f43218d660c82191c6b306450c9635983248ad715342b5456f8a9a15ba365c6af0d952a2e0278a8aa363010c8d8511780a6445a860c045218147360618095012e178a8e5d0031ffa1a6c7ee4383879215441c186609c3f387c74c81791dbd4726330810b2385471e2ed8233046219848e2c491092600d28e1c5db0bb2027487d4a8b81be110454551c187020f1a545c09701892a16545852f150946fe02a84e0a37b154c2ed81db04b146ee743826b1f9546e624584bca36f057c0d751b582c20bf28d9c40308a546c6034802503b546be010802302e11afe35386bea2a7151c411d15310451b4635386d0a35b19b42f686b98d4e1ae28d5cfb31d9e0b0480651a987fe)) (q (ReplayFast.packedGroup 6 0x114c0c780c2958b078c9b441d7a006078c0eb815f26b201e403f83f7035a4d449b182a92001075e0eb900303c62b34830906508ca4d3c9ae829d159213cc5624acda6c606a20ebd00303c6075c130829d26d24d3c9ae41d7a006078c0eb850703524d8c9b2882f20c241942308acd09da2b2a0ebc1a926ca4d8c9a785fd246a20bc800906126a211842d48acd15a619fc1d0856f09e6075c832936b236d4d9630d840326c94dae91a807901b64d642d8935d26a220bc8d9c61b23654da60af935926cf01e40d7536588a6063c37353638c3a0d643735361a0c614fc833535da0023ff48b6c53f1fed400e0f1923522da186c83b86e70c8a194480183590351472e2fe9294a007400c14e91cb26ba4d64832935f955614ac556535d81d201f41f383f3035a4154832818d15564d6e2658f12a39703a48e5888908f9472e23780e9269a13ac0748aab09e613b4449889115ba02040ab84230979400e074900326b24d3c0d481af20023ff40c6807b02ba3bd42d891cb098a2f52801c07d00fe0fd41f383f3060a07bc15490031fde3ff48e58fc1200215cc2618ccea6b3057c287516d81d211ec444c07d035d20be417852b0a622b3a417cae10a5a2b320f1d1bd0d2a1b9444481e322da03a40c6847b07ce20ba0f1c1e3053a47848de935920c22a9c2968aaca6b3078c14e91e1237a11845535353a11e4d0e3ba836c9113078c8f091bd268622249a95351a0c2222e3119068911301ec150829f053a3e7c7d390a708c2119c29f821b041e0854444888b1f4a3ddc7ac8f4f03664d448fe53558e16077a9a9d34303c648d47cf8fa7214e14fc7d283f70b614d260b08304a687078c150829d23c246f4239840f10064d0c23d80df01ca39c471a8085014a1c348c280b0a6873e9c1fa83e707e63ea47d284e125ca3ddc34d8aef0a5a2b4a401c07f00ee11ea0f1c6950dca47848de81e326824d0c7fe83f308f603a47b441e3a3c24d240f1846926a5078e8f086950dca4d249aa834921c217fc0f184650bd63e7c31480e710060aa437e807b03e60844105837106de06b47db8fcd057a06240c781b303923d0c747874126af0224059535588c24d4e9a78f9e83c747849a4934f1f4e3e7c9a784670a7e3e940f182a901c6037498fce35263e39c20f1c07b03e6085c10c821104163ddc7d48f4f1eb200ec0d9804b26a21c0437b87430e16072e0e5859503c54d460a481451d6a3ba407c9310a69f039c154934d80f606ba9a4d1bd0d2a1b948008ff71ed2118429f8ffd26924d2e07091b6a693057c71f8989035e06a403c81891e6205e47619347895e144287bc5e921ed4d161eb8704a63f021498f9196a68713ac7b4916d01d2063423d83e709c14d06075847b267f01fc154533d8bd219c419c86b8a6771eec3bd442b8b9a178412b441d883a10ac2f144b184364a7a252c4a50962198299cc107011a0c640bb53378e4a1c6a99ac563074d4cce0838660a66303c408a532f837a076a996c20903d14cae2b185b2a653044c00680a0a64f135c09d532581f60482991c5830b614c86079817902294c7e98a80a4a63b2bec29d8aeaa637023405653198366078a98bc085232e028c98ac70f0e314c4e08992c502514c462578120a61f01d4287530d81160364062530b8c6e18fc984d0eb260f41e4186508ba38a4b8c26f813521154c1610881daa1ef43dc35b52c3a24a4b0a8a6c04522994c0e1ae80c106bd4c063d4869ea45b14e491652ff8d1613cc29584cca5fb1a0c89384bc99b714cc29c8cdaa5f71c2440752f9a32a156231dc63b06194bde0678f60a5eb02248cb52f381a23992978c72f024d4bbe01c803d00763ae2976c1f703c94bae0ac82eca5d301f403f8304a5bf01dc96f52e780ee01d418352e582a60c12971d1c509c54b86329865f09c54b7e03a8304a5bb01f4182507387ca41ca666c7a9106933160d981c89973333465c8cc4a5b7410480d83671ff94b668408544a5af0cdc1b652cf84524b3c95752d582b60492969c22906454b4619b8f82a59f192c19252cda1ca1af2965c4ed02224b26240849ea17f42fc14a52c782a204f2962c7230e594b0e30b85e2a58302340b852bf8c221b5a95ec67d06820abc36585cf06494aee08882c698c7116c63152b98cca1aea95bc7130e4d4ad603a82a8a567184457a52b18d0e1b4a668c7cf0a8532869588ca109ee3342958c4f309da32ca957c5fb06861b2a956c33b0be21af2955c101027116f631c85bd0a29305e610845b182d4aa62eb8326a54f19f4952c5fb0d954a8e3418660a543185c34b83c30b154a7e1fb85b2a53b17b4627529b8cfa1b2a94cc68910114a5e1128294a52b08942f1529388b20e2421852918906145a947c61d06aa1ba2946c1d905d92ce659c845b16854a2e15791c721a14a2610882a8a50f0c6433051f18d0247c2942c403246f185c91b52838c222c0a0bac16502e94a060ec82e4a4ff053c09b527d83b215a293dc2af064149e62c9858ca0ff19fc83f5277867a19c435d52758e122082939c7050e3549c603f807b0a2149be33291d8a4db178412d526b890a120c650526982aa04f2933c0e108612dd69338b750662314a933c33d066a2caa932c20d03dd498e03b807b034d0e1636e86db070a42f2930c0790359497e0ae8304a4bb0cec35e525b80ea11f292cc2af05d1) (ReplayFast.packedGroup 6 0x3a2c0288d491a8e160c2c48e97020a1a6c09d883f0776020226ece7102a23a4c0258e79009a3a2c0288d491a8e4f6c2c185891d2e041409d81370776063474384dd24be3a041b3869b1cfe20fc8c053db809639e40268e8b1a92351c9ed8031005e040c0f684db00fe0f229edc151009639e40268e8b1a92351c09d813709b606340e08e8703da1376105820d1cfe0d9c74044db89b6137433050ad80fa01ec85653d9841a07b29ebc0f9029e04ea9eac14f02a6396c1608e809f7b09c47de53d3841608642c752ff890a4bfa9e8c2b504620c7a9e7c157023d4f362c8921b0b154f2e2b782150acd2b0e232846115854f262fe825ca707199c9c153c781c603ac218526781d2499a840d0810a854f1606d9210a787014402781a2a783039c8db53bf890a14729bbd377101d4ef62a7869725454eee21684bca7731c7439d53b786824a6a951c48b25454ed691286cea76712149d847ef890a1a3c3f7480b8a96202a9d8c6b721ba43ba8c9c61b09cd42368469192a75f1adc907869ca75b0f0c95093a309d216448c3820f275700bc0f453a98756116422653a782a604f29d2c7d510414e8e1e1869709bd38a63478e28a74317dc12d539f8b3e1a7285dc54f217541f633f907ca7034e042ad539da7021a729cdc69d242a15d29ccc61b08994e5e15980ff05d94e5687585bf061912663af87a910120b1c24c86a0a7271a7c9c8c7a90ff50b1617b82c4a71f1a5c2c5480785ee0ab440388110d3d4e36889882b0d790dae8cc836aa0ff17f483f538b8ca60b9a9c4d379106d49762f4925ca70f07642fb82568fb31f643fc5301a60220d29c2c59f0ab64e0434f53838b3e15629c0c7d910214dfe0af9170900b180c29788050d9d4df625b82e4a6f7097c12d81d1045600d29bcc7bb0c4d4dde0d586cea6eb19c419986b8a10342043675373865e1af293ec5f724f94a2e359928aa1e743cc31253718cde1ada9b7c47308fa037c22b4131805e00a409892e2a6db0b040e4536b8276041608281030cc14d9604580d9015a4c3406193618806187c8e54015802a003421b919726bb0ebc38fc7810e3d4d460f3861905214c7e2578786a47b29d437b509b89363f4607881169e27171c2ea843095b710bc21085e295930ad411883248f0f055c09047538e921e1a181c153041a0c0a0f0c57303c20ed43c0875294eb1cac0934893805e00ac0bb47598d0215ba22ac7810e69113e22784548e2b01340248f088547185437441e38e061d6415141d7869e0d2c5c740b383ae02cc7d341cb87221dcc38a40b383ae078c91a81cb14ea02cc7cf90a70a7e3e9410ecac90b6102ce0f181d71b3e29d491a86b1016618749b188931f4a087403b8075213616c409e8f131f51224e6cf850f00ea087623d847d0806472a059c1e303960a7453a81d7246a1ac47e8861b20ee1b9c32286510166143c03d85b11f522adc2ce8ab281670a747e8829f054202cc23e8403081e10cc6cf8fa50852109c2118e350bc63e4c01b83db043a07bc4498f590282012c85e86f70e020d6c8c2870f016e02947388087032a3caa10ec21d247a16a210ecf931f4a0a7414d8fa90ace089c0f8821d1eee0bfc109825f1e9e0b642ab8eb5097a126c56d421d85360bc41b4821d04763e0a449cfa50b620c147d48f770d36224c4488080816701dc03a80df01ca426c2d8850f1ce238d47d48fa5010a00dc0594fd1879611ec03a850f1fa22aaa84dc07700ea0c147bb4a758396075c53a8f9f214e14fc1fb8fa494eb0f3c03f807d03960a8414f81d707e60f9c1f68a75060a3ddc7d28f991f263f440a6804d06ee00f484d4fd19f4a130c7cc4a7583960a740f185310a5a2aac9b18a708397075c0f181cb0a6229d47e89363146929d60e5843303c648d41e58a7508f603ac06f8fef087639fa53ac1cb08c2075c7cf41cb83ae072c207846514ea4c7c7e8c07900fe0aa47b44a75839611940eb81e326c64d4403e807f060a04f47cf83f307ea0f9c7b4861d0dce4d8c91a827914ea3ea47bb8f139dd21a6c2628a7894eb419c78990551fa229d29a8c1cb08ca103c0eb931f9ed23e7c20ec0eb08f9072e0eb81e3083a072a95ac42908f92b16072847a883b3da4071841d1f3e14fc7d28ac50552400e03f8ac980f6143a562cd9f0d6218749b186e704ea092c2f18a2f080628c253ac4cb14e910760718d9f246a1ac4562861d26c61b9c13c82751eb2107423e83f507ce0fcc7d48f991f4a15cc2618a74958b038c35882a9268208e403f861b083a11f20e5c1d703c648d40e580cb08d23da471a8f9f019a39c456482a9268201fc03d82190416085c222850f1f523d647bb8f9926a23e920e5c1d7158a072c98f4ad380f64ad2566c1270026077a0e5c1d71c6a037456482a90416084410c81f303ae3ea47a78f5903961c440528083010e031c0618f2b0c36065437341cb8e8a1d340d981ca9593187413f86e6958b075c7b4488982ba06ba0ebcacd158a075c80181e3246a222403c80770196039c07080db0b624d749b0829d053e188c82e8e511d1e00dc04280b324be4052059c04707c61a6c0a68ae70dee14c40594889958a075c80181e3246a22245648ad3035d4d46261869b0ae6333a569c07b02ba16c4154936126ba188c14e905d20a24054261869b15cd2b2691a83cb0792186c01683810dce))) (q (q (ReplayFast.packedGroup 6 0x36746cb8d951b12366c6c586231929243e2fd889f0bb6243c9f693f304ae4fd616d8906a7e717ec44f890f27da05649edc2170609243e02a85db0a9e15441f383c91232097412d8043042603ac48793db01014fbe04580c6a7db153c2a893ed25d20f1a9f6c89f27da19743238d8f1b3a352c642817f1a3e090c17682fea7db17ec44f85db04b6095c10993ec9cc3188c73053ed807e01542e885d908a6036404590fb015a147c9f692dd27dd4fc66cc8d9b0a7e365a9f7c0550c9e153c2a883c9026202029f6c16107d214429f5c7310251325621a857319294fa66428e0ea7cf01f49f34c858a9a153c64253e780fe0c1a9f2c18d03492076036881ca7c7055c0924caf995e165465853e18252463c27e53d581f6048a642cc8527aa27e62ce859f13f136ae5b88b6d16e716545b94da5819a452a1cac14f072933ee2a6854f0aa6369440e81af00fa01ec0ab81db0b5e36ac58949078a9a154c4834cf799ee33d42cf8cfa99ef165c2ce8cf6a7bf11141e353db82a62c66327865b09c5227e58c83450a9a153c2fd93db113e369440e91b7035e01f403d85af0d8a4f767078e050d3637129edc6c51b3d4f562a6854f264f28042cb89faa56b02ec229527d8a9e154c0f651818a9a153c2d451438626170c28d50c58a9a154c10a81daa16f085412c4de39bc6126c70250ad9b26126c6cc4e978a563a4e24285169d1315342a884ab074d39ce2b986231401398613581e29cb712f42904dad88460fb41d24b198d8a0d142a685530bf6367c44f8da5103a37140d7807b02ae076c6af8dad05822c626fec54f0a9a16a46598caf169e32c42ca8dab9b5635741608dc29b4b01b403781ae990b15342a78a0593fa28142ca8a0292fb0564092495b8a9a153c4c0897f0b2a25f24a5c3ed01ca109423e493d90661da41874937869a2e0a496cda50aae370244fc89f02ba01b40d7491981ca4ad2487c1610102085c1098258920f084c0ed48cf8d9a320c64248ab9b1a361c1608d4a914b37ac6fe84c71ad9227e40e8888907f086c17e483d8a9a153c03e807b0b59207603b80e701c220723c8c077035d1e1625792d48e0f1f1c8af830e8b4b0ffc28c458981d611ea25dd19906dd0eee301868721d50c0e340927c85c714e42978c3485bb30cc2998c3e84130fac48c40578092015c730405b8e0e13f202cc5c70b9e0a5202bcd471a92012c73c804d1d160eec2c48209020a015c26e8e9280af12ec2aa82dd009639e41818e811a8e35240268e8b0776162410481050b063a5c2b8805b00b21a6c2d287910f72015c171813a89770b740258e7906063a046a38d49009a3a2c1dd8589041204142c18e9705de39cc25d8e930d3622ac9ea82c1023e396a2b2c1c1057112ee0258e791a8e35240268e8b07761624104810509b908260268e8b009639e41dd85831d2e162416e82091a92351c325867f06060bbc7408e7309763a4c25284b51d12229472d455f85de14a62fb85668777012c73c804d1d1635246a383bb03da00bc0e0852909b642b409d4529809a3a2c0258e79077607b401784dd1d26427c73982dd041219fc1818e8109763a5c1f585ae897719fc487869b1d1222ac25d82c11cb513760aa93268777012c73c909f1ce60134745807f00f60eec74984d7079200c409d43bb809639e41068e81041e3a5c03d82dd0d3622ac1608e5b072b03e408f42dd8412012c73c804d1d1635246a3868305ba135c26d8e9303820eec0f6820f041a0e5474b43bb809a3a2c16e804b1cf2135c7498e950b060f0c91a8e9707760834740869b120e256c29d892c87770134745804b1cf2160c74b82dd05c6135c7498305072b3a0434d88ce85bb0b8c16e82090d06012c73c804d1d1635246a393da85c7054473840578412125c0268e8b00ae016c25f84d709fe3a4a16ec2dd009a3a2c1f483e500fa082434184bd0916123c09d42dd80fa0824341804d1d1635246a380f905ba3a04167918085bb08240268e8b07d201fc03e80790d0620fa104c4dd009a3a2c16e84d71d260eec1718e5b04123a241bd890b0d02157c2b28e9684130b8c72d83bb009a3a2c16e84d71d263a5425f84dd009639e424d883d0a52227c10483950aaa0bbc73982c106063a02104c0510a7e39c4747815101d2020485b82091d020b0473945298936002c003805700b60aec33e81170e4e1e141c8840f0a510b8e1dd804d1d160b7426b8e9309ba012c73c909305c60b7c3408e731d02242c744890f1d2e24661079142921f1a6c2ab894a92170dec1d343bb809a3a2c16e84d71d263a5425f84dd009639e41dd83eb07ce0f9484f8e971d1e3a24739853f0aae0e5424d8e5b21261a0449b43958016015c02d84fd072a1e143dc42dd809639e40268e8b218a3a5c9ee8e9305ba01f403f83e502763a2407c8e5b0936243c34d83051d010b769ee8e93009a3a2c0258e79218a3a5c16e813b02a63a0434d890f123213b449e42dd89ba00c407c8e5b0aca1a041d38e890936243c485869b0aae3a0416e8e728acb13740258e7906063a0434d890f1156126c1608e891ce615941d353dd809a3a2c0aa83e90a1922961608557114913760258e79009a3a2c6a48d4709ba055426b83e927b704ec01881050b120f2241fc04b1cf201347458d491a8e20fc0f6802f0382460626d813a907f3a4c0258e79009a) (ReplayFast.packedGroup 6 0xaec08b546382be502aa30c18726c9517e0bc944ea8bb0fc41d3545b87ee143aa2cc52903b5515e21680aca8ab0384056545386f60f941d1545181aa105c051544f810e028aa26c6952809512e1e983aea893086c040544782be4ca606d81ac92b7050c994895aa88b033420b8439262d4aae0c292aaa88702140669196a883040409d543f81160364056543d89960ebaa1dd30d06a64fbaa1cc2152151220e84292f490ff220c43f8080a86f186c373543587e6143aa19c0fb26214d160269344a86300740118080a85f06f415c542d80360084040542b81fe048272dc70f1cb550a61be83a4a84f01341bb9216a84b0fd423e5423844a2b4aa10c2cd03b5507e0848176811f023c04885e2a83b158c1d2541b8872465a99ac3f12669506613880b0a82f10dc8cb541584d602c23ffc0390ffd504e0c59364a8230654908540f810a105c052540d891613a2a05c03f01c20202220c441088e178aa04c3f308f9501e1e88377075e1d2e1c8874b0f19501630d86e8a8070cac1a587f4a803199435c53fd8892112c2f1427784ee0a0c2f153fb81e60b04089516b80ea45aa991c07b00fa4c8a8e0c3eb0b064702995c3f1265515862b082eea7e706cc025917a8f6b04543da84fca6cf1b14377534d805a031a988c15b262149860af926126b14d1e10d82130ad14ca69628114a60b01d403c850ca12b03ac84a52dd87da108c25b83a2a1fb022405850c18cfa19e40ed4dc384ae097407180ac9b57024c87d4d91869a28b264acc951b560ba26a6c6231b2d333e2578cfa995b16746564b6d857e05240894b4d8286256e0788126921f15342a78b6916da16745b5489fa7e637841ec8df6903b0b0c66247ffa2961c9c08a47f181b2022c0614753808600fc12e4393810e0282087c54d0a9e0e4c96e911f121e17ec323889f0fe24b742ed865d072626dc1748b7104ba038c8db8d8d1a9605244558d870aa2153440e8d931b3a1ffc3a985570a3e256c0e78b4d0a0e14443a0810f097e055439581291ac52dc62a68553260926de0ad9346872715442a685fb0c8e227c3f8881d121e176c32e855300f201f403f8393136e096c12b80ad03b600a498882e8936f0fcc1f483f7079e01f403c8cb11b1a363c6c98d9d1b2e3654103804d0ea6090c4db8d1f095e035420b8cfb0242358c07d81451ae605f441847539b1e36342ed865d0c8e09741738d8726361e1415e8d731a9605ec4ad43938fe20fcc1f483f7079e01fc2a8854d0bf6191c44f881d121e176432e8553081e10c45b882e903b632c46c98d951156361c1bb8d9d0ffe155c0e78753072532c603e936696e31fc428f850707d2193c32d8cfb09d120761f78dfc8fe3243c2fd889f0c9e196c2a6854f0aa6154440e8dc31bfa01e403e807f079e0fb41f883e51b221fc45b883a9081e10b40d78d8d1b3236746c48d9526521a6c2b98cfb196233f427284ed199d2dc62a8854d1bfa0f941f8807f00fa01e432e854f0aa6191c25b81af05d236346cc8d9d1b1236540ed8d4d0d3615cc5b84d918aa2153440e8dfd00fa01e44878d91035e36326fed0fd074936462fd889f0c8e243c40e8dc30bb619742a685531bfa09746c8821105d2076a6c8c54d0aa212dc1d380791b2137f644f85fb121e20746e180e3085a43046c8c07d035e363c1b18d909b87176c32e854d0aa61544323825b04ae10b485690c105d201fc0ed4cfb829e03e4090481d921e17ec323889f0d9633ec40e4daba7fe055c869825a99f7196c32384bd0bb636ac67d93ff04b536ae2a7854d0b5236746c68d990d36153c2a685a91b3a369e5fc8c011a9f1654602481d921e17ec323889f0d964b7467d8d991b261974323803d07b6207415d82e705d2010c1218d4f1abb039c6a8c157035d353e2a7854d0b5236346c78d9d1a3e0534103869b190a05f46b980fb0242019c0a790fb1ac6024c0248d35019a4fea40ec54d0aa6207467d8d8d1b1e0afc15e8d4b1b0e4ff40ed4cfb8c9e17449a781a90de624b61ac86e8903b33ec496881d269924b667d93e30a9a154c0ed892c99f7153c2a685a91b1a353c6ce492d8a9e15342d4892d1a9e36746ae849b19f637f26a7c54d0a9e1a6c6d54b7396e62dc2496c54d1a9e370c24d892d169933ee34d8cfb09ee2c326a6cda71aa20af46a64da7857e0b046d353fba2961d8c17d52dd921e17ec44f85db04b64fec96e93ff82ae03840d753fd80f6075409253fb8bf6176c44f8257121e191c32e854d0aa60ba40ed807700f606bc96ecd8d1b1e0da46c5490f921e153c2a6821b25ba16ba9fcc42901594bae17f92eb06094fde01e803b1b514fce1f083dd1bb54fb60d9917a921f17ec44f85db192a243a994cd8f1b3a347c6a58d971b12366401b817f01aa029c02581fb0296462272dc723265126de2a6854f1b1e367468f8d4b1b2e364c0bf8417137626dc2cb89b4992b05740d780e701c2096a487c5fb113e176c4878c9504ae097410b8e5b02b20c12856c4b7085a0ea272dc65d0a9a154432382ed27ce0c1c0b081531cb610b41d24e5b8cb6191c25e864f09ca19741768d8f1a9636546c38d63215a366426382c3168d3256323889f0cb6241c16d8c9527da10a44a5891907e6396a64ac90705b6227c64a824327db363c6ce8d4b1a3e05fc6424c958426243c2a7855303da17442ec844d0a9e)) (q (ReplayFast.packedGroup 6 0x1f7e08681c7093e1f7c2ad55718d2a137a8edc669071e476ca95556f85ee2c4aab6c52d235124b630e892ca4134f9c90452998a964a62ab5c4ef19965586ab0849c894307643ac84a1251955a63b0882caacf423cab347b987c61ee2ab3c5c10c7e0c32ab2c5f50861558e30f84528ddb1ad437655618b260e242b3555f845e0d4c191555d855e2052aadc1632a2d55660a4849eaaaf14dc8d455558c261f22aa9c1652a2d554684791330906553e0b2952caa9b014c02a8590aa97178412c474f83be1d3c39855078c02541aaa4c07f03d5551e5af8cbd05ee53b2aa2c6010b3a1a242bb55438606264aaa0c0f3022554fe19d8970aa7b1674344869eaa770d5c1514b9d8b3a2e72a97c165065a0d2ca97877706dd46760188033233954e622e9488aa6f05941885535821a127a188c34b04420c42a99c7e710154aee17b92baaa63182c3f64ccb8cd2332aa97d1090ed254b628d85c3062153b633494ecaa4f549c3ad52bb855a4aeaa95c38f27050b1619582c4aa5302340bb5527a266423c8a1552583120692250c389021a1282a91c3691f01332e3458ccaaa4304240bb551f80fa547603d85b2aa37179c2cf8624a9ab11743125279a7061f663ec86248eaf1634a6a859084e71d5c3dd82730c4e077493c54c38562530aa8cc6150d26163224cc66909310e8e1f783a2aa2f120c1ff851aa987089ca615515808600fc12a528d8d024a32a89c38f29ed54460ac9324aa1f05ec78e550d84520abc19f8324aa170cfc91d550987fe14723dfc6050f7d541e2ce8626aa0b01dc97255038ca61ba268ac59f1a29540615b812305fe3b129c2c5e7270953fe1fe851aa9fb023c05654fb9b86023412e54f984320aa2a7bc5e70b3e4e0c3ec86268a4f125c29354f58c0e189aa79c8110eba0b1a882c02d220953c61a994d2a9df3c6c0be8e26a9db1a2c27786a0a9bf537c60654eb80aa0f0401a47d58faa1fdaa74c59d1a11539e0848170a9cb120c28d54e384b650fc94b54e180a2013c0d054df85ee2c727f0c3671fc15376867918709d14f2e9e585b10acd15a62b490710add536e2fb82410ad215bc1f89082a9b30c14175513b8c3e44ea40ac22f06a60c9a2e2c3fd0b8a1f248af87c31029486671484850a72486441954d78fda1fdaa6ac3eb0b654e2e322938aa9a708bc86854d1853a4e2205dc0bb089d04e607c8138827b4e9c09e814f05d1533e2cf93b4a99b1a1c5e354cb8bda19b42ad53b58c0e4ed2a64c04300e20104037830505c9531e97582e6a98b00d402a94b6a98707440e254c1a96a2b22980d30107754e2630185e70776167c9c454af904216fca5754b5805600bc0b8483b8c220a7441d9130a7274e4c31354858056089c6e151558bf608a48aa5225a44a43aa656c59f19594b0e2a792c2a3eb19fc8fa542787a2509a6c8cd91148907861eb81e0a48f14cc92351c78d66471a1c1c0550705505634094b4a76b17a4a42530b8d0e4ed2171c08928290b7617182dc802b034400a413180de04c293fc0f924fd08761fb821c8b7716ec985515d8a564572a5bc615296d45fe028917ea7f705249fd541781a2505aa5fc0d30149506e068941aa81f0344a07481d83ea207298bc0cd262d426e0a3909aa6db07fc9b652038d12480aa52c15529490e4610a8390a97b057ca1a5483880e520a97ec11d25f950ee06c943aa843084ca10532b842a4caaa0ec3f1283933160fa8cc4a707179c9c1480b8c16202a967c343259d4bde06892f6a5e7035c97947f382861fca3edc0410fb552ee0ab932480af011c02b490b87ca242a9f7c0d927dd3a261f78e8885471a4c151524f8d02493a910c3e52441435e0dc90d6a1ab0f9486a54b98c3e030414c54b78d264f321b5c32b053a0daaa47c2b3291d52d60ec924f085a4f22a59c6f3255d0b1633582c48f6b052c3da436b86960daca0154b1a2be20b435d54afa11e0c32a56c1650a314a6e1a2929aa95714ec28c54a98b6e146236bc4790dad529e2da85b926111f1610b87c4a94b136409d42df82b2049416f942aa9470f7c06b86f68adb19fc2b6458f8d2e163aa50c049028e1c1205ac0110169527e21c80b6a93b085c56983048723158c0ed400b807a1e0c382800b0721526e2eb85e108ad526607481aea92f0394214931aa92b171c2eb8256a92703a48db509581be031a04dc2192129026604d80990bc5524688c81eca91f0ac401a548d843216ca996c1b9265945fe0a8917ea4871acc92146e38c3a0d64371548b85620acc892548987f61062a43d0f50c51521614e8626a61f46143959197001a049a14bc079261d0a3e14b85d7051d157641487170ab90e9e2a8854d074d479e06d91e6a76b19949da54838152414e115809c9d233a4482d843720a5256e078895aa87b0f641bb843528794cc60a193308f73452c3dc8500a6670e8ca29837d089943f638d90fc8213042499954818b5241f62fa907c8f2301ec3c8547f847a178aa25c377289551f601e83d9229551ee25f850ea8f30fa404054178112505aa3bc3b50f02018aa3ac3ed084611f29fcc0e527f151ce0bc808701aa4624a284a7594ea044a41fc161107d51c621183a2a8df057c288425f897e141a12ac2550b9e097aa36c3f70a2151ae0aa84d70a1d51a6222847aa8cf12fc0944a7594ea1c8297ec0290046007401792fca8cb) (ReplayFast.packedGroup 6 0x22221b8d34706e22c4c3b0c337132116ee44d8b2886e316ec3b08343268e55bc17f83710de640323d6c7ad16ca0cdc4fa53478b760dc43b085f90de64eda2ddcb83268e1d842dd8bec8c871aa4321534786e22fca99fc53910254bae30890eaa5af20840d583baa577180c2f49224a5270bdc96b513586761aea4bdd135149916ee1a68499077620cc88487690b762d74241897b1136553a2ddc3710de617e494d4499869a1a1c35482f7055a0cac2dd84990ed64a4a321c5bb0c8620248af9293906a4e522ddc5c10b754a463628f1e95830d3c560523b8342067404980c6a2870cbc1958b64a26b0d345465129951a29f429d8a5c992b40dc814849b1d9d2cfe04280cd01492a7e1f7851094eb138c2708491078d28869f7819a93830d2c57d49758a960ffca9848bf8b3a22c614e90f68eb701e499f437186e222fc3ad876113220bfcab78b830686403419b8b128ec3125c291475b917e0dc435888b10ec20bfcab78dc50eb62642458cb6319ba22c44f948bf92ea0dc445f8bf10bf24edc5c14975892e1ad429148bf86e228e45f6899117b6120c9b1959e913b0d5c372489b86560cb44bd47dfa2520db23d6c33b067225ea3bcc229064d1cf634a84e68943058c9484373880610c21b8d58d06e21cf445f86f50cd2125c250837316be0bdc08883370fbe310c54093532576551c5764373962213dc33482f702220cdc1b986390c8253cc35044a18dea128458b849705ee044419b88b10fbe2e22250c4f7183e120c37a810f0d620dcc25093611442227444d957f0ef22cfc590852b0f570594ac7437389ee19a417b8111066e127c3d687950f561bf43e7881906e6151a250c6f5092e0bfc4ba82f702220cdc36284a092eb270437a8b070d8a25d24e0ca75153d25d627b8c1f045228741ab831f0ca6464c58548bf931e265c37a810f0d62423445f861d26c24a544ba83f905ee2584abf89c10fc247fca7647798d62187494a83430ef122fe84686f512e232544c28343117d325617b836b12d922fe4c286f5021e17e411488bf06460c7c32982b7192a464c4c44c958d6205c404c861b12c122fe2fc810f0dba0d5c85e840312c11f7e1a182292a020bfc3ef48b1865a05942418669055a549c95d475b8cd2120c1968b132b3e4aec9b0875b175a44ccaa9473d86e21cf23efcec527aa0c9239ec73d13211de68b495868e7b1bd4ab782ff092e1b145898111066e128676293e31ed50dc6ac6959906e22f841b886f50e7a13dc4c7832d117a22fc33e85f90d62043c1a284a1155a18749b08225252a2eac202840708361184a478c951ef51286334834b04420a741b787790eee1e543b4830d0c820aac3ef84a117b91cf61b886f50bf20d1491d8b8086e313dc37a85f90cd20dc44588997065a0594ac7852b183e120c5d98bd3080651341a495510e7a1e943e58183093a151c04f929291631bd41b888b0983f14b48ee956c916317e41a2923b17110dc61b888b094eb0cb41a5829d11af554489a439f81e2050c53a43718dea13dc846867d0bf21ac4087834506e20594ac7852b073e4d84518957f17510e7e27b81652b1e14ac334832d211a120c60f82ab05660ac48a187cd0ff220442a3845925d6235cab9924f03b20c0ca0a842d07360e7c1158255298a420a975c59f0bce53d434e8887110a2a9c5558689220e48dc559437386e6188c3525143a2121da48a14c1f89061f7c97588d7aa5e2ac21b8d08d0d620dc49b0898886e3423424186ab09ee1ac4334837105e22624421884512da186c20185e30456235c155865f291e307cad38992983f181c14e859f0bce53dca7a83890ff60e1c94c83bf1329235e3ef91f113250dc627b866912da0d2c14e83710b26167caa148b18dea423424184f70cfa17e4358810f068a48ec458861d26c2089494a88d911ae50542028407183e523c3ef48b1a11a120c35584f70d6219a49a382f1116222bc5bd8aa30c36100c2f1822b2b460aac32f948f2b4a2e14ad3c39b249d5696303829d0b3e179ca7b94f507121fec1c39299077e2e1aad1c7df23e22e129a3d08d090613dc33493470ca62dec551861b053a1ba41a483710b26167c1818b84a68f1f7c5c292eb83b247c49a392eaab430d64a025599ab1a56645ed8bed1322120c37a86b12b3e18742fc810f068a4d841128bad282a2b6c302955317d2096c3e1859f0bce0a6c9bc559f955e54be14e952eab3b55fc51c559b81325482711c17f1c455666ac68b830dea1b142fc923aab2f4b7c4445595a9d64f3291dc67d0d62043c91d950d0db61b741ab809929cd564e1ab923a996f55fc4b6481ba36e057c03c85108ec319a44f48cdd16ba0cb417b836b25762bac3b0881b29da32dcabf8a7cab230d0c922558fa3ba4a42ac6c4970a41551e3b0957f1036551a846c4610a5a4234ab6558b82be06b2ac4d39129e95476a3683f72a39561e1aa91f6a52b17ec0879294a9eb0a74a7a43718d4a206c37e83708fbf19a42cf85e72b0e1a9417882e70fbe0ba2ac3c81710221c5c3d3855b093e071c08682ecab0b1b14816535386960cac17b93532805560e22c844eab0314ac5e9557f8d2a24b2abec7bb0fa155ee33c95758be615baa95c29d2ae9476e27b86692a56167c8ed87170c72205c34e557990021bec2a3557785ee0daaabac6070c5155ce02280430add)))) (q (q (q (ReplayFast.packedGroup 6 0x48de2cf94d4a463333434192370a5e2efa666c813199a183491895a92b0d48c691886831789168e2d181ff299548c64098ccd24620dc2666d2c91026183433e95b9199a301a964c67d0d062f22917d133245d11e623c961ca46f1a0c5de51a9877a1132666c6872b0e33349cf506b8cfa290a68cc1650a5e1f4a681c32f135533fe2f6937099bf13b49644c0b82e64c6c114825a9803038c98d463ba2621b4c2df863a95ef0884a934a938c921914274481390262f8a50dc5951525204e6028a1b102614bc5f748139816183457b923f102620a257bca1b18161834341923f104206aca66913c9027286c605860d0f7633fc57b84591816286c306923f104244cc83583f910261a3466f8c01246e2f5267fca1b1816180c409868d0c1a17b433191a919be18942c98bb517aa4a846004cdf8d1e4cfa605c67d18152bde2f6910d17692a6e301913094372a6c50d8af714c219f43228a998dea41da50dcaf715062bdc54c8a9b19be286c67ec61d0cfa191437a86e099bf1a0c536860d0bda326491f822110422944899955b2a192a6657b867d15312a6e57b8a9a99670a74197834b235a1df63be882c95ef2bdc6064c998d4e1524a938829247d2bde306867d0d06198c32286f519be41dc57b8c991966346467f852d090633ae2f693b095ef1914371860d0cfa198c0598d0315ee181c14e90f70b2a48d467e4cdf8dea33ac0598cdea79b54cc3e15135877e4f32306c6810c1a2fe2684d0dd226918363418681178218341b886871a11568e41386b6a75b4a849d195a32b6d2fd633e86f48c1b2fd4306867d19cb1bd491a4caf8c2e4eb25fac68117f91d5e99681d50ead22fe1de84e88c1b33943408caf17ea183433188bf17ed33961b8961f19ca1a243408bfd1a1332bcb02868117b9339665786811a121a1cb028ce4ac3f1a0433e86451562053c1ac8a3aa75f1a242f4859d275d4e962f49545274a1ada2bcc3ab03ba15e2b0ec60f0a761b3a36bc5390dae1faa657c67d0d022fea656ccad195d34362ce85951a1948c633784f70d0e48c28f2c09323c9586e1f483c88f7f0a743df544987ea5122b0cc3fd2431585e382871b2bfd585617b866b0d3d560e2a083ab2b05584e279906cac2314cc347913cac1f0d3c41d560d88c217a42a088230d6d582e24285372761582637c923eac0f1a1c36756058a5e204a840c6870a5e4202a97c0c10c3e03a4073952eac071be435e560189563c4a9f6c1f527d92b36397874d159957fe04280b0abfb037415447c587de011402780dd0f8957ee7fe8ec309363fb2afcc157216957de0a580f32b811f7e3ef91acabeb14ac27788190df6150a924c53f200d006600c873b02cd08be1179248abe7121429b90ee8b4b059429685a4abe33ddcaf7c6c51ed557b607887fe92eb1aac4ba54d1869e5342a4fc0d1293d0b8e06782e28fdf14bc3f7401587a60052098c067026115e63468578abd71a5437255e98cde476294ac6af252942663399098a2ab0d0c8aa5421837a508291ec04b24790e163598384a7e700ec9f955e780ee16ca404c5971a1511d62f784748b831f043e3880922be170418955e5842a0b92af1c1bf03e12dae2ce859716d5551e3ca87a92a8d483e907923eaae717ccab954898b3e577a23ac38f291101d603a8474a41f165c907524b80f2492aaf0c0c12121522622d9488a723167c9cf93912bbf18142308624abbb1804312520fa41e436a867c6b10d2a198427490cf2bb70554aecc105026d55862f9867909ee19a43ca87a92ac1575e1c4859323d15586ab090daa5f7152497d939ea62703c498955d584420c323dfc5eb0f7d546e30284612a35283e196832f141d56de34b95b6994b1bcc84b4c9f994a13cc64f55d3844e07a2ae8c37b074914a633f8528ab9f18f48ac55cd88c218a2ae5c4650bd618a2844c53521114f860a393e0872306e41c855c983a252129bec1d926fa493a9cfc667273d3176230846518b92cce2328b32ab631abcad854e3844a538a94dc5fb253532ae1b88caaab8f187c94b55c589e61502ae1c4e30d2e4352ae0d251022d56fe2979158ab7b167440555bb82ca53faadcc4f706e156de1e184e8846b08d412285e2ab6b05f471a54f7a38a441ca7b8034a74308a49d055b38d2e138aaa3c6692a8d4896a539224ab63187c94a55af83b2493c2168254ab5b423c3fa538f8c324e3aad5c16514f956a6872923e827f040c09f52798b3e49e2ad3c5e90d6d49d62a49275247d56961de8386a4530fec3129229087908b603b80b90459568e099946cab3f054c09d46138442184a9cec59f273a4e0aaccc59d0ae9561e343913caad71fac23c8e28a51719f41a0928aaaab180c714554f813205daaa3c4812ad5550e0469454a6130d443088221261154c6060861f2a5f44ec2f082948c27184c1fd87ecaa4f0ffcaaa55018bae096aa7bd4eb07360e1a9cac1ab211e4e522bcc6090af129ce29c8a72a39f53cc3e051a9a39e46a28e6d1cd0d7533d62cf8cf4a2cf1bd48b354f38d1613bc24087b10f5213349148cca96c7179c3e44b3796c62cda9dbc1bd0cc14d4e362900696c72d8c22e8b40a68f1a5433042d185a219820a7c6f50dc904e60a78138a5d70f0c34b86172799450e1a792ea86e30dc4ac64b29a2862ca419c8c4a96cb085c92f49f586760cb4625489b81c2) (ReplayFast.packedGroup 6 0x180c34383bb260220dc1b4937899ff17a4332933f2801060e14e81832a5520ee19b883a867b0cf44404cfda3c6310cb088c4685930cf493b9569059133b60219438999b0fa426e84d700620f12665cccb0a6614e466e4ccb998e14bc65e4c9980a201542744c898ca65372635c53f1f09316636286f49807130c2638f1697eb10e498b4bc980aa51e25d1c4330a62116c239905a8fa744cc3e943b1a5ce222205ac0630e0a1e0438d80b507611b4630886d0971b0bfc8074b63890a542257bc4032ac52a6614d828e94d7120434786428acb153c34b83c30c2e56dc3308591020a1592507c40b017e115a4d6c54916c525d635686b910522084ab38af691ab15242f6911523591afe35f83129163153c2a685ae8da31b444588635260d22c6875862f0da122062f486b89027444c41c87c722be0d3431d4231856a08c419347ed81ea0bb4174821324bd1f7e30d86f50dcd1b8e1ff94aa8d030d5c379467d8de61b2c33d85208cc7490428c460d8c8218e4319832f0a270d34a539225295e1ae227dc19d01260682266ca0f135a0cec62c449f88e24ad224ecc8319110e3607a80710086010403794d8871703d417382df05d90c2e23285eb2a55060e99d836e81eb198c3068813061613ec345848109de144c35581830bda48fc93a8829104e208438b87950f621ea4899838d093a127c350869d2aae0e2c07a81490b2e13342958370899b13348a383b108aa049a0c1c18320d5144e306881309f60c2c91886630bda060cad184ef0d161ea49cf8a808307060c33e86451532144c18584fb102618341b88cff10561bec27785430a5614c45d54513902613ec1b8881306161a2c27d84ef0306183433e86630c8a1bd483b86e30fbe326c2898ced0d0214b430a91ce8fbf179c2cf9391273e562456a4681993655b467645139a221a0464d430b830619f4306881309f60c2c289837119fe20a43dd920f19ca533c5ff45a186ae053a289c5a10a26060c3ef830b09f6204c306867d180e179c2cf86070c4e1bd43fc91bd171a2edc8848be52aa6266a2d0c30b0cfa168414e8c068b431f7c28981830616183433e85ed0dea0a748de8b89176616845f047df8fbe183491f88290f76060c18588130cfa191437a94cf113a28fa3efc1830c8a2fd444e906a8a272f4c30688132ab60c2c303851286172fd41858bd30306478455a430b8616060c33e86f517ae478455c430b83060c2c33e86f5179a4784556430b8cfa1bd430684fb247e2084899882709061a9c40985e70306198c32290770fbe24b444e9235154e2acc551951712ea0c2c94c47df830633f450847a380964fb22d0c22119310e361c685a10ab11a0e87a95de8b471bd405944fb89f61a0c5be92c90306204c30686830c8a168c4968a328b4717b419794010b462f12200c549036a1fdc20046818d160eb4305939a8c270cec3ef45a38b3e20a43dd93b5155113ee27d81830d0629ac2bbc3572a1513ee33e8683179213ec40986070c1a144e2cf8663116113ee3418aa903061914947418383061a0c6668bca8803181491b41c987d60f1a0dac6ad0c25060e6018ccd0cfa2a74306923f2706204c63586390aee2e8c30685ed29aa198c41487170ab20e34a65803b104e1ea4665879518063334340867d0c8a060c2ff860509f61bac1b895b90d4a10042d181c9152a06d41e192a10b22083c2d9846f07ee417482a846928ed07263028ccd177106d66668bd88307204c41487bb29aa18342f681830c4e189406b8717299607f463586390cc615641c6803b104e1ea441087950d4e300c6668549057613ec44087030e9206d43f683ff0a2506d60fe81b50391060e4098c6b0c72535441387a910561cfc37d879510521eec38b8821199a183415d866309f623542f686270c4a035ca6581fd0ab20e3401d90990e0a1e8c23584f703061a9227dc4fb2ab21a92289cccd17cd100666688d4830717b4313862501ae532c0fe855907160e3401d90990d4e1524a3e87050e061c0439387110f461d241b4846b039242c42a1849f002606d4a5f81130fda060c289840098d753543318813104e1ea4adc869c8aef300c66685770c022a5a2bbc6630c1a204c41387a929aa20a438b85ed0d12156434e84fb071a1eec6018ccd0aee189454b457790261a24a6a88290fce15dc41387a90cc6183438b92030b46532c66682bb27e6035c87b8c08974718342f694d50cc620a438b8559071a532c41387a90f761f9c84c8ccd10260aec6368ba318d61a2430090ff0d3a189c31281f509f6035c9f9520f8d12483a8cac5ed25f248fa84cd1952131300e6668c092a261834a9985ed29aa333440986830cc619241b895b926e220a49d787bb2bbe300c9d68bb8aa273334a898bd8aa6719f46668c0eaa27333433e8c0f0c1a204ca6a8ccb2c122042a6ac8130c1a167c9c1cccd1811479e09984e2a2bb061c8f34ba38d062e4c517860d172e2e8c91f88212266204c341864906e255b45c893ad22ba2e525d1c67d17450e3e1c786870c06167c9c195130fae1c5c0d5881721d60d9c34f539b8b2e4e6a666cccd29aa48c633e8be4999b48c466695331025556e33e8bd6a9ab204c9188ccd29aa54ce2978370a9ab198c306881317c253362f6859f247e4cfe30186871052209c41087bb0f5206ac313869f06ce0eea8cad1952bd1)) (q (ReplayFast.packedGroup 6 0x37040a4810d0e8236a416093fb022635d407782911b551f6e0a98dc10196035c06880d51b6e34f46908d9300be022c0c58daf04f6030a0e7c0091bb61d1c0e7859981ae034440e8db71a7a36bc1cfc20b070709ec88b41cf807200246ed809f02a637040a4914b009636bc0a98dc10a9a073c1778da9058221020e7c10d0cba153c323909f05d5027e1e783df07a64ad46ee400982a637040a4810d00721974323911f013e35d4079800905760bac08987410e4e36dc0e78d3d008e033c8a58d9301d206bc0af81510705073e0a9810d0cba191c00482eb0e8236dc6e08367275a364a004cd9302a63704004805f273636ba004cdb70fb636a404f8d7501e6054c6e08149073e044c39387470e46447c2a781cf198a4db46d7800912fe16646898de08b33054c6e08149007216649da87008fb7027c6ba80f302a637040a4839f02261c9c389810d0e8236dc3ed8d4f810e034c050439f813e35d40a98dc1223e052408680390c9e196c32e86550a9a153c2a985510c8e0b0415f8da91b8e010c3a081db218a46c4177824d1b6e01fc6f08daf1a42034c02583930e221c149a293551bb24f7c8e4409f82a6370404f82bb058236a48628da6813f054c086865d0c8e027c1758970813f364ca4b8d21240e054c6e0814923fa34f41cf81891baa353c04f439f9b2649cc1cf8d66a4e703a493a51fd82a6010c6e08149009e36ac8fe520782a6370406980cd1b6e34f402f81871b5e09ec9e251fd9bbe359c0f29312a23f15342a781f3040e37841fa85ac9b4f32146f0415382a6364a58cc2052689054e9998152852301bc0c8813683eb09fca0841539b26222458c937102a637542e885db0522176403c80db1a7a377c22993ae82a704340a9806d00ca038406d92310351054e0ae93711b5e2c646db81f702a61d0c40e804b03ea00e4a9281a51aea06340c78d671a7a050c93982e296332d946c9481d9bb6035c06a8db71a42091c1218dc7103a36a20fac3cf03e9054e9b881531ace1cb43f981e51bbd0e0e1e7864f0cba19542a786471bba0f5458c838283eb15342a78da682a754140fa8dd502a64f946c94da7a40e227a0fac1531b5e07d413493db1b6d07d61a485d10bb607d46db82911b4e376c55a854d0a9e188c2d48de09b4f4ccc6c941f582a64f6a0f2c4bf0a9e154426284cb1bba586c6ec41b3809607ec380409f9a7a027caff93370225017e02f91811bc21a6c0d9405f80be37842a6854f1b4d017e073805f04c253e202fc05f029a364c0d9d3c11bb9017e8c08de103ea017c0fc804b0a9a06cc120824316e2371c0878d21057600dc38086f722961c3c385876303be079417d800f0b2e028419d8bfa8367012c6d493f7036647f202fc1f90a9a153c1e7911f26f2359c02f805d079e378444f83d701d6376423d8433088a34f405b8acd0e354fce2cb8de0a6f315342a783cf26aa447c6f05355879e4de41eb92b5a56a37623a0c65d0c8e09041748b7083eb07e40fa8da903664ed46db93550e814ed606783671b2634f49d6cdd5031e06a23a0c74103ea36a49d68d3d019a34841238cc5057a371a9d6cd930e8207d46d481b30196176c32e804f021e33149b682bb057a354c6e3815727260d1c0d2818f064d07d60fa8db701a61f6e1b48d210e9b09346e341f585e21974323824104862dc46e38d2105d20d8c0668d931baa34f40ab818f22c5027e04f81f50e9a06246c94383870637623a6c0ef1aea03cc07b8d531ace010402891c283eb17442ed81f505324e6c14a41f59a7a37546a78085019a4eb438d874d0026153c2a981f11b5e4ed46b380f701e235d46a981df03f207d46e087db1b514ed669e8dd51a9e03bc04f8051276a35d48e180f30082354a9dac0511baa193c2e886e90dda221499d834d15454ebe6a7854f0aa20f1c6ec843b154d353e2a7855304c209c46a753ad8a9e154c058941904c2353e0f88dae9013165c6a746ed90121bb40878c0e901315342a785a910114e6e2a78553267f082c0f65175a67e014c2e885db06a645d499fc65d267d4e4e02085530aa2024c07d8034a7070c5c1a34d138a9e154c10781ec9a1f4e0c6ca48099c1e343c2a6854f180a20246894dad8a9a15446d653839b1215cc6ce455d8bda19b42ae923ea6f30f741f18ddca6e3153c2a993d8a67f4cec40a497d85b225f299dc16b02da43ea999c0e911114c5e10c88b0a60315342a7821b26014c1e9dd83a4a6030fc42d74de39bc6357a97cc2d704b5469e8d38d4a8f171e2c1d752c9871212f2212c42507494ad62a7855109ae0f22947c0e727c9345e2598d16a4eb05440d25241817e114a91bc20f222d48c6327865b0cba1954323818d03124722912c54d0a9e01e491241c98a9e15440e44d0f8a9e343a68bc3ef074d33a62958ce89a1f343c2cf85951a2d343e2a6854f29d2343a916c6231b7535366ce8d4d1b1536ae0808daaa17f17442ed90bf222d489603b85aca41f0fcc23d517387e645ca8f5c37117dd202e1ee91ea8fbb0fc499946a1ab721a822d5c5ab0fba202a901c4852459473e747843b20a1451e33293aea22b418482b84371d2943fe30d840308ad43de8a88b86a1eb39447a181791da942c628f8510a133183cb03506b80ce01ac2874d118c2a1a4caa64cff8cca17a4301868719fe34441b183652725344667f86650bd2) (ReplayFast.packedGroup 6 0x1d041218241096e054c68f8d8f0752242c6b980d5081e36540be804d10611d8e6a68c04836736746d68d970426241c9fa82bb05ae352c7448d99029606cc1c1c42d287d06ce01c8d8f07c2176c2e48d1f04b603540bf8e5b03660e0c6c4474d800e1d348c08e890ec520762a78b73121d1d8e707881d082709b45f7400988261d8c004489f8bce49e23b1c0070e9a153c21990d50a9a1d8a3d0c64f0cb6197432a864700ca03848e447638b5232146fb84371bd91d366d68006884b10cc29a91288013104c004842488a317442ec8452884b001c6d680af000e17442ec854f113e17642e880af08a21534003842507e2153c2d780af0ba2176c10c820f1b7236c4149826b12dd109605785d10bb223542288ded0a9a153c2124009882602bc00385d10bb215342a783ab001246046d684511bee10964e48425138d044e0a195ec8013001c00481128e2f10b465883a48227104c089446d896e52ea089c3ab015e11642ec85d108a215344e3810f139e19b42f6854f1392044c19486b910521c5c21285588227043c4e7854d138e176c2e4811304b910962cb89cc8827001c209874d1ae61094236461388d64d5c3d04425884a365c0688047015e17442ec854d0aa23a24856842d1b32166c6a583a9074a432c0a58d9d1b3e00e40bd849707ca363c2288d950d8a093412384371b0e362c85c8d4d2bee324464d81e3058209bc309446d9ae6011c05785d10bb215342a88d1f006e469c066817d1a2e363c6cc8dad12fe12dc4be90c91b2e11446ca83a928ba363421b840f1b3a053434d846c8e9b104c00387630e9a31d625b83a700f23542467ce0f245a37ea3a6c007015e25fc3a68c770bb236b42e88451119e31d263cc067035d233e0038dad1d1231e40bc8d271a4a233c6944c79800e36b47448d571ab63564467c437119d31de4bf8e890c9e196c26f4c759a4605e46aa497f9b5a23562e885d90a9e227a3a6c0071b5a35e40578d77086e1d32467c4c30a7e31da3a6cd770bb2001c6d685d108a235e47448d7d0c9e196c46784df0e9a35fa467c53f1afd227e22990d48ec7001c004c42d001110962a6855107da1092209c4130ec51f6e63a88ce882702bc00385d10bb2153c6d6845321aa1d0c2098df3086e37aa3a1c0071d12153c86a865b0c9e137c3d987db0a9a31e463d8c770e86001c744865b0c9e153c86a84df0a9a31e46d68551113e0fc46fe8c81114b19b48ca489f9c1237dc29f8dfe903b37ec705853f1c091f6e45287db098613146b447db9bd2132c6b547b382a24aaa3b1c0af000e193c2e885d90cb6153c6cd8dad08a6365c86a84391b2a3a246cc93f109be1d362618c768e8f03840d347438b2e31fa2cdc65b0a9a154432383f1260e5172236c54d0a9e325c64985950b3611b22ccc185034d104e21c843b1bcd028698a80a085df4ee40b442e382b650d2148cb8718720eb4611426d8a9a153c67b41e5895e148a0e7c2bb072900260878524800f00240038d531b2607360ab949882a7013c9c94113838e157204fc4290a4100266c9809f1bb6377c0038d530c9e17442ec865b0a9e15440ab81af00f2036c0048d3d08a635d421c83c7022637642748d67099631da04fcddb1bbe001c6a9853f013e3772089cddb1bbe001c6a980410ba217640288dab030a34f4229843914b900260038d531bb6377c0208163013e377408980090f66461439581cd1ace014407c815321f6022c041941b1a79073607b81e50251054e0ab804100a203e48e1813983164ca2089c0071aa6176c2e48147029a359c6e0839527ea0b6412e800727fe354a04fc4af021e148a004cddb1bbe001c6a983df0026079400480f91acd004e27e95b90a0100266ef80071aa601042e885d90a9e154425f81e50986359c6ec805102720f3492090fa800f364c0098db702a6370404f80071a4203840098db702a637040a4854f0aa606a40c4818d031e35d46b38d3d1bbe03cc0f281290e6206bc38e807b03da0b8c6d740078012001c0bc8d751b26044c0c481a88227054c0098db71b82027e1b38dd480bf17442ed854f0aa649f49318189030e0a540f8401382a637042a785531b26017c99f8dae8013054c6e0810d040607fc6db87411b51001e0048ddb02a637040a480071ace03c404f8d21039a044c39380130e8e16620e6c1531b820b0415f874d1b51027e0038d6701e201240048ddb02a637040a4810d0072346c2a680d50026044c15d82c1057e36a43a082ef218a36dc6d78de1113e043c311883117ee078c603841304da098c46a401381e201246ed81531b82052401c854f0aa21c84393872b22960f3c1e98dd928ce0f22003c0091bb6054c6e08149021a00e432e854f0c8e027c0e787630e4e1f6c0038d3d008e1c043a182911b520bac1608113002607344bf82fb23024fca148c0091bb61f6c01c809f02a637040a480071a7a011c380870f039e1c9c02885530aa2010c14882bb022603bc00680f3006a35d404680a11a410a460a9810d0e8236dc0238dc1029200e42a682ef218a36bc7308de0800f00246ed87db039e1c9c04f805102a637040a480390a9a0a446db80071b52010c6d58d7501e6044c15d82bf05de43146e38daf1bc209340d98d210e1e353a003c1cf0e4e00246ed87db013e054c6e0814900720b040898007002645ea148c05102a6))) (q (q (ReplayFast.packedGroup 6 0x6c23f859b008641f43f7885b008641f4341485b8036216c2f6910d1169216e00d88ff221a17a44a247ef8b36164c021907d0d06480c3f78913128a4a8440ac59d12851fbe2c9859f0b2e1f4e48a92a117fd1a0e492859f123d166e2c9851f008641f45f7894912aa19b42cd8809129e4a8448b87ef1255166e28f8955008641f44a489050bda4434495447f80e201cc021907d0b66006c020803f1cae3b7423f8bef129230142f386030a3e255449588510a5e05e4888447f808601c4039907d0b66010476e803f1cae147c00d847f127625444a286650bda1adc492884d104214bc0bc87d288ff147c00d847f1282166c498447f99fe006e00d847f11a517963e5854288ff11fc2f295a110b517960378041008a01cc322886688ff010c45288d110c6122c23f8917120a24acaf99113105648fc4a4907d0a4911fe45288d110c6122c328804308fe23f447988f70a56474c473907d10dd11fe431865108fe24b440a886c88ff2294468866510c6122c021847f1222247445591d320fa23aa23fc8a511a222c4431847f008a1994328804310de15b42b785930bca1adc9d886831249218e45888a511a201bc020804500e612f4275850f2afe21e4431886d0cca2054b0688729163229446886450cfe21ba455c911123a23f449a848519d521be496887910c621b443785ed247e20a43dd948910e5229642d867b00de010402280732afe143c25e8651125922568b291e290eb4594af948698bd21af2433c6510d2a143c25e4831919a0bdc44a481d8cbe12f2383c7070a2d205629688688037006c469471585ee403200ec0c1293652e200dc715102a007400d8176902b205440e936310cd207640e936310f12076037807323c21434020803f117613bc7a28ed91ca605e442148158dea1b1410447a191be0a24472474f8d12167486d471591a60d561aa91df226e0d0c37a4477868608221f2c3f92b61028604280cd014257fa146c5e922450a2633c9572841308942fd8752812b0a24710809500963bbc38a85fd0bee082478a828d07ce0f94786874f11dd0a3604a85f70bfa011c72f87152ba23c141468f0d01be11da146c71500963bbc04a85f704123c542fe82891c421d3c20b88ee85130a2404a80471cbe012c777871527de111478685fd04a217dc77582091e2a1d3c146894687cb0f9c1f28f0d082e3c12144cee7008e397c06d804b1dde0a24780827b1de60d9c4448ef8851b155c78280b987ca574204ac0471cbe012c77787151ade35b404a80df1e1a1e84142828d017202f42f191c11e2a1d3c43a47a1808e397c04a80d901ba01dc0258eef0b0f07a499681bf04b102560238e5f00963bbc38a8d6f1ada1e8404a93fd037e161c0f4474f8e9e188c77945878e2a012c77785870b063c546b780471cbe1e8404a84451e1a082c77986231191161e38a804b1dde1e846b780471cbe02546b695e327f90256063802d0056025404b85872a920f1a3d0c0471cbe012c77787151ade35b4142827b051a4ff477985e323823c543d088c88f8b05ac15b88148f43011c72f87150c463c343b1c3e728d11d3e0258eef008e397c13d820b2bf911de22284768e9b037c1f38445269a0f1a3a2c037008e36923a1d0d9252e07a238bc0d128f91c0e96a80f528551c0635786b3068d129e25384b50cc1166e297906888d710a429243e186ee0eba1d4c74f024d0e9e1028207040236d42ed85c91b464be4483439fa10a2d320fac0dd03e90e7610d914c839f0f7c235917909f9054e2638dc880130dc45a5400782a600243a680070c9e17442a68551196237f437781a9031e1ba20d9c54f121e2074404859f16dd0026003800902a606cc0e7854d0aa21c5c004800702a636b46a08c751a5e17442ec854f1a3a05e46998d4308a61d0c86a84351a7d073e6d68e8918ea34bc022865b0a9a15443238cb111aa0e9c1d28d3f092e4eec0e7839d02a2256c698439d9a8235142a781af00ee019407390bf1a7239cc69b41b3800e15342a8945d096e06ca1c1c0f727c106ce003800902a606cc74483f1262e34e42a685510b2601142e885db0b3637f40e78d3b052a48dc69b82691572229455841cf835206340c492310f4231e20d9c15301b620f40d741538012001c69a815307e24c5c9808dad000e002469a81b302a60fc44588d8d1b2e352c0a4820f042a36246c388ab039e3a246cc41cf8096362c06b8d4b00720f7c9f641b38aa215340a984b728b9054e6d68d9d0366361c100803b0a9e154c6cb83e10706345c6cc839d1b161d8c06b81530e8a52846b193d91b12073c662415382a635cc388854d0aa212dc85683a91a3e103c04394be873b0e0c6cb854d0aa20e7406a90ad1a3d0e760d9839f01ba0e0c0278d89009636746cb83e11b0e080401d839d0e061d446c48d9d0402153425b890b1a1e4c621cecd171b3205340a38d8d1ac6085c8638701073a33ea380c54d0aa212dc1d443839b3a365c1f08d4b0706347c06a897d0e0205240a58d8d0f8a3662380c1b31b0e0e7c6c4804b1b3a080401d80450a9a1544380870f0e4625fc6b9945f10624c824bfc39f1b12013c2a98551012636ac01a8d6301de48f24bec383036625be2ed85c904b120c624b840f07511d8e6c68d9d0d361d8a0d9cd9d036636341038dad1b2e0f842a685511d1236640a6869b0ec6) (ReplayFast.packedGroup 6 0x6c87d48c9803642a201ac01b0069020600d8080918f1acc0b946d78c221b5a462c6b1268d230614b940883d7187430a81ea917b430436548bb828a049a41dc34f107522e62078ba2916b14ac9d945a18d2a1682200c3df080106b60ae81ac9167197c64447a380761e8a458c371177d1b5e34786d6845f1acc1174717808e1c5a2ccc1510b3110963668424867b19c419e449f8806127a457c6652749211e079884687c30f441f0438d87d20e32456c0cd2bfd22ae07a9258915303d492142e781ea0b9a176c0f505d90ba607a82e8812b012404a413d81ea04f2453c697195d2296adc8c9e9147199c9ce48998d56549a44bc6672709224601e9426911f03d49cb41e183f60782036c5eb2a71004600d83f70432460a005c18524fd001620b800b0e22028c002801100d9158607a8560910b050c07884cb0fa64faa200c53f080121e619a91cc90e71be43b482ad26ea21be2dc830c8a271a3c289486d8cee4b2a433c6f11f4d218e34b954c90b7131c74848559e1210dc786485180aa013c7cd8e6d086e3e5a426c2772bf9211e0bd8b6c85d703d417541ada5ce06b2421c8432b722fbc2768a78908729a453384f314d920c607a84b92125205606f847a900b05f46a747ef88661094894852d150d1c0e00d9448894f056c25387028fa71c743c7919700220eba3d0c6b3055e4ef23a9c07900ee16c22c8c0c10c3e0d4c90941e78036187c34b83c30b22578450781e7224a471409a84e88e0f00e401b8e148da3179c34584f327211aa634584f3273d1a0e30287bb0f3e1174914467388ca478c29591330f9657122f7c02d006205da2e2cf8d06ce3dda2d7c01b0ca6197c64c95a5006916360a381288ad7119422e8c1c8aaf1dbc8af9113105a146c26ec5b70d7906ee2fd825504b606ec0ed440182961314009918f0fe50e3626b84dd00620f22039c66f23de5392036c03d082e0f6490b401f8b8e175c12e401b8036221400f8073115d007e00f806d065e0d2c4668665071a0aaca5895d48513580c3fc40738bde01b2038ce6f04d63d5a00fc01f11a101be2f0843080db231c036801b053a2212036c07100de0c1c00d806d0552007c41886f51fb9010e242851a807f13cc80d401f803e006c036803f008601c41548254803f0d1400f40418bce100200fc0410512006c00f807100e607a42b5834300e201bc18386c5118e20c4039828900e216bc2c68557203d163600d889111c60dac45445578aae20522b5c6150d2616cc2c64041808215ac33988ac8ad7010442a8337057601bc03681af0ad601c44ac83070adb0bdcaf7456b808201bc036807112b24a6c456830705ee06bc7bb45578b3e165c4a644778d561712132c5e70aae53d2020c477119a010413286730ad5099600d806d00e20aa423b804322050106466801b00da01c4154847704ca010402194d10ada440c3d0456d84ca2334a688477051255dc33988a28ad71a1c13288e1114e1054198884c893305e479844778082234220ac2ad2611010600d88850082231c2f488af008a0cd442140418082006c036803f008601c42fe822905520962020c265069e231c02088b3119a4b5caf44041808222e2132c01b110901161a884988083230402088210356231c45e885b1199010602088c72b4e48fc332804311e241f44a44041808a0994414926f23b2010423b924f129109960368073118e103c23e803f1182119435a86cd0dd639440229047082a010c7db8df90c0615ac2f486a900361eec3e486250c52164c2ab856d1292223c13283ba8ad711942f4883710661eec37c86290d7a0a6c19495148933088436844778cca19c4454438fa27a4394ad342098a5e204cadf41138092044a020c66d23b1006e4638225003601044668665007e010c02286030bd2082412c875305360ca444088290f76189c2c9859f0ad62312104c01b0082233433285f7299a2312020c209003600fc021838f11a21abc020890d11e208949e4810f08ee24ac194834526c221444718483115224140b2834d055a14ec383404191a211dc10488d105120e3c34187d309320bdc038806f060e010403988df11b623842d988470b3e044476344998036126445c47d38512006c01f80431146226411285fd04b211dc453829b0c72225a341c8d10ce70d14a644639869a4e221c7c8d1051223144668639003619cc1c788c68c73082445c447f852a43641474209841211fc45942098c721fbc2aa82090d061fbc2aa847f00361b34036807100e616cc23e86f3007e011472b904b082e418a2f7c2af07190826460801b0fde18e429785ef0fa608222f7c5ef0c06167c23290f32b0d0826112863900de01b401f804312a208242fd834504b206bc362914f114e1f9617b8f768fa7006c29787ef0c72199c343855500e201cc88791d121da20148a889010b661f4a31cc7ef08fe006c3668bef0c7223c42aa806d008601140388073180a16cc23e86eb08ca4584831463988fe23c400d8bef0cf624ac29783fd180a180c2329219122e122c3f287cd0f9644240d595bf0c7244f23f7c043008a1fbc43189488fdf010c02287ef10c624d23f7c043008a1fbc431c67f24991fbe3f7847f003623b44a286030bd6119431287f70356247c42dc52f2b0d1fbe02180450b2615b4462459b8a6a426223fc01b0d9a147c377851f11a2)) (q (ReplayFast.packedGroup 6 0x84410b82e49b1f389c06a8f609b1b39940668e2694ab11942308a549b171b6c0ce4d89a5ee4bcc73e4cf58b3a33d2316cc5f0b3e3172315c62d0b6a18aa6c3c34b171535fe0c684e895eb3e0c1b48f7691fb1ac430a809911f92b1e5618af5158d35f60678e6a9af716c468880809af31ac409d86db020935de06780d31c2535d649680c69a63037c6984d739232252c1f984bc9ac714cc29589f0971f2e3c6b18da09adf0404a944b67881e517a53ecb6714f935b62878511097e125c6b5c7f3258a4cc26b4c3e928d535660aa850e971f358c5c78d590d6217742e98e0d0a7e1f6c703845302be359e06d81ae9ab32e3c3578d591ac61494291840f1c1a125c25f853f1c0e135c2558def1bca10d4a034d638d5e1ac43774d5b8a5e14d45d547178e2e1cc26acc6570c9a138c8db8d578bba172c35785230a4a2ee62559266971f37d45dc8d571ab2061c6bd818f1bae37d435885dd2276356c5c78be702ca26725c7cdf51ab61ac43598b8e9ab71acc2978b8106a22ab26accdf50bba174c2298bb9977214b429a86b117cd2ee66fa8bb90a5e2eaa5dcc6b11771355e6fa86b10cae19342ee85d314f63564271815f2652355a6acc151265237d435885dd0ba6355e2298d55990a1fbc5324d5387b251ca6a7c5c90bb210c238fc437282e1c7c1f04d4d9c6205f47924d4b81ea0b5433041fb809a012c7a941f79a9607ec10281f71f8507ee6a58fbb03f63f6a6a5c1f9040e080c7df4d4583f6081c7a84d439eae07e47ba45bd856e22ca241c4830b79317e602846508c2317a3b3c17b02fa3852135c7671d490036135800c910b10ec4424d4187a610d44424d178876345a69fd115087210d47454499893238fa69ec61b23511ef629684f30f7a57ca69dc52f13b51e260e38845132e07644c989991322199c2cf85e70ab61e243fd951b29ea26244b688f32b6134e635682210c0e535ca954d37855e26121ccc399006934d62d483eb21aa4f2a699c8d3086134c61f6847c9a5f0d344ce4d29890a47ecaf94c7598ea166a693c911045d34962f587bb0f321064aeb86249a47234c878470382ba03a438142d181ea0b42690c619252934763628f2a9a37122c28184bc86031aac23283fd0c521fe488495cf0601006e027801a9a2f03344424d138916239c0e186609a1f0fb420e4cff81ee0f7c1c18955ab722552000c049261e465c00086f699ef10b498d4c89837209f402983f10ac608d446994288a13057c2844513855a0cac338851287530cec9178821075125061a5832b12811fae3018c888ee3059418987710fd50ae601582b899d707040f64cd19cd63d541358f60998b059452749dd93ba14e44f44c4795c614e45754c3d987a14ac6234c9981ba0202546c109193129364b395ab149929ce53d8a73151932be9e181a3033a036c04042b980520ae20dfd11d037e4baa64fc053041e020264dc1090cc232669158176992f05fc7584b6796ce14bc2998b5296cf2d7429c8b5494fb2d9c5b0852b16b529ce5398a7c982f38ac7bc817f1d4d2bd657a845d15a127ce232845b139526ce4f989b308ba2712608c56b182e31222b5c56b182a11846084c939e623d0c648c6231e912a1e5bf8b7b170616ac5bc4a7b99222a1c2958a7a992314cc2978a70958300f401d80371c6d270656089c118992b065608351155d32260b2956a9907059437147db99061f6a642c4250a5e296a640d42d286205da63dc07b0a111f6e3ed849d19c50a1e1438a8b0bc5245e3b4910902ca52b428b85c3122d31de2db86330a2931d641c86fb21112f2623292d8882b0cc420a4ba388ca15125b9c51f0a0d0c36156832b0619208e2a288230d792db629b846110e91a761c580f500f6084ca1582e889831a2c87187a9253215d4260869c969b0adc0b583208d4319a43504b4bab72563a535c79519a119de33b82ad14d52b3603e925a94db085410d82ea94cf17ac23295dc939f17c49c691e2939314ac678497f8c12180c941497d844a574a4bac217042609521c9c0cd0725256601b80d3229525560a38501231e16324a8c6870a5e1b3a439c33310e525262e685d50842023ca2a41cba8a2105c0e546d381ee05a22dec9490a5e489a1d4c6bd0d7616d4317913e801f14bc4a486d32262444c2de400d83ee2b3438d80b1001a003c1d4494f86a24afa4a6c21105cd2526297883915364ac4602430f8c820c3a4a3c34b128d21e60b28878928f0cbc4ba48d7865a235a3bec34b065e1df24a2d0852885250e08c82e892830dbc8cc87f4927719ec25e45818b02427a3bec5e9053a1df435e4935880a0e1a498c03100660e1c4688120925700dc01d803d0072385c2168eb8924b17a49669610923f16dc28a491d806e00ec01e8fb50486393248bc64106250b2633882ad059124568af882d0d791e760f781f100fe00cc1e3460b8d220eb4305853707fe12143ce843c8037006c8b94913803636aa488c01b22e9243e00d933a921b006c918490b80362f22483c01b29ed241600d95949203006c94548ff803653aa47ec01b298923de00d917e91e7006ca4548f18036523a04dc01b013523be00d937a91db006c91c48eb80364b0a473c01b2115239600d92e291c7006c8e2438580360e12470c01b238d237e00d918291b7006c8b448d580364492469c01b220d234600d9126919b) (q (ReplayFast.packedGroup 6 0x207a70dc005246a087470d4e0581a603547fb46e59c0a1b926cac0d31b29386e00293691b1d384e9b4800526c648d414b821d1c25385e70b816105d1385e174920d05d938564608a909c2736eca048d8e9c1327e47d4489d86ae2274702c6e70ca64aa24dec5e90bd626f26c6c5e9290e22026bbcd771b1937d62e88df4976f42dc04042bd857a2eda6ffc8f105d937ee50d83bf20c537e650d8fa89beb128c330400d9ed239c4774800d1eb137ce0b68def856a00d26f6c10f021137ae33888b49bd33d0473184371e7908061fb82010b620854a404de78c46411a161c5fd047e178a15ec2c31d7a0af475b4d1f9a3e109c2f14ddd8bfa12ac2184dd782f205ec7244dc78bfa096a0e5d1a1039536be78c8ef50c463c3a6d4c62320892ee6034839895eb17542e38bb8958f3fdc7e690151e1e26b47474a89819e00324d6c0cf0b9d25a657a8f68896b4a9429244a7896a129a4b1ce3f1cae188c72841cb951238d46a181fb03952586329810a92bf3b0c76e86231da9182e4b0895f12ca258c30589688ab302b4129808e8823187494a4379958e15ac1108ac70ad618b462e95d50d5a179c3b68559135a0f642088379242d363e8538f689a9f12b425184ab1a9e19826bcc4310a4931ee7ae8e2702fe3a822e7c145001901be2e7806e97a300cc24a4b718276068a599c4fb02ee067252cc17304d5257e4b0845d12bd29561b38f5c919b371c7c0439991a60e642b947278cba196c466450d91e20ba222fc68b0d122f42161cbb705860afc7d543bf94aa1c9c22e8a5c853f0ac4175420187ee31ec2d841f78eb62b4c2864005800a141a0f5c2492345044e0898da91f5608047ed41bd85a2154a023c45f08ce2972002cdc9140a001414b80ad012208ac015943f18b2400c25584a3095a12bc35885250d86178c8db86d90c3a1b7430a861b03d619846dd821d07962ccc12b942103ee011a05ad0bd2b35001625184ad0d6229642a786930c2a42941518005063a1bd4361959a800b372462c84af14b248749ac826b0a1e05540b09003094612b485284ab11821bd4361800515a6421c6ee40059a22125c6e082551b1e096c6d581bd0f1208ac4d980b527324c8c1df803501de36bc14f80048ecf3ab40bf8e2e84d709ac3b38e231d392966255821d0a52316425684af0d620a5c37a9003236e043c3618a59269222ac17282e90ca61e245b88dbb0c3a24b4acd826b0ece286c7944b7194b2316425790030dea043c9a482e505d21e2432988ab0576147c46086c3052e46dc10e84ab095a125c3588d030dd2566c6bc8dd694b31bd428f88c118b21b0c14b91b7200612ac10e8529094612b435884eb037636ec30e8225252a097484f81c716e2516434286db006600ac14c840d0182290450d8f9d1b722962683cd0719ea17a48a986bc9a3f469c68f4de591e2378646d83469baf295c6c78a89219a36247c78e1f0092375a253cde1094d17de2fb93ca9bc30b4c0ad4c99843232626eecddd1481377e0b093e70a1d37764af896512ce19cc4b14ddb9ede3e141b18f7a99d7082c6754dd99c5e05f47914dd781e25702645c109062e553a632c2390496178a62ecc5d1916317422e8c649bab17242ed825a9b93147c37a4dc79eba188c7bd4dc18b9a49b2681c5c72a01282e6818a0a9b7b0d5c0d04a05821e1bd24d9c9b313e611844d749f993f228121e5c3e90795093e11d824e9af305546bc415b82b647ca6ddcad30eb6143a352c2c10f451a8e046941e85130a24314462f8d4618bc3524b6996d22d126dcc5e70cce4e049cf4bb79f5a3f541608ebe96d72fc42308bb684a30944a3f47d78b9a552a33ac29d158d156633a85592b5a1f5a5b4cb6b0b3e2da2668cc5f17dd250614e89408ae700d44688386819355f4314404788e6032402340b5a8b219fc0ed4047808e36247ce8cd11ede3e547358d0d1afa3d5401c814907ae15cc05a4d1582aa5102686cf9b1cd610ec7ca4d079a1a34546834db78ce22202023c04d0096011c73b4d4587ee4522599d1e907ee36b2544c039007a00dc70d4553a8b24cbc2a94a579a8a3a640a28ea28e4f295452b462d966e118459940c98c5a2b1c7c58f6704d23d5a061c0dd19320a9406180c9005a025c1e49398822736a454440a7809601247704005814e3aa474c8e151d460f6400240a79a8a0454393871302260f6423180a71c59044e08987ff00963b826c7cd8f01ae034c7174a91889e0fa46d34a8faade2fba50dca1b152216745474a1b8b3e286a6dacdb1078d233608588cc9b6315448ce4d75944e0bdc54140d981b2022c6ba930c9b5f3b8c4ad8ea09b4701246d14dad8b6216a410a95749b573d847b783691ef5369e30d8453089e10241e44d899b4e3ab26becd7d1b1107f60fe82031e9935f606b8d7c9b5308140fe82030abe3ec2544c55f1511154e2a986608abf157c0fb4a8983fe081c7d74a5994b211945444da79d42188c7594da59eb6188c7ba4b158ae62c526d1c04b008e39725b8cb7104224edca2c4d9d80a6082c04041cb83963aa41bb8eaa9b37035471a462d8c5a33d667a8bee83973ab470a8ea91cb202141ec81ca9a8b05240a18ee49a8735146a14d999b7a36ec3304d978e4e1c4ca2f4005828a001264cc04f1931354e029808083f73ddc7c981fb1e563e7c0a48d529b2b033406a8e7c9b27) (ReplayFast.packedGroup 6 0x256456684631f3d0b2e08983f7136e13640aa8d6928da2a7c24b82cb1ed23cac7cc8eb51eee38d47c991a501e601340a4820301a60f443ff42cb896220fc16b82cb0eb2172c95146a585a250ba1ecce9b1df63c1c7768ef107b21a92102c4bf1ed238d40698204801b295c006480b92ca3e9a2c7c7f10a45081675a8e351e5638bc77441c1918e539a0dec7ef1f4d044e08994930226333c0e08cf90a4a1b2435784732812037c03b84ab091612b41f98919101613646b481bd293609620e0cccf095612b462c811307e626dc48c8329097e475c28f8d95100637e40e082048b17271471141c18d2e35a42c5858f0ba607046fa4df982260ca462c8ccf23ae147c22c8d0789d6341a6cac45909d64a84683cd071f5133e625591e90a49202e08983f3123226dc62c8ccf0956202a667c11318b20fcc925847d084614440aa946f136e2464405c4bf040b08147744113999e12bc6fc811318b2257c6c78185031a062c67c934b192657ac445880b12c5044e6fc8ccf18b236bc7288497095e257c0a180f1097e1fcc3968723022e0aec39587310a0a140c6b68049007212ac25689631b1e05e464981871b2a044c71b8bb89bf331647264ccf8a42395c62c8e05199e257c0aa8a9f1116258c78990e11bf2363c0c2818d0316324c67c880a9bf3381426c8155153e3c4c62c90e112c6333c4af888b09a639642568df9192605e44b24e59a496562c6c74e57a69631646c74e0598b23814728d34b1b1d381662c8daf009212fc4b180371ca2125c25684ab095e257c0a187f31c0a2ee439687310e561c8c70982bb1c6e044e0f991b5022538de71b86f69ca3316492591b71b1d39360d48d8e953f12ac54f480b82f22712383c7f30fa61cc2102c707009238d475a8fa91ed23e4c0a187f3040a034c4054e37a8fa0f748314e2f8fe645f4a2f4e2d88064e6254ed191089d291e525852d148d2a165428a9c9c572ab42978aba8383070486c4e2781c2562a711cedb1ada3c5a6bbc433081e125c25f91d72542286c6bb4e1ba53e386c2d44e218396327c88e4e1f8b524a7c4018e1b841e447270ac6950d62576a642cbef06e229a23f7c7ef22523214532490d831e24320f8d26503e137ce0b58df28417082c8804e1382863f4269ec4091a79323e0ab8746929317744a44c6982a24a3a489c04f122509ce3038272870b0c741c2475783b21d5a4b5c66725f521d62958874920b1a5c4824967991e1174634496592ca25ac29789669bf73ddc8cf8eb49b5336a481e43bf877e3e7a6fcc9f702e51146227845108a601544794ded869628b2536c08111e229b26f3cf99280e3e4a6ddc1a129c2040401a4da589b2066a6cbc51f287d35de82c94072095358e4e290609a7f48d487085c7039534ee2e985dd08ad347e22784d7033533e622784d703450dfe1bf945309d133a6074847a9103199444048b191622fba4a2c9450fe5157e06f920e89a31abc1a1855e88a3113c22884d095af0fa41e3455f9bda05da089c55f02252b3e26c81a093ef1acc94349f18d660c64487866093d327a429a852f159d27a6579852d15ad27164e289e913a214bc4e149e98a5a14d44f849c593ee271429d89e899b7322c30c835c801b3da473880cf001917162e28f689773412c6f38fec8da702243694a8981aa365a445d061111640024cfcf171db63a548008fd302862a220e2d07d193e4a7c0e28bb88fb3410c80e83672001156e3ec855a83fb07f47a581ff1eb525ce4cf957712e532e67b983691efd2ede65c8cdb19d233e23f8d30d0fe250fc20195b095233c6c79486231e45279e6d28f6e93bb52940cd48c181da2eda152c2a7054a02021c6c38d13ee358c4f3438d93ba358c69d420185ca1e2417441f1a65a07c415882e683ef037c90840058a0e12bc00241cb87ee4f2c2d440c381d2483a002c005246a072c061943724d20e340cb90ff1c29030e00281cb118236ec00280c3039648d40aa813b0052080400280c303ee284c6c748c1a6c649a23a6c3f72105080610087530159072e0e580c3000a48d4358874d20ee193c9b28a91085223023a6c0c31426072c9868005246a0f2c393874c942710a4239481f903e284c52ec29d1ed1207e69f8f9e8e9b02cc52e47279a7e473c88a41cb800a4d8c3518dbb03951a8e0b0900306090876351819a839700140fb8969018608743939339000a07dc0e58b73068e093417541cba6c60d5c0e58dbc8e4f07dc10e800526c6030c358819b009e4fbc04587270c36100c161460b81a2035c73f421d818650fc0fb80c303360a5c98d41f7a696030a0e5d43727dd030e0fb92690a0e001406181f7043a48d4100849726c6055409d802f03e20e3468a90030a1e0fcc1f78f130dce4b940cb81ca843b52f40c696010dcd07de28380c3043a07dc0029235040214a68eb8df8843b49840fbc00526c636ec0fb8005246a030c1008507092e475c4fc8f1912b63b720fbc1f7009e4da40029363246a030c10086b11b1e0fcc3a680df0a0e11ec83b94370c36100c05f86530ca206540858d1f044e0e620fbd3691aee00149b1923520064d240f78a570019030e00292351c26207c0fb943711822a4413f875b15a6030a0fbc21d000a48d440f81f7228a384c9b484eb02e64684305421d8956230400292351c2608742948dfa903f230470d4287850e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326a0f5c315001a148c2828503077e326437a81f506f20f64224844b03d50f6637a84ab1aee14921dfc3150a461bd400681f506f2026422783c30e9a14a429243879f3e3d647a784670f4507ae6d081ea86370ef401a41f5862a026400693c103ea2a740608ad30eb6091c2888525080637720fac00d27820c54123831b018207d40cb8ad30eb61bd44db8462863700349e083150132113c68f805507d213549c18317063646f42918505054a0d7218dc0f50de21b743588450862b0c5400693c10dea0c6c1c38317216643841af4387abd606f218dc525062a00349e085230dea0264123827521c2141428184af095a0c6c2314315801a148c2828503062a026429280dd009e091c6ee82a5080e031a18ac00d062a026429186f50a4a091c9e0848b077e03d41c38acf034227dc09a8177080e37721c3c24704ea14142818317049237742ee954f00460e1a1dfc701068e4e0c18c8acf1a9d0c5600693c1033636940cf80510a4a148c37a85050a06026400683870d660c541238d4e870f091c152827521c20d721bcc15f22c50c6e26c83792bb1072e0e5896708c23182168cad30eb61442165c5e9008907ee48e81fa852710e421a8e688513270467a904483f738d475a8d4303f509d678984ab0a4503b62f49140813300341f98589083a100c04c80ed07e642c2089c2750502178a076d5b115a50266144800d07e61624089944d0de203b420e840301d60ca404c8445088e2a4c165874d03d6536c50d8e1081330fcc2c4944d26fe1074201829308b20262165c697223a4f4c13d82a881330264378829b03322a147d342938786185c22b4289801a0fcc2c4811301da10742018289088a111c0608ad305261442144d4930341044e00683f3083a1624201828902261bc2144d493001a0fcc2c480eb0416447420e84590512148a149d40d0c9a07aa144c00d0e9a475c1948d06833317a414440ed801a0fcc20e858909a613640aa84d703321abc1028661020a22cc26986af09b2198420184d701da17e411b834506861104a498a8d033d081633d851081db03b41a1811306b9066600683f30b120664a2686f1001a0fcc20e858909ae524c219840f097e108c29184971bcd066626b800d07e610742c4840301da044c1b0800d07e6162420e840309ae03b408984d909a6065c69d835d062a1984256852282271ac48de86dd03d503b613f90908133180c3008a94801b31640068099119e524c6cf4099801a20f491281af1b3d003662c800d02be044c07684ad091612ac0cc934b035e06a404c80771aae061434b929f09d227dc08482050af61494364954e847727a4568419981da12bc255848b095a00340af8113097e524c9a581af035201dc06d8d570ea634fc94f86970cc2081429286c90ade0b4411d883f259e159416581990d2e0fdc274858b0af6160c87a82930ce90b2e09a86a4840b12b46ab866100ca524c255851f15ea01bc2fa907d0bc60b446f041cb88ca259a0e0d1bb04d209bc73c41999fba3fdc77a8ec31cfe3fb431681430fe60bcc38b416187a6345a023c0471e5d03b6006811302be51b204bc4991d85011e71e81791d81003662c80470226003404b84ad095605840768697039503b60898047001a025c24580ec82c34c6c03b8253049a15bc94f40ed895a27dc0468da12a41025e925951d263633dc12685f50ade1b1c291400d8226003425684ab012e02661fb85f70b51025e00684ad022612ac69f85050916011c1fb869713ee025c29286af0d920424acd81770c32185c049847301da50b410d835d0b89025e255851f012e0d1c9278e1e801b14840238199118e044c1fb946d00f616c434b815502c254744db85f50a461b1c0e08093013215f400641998a42044c1fb946d00f616c491a869702aa019ca8e924b008e17d429186af0d8e04240cc85f509f605dc483831b21764d4491d41998d2e0c5c66d40c58b961774218404798b2044c1028387008e12ac25683f71232066406285250d9209342b740c59c360efa023c38709561414256811307ee081448c8199136e0ca425f851f085e072c165824d015602a483e892b193e388406285b309622b1c6d18d7d03e6295c02383d90dee1cac3f98eb4870f148408983f728da01ec2d882050332163c48c84210a461abc161857b0c32185c40f43798fde3832165cd691c2a4a1498687270fde29945318a6114b6180c343913e812f12ac28284ad07ee147c0378f130396218c34b8ddd0bfa23042ee8097080a37946a741cb8b5217d40e541c591fe50320ccc11307ee26dc2c98329040a24641658497095a122c25581c5070e50fc29281991afa369468f80570d5e1b246d683490cc20aac12683150ade4bbc2d9807703e6083ca7e90ab253617fc17f8ac714ae0de21c3c4ab0a0a12b41fb851f085e072c12680ab015241f471085b300d21a5c0ce819b281a50ec1e08a6d068d07160898205059612ac282848b07ee24644db84bf00a235a409a81c51e563e4c7cf8f99287e1c7c73841c589560fdc28f8421070e0934055823f015207145368399056a0d1a165c3f728da148403d8155084216c429186af0586186430b8a20840b044c1fb89b70596081428284639e563ad477491a51ad90816165811307ee26dca368161028212fc7b48eb51eee38d477487f3040601241028731081e) (ReplayFast.packedGroup 6 0x54b2188cbdb02ca0c4219ec16529521ae2021cbed17e21afc5f7835100860d5c3ef85e90cca0cf4a858612867b1b5c19e46bf86a2010c1ab916680872fc41a8804306b227d45f687df17de459c49546b98d72208489981650a32145c2e186410d7d24ae2f486650d721b5e41487e70dad010e1a889f517062fb45f786650bd21ae441488210f7644cc847804317b619040b28aaf2a5a0d241518beb125622ba49bc11d02151b5e5e786d7175924ae13495068daf56f45f5404397b6059436b86bf15c6170c02146d784421afc0b28bda8c272d545ae960b168113ee2fe825108611306335859d09822f3a1a8c99106a22fca231c0d10c250d465e7835117d911262018d2686a322c41a8851f0c062e64b0c8bda86a311241a884fb2a16543419f834906a6058c0c986f1127a118c87588330df21b5c663925d19911b5e341833b15f21b5c6704683a06e3bfc262903889f72f3c3d68bed08c6112435986831222118c3d6860309f64d843ed86cf10661be44958bf089f713ec5ed4683927a2f6c29c913f17e113ee29c913f09f51126224893723d630aa2bec5eb0d05112649b857d189a112461a868f1892180c36788332212147c4a7493797e60cb45ed8bcf126e05d23b8d24f096e4a322dfc1650ee216fcab545c18d5a17024c0caeb15c62b440b28b628afb2fcc2be8bee918319ec1a182292a1617ec28f93d11b8612aca2c435186a200145f646eb92ca46822becbf113662f6a2b5cf2902f63aca1a8c35126d21bcc7d386f317de4a6c6ef87e514f90d469b482970dd60d4443387db20061494201856b2276109c693456b8afa0aa452e856a86a31bac5f7850720064da4292898106a23e9c2be8d05089241fc94f8bb70b3e32cc7078e11118126ce9018bce93031bac4b3c7db1f4d0c461888aae8feb0aac13c435196520d1c7c141bd86a206f43fa49658d8a09aa4acc34325a5253e61a8c1522de30fa49ec603256524ae6db913f16b924761a6893d226123fe29b8c8c91db1abc046842d02ee47a488188ab03b62f442a94847908e3dfa463d36106b923069b0856a90c71f6c81c4847992e38ca119c65f046520fe1968c48907b3a0c8058efd1fc626b47e3481f9c963fac06985ce902719ec95248058c4641622e7cfeb1e063a1c80785cf1f9515ce46a85728fff19ec36547ef9c823b140bc8f328ab336a47f542c38586156227bcc6f09ee31fa3d1c03924a2211a3acc0cd1ce11d36323865b2592001a38bc3eb2646327a383cded14211b4e17b8a40846723b4193409d84660272364cfdf20420d9c80346c79baa352c12a46a598e213cc637469f985e13cc61346758cea13dc2768b588ceb2d1c2798b4e8c733df47c383631ee10c1e4ba825505b60c1a2c5c58b1f49172e7f98f3f205e393c7699013108e4adc40245c588522e3c56d458f81d650922c5cfa70a7e3e7a1b2c3651ef229547b545898da64ee497a457d999634022b5cc4715f514a6375903889f7586463342cb86660b2a26ec4ed13c9000e26e89d880034c3c00086f70e36000c97844dd89e6274a26ac8a5194d115622a858c816b340c05a42dd85ba30f2269c4c70e0d0efe4d983be89a32dd44c08a07066626a2258c0792bcd12b65a884ed16b5129e25384f709da2b9a253cadd09e62b6224cc97f2261119e34393770d3d118e3478bce88a332e47b2407580fa01d2225c22700690d96225836506c63d6a225cf6d06d23d7a1c5c1d10715112616e8c4c888335fc37440c5818a3c4cacd442f9e8e39540bc8eda883f02a41cc43d9894e4b521dfc9f313710e1e7588e3302f23c9a1bfd04306ce40721bcc2f716150c560278055089d0b4646a845285832a042968a5e85130d5caf542838d7a31dc35d427f8c1a0d34297800f102620cc28a86f909b909e61a595d483f7442c35d8821226607d60d587fc83d7245c1a68833001d06f683c894e813314bc540400d801a02649e081bd021e174437a90e0837b1bcc6cf4099801a09fc04c8503037a14140f58283009e0a920f5c1bd001a07ac13f85030cf61b2425581f5254247a412386c5095e4f041a181fb02e60b020fdc27f0a0a00340f58345229e0d0c12093c1048e1b1404c85030cf61b2425581f5037a4a8425791e9237a3e7c6cd827909aa13642279303213a0a2452b81fa84f309fc00681eb068606f4281867b0d9212ac0fa92a10d8a47a412384af2782026413c80bf09a20b0213cd1bd04f10b068d08e088507113c02a82a484ff06f40f586af001a0b449b0852084f30d7454e41fb9bf60e1a0dec1eb037a12ac00685030cf61b240fa91e90a3e1b149e080991f3e334462e859f1f5107d6a4682410add072e30c959a837b07ac00686c505a247840f5800d04820d0c36286c90d8e4f0404c829b037a07d48748f9f19a2072c2b5863918b907d61fb946d0e9a52340aa869706fe15ba0dec00d03d60d1490492d50482492c36286c90d8e4f0404c831521d207ec0fa81bc83f71a5c4588f9f08c23ad47bb8f4f1f520b045b441f5801a07ac36386c92496090418a86c505a20d1490492d50686091c9e086af013209e40fa828304f609dcacd841f03f6067213cc1eb0d8e1b1400682470d924f04357809904fe044c13c82811916107c0cd81fb89ae07ea18ac21907ee1d34a4682a90ade107c69041f58342067ca7084d313e2)) (q (ReplayFast.packedGroup 6 0x2540008efc8bcb0bfc29585c12012131477b43e585fe0f942958fe30c62402a1f2c2ff0b8240141f2900889330bfc7bf85bf1ed50bcead08359018254bc34981af19622b346d3400185ea0bcc27880cf00010f962798d8715dd0ea617f8fa70b7e3dda1c7c07529310a3617b8bd481930a3458e828d17b20324139828d071e14ac6799277104e1ea48378cf0871f09cc146838f24ee20ac37d923318190e3e14680c9181d0a36064828d071e2c6c1d48b10871f0a3458742cb865a0cec597428d8192149416582290d66032413985fd071e14bc29987db1982112485d867115c232ec665834f05190e3e0648273066e17f416582290d660e3c1f284492176179493b8821035612648a8834f15c91796574960f19a50f962f28bd2871f032419b85fd059608a4359868f071e112485d897f0d9e20cc37c9277180e583c55c438f819209cc19b838f0a8a0f941d4892517c10f965b58c06871f1f343e586f9035649dcb088c068597032429280c9066e0d1c37788631ba2374c9b080c904e61bbc1a383370cee0f941c7852f059519de299903881930324021463f80ca31e22ffc5071ef9146e33a85070a3507ae19681ea845f1a1c17b82ad069a4e549a140c981922c740648c0901922f64064822f17ce2e9424ec52b08ca2252117c0c9045e14ac412851f179508be0648be682eb0d0c2ff40c981922c3c11780c914fa180c0ba849d2c322c24b0888390df6150c276851f16191276b0888370f76180c550834f053a572c59a851f127905d6b0888390df6180c0648a7d02ea2c445b6961924662cec2fc84491689078e2fc84488193078c5e981e3019207d62978bcc819305d40f1883b093a2aac3018bcd172a07d42f584651752439c14d80c88bcb2f340fa8ba8895b1194064449d8bf2078c0ba883b179a07d455584491751078e0f1822f8a661a3c5f08485245e1f2c9198c0483c71a3cb0888350f52584c0f1880d1741078e2fc961110721bec299883b104a05d42a284610a3e180c5de921907f22aa4488822f174d05d60ba8bd902ea078c1f2cb57186e32f4665833703d5078e0ba860303c62c9453e8b53065a245c41986d483c705d40f18b7e83eb11842a287cd0f9644240fa41e3866e180c0ba82ad179a14bc0b2891c837b2b34a4c417582ea06f40f18b7716622cf453e8b61065a119448b912c83c705d40de83e502ea30240ba81bd03c60cc62958be683c70cdc5d284650a8a1f3448b8be6837b05d4357851f037a2cc45a884ad14fa1eac5b041bd8dda127441f4175866224ac29983370d1e05d40de8485245e1f2c2a281e3182105d6198817512550cc6299851f0bca1abc087833087cb30f462a8c190c7e11948ab41e3971214cc301960f101a48641f28abc837b310c4068c1282eb14cc19b868f055a05d41a681bd272a1dd43e5836f06da0bd417985450a8619dc06b84f11246249c0f14677901a2e5a064c0c90a89127624e936110da25046778677196921b656f8af30cef14ac412449d893a20946548cb516da31ca198c533066e19dc43693610662583c4128abe90db21b487c9611184121b641a88330f2a44244368c292be6306a33bc33702ea0d3433b8bbc8bcb1a3c4a78b2716461214276922f0bc9253e0ba834d127b491c5a4492b925605d4595880d163d24ae5af880d166920fe61e8c31104b21b42768a6a901b14cc5e49610900f561482e47a58f4a316c2328c7c8f4b1184631476f82f23d12371c53108c25712352c4ed0d491b5e23087bc8d7f0a6c315445f86ae117a2dfc52b0b81146e81986c520c910566e586c51c050e3e6198ae10a3632fa198c5330d1e0e3c242922f06621e944368c2c871f310c20a8aec85970b2c3358687071e30ec20a8ae886631a3c19882ad082a16fc57642cb980a30e466b82cb15cd18fe0d5913319fa306231bd0010bcf3f4c80e8e95135a3c5a2adc5e70ab518c61b390248bff56c49e888d48b831704588447988f21b8a2e0c2f717c50a5630c82948aeb167c6dc4477a42a54f20bac32d069a05d21a8c16507fa11dc31883508417082c10c95188a73194425e451d869e2a8a1d4c68f0a7212141d4401d8c021674aa2857503ba0eac00e451b8d0e1052260c60d069a155c40690dd061d0d4631e86370c7e170428d4311865a54da0dec331037909ce4c8804386a2010c13983570622117e8c986532b210c461a8804304e60d5c8aa831106a2010c13983570d8a2f6c22f835709ce194c922445f97de175c2ff90d1063e0aac5f686ab17d61afc58984c10f810c461a8953b04e72f3c5c18bed008609cc28e8bef17d6152c356845f0b3a0c445ed84850dae0d44ad0864f06b2010c358880716250c46196837117b62efc18884850ede444cadd857c900f17ecad89361044a0d1420594b9213e370a28ecbcf170609cc5ed8bef17d62fb40b28485175a14dc1ff851c8daf19ac403451d8a3a4634ade4273979e0d44021869304e656845ed848517062f6c196816506221dbc88994ff17de0dc45df857d8a3e2e62139c35100861a4c30a857d06b22fbc1398bdb0a6e2eb22bec2a306a109ce1b8857d17b612145c1831104e61dbc88989808afb20fc1968c2b183a147c4a78c150afa1f0a139c16506960884a9b88250eda16dc1ff8c8d053a09ca19ecd0906791afe5e795f31759184e0b2830f861e) (ReplayFast.packedGroup 6 0x55fc34a923b00f2492c53a40d98dea1b14000869501b2048c05a811185fe0cdc7b583e502223a9206cc00109161a5406c8131872a1e1427140d98dea19ec000848b0d2a1ac4098835701b204960878c9a81b304c436e86f50a3e11cc36186c500020bfc05a86950d62259406c822d066e0492116c0e3021e53f2098c6f505fe02d428f84730d8a0cdc6ed856d19a1016e1ef805a824b11446d58f6b1cce0bdc21c8bb48247049409192d50261081629f8f7a816b000405a944d031a063c34a957f0dea4d3c3c88cb1040a206c27084e3078619242d886c50d8614848d984290846159c0dd4205a69e186c34a848b09c6524c9a584530d8a3702064c2bd166d02d606480b506ae1bd41168001031a206c11c869509c6196c9f187910c7e55fc9a786dd031e062417f86b10d8a1b0c290820515b6023c11388e4847316ec1968b2116562cb4591908d164d08162c38204845b1bd46588791000255fc9a780b50dba06340c7818906ae0bfc06486950d62122c33d940d1b62138c1e3815f29264d2c2a790a523e60ae436286c30a3e10342f1897d040a16ec19682bd16422c9c29685ca840b20f43f785c102a614b454740c9816a06240c682ff0dea03249f1881b0d8a0cdc11682050a4108b62e083e5022208b476642058fde40248058ef71d8a10a42009352819302d41ab8189031a1bd4658800105fe1a54358848b0cf650342718db126960f1c2a787a50d8a0cdc26a82390fdd02d600086950dd2175c06480b5040a0614362832284731704116c2f717de14b45da420580020a8c3c88cb10b621a5453a815f0a2232bc0b688c0819302d43628cb1000255fc3c8934f0d2a1ba42eb85c701920614253825a81931a541518a7502be144410286950dd21744358848b281a138c64d815f07d232ba05ac0010d2a053a000c273000202d406480b3162d02d605a8239065a0ca4021800101921bd417f82f30a3e08b41ab845f07990bce17f86750a0e3dc41798fa0816b032402186f504720cb419480010d6202d41169137269e0d5c969810f2a860ec611485fb1a0637042f1422d965a2c945938b1f0ce62caa05ac0c904720cb400080b506ae2c1a05ac499030e03241518239065202d4a02822d0ca649142f740b580861e4437a86c10932032415182390652147c9f185f9076218fc19680010d620f245a693d1226e05b4487959111a64d3c01a86530cbe02d421688ed1a6a24d224cc0c900861bd411c832d0652000424c94050ca60c84583449992b20f2211cc6f50d8a08e2179c5bf161d08e60218001093208e437a804300020ec49b482f3161e1704295903309e62cec28dc49d180908e637a8043000208e428f83b126d2146c2f28151031a06bc07386c88bcb1794587449989322c3a2a8cfbd1cf5135679c8ecd02f2391a25ccb5f0a562d5a253c0e101b206bc237c15103450f3623982bd1bb50f265958b2516422db459342bd8c5a2ce211cc51f0cea17fa0a9c379168900fe11c8ada8003032401f82ff000209cc05981530fca30120a9c0b326c648d40c481870f2250dc0f78c05269e0bdc3ec8fdd038220ba01fc6f50d8a1bd40a98043000200fc19b8f7f0a3e141c9ea8f7d1d4a044426a852b19460bdc17f8f6a82a731640a9422da1fe46cc23783c882a700043d9804307624da401f83370dea147c9f181530aa217941464153a0163b142f281111775000601f80c905fe000413980b302a622741a3851f0a0e0f320a9c00104e64b44064800105fe00fc059936902a60af41ab822c879b30146509222857b02cc372822d980a0d1c17b851f1942406a0a9c0b3066e1c54602400185fe0cdc021800118b23dac24c828c80030324116835700021b141a34001845a06340c780c90db64da417f803f066e1ac400093e3039a055c8d9811f02a612e407f4001845a06340c780c906ae0d649b482ff007e0cdc37a851f057a10cc8d98001051a10a43f742bd866e203480590091d8a17944178ca10222309cabb8ca2845b18fc01f80c9045a1b140a786d90da908b69b482ff007e0cdc0648dc9045a186c30e880d269e129c7ea422d904a032415182ff066e0af40a881af01c2039c11683cc857b0324374864f007e0bfc41286b103461bbc20180c105791bbe40686ee904b0e540ab8d670345203617b8c05051a17045b68bb48f573b2479a81791c851bbe9f183b126d20cdc7998ec52012044426a92d302ca1a7a2a8c2f7051a20945e343cda6d24d3c25386ee82a715442a78dbf1aca37341e6815305190af69b48337269e129c37782510579129e3d58ca1053a129a3d5d00906ce408a3d2c15723e51b2607493050d9214fc8048fe120451dd60a8936a8ddf3afc71d81791e591b561a387790462197415b8d22807f00fc021467785ee405a1f2c2f7178d025631886c51efe14fc7be403f812a00fc33b84730f4a0f941d8828d202919de01f80950a4a0cdc23987a50c620ec414693528c631b147bd403f819200fc04a8525066e18c41d882f305ee170462f8875176918c6362849887cb11cc3d28f9e87530d2c5618ab4812b149419b80c905fe025414682f301662f4a179d5ef26d206f4362900b2492402204ac0c90a4a0cdc04a803f85fe02cc1d48c0526d20bdc01f40958866117c362849926d20bcc000c2ff269e0f940c7818d0bca3f8c80590331d06))) (q (q (ReplayFast.packedGroup 6 0x1e4400480012bd6029c161837e82c357e441240b786f218fc65887910012029c0f791550cf6147c000848b2bd6043c357838f04b202dc0b18185030e550c2f78c9b0d0a1a5c23c83c7203a3b247218efb202a3a040b09010816f002405380012bd602dc161cd97281604cc0d1428b807200f476841ef8012029c1bc8189259e043c3578001051614840f791bd118d07be000800906f20a2c40d8cb1031a07bc34a923514e907be14580a7001217ec0008379031a206c25385210d964f8c0c492cf031e043c25f835d116202dc11285c5048e10a40f7428b86f232c43c880010012029c0c492cf021e1abc245867b051646f42b2835d2b6225241bf8157279e12dc869802f0bee076c3eb428b814e19ec004851f06f206249678001091632c40c686af071e09641458695246a36d4274428b814e17ec00487ff06f20624967818f031a043c3578001097e0d7405b80e1048e252416181ef851607ba12cc2590ad90de61bc8009000246f4234437980123e9c7bb82498b822a3c2968378836356d479540b78f5610ac21740a7836202dc0008009068e0a24053813321a611a20d8c001001202dc053813321a60f42053c0b7014e092400083470dde16fc9a793c1094e13842918525091612f422495c2814f1bbc05b8001014e4d3c9e083532abe4f448fb816d0361029e05380b70dde0024000934f23c214a22dfc0b71aba1bba234cfa70b763dda1e8c3d1237a3ddc2dd886687a30024000846905123ddc1e887ad0b7e219a234c0a707a300247c1437f801210bc2dd87aa83df2b1c31b860b08563cd477d81ef1d0106c632984d4816f002400086ef016e55fc91a91bd2bd60a240c6818f068e1c5a05bc6ef1962002400084bf036206140c495f9030e0dfc80e8fdd1df6403c7648e810fe6033c13787310e3a02dca4f843319d240521bfc1b10dde062400494df151e170429787d883631d2c1a386ef19621e4431f8009000206c480e8f351fba0dfc41287790f56194c32f86e486ff371465884bf031a063c77d8e81019e07bc80a81bd292633a4234911a83df03dc21c92f50e361cbc2c687f320361e1476441b18e9600041a387010dde1e4400485bb20023d1c1bf8e0b097e06340c783531e2e18dc0a280f703d207bc996812903621a5c7dc873307a21d249b68eda8e971bbc3c8863f001200043a580a70ea606140c495f9030e05b40b593d1248a1d0c329828f0a3a08ea3a9c74b014e08a400086b30dde1e4400485232abe2b249698325091607a40c6818f0c96194c32e84e30c6e1e949a585bb07b11d2e00485298a5216ec8064717814e3bfc742900d1fce40e44d683791f9210ec3ce902a8ddf002400086ef05120d1c0538f828ddf002437794df151e17042978fa68ddf00247bb46e5a696479ca0546d9a92e05fa039c3ff00e51b560bd8f2a82ff3e0c71a817f1d691b263ac8e348d87122c1f383ed09be191468d4639a086410429f903c8c630e8433f84bc8c5b45ac08f45ff8a7e179631190668b0f161c7fb42598a9e1a5c3d2405980b209622e5c4430c4108ee4cf823b038307047f58fc104e239fa2c3cfef1cfe3fb438f8f30807f038c01f41318b0e04c22e3c11129bd0f661ec817d02fe3a7a1ecce1902f6389201fc03f29f90f4609183d9227108ee11d89e926390ece1bb83d10e960eca2dfd4df0a6a0de22ddc5c129be14bc54741cf882e073a2c3c48b024515b61ca8785279e482c270456ba52a42f41ae41d78222075c55d44e5aa1e3a8a134c48b09c907f613481fc840b3df41028f7e85730ae4116451d806a238c45f431b862a0c6c227405b8a7e016a26ac4e100aa239215ec3bd017e4ff411382bc894f191432484e28933034421c92f487cb0f945864259844a0b2c12c44798b82537c23c8378885710ac2e0446988861382215c3790a76537a1bcc37917690a4e1498d0c879b037c3b143c982fa38ca1dbc53f1ec50ec634d87b885e71c5c2c18752836706cc78d40b5816a3dea165d29721ae0a3a15ec8e311ce258401a41c58d2e0712004c0090de50ae642380950a7e38c40bf8eae8397153c0e54239866e0cb4583422d8ece18c20fec26f1ce9072679b8ecb02f239120d9c17b1d41064e6ec8630824b043c1d84111869a1472064c22711c502d6791817b1d59029e19b82ca80131bd400080c90d2a464c30d86b10d861b04004810f2b35002606480010dea049429084030d821b0c36281110d2a002409182ff0c36513405a957f0d622594216842908a638b4942810f18ca09440cb93fd076e36ac0fe8a572bc636b40538f8f162e23344f38a9108d21e8c6c441538ad63e02088c001016a1bd409286c50d2a048c08841258dea19ec000848b01921a548c986b10262049428f86c30d8a19ec000848b0d2a03248c9861b016a1ac44b2822d1ae650fc087819b08a6198409a942f085503662ce859f15f9032605a80d901921bd417f800903260d5c11c95ef02a61704362852d1efd064e06c80c90dea02d4000957f057204cc362800905fe0d943ad93410a22376c58b863908c214fc0a98f72801300245f740c980021a542458131057a1b741ab86f505fe19ec06c80b500021a5435886c50d86147c23980c905e625940c9959b281a06cc0e48df685e70324239822d1b550af637a82ff01b202d4362851f08e603246ed42b98546) (ReplayFast.packedGroup 6 0x4e477a84c509d620fc76180f108023fdc07483770102354c3f28fc1051e09c444648638576129a42ac1391dea051409484cb20012136a198ec2907f1e447b4478d9fee252c7f6449b936e3b0a1d7c919012d0dde76183cf07e60fb41f38ffd1fda57ec7f7814b06ee10ec26183af0f1a1c8c08a849b107b0aec0004139827239fc0a881a9035e20f476181851e62400406580e101d238fc04b8ff7087251145fa92f51fda103c290871b092e12ac3928ffd02964c8209cc151027120f60058f3101f2054498f8787096e3ff493f8fed031640041ed8e7f035e07340708ff71c7e10e420b853f08c50bbe1779196907704040c2925290730424a94482f80fa2462412c0fb011a542c0bb480d84362322404c8551cbd0afe80b82bf1dad1ffe30b911d0b8e4464ae944838692120a1cfc39f28311fbe1fb8081043657922cac105230d092e2ce859518a100fe125803e894f129c3f947e580a246fa3ecc48b0cf6196a3ebc4571a6211323e9c3570002010c34a89008f73186c39e82728dff0cd437f47ad8a821f443e687bb2212247ca95448382c6120a3d5c6650d0e4aea0f5c52f03d5145619791d50a291e963ad841c8f470a3c0eb410b81fe042a3cec65f09520ba23c2c32d1821036606c88091606167c58240d99602036457f45af8bc2177c2df81c30b5e239c28e8155153d112e115844a886f034421b87d28ef3066c0ce8359018d1dd60028a3e80bf0eb402f476f81ea531a3b3c8d5235200d23b1c30511551d665538aab25d62aca3a9c343298217ec11492cf29f622f403b821118151b6636c82588e9b024c84a43d18a762622003c00707a115ae003856a807f001c01f474b800e1dd23a4c00723e513ee00384fa8b8b001c2e24741800e352a1c5c0070715031600380c48227001c0894717800e27da380c00729f90a1e00382868ddf001c9b54251800e0942127c007049d1bb6003959a82b7001c0ad46e5800e23f236ac0071a451b2e0038c888d87001caa7469d800e1a7235cc0071a251a9600389488cc3001c426465d800e518211ac0070469196e00388c48cab001c867464f800e446a323c00726c10b7e00382de8c63001c454408f800e023a13bc00704ed188e00394128213001c08445f7800e50aa26dc00709b517c600392a2820b001c08245e5800e223a2f1c0072395176e0038ada894b001c2524385800e0e1207fc00701fd174600390f08b93001c85e45c7800e178a2dfc0070cc1058607a82af02c116ee19a86b88adb0d3c4b6454f8bd217c44dc454d8d0e2662168c61b05a114de9e695f28a5331548868c2089834ba4900447788ee11ae34484408263192c329813123710b5e0b282d688831804acc4413869a26120a9c00704d602d40a9803f0c4606ca1eed12113290e9e301860f13950a361468b0e845f0cac117420b80ee082a180c53323350b5e19784c084ff1a542204027805a009a09ec13f027909b61f986c284270cbc13f404b8c0e012a0bcc5eb0601043e6dd819e804f009c498405f8a6e34a2025c34b21bd001e2df863f021e001c2e381cd0a52001c9ff85c6800f043c2df80070dea2d9432e874105d64f042dd4007821e001c2ed85c904b611ac8c086f50ba2193c2a6854f0dc2233c3768c0517fe382c707826d0b2e14bc6734007821e16fc32785d105ae460400393670ada06a2003c007007a193c2e8865b0cba191c37093e904261bb47058d991abe383c6958dc507ba0e9c20980d302f2052429a85331b06017c6d9804b0e0a452c38d873128861fcc6a389131ae10b5e32785d10a9a153c44d846b23021bd437088cf05ae1bb46028bff09d61824707826d2102165c67345d997de0dc41398a688b8f1bd46cf45bf940a367a2ddc74d000e0e246e28de307c9084e109896e8aa7062c93f42d78a9a153c2d488cf27ba3012109c0070712193c32d86550a9a191c10982d70aa515b648686e88aa314cc29a88f48937126c08b447d80d6019423e41218046019c0904539ab721a7a294c007071217642e48d7889ef394c3b78ed887530ea4608429fa65a0a7c0f444e58e621632253d2c51c2511e660284f314ed1126257850688571a9427b43d99b223e321e8c659020e553a004c009071f1b4c50e437f948213cc51a437987ce2b1215ec00102e509667c186d51d6909262768bd4847730146508caa836706cc7ae41cb8396294211bc00d000907f66a68f7c836306c47c141ef8c8a14e20f6c8d10c61072e0b28a8283770f643f7416191c20c9a088c1fd0aa102de2f2905c814f425c0dd400185fe0002004c4e51ed5000600480a703de455400095eb021e17ec35780b706f21e4440d8249030a061c25384e10d9605841e1889304b214840f69361046e3f140888e8104e22aea0b0c0010012029c2fd80b706f2206c124818509c2129c0c381ef02c257ac8aa810f19621e4435785ef11260f1c34b959b03964d3c86c823a8493000400480a70bf602dc1bc881b03de058431f8cb10f2257ac458810f0d5e0dfca0581330346129c270943f0d960af412384290fb24b6c12482c38a7e405212cd0430b76403a05bc0010012029c2fd81ef22aa57ac35784bf0916147c33d87ff06f21e4405b84330aca058412c8185030e550c44981ed046e3b247218efb128a3a0211bc5bb0c6e410c11b94b90b8d09660b0863f1962)) (q (ReplayFast.packedGroup 6 0xa74ae587f90ed2117c1888b8a817f02fc08c80f5005e186c3588153154a2e5c4c38607053a060ca2686950e7a17c4245834916f20aac14f832d173a189a0c1c005172a13cc2958ff9269e3e820a9c509023217ac2328153030619cc555898d2a561fe43b4845f06222dfa0c1c4650bd62ab45e6952b09e655e20a9c315017e046407a861b08661ac425f944d0d2a1cf42f8848b06920aac15882b3053e060c2ce860102a62ab45c0898f053a0cb4313418388ca17ac4ca8759170e0cb40c1415387fa11942f5859d14ce1fec3fc90e30f2e11ac20c83ab0712283c2b94119805e2e7c6028be102322f4c13984f323c614ac8ee41198a1202fc46580f50c361ac434a85f1091623cc15985fb0b8e08ac2d740bf8a4200be284861b0d62100c05f84e90416141c1398249005e30145e28bd304762f8429595f520ca3fe4a7686c506d240ca017c509017e13a4139861b093e1ac405981191112117c01793d72a22362c16f402f841603d4284811925d217e401780bf0d62186c201849f09d209cc059888924021b1425893cb05e209240cb825108520bb471680070756054c4c58995133219a423b419785e209540e3819718f6211c14e935e832f26544cc89930d12225a08cc509041602fc274827301661ac430d84030492141c07a802f0bf2127c22f8345096206cc08c94050dda0d240cb829d076e055c0c782012366115c22c83ab0fa90ede2288f5d076e36ac21494ef131a14ac4c741198d62194c36d938b05d213ec9eb81cd02321b0c0ce41b381661ac40d7845126be0a740d986db06c906ce07a86ed0bee06cc100424981ea2b4c9ed8235068a4e2c2fb82e4841713a401780bf00020bfc0df8005131626544b68971131a26642ce829d09de0bdc7eb901903871d6c84141bf8002265a0a0c005024f0bfc0008273131e25c44c689990a5613cc33b402f8a12147c284861b093e0a8c1058693005e44d4a5b83571a2202fc2fc86b10806171c458844b025e049c124869f0c562f1a093c5f90806171c225812f05fe06fc4588507024e4d7c14e8fd70b0e1702097c757068a1792093c1bf0bf2100c2e3844b0a0e127c093807b035e3e82093cff901de0ee42b885f90806171c24f95d301023f3c0a0812f1e22049c3998751053a4bb20dfc8b117122ad46028be1178a2f4c29594f30ed60c444cb402f8a1248d405f861b0bf21ac420185c7006600bc0e1851f0d621a4c36084950b7d02fe30d85090bf21ac420185c7037e02fa315caa9178a55dc58640bf89d202fc45844e98a3e142205fd44d0692186c39e8403017e46cc22b84590756065c3158997132a266414e84e88c571f545c48c0517c218ac5e247d5853a1f545c58be311ae2f1a3eac4e9170e2f0c5ef862b865a56e4aa887cb0a8d13a62ce846b0faa18aa0cbcab515462adc5598aad12da2aa43a7832d2aa2203a064c96d130a2664abb8970817f186c3588403062a1a54a2680bf032e20bc22280c909d120be18a861b0e7a1a5435884031a7a20bc0008971132e25b44c29577133120be06487948fbf13ac317477b865e0cec4c24249ab7209245f745098ef6168c60385090b462e242d187df069608845f08c050cca21e44cb47df8b462ad23bdc6f526c5189e1b7877b0eee1eec3b4886f0c4d082e10582a88f2b03d447885be8f1b17f411385c6862b013c02a831521fe11f2305c46507fa34e2064c5fd0b8e08ac06445a38b461bd48de82728b2b14ac62145898bea4f2a2c3c52b05191376adc84dc8a130d5c3ef44b1a0e6108c71644ad8bd6181c14e84ac89371e5466f4401945600044c1415ba4fe056c27143af8d2a501447995b106b50e7e2e0907486ef080c103862685a7447495084b1193d0a7e2b2911d25420ac490d4271868253042fd950b2a1a46bc1c241398b2a1364934412d8552016e7b4805b035104ae9ae92f480b7016c7b440a38846148204bc2d30b7d016e02d9000810b00044b6405b82723bd441f805b1ffa057c0428f3101ee025c73f804f01b6006c48580811fee3fbc1f784cb1fda50f43c087350259025e0428f3100b63ff40af81391dea20fc05184bf09963fbc02a83e91216518c28480cb04e614ac2988589095e025a051c0af010a016c7fe80a307e60fbc1f48586814704e477a80851e62016c7fe815f107e028c040949301963fdc21c92f50e361cbc3f9849a8147021409c8ef51e6203dc02a80651fde10ec051873110aa22247ee40a38e3a1e3ca21941707c21e3471f408580b63ff442681871cfe02147fb84390c16016c7fe815f02723bd441f814301e235047f7805507d2242ca318e3f28861c6c392872f025222ec25f8fdd260a4b9c24b9464810b06247f581871cfe016c7fe815f107e03a41f98d5301023f041478271110d016e09c8ef5098a0ebc7988187031239fc02d815702ba3b0c3f984010e5a1cc47fb870f0e3a02144178e3e810b3b0c7f58ef5107e02140669443115a0e7c21982611f8201d420780a3053e000202dccb10c7e0ebc79881391dea13140a38049107e0ddc09581af281652ec0e680cb1c7e125c7fb803700b50ebe09c8ef5098a219c7fb81391dea03dc2c6872d0e4603a40b184eb196207341d78ec3266251d4afd4867898a14fc67f412b80c204e477a84c5028e0ddc09587350f2607348b6801286ef06247f581871cfe) (ReplayFast.packedGroup 6 0x1d9a168c02105a10586010816086a3008438141ed804207b218bc0210a3905d601081748467008411943158042107a152c02105490b7e010850c850f00846ff4285804237ca131c0210731092601086d48443008435c41e780420e720efc02103cd004601080108387008448341b7804223ca0ccc02111e10506010940a8137008404d412f804223ba096c02111c504860108384812b008446f40818042236a03dc02111a901ae01088d280d300844684035804200d2033c0210101019601084b7023a34ca02ace970a320ff45ca4053948201945198067146a13bc240868b00aa290c51c8053145e476c2328a3b2ac21f3c2a34053947201a402a8a430bf21a4c520861b0d62191c3278a1100a628b4abb812f143901a652080651466019c51a84ef000a186c3588a3d0b3a1d3c40b87bb14ce28bc323864f14221c1c1ad829d207e070c7f440679482019451980551486186c358944d1472019c51e859d0d121d3c40b87e70f7617ec2208a67075628bc71690ff08e20a1a033c6950786563400d8e2d2ae2050485140658042290402a8a430cf6019451c8067146a51343ec848b069219544ae83ab078628f423587e90dfa4a4c50e8271075d019e02a8a43146e19cc28f8a2e80cb01545218a37148246f428f8a35145e19cc51c40558d6a290c353885910ba186c6728a3d1482013e33285e90d6e209c3d488290f761f9c2a586010b3a22bc8a386892a0e54f402783770c4a05341fc94a30f921c2c13181b703bd013e300859d08824ea431240458dea009601282a306920d5c1ac86150d26000435880210bf60d143ab812f008a014ca42804f11d5014e010840321761e34027d135089501165538b7b053a0cb41b787770ed20c445d5402580021ac40118025005e013cabf800500862ea45da8b7b09e616741968345008a40d2027c04f004901463c88cb10b61013e01180010d620d14022802f176a2a9c5bd859d053a0cb47c0934f1fc9011607a85a90982011492781d9096e41c49c5807b0bed01162d484c1250100960178bb0804715dc000402180d60144027805500ce21140228021089e009402980230a1e18fc021809506a20cb411088d91b7a2192029c02100a6013c02a8045089e246c16f8021009e0154022844f11ea18fc4284053809e0154022844f00a624240278055008a113c01082df00ca00840344065804241aa029c12112a62114010804300a60192090d0f91066442409095f31251048629e806580422114033806b0086143c03240258042211402188cb004a013c02a8045089e008409088f508c218fc6864121809e0154022844f024214ac29888f8824300840028069809e0154022844f0c7e0d42032c04500aa013c028846104922022012c04f00aa01142278025116d014e0278055008a113c01082df123614c44844025808a015402786f10e4d008e02a8045009e113c39388b6804318fc022884500ce019402a80230042013c028806900d600946888d7b00a605dc0cd887710f621c443588610b3a05946f4828480a7009431f804f00a236f442f40258de6011402a802300420094027805306361f9400687271205014e31f8121108a019c032806900d6014c64082588243014c090806700d21d8a090c045108a01540118021004a013c000831b0e4e2192029c0550046014498884e0808b019c03281af008a11f418b8023004253840b88120808b019c032806900d604b402288771902014a022c12d008a008c010817700a70c5c9e1404580ca01ac23d812d062a0c5c22c884500ce014c027806910fa21fc43085e90c060cd402281991532215a096c47d00ca01ac23d812d0c36193a096c3172a160194035847b0de22114359847d000221dc323812c862f019c0328055009e01a403583b708f611f420183b92bc2115c64083170552525c68143b9a35e0ede31f83b68243211401093f90a3e04821dbc04f00a2066c42f412d825a215a1a8c05500a23e5c7738fa110a2462a16fc8450aa2010e0218a3882430484375429f86860c9214cd0651806415a142c04f00aa113c432424990b64132110c06700ca01a40358d7b0a5a0924494892f08c2167411042499a222482110c055009e413c21d8e8c8417089412b825d050200fa0d9c69109e6017a096c06500d2098414e812c832f1814ae6418387fe18d4320852d0a2905be29690ee82a741341e5905a817b1a4ca7940bb820e37bc0b7401ba5420fdc88e820f0d2e185caa681532b6e0554040801b089e02ec05e88a68037054cadb8155254251b434b86172a9a0fdc88e820f010211c400d929f26de34ec33f8409081616fc0828795006a0ad42b24153a542122ca36848b09261924950911d0d2e185caa68141089a4a143ee85cd11aa06e42b7951e8283195c32492a1223a185ca8f8acd080617d422b85c7050a1ffa093ca0b06760cb462b41199fea3fec29f8ffe81931b1405940bfa0e61f5a017c61b0d6200bcad0957f06b21a4c05f80050a12030411286470bf64a5414c840b213e049c1a28dc2817f2fb401780c12afe1ac46028bd317c202fc3238b9e817f13cc29591e30f8244cc3d887cb2b064bfa017c02f0002265c01780010c36032439e8140805f046401780bf0f722e645578b8313222f6c2f58607065a08841a840bf8a12046401780bf156e2e845f189990c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2a0b0ce491d9e15846e9841702c23cec2c0810882c32a24990413180022962095c3f508e2019a064c211012901ce21d812a80db28e4020c0412afe2aba020cbed13220104036833b00e60ddc5c14073865226440009593189501b64c88001008201b4022869517060ddc318835717e2122c0b08bdb0bd22efc0b1807280db0a245c1404193220104036876d0f7622c40178bad0f7e15f2036c31117b501065f88509132217a419a891513220cd400086950d621fd42f88bbf0cde2eb44a38bda8033103c292898902ea103c0ee81b508e6264400c91db131606d44c48175019207744c8840f08e60064368816f132200642cf86050cce156c0e3951b0ff61ea440086fb113e0e24036867b0d2a1f6424591b90262138c69b927f008232da036c4eb095e18bc2a082f10a5a0b9422b4019932201b433989910a5a17ac14d88491096277c6f8895d2afe25b430580188537264430283c30fa212544c8406d881e56344c883fb0c0a2ef44f5867b0be634943e888170dc625744ed87d92afe25b43df87f90f2e01b41c4957b0ace1e242c9813108ae1f7a0dac1dd019226241fd860502ea103c2398991036a27f469287d1092a27ba0dac9910d5e18142f58555036a1e643dd8475032e1894a9583d113b20a6c4fc896d035218542fd8225017636aa0dac9910f8615542a48853109e17ac4ae83d10fee0f74abf896d13de06d4296801887bb27948f189ee87a318142f5840f032e1894a95829b13f225b430a83590bf6538a0eec0c9131205d41e88a0d132207741ee89d9081627f423a87990fa24222205c3fb0c0a349441b854d22790f76379881287a30324652898913220f444c489912a361fdc0d5859b13390f4663a89fe81931b140ba840f08e6358c064899086db058c18542f585ea0db21ddc52b138505d622e89888097180c0258985069a44c44c880af8a5e263a025c04b221202bc4c487fd131d02be057896d00961be41dd83dd06922574a8587c512e205d499e899a877702bc4b6849f03be2572025c04b12da02be2a691428097012c24f822907761fe43cd83d10d1a26544ae860306a6077c4c7898907fe14ec21e843f075602bc9c782950b261afa1e8c6b30c0643ac367834912ba1f144c7853b1312191c8738175053626f4314404b80960f420eecbef0a6a2732025c49f0eaa104c4ae840b130a44740ef81dd009625b21ddc4b108260eec4cc43d1931e0f442098a9a89632574301898f1c52263422c898f0fc615348a1961d12da26240ef80c10b2226542bc844e893f2634aaa898e82df25744f185eb07f6118424f86930c2a24b4273896d134a54ac69c87f90c7a44240b789da893f27844f1860513ca167423085eb0c4a200437d89db092b14b42a244898e12203c350448780364e8a23ec1a3033a036c063446b891e0adc2df445f93320bdc4b8430b86160d0c22f800124f61a0495e445f92b20d5c4ce441980022672185c343083200044cb955f083200044b6834f08320004162851f1322117c41b87bb0616261a22fc00f131d106636686f325790b161628bc4875b09c41e542c58a42103c16240998496026466e424b8a5e28e20a9c41914e50076235847d003a092c61d815309e6315a0a9cc53000a30ec45c815284970074243415394a61424612401d88fa12240a9829108ca007461c853114a200944d5401d8496122423e8153052217ac2078359125a0a8c3428b870c02167431287fb21c6007454342918b2a30da125c47d0912293c52486731495054e244847d081e127c608847302a61a4c4968a510496416c27984951865092e23e8489081e127c608847302a61a4c496845e82a72e1c0a98c051872308c14885ab209a164c125922123d1054e5bf8b8709e6416c0a98005075a308224fc02f08fa1224525849594a2293c3398a48891355fc5164487aafe11ac529447dab3a11de1398a3888d71ad437a93631459117e0028a4e88af25e417b89ee8007176426e8002889b3c840bd8ea688170eec8908a0283e307c484f822504ae3e44675876e87fb03d418181d90ad2086412a42238456102c2e340d9853a036210fc07b2b6105e65de8507197e13b440340198bd61194a9587f922120a7430383fd02f2456428c821f0446121c244801888970bdc5ab42bf857e40ca20fcf711ede14fc7b943e5999633bc2958cd4858b0b1420f898b000229bc1f282ff00022efc0d480b32bde0cdc511441f858a2e4c4c585f90d5e107c1a28bbf0de609c4225861d044a4a542ed9415080a101c6e093c9033207441db84570d2a1a4c00285a9195a11345b2894321a5115e07a86af0dda03fc4b28b6505bd112e379827108ae2ef42258b7d065a0d2c25d831088972efc379844b1779115e3798271177e2ef414e844b957e0cb40b28441089600bc565444d9f463e04196869e889706a40b99290888311842d2852d22c9107e5df80b317950b1636686f325362f1c5de86870d9a1bcc5df86030a5e254441a875f0f52107c4bb96150b26167c4ea867921d24abc0e382c51345107e000912a883300041c643cb8de64a6a1e1c3fd08ca34921dcd50b171909c607a950b25360d5c138401b8786006a1dbc06b0bc50ebe3d486a8873b478c8ff906e81770bfc96f83450a3e1c0412d4021804202ea1ccc0210f290e1601087ee86ef00843e9436f8042) (ReplayFast.packedGroup 6 0x184009903700163bfc0088ecf01e22552030c013206e002c77f80111d9e03c40a1806107be0f6c1f180e7206240a481d86d906a2403409487330e5a1d9439180772356384c27c82fa80ef108ca0e401380163bfc0088ecf01e2050c03b80131e76026c7c1807f022a389c6eb407fa072002c77f8f8302be004476787210e5601fc3f9409b80163bfc81c807700223b3c7c1815f0136000403f8d6a8137057c0058eff207201dc0088ecf0576129c03fc4bf099640ac1f4850e802740e403b801320620044767800b1dfe01fc7c1815f030e3a140688d4120560fa404d8001057651ec253409b80223b3c0058eff002640c403f90391f06061c74280d11a8240ac1f4815f1ad901fe7c194472072004c818800b1dfe00447678e8501a2350421c902b1f06057c3a38e49288605bc38c84ab0e1e503c8144077892e004c0058eff00223b3c03b83ef07d240ac03f825f0fe501fe814903100163bfc398878f287a40e203bc49728de3e0a031c3d3086d004ea498f8280233e0c0318f830026004479d80cb01b63a1403b903700163bfc07b90390d0610e4441858c80ef004c03c89b6802735447c1401181f63e0c008931f206e004c13980178a7e40e2009cf8301f64c7c00586831f06055c0d380db1d0a52ec25b9029191e39240058eff01f64c7c81b8147092e01fc81c40119f0606a47c180130022005ca5d80771c92125c0058eff206e051c81484bf030e40e4742806300ff033429f8439039d01de07d95f9258206244124013802240a400b903707b6002c77f8147097e3cec07b858d0e6a1e4c0098017206e40e47c1853f00c5005e257801680c707348184017802240a425f8f8302ae002c77f94bb1e7603dc00b807f07d20fcc8159031207250f43c0873502520514182900c802f005c7c140119f06004425983ef002f055c28840119f06002c77f9037207213841bd92dd08da40c44338f3a80173e0c81c8063206201dc00584390aa63a12005c07724fe374c03b800b1e7603e4008903700c640c41ef90390a7e005c25f818b1d0a034497a871b0efe1edc3c38831279e12dc24b902909fa512c0a6902b201a0b3c26d4077802240dc031903107be40e429f8ecf029601dc04d8e8501a210e404f818500023cec15d80f308c64bd4207871b0e4a4a6c2938116813701dc7678dd30c46026a04fc0771d9e05440d280e10137375c0dc40778022005c25f903700c640c41ef90390a7e3b3c41d8f3b01e61ed464a849700ee39242169453013e257203bc011002e12fc81b806320620f7c81c853f1d9e20ec79d80f30f6a325424b814b0072035404d944f081e514c815804d013e01dc806817502c20ec47d9932b2075027e81c8063206240ac21a818b089e262204dc83b1e76021c00b8ecf01e61c443868737013606340b390272bd634ba04dc011206e018c81883df002e12fc81c853f1d9e052c3db850110763cec392954100ee1c52031c017002240dc074809b1e7602c493981350f0e3b3c039814b01e62efc08181150e4a018c04f8e4882070004953852281930fb4a3840b1839a005c24b809b1e76004481b8ecf04da052c07980b1022a264439280c881af11148154063a072062c03140c981363cec0a8903922e224640c58e4900c7018c74240b19232375a04dc0e90b31005e96387b31e76004481b903903163a149eb8ecf002e40c407480730136375c000842901ea12d204dcecf01e640dc0a58089022a1c8439b81da80e751d464a406381121c6c39c94430a5a05a200bc53f04e500460a8813b00c6004409a91708023018c1f988f710763cec09d84d909ae12fc0a89039026e062c0c68e85204e081c008931f1d9d0046742808901d20fcc815810d0022016c13780cf0162005c38d83d70e4a40ec1a88385042a403400093fb1f65004681582170022364c6ce80c927a640ec7e491ab1629005e01c8e85011207cc026919700e61c6c00b87050292403410d8217041a40ec08881e11f91018e41d8f3b0276135c81584bf207240c41e98063031604d474280d1282e1c7c039871920520dd4387931f269612ac7678e4916ce0e8a031d0390276135c8159031086a0f4c41d804d09b212fc0a88dd3230e04e493f810301ea3b3c01c81dd18d2016c06b81f920520f843c081ad201a026c0a4806283f30fbc252851083bb40e481395eb064225ec6aa9447089d04ee0a8813b24d21ecc79d81dd1c92021c07c8ecf1bae03bc81c818b1d0a03340fc4207a07210cc21d8ccd205507e64c8898d0a6214ac17741dd81c205440d741db82d22644295898c813740340fc8203040e07fc0b08fc91fce40ec7d9809b205106e641d8f3a80ef4b9403b90a082c340340ff81611f6506d6035956482c340346e981f90406081c7e48fe720761b2c018816082eb3b3c01d81c7201a46ac17281ff27f62104928416f87d251ba0b0c391266a1b2c159811d05d1039e1ea83db20560dec814409b8ac20e241088dd301ce004481b809b1d9e32540b0900d02ba20348158581020a3bfc263886305f9026e008903701ce08440ab80f901f633b404d8eff1e764eac815903104f6131c38f8e8482c3004481b814d05e20f6c0778029006206e413e83890422374c76782df192a076c12182350aaa39240b0903102de103c2c7416f872e1e0c3b987110e522cfc08a8e850002)) (q (ReplayFast.packedGroup 6 0x7460ef899480eb0aec0d68001130a0aec0d68001039e18444b6860f1322263c4c68989073a078c4c3405d857606b40008991039e076c02e84f31319017615d81ad0002073c4c881db2b72164c02e8075170e16744d4407580ea06b4185816b02da0aec00081cf1322076c27581d1077a00d42c989950b2e264c0e990e883b71a1c836880f131e06ac4a841d18002117c17f8991015e074203ac2c5035a0c2c0b582bb0002117c17f8991039e1a1c4e286cf106a1ea483684eb00ea0aec0d68001138a0c2c22f82ff03a313840c28f7280eb19ec86a91b90a3e4f3c85a8075083d017615d81ad0002117c0e786870d5e4a8434b89c50d9e20d43d4906d0d4213ac02e830b058a19ec24585bf09be0f04142405da5420aec0d680011346147c02e41cf857610640d641b9857606b40008990835b257415d82ff03520bdc19b95f0834f1bcc00541938326170417f895d03520cdcaf7839e834b0bfc2e08f728033064400c8972832700044c74191803226ea0c5c69100bd05d630e9289003d05be35d86bd0c6618d42dc85570625007600e8aa282d30ac4a6181d105ce08343b741618bda27ea0afc00108bd05764c48045176504961b18f7281cf066c4ae409781ea025a05ac205016a04940bd8f250a7e3c9a070c0e702ba42cc070415d81ce05666c8861d0e0d039e2eb858b0d8a08140ac832301c2434418f8363056e107c0b880e7011a0ae20acc14b0b1504ee2c581fd032614fc09d414b8dba1bca0a4c1971632577a0a3c00d0a0d0516aa387ce8287167c33390db12d615d440882ab038e1e9ca9a82ec827708141e48f26826f09ac21480b4826b0efc4c84129936200644f640ed8a620eea007cbf717d2003c5fe80ed17f628ec0298baf132600041388b8508822f72076c00f17fa45dc059400f97d2264c09481ab147600040078349069a0d3c5c28ab129a655745ee834102c614bc0768bfa801f003c5ee41299476180c094883317ba25445fc4129a2120004410925d17f61f2c5ee852f03d62e8c5c28b9b0a3e54342508bc0824b3ac429f8eae822f548c08c4115892e0c2a088c2171299017602e8996807b0c0c0f3924e8077104c4ce40398ada267201bc037007200f470e828b085a04444748039007600f475d80371c3a0a2c6b089391296257c76a83f10ac6085422e94290b5a23ec30b8250822300dc01c803d1c3a00ec1218eba807b00ec01b81151c72044417082d5022e00f48f8929b1266157449f4111807600dc08a8e39022e044445082410ec2002a08ac115022e04444c88243024a091c005412586520b9c15788dd066a4a6c49f4117807600f408a82db1f6a12dc4584111822a00ec01e8bef06e22efc08884b71f69044608882e127fe25a2088c0370076016c71c81111c8504564c880011471044617083690015040e29684610a8903e6000897081e3406c161901c81b327e49938c048147340c9d080e906ae028c36d869301e203644ba925e81b344dc51f85a90016016c1b480d9203d03c611480a31a0603a436d83571b8e25a44ba9349060a2b342c58a388147340c37080a30de903a6a81924481cf42bc8fc80fd064103867c38c6b1f11035e06b8c870a5631f206bc5310a5a32f206ac8252bf103460cf895c819f1a3c242922f10421af42da85b72431012e02590e526e50336017895c8193010451c40b1889a3de2053d29b014d0046324801080a700bc02940a38d660492020c04104e5027e359846a813706448f2408b8bbe088203fc33b067901de0ac830680e7196412740618c96207202ec019130d01260cc83990be20e2c0964017998a2a02009c64d0cae138a008c651091617da005cf83002e012474280cf1fce033472480d12062032c009800b1dfe0044767868304862d9403991ab094d012600b805d0196004c81b800b1dfe00446e980490cba022ca1f8f3b20721a0c21494572062325429f83828093005c009800b1dfe00447678e4901aa40c434181a9030e3cec6eb8d6b092e028c64a4017802640dc03b8049002e40c2024c0491d0a01dc009903700163bfc0088ecf01e2050c030807f20561a0c2c68f830e5a1cc439a80e900e60de439187931ad6129c724809b09fe0aec3a282f900024284806407f80923a14009903700163bfc0088ecf07aa221481c406180923a14009903700163bfc0088ecf0866018403f84d3205501fe21980491d0a004c81b800b1dfe004476780f107ce1a0c2c687310e3a510c48c8e4880c301dc009903700223b3c0058eff09e213d40308d6a809301dc0099037207214fc8188049079e0f5406b88148093004c81b8077207214fc81880df1f06002c3418eff00223b3c0a180390092027c24b8c9507da108c064807f102a514c1ba86f708661e2c815409f802640dc03b90390a7e40c404f8a8b1f06002c34180b108661114223902b09c203841da83e10ae240a421180be81c3004c0058683206e3bfc0088ecf01e21152058c0111d9e002c77f915d261a3cec6eb8d6a813f004c81b8077207214fc81880df1f06002c3418eff00223b3c0788143007201242c6872d0e621c8c04d914b00fe40a464a909b107a045203fc3ed00fd026e009903700163bfc0088ecf01e2050c27a8061022901fe0f9816102ba019a03bc01300161a0c4c88013206e002c77f80111d9e03c403093e11322) (ReplayFast.packedGroup 6 0xf2c4c6868b003e263c0108033137e275c4ea86470d52228c2ba896d102e1eec13240338012263424286ab0d1600644b88345132200cc0a180cd139500ce06689c680430f2c28f834501ea17ec357924f06060764a0a95af073608642b4822504562b4c34985f7050d007e00c897101ea264400485fb003e2ef44f686d10dc605144f5401f8a621a2c36b926b21de017c4eb87c11402185405e4009803e002407c801900e900264ae80090cbe194c32585fb006605cc88294b5020e0c7438b82290042023412d8035226e1b94a26875b078e16f201ac0090c9600cca598172806706a400f80090c96194c32f8033009209ac95285fb0d5e022c11482b7056a0c8c2de814b0b92023c1c080348117007c02481a9148208e400c8f1f00e3287c0b28a2680931b14024806d068601c4059801680e306a47954049868606a41af83d880671abc0ad400980e21b1403880330fb2007c34a8049024600040d4808b24e2482492580090bf605cca5a91370452491415481212182095a045c07100661f6400f86950092048c00081a900da17ec357809108b2022c30d8223014604dc29040a3a96a05c408084d4812306a42fd80e1016a1ba43608173296a0482045c1a908b211cc09b8173226e08a492293410dba17140514071809200cc00f800103521f6434a806d20ee4784038808b0b16200c5099341014d022e938920924960aa44b440718092007c01995eb0d2a41dc3ec8123000206a4036834324ae01c400680171e5501c68d08a130b1501264ae801f12e20064019957f12da30140af836b13560d0c023c357248900ce023801f0065011e00f8001003e06a401fc2ff0de611a2019c97100322662015c343248a0b14241802784520a7a00fc3cb0066007c1a280f50bf61abc13886950cb61f640b9802b09261244013812d0a421a74097948300d61982019c01f0ca60acc15882af079628e4019803f0dd206a40ac8a31146e14b47c4403f803e0acc15882af079600cc0b981a9068a17ec357835b216622cc208820b076e0e0416a8789081a02441354033a89a087c1ad4027868a1abc32884930916124401580350152148200fc6af0bf600cc00f85c7044e08ac09683ad25360d1407a86f300821a5492a865b0dda0124159803f004e1e4492f818d04fe4b8418b837b2622030c9a5806f040206ec01ec15d007a07241b48046807b118422d8b9e804f00fc2fd80330d5e007c2e38227045604b407a929b0de6196c15983ad0d2a1bb4045802727f20dba013c033003e4a541d685fb0d5e171c113822b025a4a6c379869501ea196c376803f011609441a282b3120a012402093ef1426066c0998027007a0b9405a92df25ca49c428f8700807b0d1407a86af059e17dc257851f040a1e146d5402794264a549f785fb0d5e0d1407a896d007a0b3c2fb84b7095e009c9be841f1a6a036408b403d8bf60d140f886af05ca4ba426092df007a1c0406c851f0a2201c408c408ba5360d1435786c704aa25943c4403f8bf600cc357801f0b8e08ac113812d252a03d494d86f30cb60acc48283ad0d2a1bb40208345007e508c11a875b269e527484183fd05ca17dc257851f011611cc09d8135025203640ae852d20bd007e00f803325360d14379861b08221b740588d03292a4fbc0ea81a3033e054465881408163186c9a7819f27de03740ba401f875a00cc94d834501ea17ec35785ef0de6186c02084110d2a185436e8839003e340c1fe875b26824d3c6fe80c50a42122c2f887410f1202c41d4822c80670eb40198695079502561a286530a421dc42ea85e10bf61abc17480bb25d2085c9a4942903dd00ce2ea85e125360d1407a85fb0d5e1bb40198091080e370412e852103b2122c2f887410f12259465893c1285212f2019c5fb01ea175435786ed068a00ac2f0929b009204b4204837d080a0e042df85211b860b343c482d51a360754030850500ce00cc6e0809512c900ce94d83450d4a0394121943f0de61144149815c805700cc01580488323064460241b986b21874a7141ad868a32c49a782a516ca055c100415581c2114a058c0b11802305a057c1550ddd0096001802504750176200805d00eb00044cc405d85fe06a43698f6a807714b465f4019835a00ec01782bb0002262401d81ad0082006417b82bb00020bfc057807520de14c4408910900ba00ec0d680410576000417b82ff015e01d483788190df61b8c4f640af808255fc057852d131d02be4b68433132e118414e901326823f6203ac1ad057600044c6405d87fe55b41b693be8033017415d81ad000206e44d48019131a41bc40c86fb00ea1b8c4d04075835a00bc01d401980ba0aec0d68001135206e401d8019005e268200cd57f1546000421980190a3e269c84689a280bb0aec0d680011322017403a81ad007656e419582f7055a1ab415d80010cd655dc4b6957f000a26343458481082a122202ec05d00eb0aec0df81ac80bb00ec0d6802f065619ac15682f7057606b4000803b2aee25b4abf898d20de20443ae82c7101e1ebc279868b01da0174242819280bb256c267403b857606b40008991039e02bc15d81ad0002073c4c8868700ba585440781ab00760c248a1896d0b36117c335846722a201d40e88988807700ec05792b080bb073c11782bb035a00040e7805d0c1218444b68075074e))) (q (q (ReplayFast.packedGroup 6 0x641e58970804b00744cc4021803a26440018009004200944c6802706520d144b8801913de26ec4d5848523c608243e38a0d22be500c4b680290321009e2fd8003004219f40018025003a00244c685fb004e00ac016896d082206e4496809527ae421a016c003003a26440178191026a04a427987bd090a1eb44e5402b801200744c68991071a00bc076402986b20304068402792e200644d5832b00b9009608a85208043257400ec009008600240108345253600940139369052e112400e89650bde00ac01486a305bd00ae2f783450bf61abc019401d8042000c0138009052e4da400e86af287e4c6c056802901ea066c4ee80ae804f009400e8003004e00b4015943f033e35bc0d0402b8042000c2908031005601e4016802500060084290929b068a17ec35789650bde0ae41f692fd00671b0c0978175079500ae0168027004a008494d8345006625942f782b90796000c29083450bf60a8c20e83fd005604ba019c02100061484018c11d005a009c012801d00124f5c599402d804e009400e8003004214841a280090bf61abc6588791006200b40ab811d21a606bc68180db0d862dc2018d43f2a8611bc0a0402d8006007401083451962009c012852101ea17ec1e581bd05460ff4015802d00c212f4174848d16ca04ba016ccb100060d1407a80090d5e0e94a14837b005a17bc20893990fda11f4329874a805700c46fe92fc804f000c01083450a42009c32f84a90fda00841a280030a42009c254848d091e1944012929b01ea17ec357802b12ca04bc37682810f4a0ae2015c00300421484013848f00120d143ce959f004a0074a1f821c804f009400e8003004214841a280f50d5e009c32982b3005600cc49d80351072252c05a4035a5360d142fd89650bde04bc68782b88067194c94d8345001217ec357874127ae082c1ae86dd000e066ca1f813b0f4a1b1a015c0270ca600841a286af00564ffc0ab90d30d8d00ae00180210a420d143c8925f26fa00740c48cb125361abc49d82e501720e94a14802d28aa06ec1e581bd0dba4e6411a803c804f008494d80f50d5e16fc36d83ca804b0eb4010401d80420eb4010801d079600243ba401d82e606a40108345001200745208f25004a3c7a00ec1a900420d1400481cb003a29ec7d08f7f004b13cc1968a48803b072c0d480030012005c012801d09e63e8200ecb95095a00740b28a70804b00840b981a9000617ec1a295c90a424a6c012853f0056009c4b2813b023a11cc10f87a506b601dc1b24027800617ec1a286af011e4fe405692df01c636aa012c173035217ec1a295c90a421abc0fe8f7d287e0cb40bd8a471d5e186c111811d27f20b42010c00103520084012802704723e943628f7c804f00240008025004e29cc0b981a91bbe00140198f1d006a29e42958d74806b002400c84b8806700240008025004e29cc0028016804f00040b981a91e4e072c00c8070804b008400081a9000600241a180251f423dfc14b84491d62211c0bd931b1e4d009600187530d8214841a194c1035200242fd86af14e6009430d82230b9203a4034807b0db6048415b81050215009617f8a73071e0b040028f70804300040d480030bf613ac010822906861d4ca60802502c6009c19182b705fe052c2e4807b071e11cc20f40258006000401087530d8213ac0128033006a0d240048153035217ec17f850b034a052c2b58f731dce0fe414694df0992198a01ac1a9068600240a98f7f1f120bfc0924033868653043a981a90bf60484074802b8c3611cc0704025835200240138f27027e0bfc76f8f1d098a0a32010c001035200240b980331a3a08e478f40038012000c0108345068600040d481730056009468e80338002072c00c84f3144900ae010834300060d1400081730352002452680c902a63c9a012c001004a064c5134025800200942958a7900322892012cb731f4100860018025035200041e58003004a06a4000929b0f2232c4004851f0a0e22c401082710b6600ac0198c0517c200d41968291185a30dc2a18b4b0cd21f3c0bd849a806b56048194033800200cc5de8035065a31146198c410d1612042cf8e01028500d6022843308c233a48164033806611040224033808a307c5b68c268057000c01281a9000209c494d8cb10a3e22c4004823b006600ac022843308c233a40bc8b6d088230e2019c8a50a721104017842a804b147c4588009004a00cc27995b9177500ce004851f0a0e3df4012801900664a6c4588003065a00d47d083ad05ba0a4402285310a5a30ca01ac0090a3e141c7be8003065a009400c8033116200247d08a7304e205cc52381fd080602a49fc87f102a90096004851f0a0e000c012803508020cdc7be4035875a0f2c94d80250012147c28388b10006301401a8173008a00ec7d04035980a4a6c01280090a3e141c458800303fa02a49fc80ab016a33ec520804508661de2012c0030a3e00d4000802b116200247bf803b004a0f2a01dc531007500d60048842805722c419b832d080200ac27682c4805722c40048cbf187209c4157802b19b100860018009004200d42008001066e06a4024851f0a0e210c7be40498042000c00081a9006a0d0c0b981cb1a3900d60108019006703e40d480090a3e32142838675003f0bfc1c78f70800700244cc801912e2147c00189910d5e) (ReplayFast.packedGroup 6 0xc4062897113c626444e5867113da22d401840178a323a4c1ff8c7c800f17d483e91d70742001c83f8027002e074c05a8021091e01a403580a9086211641fa8ce908f6037c015905302da29dc52f8a8110ea28e2015c04900860e1a010d1d70742009c33f84bd07ee005c00380b520fa35149ac802b0d260082015c017004e475c1d0867f097a001ca2d916b07ee356414b935920fa351405a81d300ce3774015824d0152174c30a86190af616fc03b80c704c6041c12c80e680cf177403584210212027c1c380488057005c8eb800728b645ac83f83a120fa377427d85d1049a00aa00bc0070806009c83f907d23ae08542fa867f03a6019c03e85b10c2e193c04a8049008601cc000801700de0944111824f03da4d64098406f8cae19640374067a0fa074c8eb8215074217d4a2d812b03da02a41b94043857a0122013c06723ae41f410a80270b62185c201907f0c9e0254024800100e605cc02140738c9a1a4c12781a6808741fc03391d720fa085401385b10c2e001c201867f0c9e02540248001002e12a403780731e720374021406fa14a16fc03b8d84804f019c83f83a123ae41f42fa867f00fa0fd41b9824d047a047c85a80fd004e0c943a4802b812a00aa033c10d20fe001c8eb8593074241f433f809100fa0fdc1fa83eb0b4e02d40408395216a03f4047802700de02d460281c700ce007c03b8299064a4814225810080cf019c0188049059203e2013c64d049a1084128823d064a025402481a700021b7c89780268123475c83e82150b62074c003907f074219fc05a8091011e01ac040857b023e09248b58095036a13ec1268dce8123475c83e82150b6215c41d0840f092e1a4c2bf93d700ee020482b904902360ecc2878298811f03ec07f809f0092000400b8d80810341f40e983a1062a18b40da406796ae2d7c5b78537168500ae35881a6800f41fc003848b20fa475c10a83a10cfe00ac25e839500ce1a5c2d883eb09c1019e1d0848b0cfe00ac25e83950d66475c8fa809f0b7e09a403e82b50b1215ec124402b8d66122c83e91d7042a0e842fa867f0a0614146a280670d2e027c2df82b50102070c12493c70156185c04893a10abe0c6404e4007a0fe0254003802b034d001e8eb907d0cfe0e8483f8007011e3512003c48b097a02643588695000d02663798997037e05cc00b80991e8d02be34a80af0001009e51c86b1004e042c08186e924fe191434a813908f204f49d380dd057e28a2081c0270205042e0ce80bb020701742eb861d06462864527834b008e3de2013c05d0176187430d8027020604163328a40804f28c41518a4100ba28e42f488290f76577c332859d142e009c53f4103ab4e017203cc01f06ae01e2080c7db2039026604c8a9681f32e1c6108c430a6e30da076c047257103a6023800a81cb090417540e385ae2572070c0470a5e02fc109883321ed037653b852b150103663e3882d0505035e000804881a3007c83b404780521dec19d832901a2011c03b80d701b206a440540d9aa165434a78816d02d606540b48249008a098c2c285cb0d320c6c31040d7aa1a18c44ae816d02d201a40224047855e011c4ae40d1867254fa066c1651a32012e86e816e8093012c02440c58bd20582025c991132e00a4062898500ee0cbc2f4804b10d22f9c415877d0df6033408189d0819b25b4112895d0c8e187c0608d490142171469640c592ba00a44c2832f10d2208441591330df603143be896c818b000c358861d2afe178c4c683f90fc2270c37189ee818721cc41983330c76456c83d40bfa2121be414140bb804a1b9a00fc69508ee1a5405d837f017602fc0d48fa5017e02ec0d486db2a16007a05dc0bb0d2600bc011898f131226540d98998817f02ec34984eb017e00bc011898f1312062c4ca40bf8d2a1dd205ec02523bd02ee34a80bb131a000451a40bb8d2a01c44c6833b2a160cfc36d800a81730acc49b40b581ae337447f8cc681630904165402d805a308461b8c430cda17b445a40af8c62122c022405586760cb402a40038006168a056c003024d029e00181e48147000c5f8409580061342048c00304e9023e0018ce48117000c266407b8006168203cc003029d01de00186f080eb000c5f2407180062f5a031c00315e1017e0018ae880bb000c5214055800630ea024c003133501160018522807b000c55c403b8006303a01ac00315f100ce0018ad48063000c603402d8006314a015c003068d005626380148053000c292401580c600542724027ab4e20a43dd879f0bd214b423093b104ce18f444c402580061bd2010c6f31f4d00761988bd880331e8c40f400988c210fc21e814921f9001e07f942f0b7d000e00485fb000600744c88007035232c49ac8025004227bc4ed89b1003225c42798345035a06f44f681b908ca25b414e8ff08043009400381a9003a264400180090bf600844b88345131a06b429581b9005a25b2010c01d1322000c004801913ca146c4dd4007803a26440018009004a001c1388971003230144f289ef093a26ea003c025004200744cc8009003a26344c880030bf61abc00c897101ea0d142908027000a001c076861b0d861bb407d92fd0d26025405f400782e6058c01586730dae00a44d787710c36001a015c02f025100a602a86730f820ebc4da4027803a265a012c01d004a)) (q (ReplayFast.packedGroup 6 0xbcc0e08e2b0bcd00160d48003804600940018037004200142c58041171e468412c8fa7048e094c0068237028e00a483f823f1b1e1f6c85d85a8800b000c010801f0052103c2118427085206c48d082e100920b645608da11c6a3e947bb8f2b029a021c7d38f931e9e0f6c0ff800500120f3406f8f990986009c6f38891086600d423d875b00b5002602b8e710d921c143888b3e800b098400280571ce21b24b0b4005879a09dc7cc805b009a00d48c494be8007002401280370056065402980050b163e3400181d6800b0014029c02b0126009401093630182014ca1985ef0332259c0068e1680a7026c01280370b160f3427089668057009401b8021008a17bc4498029092e103c029805d26c6017ca1984a300c6493c1128065292e02342e28b8f15ee0e6430c828115ae16a434c805b17721c9c25f940700550196014817f001a259c6d0864680c750cc0d0810f1a2a0234006817e80bf009402e8261006e01140148053081e00842c592fd292e05dc3648e35010602943869185115a39c202ec037004a02cc02e4005804a008407a943300ba1ac411b80050d2a20e40bf405d83ae0d747c640538956108c2c5400383ee000c3a6404f889e2ea2025c04b066a21a4415873f030205945e6892517cd012e03a803b0fd601c2024c00d05c5010e003805b06ce156201bc0c91706001c5f780a30de600dc021897b13822f6c5f98273066a220441091330d4e320c5d688c30c3e077c0278bea80870cd44408821211e44cc30987ab19c50106053858a807f324c0be8962807b008c024400f801e0a6478584c520a900e607287ec80630094059402f9e8600c402d4023804600240008079005e00e401f804a805f0104021800900f2008c000803f05fe00bc3598261004a3a040508e43007a2714ae38647054e4c6a01ec023005e00fc0208007004a0bfc004800104c23a040508e4304524b4c1938231048e094c325847f052a0a3c10794910079012e17f802f0de6403a020c043001201e40118001008200e406089c48083008c020803f8012008c025839505fe00bc02183090002014c01f818902ae047c07780251e6a3a0477d808902ce1ce439d872f0e3a126480a9493203613142c6403f80f2008c01f4053804601e417f802f031e0172025c02305fe00bc004804b031e00947bb404b8012012c021805f00460bfc0178079061201dc79a8ec91d0203cc04481670e761c7438984990726014a02fc02305fe00bc00480790312017603b8f7680a740540198e428097008c0008008808f37048294043804a008c17f802f2039008e012833f000e008c19f82af04524344a86811102d21dbc121824500120d4c1548ad3293a03ac455932500ca00a2011c22921a2016c01183530011008e00b8361053a008a020c025005e0ee201ec9f9203d00d60698e34806710a401440319922001a010c0d70011003e1d58c0326b60a62004c0070012005c522805d008e17a43018a412616092c51b4009945a003c018830900ba011c50e82ad00123644522860d0a26030c3218a350d1a011451e848b090e10945184009800e28e40078a1d055a2164018805d008e17a499e80530efa20a4410882d146200843cf87bb211e1bf43028349032e487c18682a10b860bd4004852d146d003e022800f12ba41fc02e8a2f255a2084899908f146e0b5c01a8a44801f00cc02e8047001e46b44109133211e00d651b830900ba011c4ae8165061e0d240ac80ba8067291402e80e3146d00c6082805c805f057c1c7402d87be0f8c831402b900a4142011c085067e00f401280e8802f005c0298006802f0d5400b896d0056008c0208a108047005c0168023142900b60038047005a01e4518402d8bd2118429688228057005c4b68035002e018c019800716da017c057805c804302f4508401f883600a200bc02500f2007c0688016803f007c23b4017800e181c02e8a4114621994230829d002d007e00380b300d9005e0238d8c8023123c05c400b8cae0042003c00b147e001cabf8ab5001628fc0038017065200bc5f0803100f62e245f68bb3030614b413c915f01b1005e01280e90061001e0138bc5001628fc60280070002005c50480010062122c0768be1104206acb0e899117c214bc8a88bff090e2eca003c007132d005e60286871811001e005802d008614142818bed003e2ffc00b80070051005e5f0803105a6005c19a80210056327200fc01f181100b6005802d00871e845ff8031008e30145f08031257220840d58c090c1225445f6402d8016265c2458bed17c200c4604833b01c24e8c015401780624a7400b402b97c200c40fd8c8d019a308200fcbed17c200c4297915110661bfc87686f9247e007a010c3ff0a5a0cd40b2804b2959007e627800716f1005e5f085290061002e51f803104e600ac0058357003e2f8401780b5008e008c01680210d7a2084899801702c608cc3188be1006225c44f18deb139500860058357005e00c4a858021000e153a016c02713ad00ae5f0800b005e02d40188273004e012419d80bf0f9a1514021802d185a00ac608404380fe0594319804b0a2d00ae0038c4e801709cc5f083e50062010c5048cd5000201dc02389cf001600ac2f6866d0b760cfc62a404384e62f841f2803117a6011c067402b804e32d463680071a15009e24b80448043) (q (ReplayFast.packedGroup 4 0x2722005c4f303ea0072004c009004600dc5c780050002000cacb800b269e434c0ab815100720acc01482b100d617f413b81130345002e0018cb10012008c37980050002002c0c7818d06ba0894007936910364d2c0068011034e09540b49387008e00fc0e290c2801f0014001800b031e0024011835d0de6006c02b818d00b6565c01b80f1002a356c045803b054217a435e88290f76007c2c980512bbe42ac2c1800e803f016c101802f016e36bc01685ff029a131407b906323da1a6c4ab401b95ee00a200ac6f320c23c5c74a90650c6e222c00a82f320ad002e379805b0006565c01180370016075c00d836701e1006e9a591b701b60162005c0030f22008c3798037000a00042ac903d0c724a7c028846508c24da440d907f00362e42004c0230006002c65880088017001400181870312061400086f326d2565c9e0800d0f224d2c8db805902d2032c0eb81e90b9d00260028003030e0614379800b00121c9c007c4e1001e013a005c037000a000c0c38189030a000437981a7015a565c045830100aa4b843f682e702ae002cad980d5213e434c00c4009800a000c0048037171e061400085ef078e0f1497093bd008900260019597006e001400181870312061400086f300124d3c869913b0162055c0db82ea801303c402d95310086) (ReplayFast.packedGroup 3 0x3d000e000400b8031006d000600680050006002c0c28009000207340de95971962524c67492e109c2004c20187ed05d6110c127400d800a000c00581870312061400480010de652f4a4b80450052108c0118893039a565c3c8806100721d0c00c400b801200cc0048005000203d4001800d001607340de9493084646e4022400d80121bcc00181cd085d002e0048003004600dc16e81bd0de6000ca5e800d001e108c005400f9b0a381c0b284f303ea330a005c045001607bc086804a80170114006800500021bcc00584f71e8a394c254809702fa069a006cbd50a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30756 : (runProg 6 (evenMask 217) (s30756,get4 s30756 0) p30756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R (R Z7686 u64 64) u111 111),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z4894 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1893,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1893,Z1893⟩,⟨(R u53 Z2807 53),Z6683,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4119 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1164,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),(R Z6991 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4538 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5300 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2267,(R (R Z5849 u112 112) u120 120),Z2267,Z2267⟩,⟨Z3351,(R Z7262 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4795 u78 78) u120 120),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1698 65),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6284 u111 111),Z2648,Z2648⟩,⟨Z3633,(R Z7451 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,Z7735,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z4941 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1959 110),(R Z5538 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2857 u120 120),(R Z6761 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4285 u112 112),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u32 Z1202 32),(R Z5200 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2161 u46 46),(R Z5757 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3075 u64 64),(R Z7070 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4632 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1496,Z5329,Z1496,Z1496⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),Z5998,(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3412,(R Z7298 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R Z756 u111 111),(R Z4815 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1755,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1755,Z1755⟩,⟨Z2680,(R (R Z6348 u16 16) u64 64),Z2680,Z2680⟩,⟨Z3689,(R (R Z7480 u16 16) u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3987 u78 78),(R Z7790 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2007,(R Z5560 u109 109),Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z6829,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z327,(R (R (R Z4342 u27 27) u91 91) u112 112),Z327,Z327⟩,⟨Z1302,(R Z5228 u112 112),Z1302,Z1302⟩,⟨Z2191,(R Z5794 u109 109),Z2191,Z2191⟩,⟨(R u110 Z3196 110),Z7112,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z546,(R Z4666 u112 112),Z546,Z546⟩,⟨Z1533,(R Z5366 u112 112),Z1533,Z1533⟩,⟨(R (R Z2475 u46 46) u64 64),Z6078,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,Z7386,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R Z4850 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R (R Z5467 u27 27) u91 91),Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z6502,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3737,(R Z7577 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4068 u15 15),(R (R Z7841 u64 64) u111 111),(R u4 Z157 4)⟩,⟨Z1129,(R (R Z5009 u15 15) u124 124),Z1129,Z1129⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨(R u121 Z2945 121),(R Z6916 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R Z5277 u109 109),Z1331,Z1331⟩,⟨(R Z2237 u111 111),(R (R Z5821 u109 109) u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3258 u111 111),(R Z7189 u16 16),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4740 u15 15) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5396 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2601,(R Z6168 u64 64),Z2601,Z2601⟩,⟨Z3570,(R Z7428 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z940,(R Z4871 u78 78),Z940,Z940⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6622,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3784,Z7647,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,Z7692,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),(R (R Z4900 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z6702 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4209,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R (R Z5036 u15 15) u112 112),Z1172,Z1172⟩,⟨(R u57 Z2102 57),(R Z5731 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),(R Z7015 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4552,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5315 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2290 u112 112),Z5856,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,(R Z7275 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z734,(R (R (R Z4802 u27 27) u78 78) u91 91),Z734,Z734⟩,⟨Z1712,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1712,Z1712⟩,⟨Z2659,(R Z6298 u16 16),Z2659,Z2659⟩,⟨Z3641,(R (R Z7458 u16 16) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7747 u64 64),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4948 u15 15) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u110 Z1965 110),(R Z5543 u109 109),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2883 u64 64),(R Z6783 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4302 u124 124),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5212 u27 27) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u110 Z2169 110),(R Z5767 u109 109),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7074 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4636 u109 109) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,(R Z5333 u112 112),Z1500,Z1500⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),(R Z6018 u111 111),(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,⟨Z3420,(R Z7305 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4822 u78 78) u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1763,(R (R Z5455 u27 27) u91 91),Z1763,Z1763⟩,⟨(R (R Z2713 u120 120) u124 124),Z6370,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3710,(R (R Z7488 u16 16) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4025 u78 78),(R (R Z7816 u64 64) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4970 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2016,(R (R Z5568 u112 112) u120 120),Z2016,Z2016⟩,⟨(R u121 Z2933 121),(R Z6847 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z332,(R (R (R Z4355 u27 27) u91 91) u120 120),Z332,Z332⟩,⟨Z1313,(R Z5255 u124 124),Z1313,Z1313⟩,⟨Z2199,(R Z5800 u112 112),Z2199,Z2199⟩,⟨(R u110 Z3204 110),(R Z7127 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4682 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5374 u109 109),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7397 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z885 u22 22),(R Z4854 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1815,(R (R Z5471 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z6542,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R Z7596 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4090 u15 15) u109 109),(R (R Z7852 u64 64) u111 111),(R u68 Z162 68)⟩,⟨Z1134,(R (R Z5014 u15 15) u112 112),Z1134,Z1134⟩,⟨Z2050,(R Z5692 u112 112),Z2050,Z2050⟩,⟨(R u57 Z2949 57),(R Z6939 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4485 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z5283,Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R Z5827 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7201 u16 16) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4746 u15 15) u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1617 32),Z5403,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2608,Z6206,Z2608,Z2608⟩,⟨Z3591,(R (R Z7433 u16 16) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z5488 u27 27) u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z6634,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3792,Z7655,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R Z7717 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,Z5521,Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z6712 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4242 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R (R Z5044 u15 15) u124 124),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z5739 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7028 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,(R Z4594 u112 112),Z459,Z459⟩,⟨Z1471,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1471,Z1471⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5864 u120 120),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3375,(R Z7284 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z742,(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),Z742,Z742⟩,⟨Z1734,(R (R Z5443 u27 27) u91 91),Z1734,Z1734⟩,⟨Z2665,(R Z6314 u16 16),Z2665,Z2665⟩,⟨Z3647,(R Z7466 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5550,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z6788 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4316 u27 27) u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5216 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2176,(R Z5780 u124 124),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7079 u16 16) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z523,(R Z4642 u109 109),Z523,Z523⟩,⟨Z1506,Z5339,Z1506,Z1506⟩,⟨Z2406,Z6034,Z2406,Z2406⟩,⟨Z3427,(R Z7342 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z4841 u78 78) u109 109),Z811,Z811⟩,⟨Z1788,(R (R Z5459 u27 27) u91 91),Z1788,Z1788⟩,⟨(R (R Z2717 u120 120) u124 124),Z6422,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3719,Z7520,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4038 u78 78) u124 124),(R Z7822 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z4976 u15 15) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2026,(R Z5574 u124 124),Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z6873 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4362 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,(R Z5261 u112 112),Z1319,Z1319⟩,⟨Z2217,(R (R Z5811 u120 120) u124 124),Z2217,Z2217⟩,⟨(R Z3233 u64 64),(R Z7151 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4714 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z5381,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6130,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z7412 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u86 Z895 86),(R Z4858 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1822 4),(R (R Z5476 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z6566 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3761,(R Z7626 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4104 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5021 u15 15) u109 109),Z1146,Z1146⟩,⟨Z2060,(R Z5714 u124 124),Z2060,Z2060⟩,⟨(R u57 Z2953 57),(R (R Z6945 u16 16) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5290 u109 109),Z1394,Z1394⟩,⟨Z2247,(R (R Z5836 u109 109) u124 124),Z2247,Z2247⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7226 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4784 u27 27) u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5409 u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2613,(R Z6230 u64 64),Z2613,Z2613⟩,⟨Z3596,(R Z7439 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4882 u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R (R (R Z5492 u27 27) u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z6661 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,Z7673,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7725,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z4933 u15 15) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),Z5531,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z6737,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R (R Z5054 u15 15) u124 124),Z1181,Z1181⟩,⟨Z2140,(R (R Z5747 u120 120) u124 124),Z2140,Z2140⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7038 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z469,(R Z4611 u124 124),Z469,Z469⟩,⟨Z1479,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1479,Z1479⟩,⟨(R Z2319 u46 46),(R (R Z5869 u120 120) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z7292 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z752,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z752,Z752⟩,⟨Z1743,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1743,Z1743⟩,⟨Z2669,(R Z6330 u16 16),Z2669,Z2669⟩,⟨Z3675,(R (R Z7473 u16 16) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R (R Z7767 u64 64) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1986,(R Z5556 u124 124),Z1986,Z1986⟩,⟨(R u57 Z2921 57),(R Z6805 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z315,(R (R Z4330 u27 27) u91 91),Z315,Z315⟩,⟨(R Z1282 u91 91),(R (R Z5220 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2181 110),(R Z5790 u109 109),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R Z3180 u64 64),Z7087,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4657 u112 112) u120 120),Z541,Z541⟩,⟨(R u32 Z1513 32),(R Z5359 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2413,Z6054,Z2413,Z2413⟩,⟨Z3445,(R Z7359 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4845 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5463 u27 27) u91 91),Z1797,Z1797⟩,⟨(R u53 Z2725 53),Z6466,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,(R (R Z7565 u64 64) u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4061 u15 15) u27 27) u91 91),(R Z7832 u64 64),(R u4 Z146 4)⟩,⟨(R u86 Z1125 86),(R Z4996 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R Z6886 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4380,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,Z5268,Z1326,Z1326⟩,⟨Z2225,(R Z5815 u124 124),Z2225,Z2225⟩,⟨Z3242,(R Z7166 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z586 68),(R Z4726 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1599,(R Z5387 u124 124),Z1599,Z1599⟩,⟨Z2581,Z6150,Z2581,Z2581⟩,⟨Z3550,(R (R Z7422 u16 16) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4865 u78 78) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1831 4),(R (R Z5480 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3776,(R Z7640 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4110 u15 15) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R (R Z5026 u15 15) u124 124),Z1160,Z1160⟩,⟨(R (R Z2080 u112 112) u120 120),Z5719,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),(R Z6970 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4524 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,(R Z5296 u112 112),Z1409,Z1409⟩,⟨Z2256,(R Z5842 u112 112),Z2256,Z2256⟩,⟨Z3331,(R Z7245 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z657,(R (R Z4791 u78 78) u109 109),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5419 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2639,Z6270,Z2639,Z2639⟩,⟨Z3616,(R Z7444 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R u4 Z978 4),(R Z4889 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z6669 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3827,(R Z7679 u111 111),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7687 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R (R Z4895 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R (R Z5502 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R Z6685 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z175,(R Z4120 u15 15),Z175,Z175⟩,⟨Z1165,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1165,Z1165⟩,⟨(R u57 Z2089 57),Z5724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2982 121),(R Z6998 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5303 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2270,(R (R Z5850 u112 112) u124 124),Z2270,Z2270⟩,⟨Z3352,(R Z7264 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4796 u78 78) u124 124),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1700 65),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6290 u64 64),Z2649,Z2649⟩,⟨Z3635,(R (R Z7452 u16 16) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,Z7736,(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R Z4942 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 Z1961 110),(R Z5539 u124 124),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2878,(R Z6764 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z250,Z4290,Z250,Z250⟩,⟨(R Z1205 u22 22),(R (R Z5208 u27 27) u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u110 Z2163 110),(R Z5758 u124 124),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3077 u64 64),(R Z7071 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4633 u109 109) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1497,Z5330,Z1497,Z1497⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),Z6002,(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3413,(R Z7301 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R Z757 u111 111),(R Z4816 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1760,(R (R Z5452 u27 27) u91 91),Z1760,Z1760⟩,⟨Z2681,Z6354,Z2681,Z2681⟩,⟨Z3691,(R Z7481 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7795 u64 64) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R (R (R Z4964 u15 15) u27 27) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2009,(R (R Z5562 u109 109) u120 120),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R Z6838 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R (R (R Z4343 u27 27) u91 91) u112 112),Z328,Z328⟩,⟨Z1305,Z5247,Z1305,Z1305⟩,⟨Z2194,(R Z5795 u109 109),Z2194,Z2194⟩,⟨(R u110 Z3198 110),(R Z7117 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u4 Z548 4),Z4674,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u86 Z1535 86),(R Z5369 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6090 u111 111),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3489,(R Z7387 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4851 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R (R Z5468 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u53 Z2735 53),Z6526,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3738,Z7586,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4078 u15 15),(R Z7842 u64 64),(R u4 Z158 4)⟩,⟨Z1130,(R Z5010 u15 15),Z1130,Z1130⟩,⟨Z2042,(R Z5676 u120 120),Z2042,Z2042⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),(R Z4410 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R Z5278 u112 112),Z1334,Z1334⟩,⟨(R Z2238 u111 111),(R (R Z5822 u109 109) u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3259,(R Z7190 u16 16),Z3259,Z3259⟩⟩,⟨⟨Z599,(R (R Z4742 u15 15) u78 78),Z599,Z599⟩,⟨(R u32 Z1607 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2602,(R Z6174 u16 16),Z2602,Z2602⟩,⟨Z3585,(R Z7429 u16 16),Z3585,Z3585⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4872 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z6626 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3786,(R Z7649 u111 111),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R Z7694 u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4211,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1173,(R (R Z5040 u15 15) u112 112),Z1173,Z1173⟩,⟨(R u121 Z2112 121),(R Z5732 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3002 57),(R Z7021 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z436,Z4567,Z436,Z436⟩,⟨Z1464,(R (R Z5316 u27 27) u91 91),Z1464,Z1464⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5859 u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,(R Z7277 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z736,(R (R (R Z4803 u27 27) u78 78) u91 91),Z736,Z736⟩,⟨Z1720,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1720,Z1720⟩,⟨Z2660,(R Z6302 u16 16),Z2660,Z2660⟩,⟨Z3642,(R Z7459 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7753 u64 64),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4949 u15 15) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1966,(R Z5544 u112 112),Z1966,Z1966⟩,⟨(R Z2884 u64 64),(R Z6784 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4303 u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1235,(R (R Z5213 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u110 Z2173 110),(R (R Z5770 u112 112) u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7075 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4638 u109 109) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1501 32),(R Z5336 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2402,(R Z6026 u64 64),Z2402,Z2402⟩,⟨Z3422,(R (R Z7306 u16 16) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4823 u78 78) u124 124),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1765,Z1765⟩,⟨(R (R Z2714 u120 120) u124 124),Z6394,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3713,Z7501,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4027 u78 78),(R Z7817 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z4971 u15 15) u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2022,(R Z5570 u112 112),Z2022,Z2022⟩,⟨(R u121 Z2934 121),(R Z6855 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R (R (R Z4356 u27 27) u91 91) u120 120),Z334,Z334⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨Z2207,(R Z5801 u112 112),Z2207,Z2207⟩,⟨Z3206,Z7131,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z561 4),(R Z4683 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1555 32),(R Z5375 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6110 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7399 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4855 u78 78) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1816,(R (R Z5472 u27 27) u91 91),Z1816,Z1816⟩,⟨(R u117 Z2739 117),Z6549,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3758,(R Z7604 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4092 u15 15) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z5017 u15 15) u120 120),Z1135,Z1135⟩,⟨Z2052,Z5701,Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R Z6940 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4486 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R (R Z5285 u109 109) u112 112),Z1338,Z1338⟩,⟨Z2242,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2242,Z2242⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7212 u111 111),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z637,(R (R Z4750 u15 15) u78 78),Z637,Z637⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5404 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2609,Z6214,Z2609,Z2609⟩,⟨Z3593,(R Z7434 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z966,(R (R Z4877 u78 78) u109 109),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R (R Z5489 u27 27) u91 91) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z6642 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3797,(R Z7659 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R Z7720 u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4926 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,(R Z5524 u109 109),Z1928,Z1928⟩,⟨(R u53 Z2822 53),(R Z6716 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4244 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5048 u15 15) u124 124),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z5740 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),(R Z7030 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z461,Z4598,Z461,Z461⟩,⟨Z1472,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1472,Z1472⟩,⟨Z2310,(R Z5865 u120 120),Z2310,Z2310⟩,⟨Z3376,(R Z7286 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z743,(R (R (R Z4807 u27 27) u78 78) u91 91),Z743,Z743⟩,⟨Z1735,(R (R Z5444 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2666,(R Z6318 u16 16),Z2666,Z2666⟩,⟨Z3651,(R (R Z7467 u16 16) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z7760 u111 111),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4956 u15 15) u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,(R Z5551 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2917 57),(R (R Z6790 u16 16) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4322 u27 27) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5217 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R (R Z5783 u120 120) u124 124),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7080 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z526,(R Z4649 u112 112),Z526,Z526⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨Z2407,Z6038,Z2407,Z2407⟩,⟨Z3428,Z7343,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4842 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1789,Z1789⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6446 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3725,(R Z7530 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4039 u78 78) u124 124),(R Z7824 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4977 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2027 u111 111),(R Z5582 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6877 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4366 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R Z5265 u124 124),Z1320,Z1320⟩,⟨Z2219,(R Z5812 u120 120),Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7160 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4720 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1593,(R Z5382 u109 109),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,(R Z7416 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R u86 Z897 86),(R Z4859 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1825 4),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z6568 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3762,(R (R Z7631 u64 64) u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4106 u15 15) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z5022 u15 15) u112 112),Z1151,Z1151⟩,⟨(R (R Z2077 u112 112) u120 120),Z5716,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z6958 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4518,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1405 32),(R Z5291 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2248,(R Z5837 u109 109),Z2248,Z2248⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7235 u111 111),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4787 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5412 u120 120) u124 124),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2623,(R Z6234 u16 16),Z2623,Z2623⟩,⟨Z3613,(R (R Z7441 u16 16) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z970,(R (R (R Z4885 u78 78) u112 112) u120 120),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R (R Z5493 u27 27) u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R Z6662 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3809,(R Z7675 u111 111),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R Z7726 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4934 u15 15) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 Z1952 110),Z5532,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2846 117),Z6740,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4270,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5055 u15 15) u124 124),Z1182,Z1182⟩,⟨Z2151,(R Z5748 u120 120),Z2151,Z2151⟩,⟨Z3072,(R Z7052 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z470,Z4620,Z470,Z470⟩,⟨Z1481,(R (R Z5325 u27 27) u91 91),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z5923,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R Z7295 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1744,(R (R Z5448 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2670,(R (R Z6338 u16 16) u111 111),Z2670,Z2670⟩,⟨Z3682,(R (R Z7476 u16 16) u111 111),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R Z7768 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1107 86),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1995,Z5557,Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z316,(R (R Z4334 u27 27) u91 91),Z316,Z316⟩,⟨Z1288,(R (R Z5221 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2182,(R Z5791 u109 109),Z2182,Z2182⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7094 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4658 u112 112) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1516 32),(R Z5360 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2415,Z6066,Z2415,Z2415⟩,⟨Z3446,(R Z7361 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4846 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R (R Z5464 u27 27) u91 91),Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z6490 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,Z7567,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4062 u15 15) u27 27) u91 91),(R Z7834 u111 111),(R u4 Z147 4)⟩,⟨(R u86 Z1126 86),(R (R Z5004 u15 15) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z6900 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4382,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5271,Z1328,Z1328⟩,⟨Z2230,(R (R Z5817 u109 109) u112 112),Z2230,Z2230⟩,⟨Z3244,(R (R Z7171 u64 64) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),(R Z4727 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5389,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2582,(R Z6158 u111 111),Z2582,Z2582⟩,⟨Z3563,(R Z7423 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z914,(R (R Z4868 u78 78) u109 109),Z914,Z914⟩,⟨(R u4 Z1833 4),(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6606,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,Z7641,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4112 u15 15) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R Z5028 u15 15),Z1161,Z1161⟩,⟨(R (R Z2081 u112 112) u120 120),Z5720,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2978 121),Z6972,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4525 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u27 27),(R Z5297 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2258,(R (R Z5843 u112 112) u120 120),Z2258,Z2258⟩,⟨Z3337,(R Z7247 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z658,(R (R Z4792 u78 78) u112 112),Z658,Z658⟩,⟨(R u65 Z1689 65),(R (R Z5420 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6272,Z2645,Z2645⟩,⟨Z3617,(R Z7447 u16 16),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4890 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5497 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6670 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3828,Z7680,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,Z7688,(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R Z6686 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4194 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R (R Z5034 u15 15) u109 109),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R (R Z5725 u109 109) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7000 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),(R Z4542 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5304 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R Z5852 u112 112),Z2272,Z2272⟩,⟨Z3353,(R Z7269 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z732,(R (R (R Z4799 u27 27) u78 78) u91 91),Z732,Z732⟩,⟨(R u65 Z1703 65),(R (R Z5425 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z6292 u64 64),Z2656,Z2656⟩,⟨Z3637,(R Z7455 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7738 u111 111),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4943 u15 15),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R Z2880 u64 64),Z6768,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z251 u22 22),Z4291,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1209 86),(R (R Z5210 u27 27) u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2164,(R (R Z5761 u109 109) u112 112),Z2164,Z2164⟩,⟨(R Z3078 u64 64),(R Z7072 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4634 u109 109) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1498,Z5331,Z1498,Z1498⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),Z6006,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3415,(R Z7302 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4817 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,(R (R Z5453 u27 27) u91 91),Z1761,Z1761⟩,⟨Z2690,Z6358,Z2690,Z2690⟩,⟨Z3707,(R (R Z7482 u16 16) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7796 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z4965 u15 15) u27 27) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2010,(R (R Z5563 u109 109) u124 124),Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6842,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z329,(R (R Z4346 u27 27) u91 91),Z329,Z329⟩,⟨Z1310,Z5249,Z1310,Z1310⟩,⟨Z2196,(R Z5796 u112 112),Z2196,Z2196⟩,⟨(R u110 Z3200 110),Z7118,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4678 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u86 Z1544 86),(R Z5370 u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6094,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3491,(R Z7391 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z859,(R (R Z4852 u78 78) u112 112),Z859,Z859⟩,⟨Z1813,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z6530 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3739,(R Z7587 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4080 u15 15),(R (R Z7847 u64 64) u111 111),(R u68 Z160 68)⟩,⟨Z1131,(R Z5011 u15 15),Z1131,Z1131⟩,⟨Z2044,(R Z5687 u112 112),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z6934 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4414,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨Z2239,(R Z5823 u109 109),Z2239,Z2239⟩,⟨(R Z3260 u111 111),(R Z7191 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z609,(R (R (R Z4743 u15 15) u78 78) u109 109),Z609,Z609⟩,⟨(R u32 Z1608 32),(R Z5401 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2606,Z6194,Z2606,Z2606⟩,⟨Z3586,(R (R Z7431 u16 16) u111 111),Z3586,Z3586⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4873 u78 78) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z6628 u64 64),Z2753,Z2753⟩,⟨Z3787,Z7650,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7696 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),(R (R (R Z5507 u27 27) u91 91) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4220,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,(R (R Z5041 u15 15) u112 112),Z1174,Z1174⟩,⟨(R u121 Z2117 121),(R (R Z5734 u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),Z7025,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z440,(R Z4578 u124 124),Z440,Z440⟩,⟨Z1469,(R (R Z5317 u27 27) u91 91),Z1469,Z1469⟩,⟨(R Z2292 u124 124),(R Z5860 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3372,(R Z7280 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z737,(R (R (R Z4804 u27 27) u78 78) u91 91),Z737,Z737⟩,⟨Z1726,(R (R Z5429 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2661,(R Z6306 u16 16),Z2661,Z2661⟩,⟨Z3644,(R (R Z7460 u16 16) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7754,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1968 110),(R Z5547 u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2885 u64 64),(R Z6785 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4310,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2174 110),Z5774,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7076 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4639 u109 109) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 Z1503 32),(R Z5337 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2403,(R Z6028 u64 64),Z2403,Z2403⟩,⟨Z3424,Z7333,Z3424,Z3424⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4825 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1782,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1782,Z1782⟩,⟨(R Z2715 u120 120),(R Z6398 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3715,Z7502,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4034 u78 78) u120 120),(R Z7820 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z4972 u15 15) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2024 u111 111),(R Z5571 u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6862 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨Z3211,(R Z7134 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),(R Z4694 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1557 32),Z5376,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,(R Z7400 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z888,(R (R Z4856 u78 78) u124 124),Z888,Z888⟩,⟨Z1817,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z6550,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3759,(R Z7622 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4094 u15 15) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1136,(R (R Z5018 u15 15) u124 124),Z1136,Z1136⟩,⟨Z2053,(R Z5704 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R (R Z6943 u16 16) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z384,Z4490,Z384,Z384⟩,⟨Z1339,(R (R Z5288 u109 109) u120 120),Z1339,Z1339⟩,⟨Z2243,(R (R Z5833 u109 109) u120 120),Z2243,Z2243⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7214 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z639,(R (R (R Z4769 u27 27) u78 78) u91 91),Z639,Z639⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5405 u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2610,(R Z6222 u111 111),Z2610,Z2610⟩,⟨Z3594,(R Z7435 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3801,(R Z7666 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7722 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R (R Z4929 u15 15) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,(R Z5525 u112 112),Z1931,Z1931⟩,⟨(R u117 Z2843 117),(R Z6733 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4254 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5050 u15 15),Z1179,Z1179⟩,⟨(R Z2131 u109 109),(R Z5743 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3037 121),(R (R Z7035 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z462,(R Z4606 u120 120),Z462,Z462⟩,⟨Z1474,(R (R Z5322 u27 27) u91 91),Z1474,Z1474⟩,⟨(R Z2316 u46 46),(R Z5866 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R Z7290 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z745,(R (R (R Z4808 u27 27) u78 78) u91 91),Z745,Z745⟩,⟨Z1736,(R (R Z5445 u27 27) u91 91),Z1736,Z1736⟩,⟨Z2667,(R Z6322 u16 16),Z2667,Z2667⟩,⟨Z3663,(R Z7468 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7761,(R u65 Z34 65)⟩,⟨(R u86 Z1103 86),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1982,(R Z5552 u112 112),Z1982,Z1982⟩,⟨(R u57 Z2918 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,(R (R Z4326 u27 27) u91 91),Z304,Z304⟩,⟨(R u121 Z1279 121),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2178,(R Z5785 u120 120),Z2178,Z2178⟩,⟨Z3158,(R (R Z7081 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z532,(R Z4650 u112 112),Z532,Z532⟩,⟨Z1510,(R Z5355 u109 109),Z1510,Z1510⟩,⟨Z2409,(R Z6042 u16 16),Z2409,Z2409⟩,⟨Z3430,(R Z7352 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R Z4843 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z7545 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4046 u78 78),(R Z7826 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1123 86),(R Z4991 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2028 u111 111),(R Z5583 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2939 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4367 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z2223,(R Z5813 u120 120),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z7162 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4722 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z5383 u112 112),Z1594,Z1594⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3538,(R Z7417 u16 16),Z3538,Z3538⟩⟩,⟨⟨(R u86 Z901 86),(R Z4862 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1827 4),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6570,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3763,Z7633,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4107 u15 15) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,(R Z5024 u15 15),Z1157,Z1157⟩,⟨(R Z2078 u112 112),(R Z5717 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2955 57),Z6961,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4520,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1406 32),(R (R Z5294 u112 112) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2253,(R Z5838 u112 112),Z2253,Z2253⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7237 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4788 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1659,(R Z5413 u120 120),Z1659,Z1659⟩,⟨Z2634,Z6262,Z2634,Z2634⟩,⟨Z3614,(R Z7442 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4887 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5494 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),(R Z6664 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3823,Z7676,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7731 u64 64) u111 111),(R u65 Z21 65)⟩,⟨Z1018,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1018,Z1018⟩,⟨Z1954,(R Z5535 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z6747 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,Z4272,Z225,Z225⟩,⟨(R u32 Z1191 32),(R Z5056 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2157 u46 46),(R Z5749 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3073 u64 64),(R Z7053 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4622 u109 109) u112 112),Z476,Z476⟩,⟨Z1485,(R (R Z5326 u27 27) u91 91),Z1485,Z1485⟩,⟨Z2321,Z5954,Z2321,Z2321⟩,⟨Z3386,(R Z7296 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1749,(R (R Z5449 u27 27) u91 91),Z1749,Z1749⟩,⟨Z2671,(R Z6342 u16 16),Z2671,Z2671⟩,⟨Z3683,(R Z7477 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3935,(R Z7786 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z317,(R (R (R Z4338 u27 27) u91 91) u109 109),Z317,Z317⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2186,(R (R Z5792 u109 109) u120 120),Z2186,Z2186⟩,⟨(R (R Z3182 u46 46) u64 64),Z7107,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4663 u112 112) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1519,Z5362,Z1519,Z1519⟩,⟨Z2418,Z6070,Z2418,Z2418⟩,⟨Z3451,Z7381,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z6492 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,Z7568,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4063 u15 15) u27 27) u91 91),(R Z7836 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1127 86),(R (R Z5005 u15 15) u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2033,Z5657,Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z6904,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4393 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R Z5274 u124 124),Z1329,Z1329⟩,⟨Z2235,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2235,Z2235⟩,⟨Z3246,(R Z7172 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5390 u109 109) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,Z6162,Z2585,Z2585⟩,⟨Z3564,(R Z7424 u16 16),Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z4869 u78 78) u112 112),Z917,Z917⟩,⟨(R u4 Z1834 4),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z6610,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3780,(R Z7642 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4116 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,(R (R (R Z5029 u15 15) u109 109) u112 112),Z1162,Z1162⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5721 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),Z6976,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4526 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5298,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2264,(R (R Z5844 u112 112) u124 124),Z2264,Z2264⟩,⟨Z3339,(R Z7254 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z660,(R Z4793 u78 78),Z660,Z660⟩,⟨(R u65 Z1692 65),(R (R Z5421 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6274,Z2646,Z2646⟩,⟨Z3619,(R Z7448 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4891 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R (R Z5498 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6678 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3829,(R Z7681 u64 64),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,Z7691,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R (R Z4899 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),(R Z6688 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4196 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R (R Z5035 u15 15) u109 109),Z1169,Z1169⟩,⟨(R u57 Z2100 57),(R (R Z5728 u109 109) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),(R Z7008 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4543 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5313 u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5855,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3355,(R Z7271 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z733,(R (R (R Z4801 u27 27) u78 78) u91 91),Z733,Z733⟩,⟨Z1706,(R (R Z5426 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2658,(R Z6294 u16 16),Z2658,Z2658⟩,⟨Z3639,(R Z7456 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7740 u64 64),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4944 u15 15) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u110 Z1964 110),Z5542,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R Z2881 u64 64),(R Z6781 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4298 u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1211 86),(R (R Z5211 u27 27) u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2166,(R (R Z5765 u109 109) u124 124),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7073 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4635 u109 109) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1499,(R Z5332 u109 109),Z1499,Z1499⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z6010,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3417,(R (R Z7304 u16 16) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4818 u78 78) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1762,(R (R Z5454 u27 27) u91 91),Z1762,Z1762⟩,⟨Z2695,Z6362,Z2695,Z2695⟩,⟨Z3708,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3994 u78 78),(R Z7807 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4968 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2013,(R Z5565 u109 109),Z2013,Z2013⟩,⟨(R u121 Z2932 121),(R Z6845 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R (R (R Z4354 u27 27) u91 91) u120 120),Z330,Z330⟩,⟨Z1311,(R Z5251 u112 112),Z1311,Z1311⟩,⟨Z2198,(R (R Z5798 u112 112) u120 120),Z2198,Z2198⟩,⟨(R u110 Z3203 110),Z7126,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4679 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5373,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6098 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3493,(R (R Z7396 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨Z864,(R Z4853 u78 78),Z864,Z864⟩,⟨Z1814,(R (R (R Z5470 u27 27) u91 91) u124 124),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6538,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3741,(R Z7594 u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4082 u15 15),(R Z7848 u64 64),(R u68 Z161 68)⟩,⟨Z1132,(R Z5012 u15 15),Z1132,Z1132⟩,⟨Z2047,(R Z5691 u112 112),Z2047,Z2047⟩,⟨(R u57 Z2948 57),(R Z6936 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4470,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5282 u124 124),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R (R Z5824 u109 109) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z7199 u16 16) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4744 u15 15) u78 78) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1611 32),(R Z5402 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6202,Z2607,Z2607⟩,⟨Z3589,(R Z7432 u16 16),Z3589,Z3589⟩⟩,⟨⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z6630,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3789,(R Z7651 u64 64),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7704 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z5508 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z6710 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4230,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5042 u15 15),Z1176,Z1176⟩,⟨(R u121 Z2119 121),(R Z5737 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R Z7026 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z447,(R Z4579 u124 124),Z447,Z447⟩,⟨Z1470,(R (R Z5318 u27 27) u91 91),Z1470,Z1470⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5861 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3373,(R Z7282 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z739,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z739,Z739⟩,⟨Z1729,(R (R Z5430 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2663,(R Z6310 u16 16),Z2663,Z2663⟩,⟨Z3645,(R Z7462 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7756 u111 111),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 Z1970 110),(R Z5548 u124 124),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2914 57),(R Z6787 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R (R Z4314 u27 27) u91 91),Z281,Z281⟩,⟨(R u121 Z1268 121),(R (R (R Z5215 u27 27) u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2175 110),(R Z5776 u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7077 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z520,(R (R Z4640 u109 109) u124 124),Z520,Z520⟩,⟨(R u32 Z1504 32),Z5338,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2404,Z6030,Z2404,Z2404⟩,⟨Z3425,Z7337,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4838 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1787,(R (R Z5458 u27 27) u91 91),Z1787,Z1787⟩,⟨(R Z2716 u124 124),Z6418,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3716,Z7510,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4037 u78 78) u124 124),Z7821,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1120 86),(R (R Z4975 u15 15) u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2025 u111 111),(R Z5573 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2936 121),(R Z6871 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,(R Z5260 u109 109),Z1317,Z1317⟩,⟨Z2212,(R Z5808 u124 124),Z2212,Z2212⟩,⟨(R Z3232 u64 64),(R Z7136 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4698 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1562 32),(R Z5379 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6126,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3503,(R (R Z7410 u16 16) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z890 u22 22),(R Z4857 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1818,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z6560 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3760,(R Z7624 u111 111),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4098 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R Z5020 u15 15),Z1137,Z1137⟩,⟨Z2057,Z5708,Z2057,Z2057⟩,⟨(R u57 Z2952 57),(R Z6944 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z387,(R Z4499 u120 120),Z387,Z387⟩,⟨Z1340,(R (R Z5289 u109 109) u124 124),Z1340,Z1340⟩,⟨Z2245,(R (R Z5834 u109 109) u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7224 u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4773 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5408 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2611,(R Z6224 u111 111),Z2611,Z2611⟩,⟨Z3595,(R Z7438 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z6652 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3803,(R Z7672 u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R Z7724 u111 111),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R Z4932 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5528 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z6734,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4258,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R (R Z5053 u15 15) u120 120),Z1180,Z1180⟩,⟨Z2136,(R Z5744 u124 124),Z2136,Z2136⟩,⟨(R u121 Z3039 121),(R Z7036 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z464,(R Z4610 u124 124),Z464,Z464⟩,⟨Z1476,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1476,Z1476⟩,⟨(R Z2318 u46 46),(R Z5867 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R (R Z7291 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z748,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z748,Z748⟩,⟨Z1738,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1738,Z1738⟩,⟨Z2668,(R Z6326 u16 16),Z2668,Z2668⟩,⟨Z3672,(R (R Z7471 u16 16) u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R Z7762 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1104 86),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1984,(R Z5555 u120 120),Z1984,Z1984⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4328 u27 27) u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1280 121),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2180 110),(R (R Z5789 u109 109) u112 112),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7083,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4651 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1512 32),(R Z5356 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2412,Z6050,Z2412,Z2412⟩,⟨Z3441,Z7356,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R Z4844 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R (R Z5462 u27 27) u91 91),Z1796,Z1796⟩,⟨(R u53 Z2724 53),Z6462,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3727,(R Z7556 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4056 u15 15),(R (R Z7831 u64 64) u111 111),(R u4 Z145 4)⟩,⟨(R u86 Z1124 86),(R (R Z4995 u15 15) u112 112),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2029 u111 111),(R Z5584 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2940 121),(R Z6883 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4378,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,Z5267,Z1325,Z1325⟩,⟨Z2224,(R Z5814 u124 124),Z2224,Z2224⟩,⟨Z3237,(R Z7164 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z583 68),(R Z4725 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1595,(R Z5386 u120 120),Z1595,Z1595⟩,⟨Z2576,Z6146,Z2576,Z2576⟩,⟨Z3540,(R Z7421 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4864 u78 78) u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1828 4),(R (R Z5479 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6580,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3775,Z7638,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4108 u15 15) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R Z5025 u15 15) u120 120),Z1158,Z1158⟩,⟨(R Z2079 u120 120),(R Z5718 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2956 57),Z6964,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4522 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),(R (R Z5295 u112 112) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2254,(R (R Z5839 u112 112) u120 120),Z2254,Z2254⟩,⟨Z3323,Z7238,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4789 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5414 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6266,Z2635,Z2635⟩,⟨Z3615,(R (R Z7443 u16 16) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4888 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6666,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3826,(R Z7677 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7732 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),(R Z4938 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u110 Z1955 110),Z5536,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2848 117),(R Z6749 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,Z4275,Z228,Z228⟩,⟨(R u32 Z1200 32),(R (R Z5193 u27 27) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),(R Z5753 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3074 u64 64),Z7057,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4626 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1495,Z5328,Z1495,Z1495⟩,⟨(R u110 Z2391 110),(R Z5970 u16 16),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3390,(R Z7297 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R Z755 u111 111),(R Z4814 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1750,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1750,Z1750⟩,⟨Z2677,(R (R Z6346 u16 16) u64 64),Z2677,Z2677⟩,⟨Z3684,(R (R Z7478 u16 16) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3963 u124 124),Z7789,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2001,(R (R Z5559 u109 109) u112 112),Z2001,Z2001⟩,⟨(R u57 Z2927 57),(R Z6828 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z322,(R (R (R Z4340 u27 27) u91 91) u109 109),Z322,Z322⟩,⟨Z1300,Z5225,Z1300,Z1300⟩,⟨Z2189,(R (R Z5793 u109 109) u124 124),Z2189,Z2189⟩,⟨(R Z3183 u46 46),Z7108,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4665 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u86 Z1531 86),Z5364,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2459,Z6074,Z2459,Z2459⟩,⟨Z3456,(R Z7385 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4849 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R (R (R Z5466 u27 27) u91 91) u112 112),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,Z7576,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4064 u15 15) u27 27) u91 91),(R Z7840 u111 111),(R u4 Z156 4)⟩,⟨(R u86 Z1128 86),(R (R Z5008 u15 15) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2036,(R Z5660 u124 124),Z2036,Z2036⟩,⟨(R u121 Z2944 121),(R Z6914 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,Z5276,Z1330,Z1330⟩,⟨(R Z2236 u111 111),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3255,(R Z7173 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4739 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5393 u109 109) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2600,(R Z6166 u64 64),Z2600,Z2600⟩,⟨Z3566,(R Z7425 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u27 27),(R Z4870 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R Z6618 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3782,Z7646,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4118 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R (R Z5031 u15 15) u109 109),Z1163,Z1163⟩,⟨Z2083,(R Z5722 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2980 121),(R Z6981 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4530,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5299 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2266,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2266,Z2266⟩,⟨Z3341,(R Z7256 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z669,(R Z4794 u78 78),Z669,Z669⟩,⟨(R u65 Z1694 65),(R (R Z5422 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R Z6282 u111 111),Z2647,Z2647⟩,⟨Z3620,(R (R Z7450 u16 16) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z984 4),(R Z4893 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z6682,Z2806,Z2806⟩,⟨Z3830,(R Z7685 u111 111),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30756 ok30756)
