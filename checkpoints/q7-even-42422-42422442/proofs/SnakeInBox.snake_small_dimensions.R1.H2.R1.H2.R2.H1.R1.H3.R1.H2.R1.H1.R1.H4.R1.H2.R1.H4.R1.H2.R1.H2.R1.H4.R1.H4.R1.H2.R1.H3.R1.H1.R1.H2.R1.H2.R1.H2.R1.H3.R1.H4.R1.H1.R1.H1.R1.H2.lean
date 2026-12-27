import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s35024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 104465953177660) (lf 57349)) (node (lf 33538393350181) (lf 756691606870229022) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 7822320309438543102010) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1071934784021839884) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 8265069173412979130398) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 9371873843126332932172) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 1099008059235991564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 153937533632520) (lf 94562496659500) (lf 153937533632520) (lf 153937533632520)) (node (lf 138001528610995) (lf 900814488306303020) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777863) (lf 116009885728810) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1062950677062189076) (lf 16846315699) (lf 16846315699))) (node (node (lf 8486322021408760414342) (lf 918839888039215168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 105561169854510) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 7674584199774221926408) (lf 778271) (lf 778271)) (node (lf 140204578889919) (lf 8560081977201117233194) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1071971072872398928) (lf 1335443)) (node (lf 1062946280693907620) (lf 900806791724908574) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 9371900854828492554298) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 936839987327189004) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852236837) (lf 7084324435803647606824) (lf 7852236837) (lf 7852236837)) (node (lf 7584096337) (lf 9372026966613175435342) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 7674611224670521081870) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14765211796) (lf 112163272884270) (lf 14765211796) (lf 14765211796)) (node (lf 4094124077) (lf 7822257251347178405932) (lf 4094124077) (lf 4094124077)) (node (lf 729173) (lf 1062965522348212272) (lf 729173) (lf 729173)) (node (lf 8121147507) (lf 7674638258362913259556) (lf 8121147507) (lf 8121147507))) (node (node (lf 92919941079177) (lf 1144021520621748288) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 1144027563506122798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7010555456314998652936) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 1098971775351881770) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1098992666072973372) (lf 13221666949)) (node (lf 61027123585067) (lf 819742001653530654) (lf 61027123585067) (lf 61027123585067)) (node (lf 121510062301381) (lf 8855355995265201438784) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 882802288551657484) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 3359103) (lf 5436219405) (lf 5436219405)) (node (lf 105015777091751) (lf 92367030173736) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 1044936278150021134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1843393) (lf 900827140072210486) (lf 1843393) (lf 1843393)) (node (lf 34638576148527) (lf 7822347323339725979692) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 1098994321514725456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988130267224) (lf 1062939679261163556) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6789194545579406164104) (lf 112158239719491) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 7527136373262611120182) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1071957875511640072) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 1098979475960266800) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3391835) (lf 9003083079038570184784) (lf 1122313)) (node (lf 4362477609) (lf 8855301933377975222302) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 9372026958916594040896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 104457765879820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 188435) (lf 900827138461597726) (lf 188435) (lf 188435)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 1004417075643023374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 8781695092272004923406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8412490009117514285188) (lf 1008908582051905594) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 100063611633710) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 6124958618387998687240) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595836) (lf 936849888703545382) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 837764100167843978) (lf 123156242038880) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 9371900852629469298742) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 8707908134668730171440) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 129754720993340) (lf 1106053)) (node (lf 59927477755949) (lf 6862963501421172195358) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 9371846811632964010042) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 81367887151116) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 8265096195010743402526) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 9371900864724097204300) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 738668408241160206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959676955) (lf 918841537910636588) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 1080958476085477420) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 950373881993625642) (lf 2023635) (lf 2023635)) (node (lf 8121131093) (lf 1098959680723976212) (lf 8121131093) (lf 8121131093))) (node (node (lf 22542605918217) (lf 954870336271843392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581247) (lf 1008916274136809518) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 828753600028393480) (lf 1826975) (lf 1826975)) (node (lf 17114734817) (lf 828760199379959850) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1071986466035187820) (lf 872488965)) (node (lf 26941189349415) (lf 1008893184392413214) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 1080966173204283450) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 101166478606348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1387172460260261908) (lf 7822194198753371848744) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 123709085573321) (lf 9371954912317672259668) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 792711603769704462) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10551960982613777399822) (lf 123158389325870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 7379562415175108132908) (lf 499757) (lf 499757)) (node (lf 8120901705) (lf 950363986925699122) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 7010564478907416199204) (lf 8523800691) (lf 8523800691))) (node (node (lf 101716168335497) (lf 1080973874818842696) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 1080987063388209198) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 8707655911099364409352) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8560226092389193351210) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 1071986461069115452) (lf 2617319431)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 8265069192104676802624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 1071953475719790604) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331226120) (lf 3473791) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802102669479) (lf 7527091329569755938856) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 122606955347980) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 1044913185855340558) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 69823216705583) (lf 954857687056285740) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 765686706262343688) (lf 2056413) (lf 2056413)) (node (lf 1007723) (lf 8707718976887310499876) (lf 1007723) (lf 1007723))) (node (node (lf 8560118009301034123400) (lf 954876383787122766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 8855301946572114755638) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 936823494652952584) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 1044931877553012784) (lf 3490073) (lf 3490073)))) (node (node (node (lf 598025) (lf 3408225) (lf 598025) (lf 598025)) (node (lf 91882494649641645491191848) (lf 7600959365160463040542) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405666967695) (lf 9371864833728054919240) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 129749620326412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691241495) (lf 1008895937332641822) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897448) (lf 900812292504485928) (lf 105565532897448) (lf 105565532897448)) (node (lf 974937) (lf 1004399484933111844) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 738671706776043540) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88858040197222780681601030) (lf 1080966172667043898) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287689398) (lf 927843783054671918) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6241820749) (lf 639585917903945736) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 936839987327369254) (lf 2089087) (lf 2089087))) (node (node (lf 1053944578863022218) (lf 1144037459110920259) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527523827993837576) (lf 1080963974181027894) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 101167015624754) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 1044939579503476798) (lf 1597573)) (node (lf 59926403915789) (lf 7822194193255813709854) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 90163980304396) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167489029) (lf 3211631) (lf 5167489029) (lf 5167489029)) (node (lf 8929061901273685835922) (lf 8855446048566051340318) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 1144026463994839116) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 8781388847497343172622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1532059) (lf 1008913530458210348) (lf 1532059) (lf 1532059)) (node (lf 1126004372998013082) (lf 7084369473998944649260) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023623) (lf 1098994318964588586) (lf 2023623) (lf 2023623)) (node (lf 958549) (lf 747687702123823140) (lf 958549) (lf 958549))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581233) (lf 927853678659469358) (lf 1581233) (lf 1581233)) (node (lf 1585320401457348696) (lf 828755799051681800) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17047617760) (lf 1062950678538584106) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 1098982770468175932) (lf 2483134469)) (node (lf 26941189316623) (lf 6863008537417445982238) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 7822320312737077985344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461608) (lf 936842186350477324) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739465) (lf 3187075) (lf 1006739465) (lf 1006739465)) (node (lf 11437260579116744491030) (lf 9371720700947792756776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 8560081961807954444302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579279) (lf 13087211566) (lf 10671579279) (lf 10671579279)) (node (lf 35738356244511) (lf 8265006130714777223212) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 134154580066420) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 936849888569327652) (lf 16577880247) (lf 16577880247))) (node (node (lf 128104984289445) (lf 109964249989192) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907571875973) (lf 139646433427502) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 828760199782613040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8560226103384309628990) (lf 11208302727)) (node (lf 3288719405) (lf 8855274911780210950174) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 8265096213702441074752) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 12348522508) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9371765736944066543656) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 14965768204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 8707718964792682594318) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 9371954890327439704108) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 855758700151930888) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 8781587017975575740452) (lf 17114816755) (lf 17114816755))) (node (node (lf 90067113590792198824411146) (lf 1144027568137027662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 8265042165009354391606) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1098953083654209544) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 7674701315354766327856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 105564995944616) (lf 900806794946347038) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532684431) (lf 8855446071655795523656) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1062953972912341004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282224791) (lf 89620801847326) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 8265069178910537269288) (lf 1531963) (lf 1531963)) (node (lf 679959) (lf 1062965521542905892) (lf 679959) (lf 679959)) (node (lf 16174948529) (lf 828755799856988180) (lf 16174948529) (lf 16174948529))) (node (node (lf 88859811120685952352403462) (lf 102262634995770) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019321196298398) (lf 102262634922030) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101305037) (lf 8707502788712033533960) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1098969576328626214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26941055131661) (lf 6346436652957855711262) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 7600923351756606799930) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 765690004797243404) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1098979476094484530) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1062957276547874884) (lf 1597575)) (node (lf 130303739125925) (lf 9371720695450234617886) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 9371873833230728282170) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 1062939679260966924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080497671) (lf 3441009) (lf 2080497671) (lf 2080497671)) (node (lf 3422855189) (lf 1144001175227400222) (lf 3422855189) (lf 3422855189)) (node (lf 6510223437) (lf 8855446074954330406990) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 8560036925811680657422) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627475) (lf 107214866432046) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 819749698234925100) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 950363986791481392) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 7674611236765148987428) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57727649128457) (lf 107215269593152) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 1144026463994478638) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 7674611221371986198536) (lf 1843421) (lf 1843421)) (node (lf 139654084690112) (lf 936842186350624810) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 1098986069003108412) (lf 10000343173)) (node (lf 34637770743847) (lf 7600878300367170224158) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 9371846814931498893376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 1098971775351734284) (lf 1925227) (lf 1925227))) (node (node (lf 5435940873) (lf 3416479) (lf 5435940873) (lf 5435940873)) (node (lf 105015777091763) (lf 900812289283047464) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 116010825875464) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856716849) (lf 828760197500911630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014032031887) (lf 878304194132918326) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 129757338239036) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 1098979475154960420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101716705222793) (lf 954875284275494988) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 8855274924974350483510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 882806691161735176) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 936849889374634032) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8707908152260916215888) (lf 13355835527)) (node (lf 7583703087) (lf 7527136360068471586846) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 8855446067257749012544) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742797) (lf 127555697704972) (lf 7315742797) (lf 7315742797))) (node (node (lf 14295408787) (lf 837759151492251678) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 837761897721184296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 950352989393338382) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194321) (lf 8707800029585975410702) (lf 16175194321) (lf 16175194321))) (node (node (lf 95119098552453) (lf 927843783054671907) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405495) (lf 900819985864507438) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 1062924286097981448) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 828759099599880230) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815948431499) (lf 1144030864524427348) (lf 102815948431499) (lf 102815948431499)) (node (lf 40136939708425) (lf 8855364996966898057270) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 8781505937789120135176) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 8560226095687728234544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438189190) (lf 3228003) (lf 109962438189190) (lf 109962438189190)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1144024264971583560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 1044949469739221004) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1261056275651919880) (lf 774711505823563816) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 34638576115755) (lf 1144006672785539112) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 950356289807319082) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 828760197903564820) (lf 16846332147) (lf 16846332147))) (node (node (lf 127005875298439) (lf 900825483422728227) (lf 127005875298439) (lf 127005875298439)) (node (lf 175926223028284) (lf 927847081589604398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810637) (lf 7674512142180183867400) (lf 1810637) (lf 1810637)) (node (lf 17114816703) (lf 828759099868315690) (lf 17114816703) (lf 17114816703))) (node (node (lf 59926403964965) (lf 7379454321087469649950) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 864793391090106426) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 855761998686830604) (lf 16040927463) (lf 16040927463)) (node (lf 3326257) (lf 7674701316454277955634) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 107764488110140) (lf 90119)) (node (lf 26941055082509) (lf 9371702681051725103134) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 8265042167208377647162) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 765693303332175884) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 133603213631667) (lf 8855364983772758523934) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 8265096220299510841420) (lf 5436465229) (lf 5436465229)) (node (lf 1080994217999302828) (lf 6125057700878335901710) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269787) (lf 107213926809644) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 918828887084220460) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 122606955495466) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 1098979474081218580) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 918841539252813888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575609) (lf 1144019866924613678) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 8560027915313891016712) (lf 1843423) (lf 1843423)) (node (lf 140204578824383) (lf 8707655929791062081578) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1098992670636671056) (lf 1597587)) (node (lf 129754184655018) (lf 918821190502826014) (lf 129754184655018) (lf 129754184655018)) (node (lf 1679437) (lf 8855446063959214129210) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1044926379994693644) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955787) (lf 3375481) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852236821) (lf 7379472340983537303592) (lf 7852236821) (lf 7852236821)) (node (lf 114912858317001) (lf 1144027563506466894) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788374758) (lf 8560054940210190172174) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302559) (lf 113262784528430) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8264979109117012951084) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 1062972119417978928) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 8707655926492527198244) (lf 8523817079) (lf 8523817079))) (node (node (lf 101716705222823) (lf 918844288233209928) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 1008922871206674478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 7231916385199915925512) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 7674701312056231444522) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 1062977062656868412) (lf 13221798021)) (node (lf 61026049810447) (lf 9371765731446508404766) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323589) (lf 918839885153534016) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 936845484885409804) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436219401) (lf 3383707) (lf 5436219401) (lf 5436219401)) (node (lf 105015777091735) (lf 1144006672784932904) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 116009482878988) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 1098979473678565390) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033958558) (lf 918841538581725238) (lf 15033958558) (lf 15033958558)) (node (lf 34638576148511) (lf 8265069181109560524844) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 1098992666073096272) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 1071946878650122276) (lf 2056315) (lf 2056315))) (node (node (lf 8560118009301034123428) (lf 112163273244748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 7600923349557583544374) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1098979473275912200) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 855780690384879664) (lf 3408153) (lf 3408153)))) (node (node (node (lf 73735) (lf 3539291) (lf 8781713156148537688168) (lf 73735)) (node (lf 62126769446953) (lf 864777997927317534) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644899552838074382) (lf 1144019866925072448) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 107756703416332) (lf 7315693645) (lf 7315693645))) (node (node (lf 253975) (lf 918841536971112478) (lf 253975) (lf 253975)) (node (lf 9076653868811560468630) (lf 864783495485456424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 950352989795991572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 8781713106670514438158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1026913085091496068) (lf 1008913531397734458) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551866527) (lf 864793387331960878) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 6272532570977943535624) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395464764) (lf 1044936279760633894) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1053944578930204834) (lf 123158389522528) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 8855446061760190873654) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8707800026287440527368) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 8781695110963702595632) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 130854232637500) (lf 1138821)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 8265060181606887161914) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 765702099425329164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 8855392005370522796062) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192783) (lf 8855446073854818779212) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 7674584203072756809742) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1302683) (lf 954857689941966892) (lf 1302683) (lf 1302683)) (node (lf 855786745484361882) (lf 94566053429292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728663) (lf 1044951123436044330) (lf 1728663) (lf 1728663)) (node (lf 991349) (lf 8707800032884510294036) (lf 991349) (lf 991349))) (node (node (lf 57727112241189) (lf 1008911880586788928) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 1080973869248479278) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 747672308961034248) (lf 1843297) (lf 1843297)) (node (lf 17114734785) (lf 8707664936990316838954) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1099008063799459948) (lf 1409359877)) (node (lf 34637904994347) (lf 1080950779504082974) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 1144016568390189114) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 93462515236876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113259295359110) (lf 3473785) (lf 113259295359110) (lf 113259295359110)) (node (lf 1387172460931350548) (lf 8264916056523206393896) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 132505178595529) (lf 1080980466855444564) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 7010555459613533536270) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10551960982613777367054) (lf 131954482479150) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 14161477692) (lf 729161) (lf 729161)) (node (lf 8523800679) (lf 9002812838871671652388) (lf 8523800679) (lf 8523800679))) (node (node (lf 128104447402121) (lf 109959216431139) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 123153356161070) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 8781442887394336833544) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8707800044979138199594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 1099008059235991612) (lf 2617368583)) (node (lf 61027123585039) (lf 7600896314765679738910) (lf 61027123585039) (lf 61027123585039)) (node (lf 990906280989769924) (lf 8855365002464456196160) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 1098975073886666764) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7600878305864728363048) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 116010288283660) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1062927584633257998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 417827) (lf 107214598504502) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 9371900847131911159852) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 792708304429219848) (lf 1810587) (lf 1810587)) (node (lf 1007675) (lf 9002866882067200196644) (lf 1007675) (lf 1007675))) (node (node (lf 8560118009301034107016) (lf 1008919579315667022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 864791192066850870) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 1044909887320457224) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 1062946276330930224) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899282953) (lf 3440993) (lf 4899282953) (lf 4899282953)) (node (lf 106114751766697) (lf 7822320294045380313118) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405532717255) (lf 8265069196502723313736) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873101) (lf 130849266171916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 12886417590) (lf 9371846801737359360040) (lf 12886417590) (lf 12886417590)) (node (lf 729111) (lf 116010826104868) (lf 729111) (lf 729111)) (node (lf 16175145169) (lf 8560027921910960783380) (lf 16175145169) (lf 16175145169))) (node (node (lf 88859811120685952419553314) (lf 1080971125435793466) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9371810785588751548574) (lf 954865381221548078) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 761941) (lf 7010402333927667777544) (lf 761941) (lf 761941)) (node (lf 69827243663423) (lf 1044926379994873894) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 1144014369366933558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 9003056017858387312648) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 936849889508851762) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 1062953978012991550) (lf 1138823)) (node (lf 59927477723149) (lf 8264916051025648255006) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 7822347331036307374138) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227497) (lf 855774093314916364) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5167751181) (lf 3342703) (lf 5167751181) (lf 5167751181)) (node (lf 4094058533) (lf 1008893186003435550) (lf 4094058533) (lf 4094058533)) (node (lf 62127843418185) (lf 8265096221399022469198) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 828753600431046670) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671579283) (lf 1080971124496269356) (lf 10671579283) (lf 10671579283)) (node (lf 1126002723126591642) (lf 7527091331768779194412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1630359) (lf 116010826203184) (lf 1630359) (lf 1630359)) (node (lf 134706416615636) (lf 7674593222366639472676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26940786647049) (lf 1080969471201927232) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 954875276826345518) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 765686707470549000) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17047617728) (lf 1098979475557613610) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 936856480001851452) (lf 4630618117)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 1044928579017981964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 11437512784544503578662) (lf 819747494782418984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132506252353741) (lf 1144037459111116896) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 8707655914397899292686) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546511) (lf 139648916504622) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956091) (lf 8855301941074556616748) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 116011227922492) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 1044936279626416164) (lf 17114783975) (lf 17114783975))) (node (node (lf 101716168319113) (lf 1144024264971190307) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 7084387493895012302902) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 9002812823478508863496) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7674647272159237783600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 9002947961154144174142) (lf 13355786375)) (node (lf 3288719401) (lf 837756400163045406) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815684) (lf 8855392024062220468288) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9224444023324234301610) (lf 104465953177612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 107212987285534) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 7822257249148155150376) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 116012436029452) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194345) (lf 9002866869972572291086) (lf 16175194345) (lf 16175194345))) (node (node (lf 1466531) (lf 918836583665713187) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 1144008871808794668) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 882780298318807048) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 8707908128071660404772) (lf 17114816747) (lf 17114816747))) (node (node (lf 90068884532267570048622626) (lf 1008922877850550356) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 9371846809433940754486) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 7231979435594699227144) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 7674728336952530599984) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 92368171745412) (lf 92368171745412)) (node (lf 131954281685164) (lf 9371846796239801221150) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125297862) (lf 1008916275747618888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1098982770468175884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 107212987891742) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 8265096200508301541416) (lf 34638710399027) (lf 34638710399027)) (node (lf 778263) (lf 1062972118612672548) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 765693304540315668) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100616656707719) (lf 107214866939962) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 1144016568389681198) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 8781289765007005958152) (lf 1843421) (lf 1843421)) (node (lf 14093884494345342271550) (lf 8560226090190170095654) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 59926672416811) (lf 756691601904173086) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 7822284280641524072506) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 792711602964119564) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 855781789896507442) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1098986073566904388) (lf 1204363)) (node (lf 130304007577765) (lf 819741997224280094) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 8265096210403906191418) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 792724797103849484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154370575) (lf 3457393) (lf 3154370575) (lf 3154370575)) (node (lf 7852154917) (lf 774711497971826728) (lf 7852154917) (lf 7852154917)) (node (lf 7583965261) (lf 1008919574282502222) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 6494019603950962294798) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627467) (lf 105564055535662) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 9371765739143089799212) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 950373882396278832) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 8707628904894762926116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10920688686960707141640) (lf 1144019866924613667) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1613893) (lf 1008919572671741998) (lf 1613893) (lf 1613893)) (node (lf 1843417) (lf 8781415865796572561416) (lf 1843417) (lf 1843417)) (node (lf 16107962560) (lf 1044928579018129450) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 1044949469739221052) (lf 11074084997)) (node (lf 25841409253391) (lf 7822239229252087496734) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 7600977398250670227520) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 801737494051029004) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219407) (lf 3441021) (lf 5436219407) (lf 5436219407)) (node (lf 101717107957927) (lf 918826688060964904) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 122607895642120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 7674647253467540111374) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140077751713934) (lf 878307492667850806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356146207) (lf 8265042159511796252716) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 130856044576828) (lf 1007691) (lf 1007691)) (node (lf 1693419988264583272) (lf 855774093315112996) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 128105521225897) (lf 1008918479804039244) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412634141899923931268) (lf 837769594302578742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 936849886690279432) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1044936280431722544) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8781695128555888640080) (lf 11208417415)) (node (lf 3288703017) (lf 7600923336363444011038) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 1008911877701107776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 129754720993292) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295408773) (lf 878304192522305566) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 7379562412976084877352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 950356287928270862) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194289) (lf 8781587005880947834894) (lf 16175194289) (lf 16175194289))) (node (node (lf 125905692598437) (lf 927843783054745658) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117051) (lf 954863182198259758) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 1071931485486940168) (lf 1663131) (lf 1663131)) (node (lf 1144052310303654074) (lf 792724797909237798) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 129205167038635) (lf 1144030866671910996) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 8265096208204882935862) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 8707800048277673082928) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109962438189188) (lf 3309923) (lf 109962438189188) (lf 109962438189188)) (node (lf 3959873587) (lf 8855355976573503766558) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 8265069198701746569292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 1062963868517138444) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 153937533648916) (lf 878307491728326696) (lf 153937533648916) (lf 153937533648916)) (node (lf 94905178124558541550665754) (lf 819749693805674540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038938879508502) (lf 1004399485335765034) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 801722101559345172) (lf 16443662515) (lf 16443662515))) (node (node (lf 819747502366670982) (lf 900825489529700416) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 954868679756480558) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794719) (lf 6567779555349635563528) (lf 794719) (lf 794719)) (node (lf 17114783983) (lf 792726996932493354) (lf 17114783983) (lf 17114783983))) (node (node (lf 33538124898317) (lf 7600815249972386922526) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 9371810782835944980538) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 936826793187459084) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 8707718984583891894322) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 114361557975100) (lf 548871)) (node (lf 59926672416805) (lf 774706000413687838) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 8855337977568157040698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 792714901499052044) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 927828392710619166) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 8855392030659290234956) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 2080595987) (lf 864785697394393132) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 954857684640055340) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 950363986388828202) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 1044916484390223892) (lf 2007157) (lf 2007157))) (node (node (lf 1384489) (lf 927847087293972544) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 927851479636181038) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 9002749773083725561864) (lf 1827023) (lf 1827023)) (node (lf 140204310388927) (lf 8781442906086034505770) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1062977067757174888) (lf 7158066364012550996100)) (node (lf 129753983303844) (lf 927828389891784734) (lf 129753983303844) (lf 129753983303844)) (node (lf 42336231399437) (lf 1008908579166224442) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 792726996127137804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 3408249) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852040213) (lf 7527046293573482151976) (lf 7852040213) (lf 7852040213)) (node (lf 123709085573325) (lf 8855446078252865290324) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 8781415869095107444750) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10551960965571011592206) (lf 116561319460910) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 8855274919476792344620) (lf 532541) (lf 532541)) (node (lf 8120967257) (lf 1071972721602969648) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 828760198977306660) (lf 8121147495) (lf 8121147495))) (node (node (lf 97318121824393) (lf 954873085252239432) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 1080980466318344238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 7674638242969750470664) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 8707718980185845383210) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1071984262045827132) (lf 1105927)) (node (lf 34637770711055) (lf 7084387480700872769566) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 9371864829330008408128) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1044931877552914444) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080049508360) (lf 3408255) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802505339063) (lf 6863008542915004121128) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 122606552645644) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 855761998687207438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 8265096202707324796972) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 639585914816921608) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 1098968476816998436) (lf 1040507) (lf 1040507))) (node (node (lf 8560081976655523119240) (lf 1144026466477916236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6912860231) (lf 7822284278442500816950) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 855758700152324104) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 882802288551755824) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73733) (lf 3318163) (lf 9003074085033454960744) (lf 73733)) (node (lf 7583703081) (lf 9371810767442782191646) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 8855355999663247949896) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315693613) (lf 114354578489356) (lf 7315693613) (lf 7315693613))) (node (node (lf 188423) (lf 927848736225869854) (lf 188423) (lf 188423)) (node (lf 106115288719529) (lf 7527172394363048755240) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002017000365523092) (lf 950352990869733412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 6567779561946705330196) (lf 16175177937) (lf 16175177937))) (node (node (lf 1026915284114751620) (lf 1080966172666970147) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 900822184887795758) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 6493893499862860808200) (lf 6510321741) (lf 6510321741)) (node (lf 1711434935858593852) (lf 1098979475289178150) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1053936882281627786) (lf 1144037459110920227) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 1008906380142968886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8781587002582412951560) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 8781713125362212110384) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 134152767569980) (lf 1204357)) (node (lf 33538124849165) (lf 7379472335485979164702) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 8855355991966666555450) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 792723697592205324) (lf 1908841) (lf 1908841))) (node (node (lf 909820593553129611) (lf 3342701) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089971177395601554) (lf 954849990474891294) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223439) (lf 1008918474770874444) (lf 6510223439) (lf 6510223439)) (node (lf 69826438094895) (lf 8560027918612425900046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269907) (lf 954870334929666092) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078634) (lf 1144008871808188460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827015) (lf 1062965521945559082) (lf 1827015) (lf 1827015)) (node (lf 8121131093) (lf 9003056024455457079316) (lf 8121131093) (lf 8121131093))) (node (node (lf 26940786663433) (lf 1008913531800387648) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 109959216431150) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114603713) (lf 101166478753834) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 936853181466918972) (lf 2483101701)) (node (lf 61026184060971) (lf 86869472034846) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 855777391849848844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113260302033034) (lf 3506553) (lf 113260302033034) (lf 113260302033034)) (node (lf 1499191) (lf 8855211866882985787432) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 1144030862041350228) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 7231916388498450808846) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 8053440547) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 7600923344060025405484) (lf 35738356244535) (lf 35738356244535)) (node (lf 991321) (lf 116012436881488) (lf 991321) (lf 991321)) (node (lf 8523800631) (lf 101166076100644) (lf 8523800631) (lf 8523800631))) (node (node (lf 101716705222821) (lf 109962102505544) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377215173) (lf 1144037459110920238) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 828760197098258440) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 8707908131370195288106) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 7674728344649111994430) (lf 9597689991)) (node (lf 1450033) (lf 7822257243650597011486) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 927847084408291392) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 101167015542796) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8264961092519480180776) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 122607358050316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 1071934784022216718) (lf 16175194349) (lf 16175194349))) (node (node (lf 1351843) (lf 864793393975787578) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 8855446056262632734764) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 101164196659208) (lf 1827019) (lf 1827019)) (node (lf 8523833459) (lf 8560226089090658467876) (lf 8523833459) (lf 8523833459))) (node (node (lf 1400875) (lf 113260637388878) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 9371810780636921724982) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 1062924286098374664) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 1071953475719888944) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 4899282953) (lf 4899282953)) (node (lf 132503030833321) (lf 8265042151815214858270) (lf 132503030833321) (lf 132503030833321)) (node (lf 113813078204559) (lf 954873080219074632) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 134148203708428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159251) (lf 1080953531370700830) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 8265060171711282511912) (lf 105565532897448) (lf 105565532897448)) (node (lf 680007) (lf 116009483075620) (lf 680007) (lf 680007)) (node (lf 16175145137) (lf 9002749779680795328532) (lf 16175145137) (lf 16175145137))) (node (node (lf 88859811084653856798556166) (lf 102262634922019) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019871287689374) (lf 1008908577555300398) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 761933) (lf 7674485120582419595272) (lf 761933) (lf 761933)) (node (lf 14093884496544902529118) (lf 1062940778772791334) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26941055131685) (lf 131954482544752) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 7379562422871689527354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 9003074032256896827400) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 1062950679075455026) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1098982775032021054) (lf 1204359)) (node (lf 97318390292645) (lf 8855211861385427648542) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 8855364999165921312826) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 936838887815544844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094058517) (lf 9371954882630858309662) (lf 4094058517) (lf 4094058517)) (node (lf 5436448841) (lf 954876378753957966) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 747675607495917582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579275) (lf 107214597963822) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 7822239236948668891180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 116010288382000) (lf 2023575) (lf 2023575)) (node (lf 16443654372) (lf 6494019616045590200356) (lf 16443654372) (lf 16443654372))) (node (node (lf 57727649128485) (lf 1080971125838446656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 1008918473160097838) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 7010528434717234380808) (lf 15101305049) (lf 15101305049)) (node (lf 17047486656) (lf 855777391849996330) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 1044942872669356092) (lf 2483200005)) (node (lf 34637904994319) (lf 7379517371482252951582) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 8855337980866691924032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 1062942977795899404) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435940877) (lf 3375485) (lf 5435940877) (lf 5435940877)) (node (lf 11437512784544503578646) (lf 837761893560336424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132506252353737) (lf 14160748556) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 8781442890692871716878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819095703) (lf 139651063988270) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 864785694508711980) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 116012436029500) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 1062950678135930916) (lf 17114783927) (lf 17114783927))) (node (node (lf 128105521160357) (lf 1144024264971190339) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 7600896327959819272246) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 101164197052424) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 101166881407024) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 9003074061943710777406) (lf 10134610055)) (node (lf 4362477615) (lf 9371783745845017919518) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 954868682172563520) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 107764488110092) (lf 1941613) (lf 1941613))) (node (node (lf 172037) (lf 819744752982736926) (lf 172037) (lf 172037)) (node (lf 105015642742935) (lf 8264979106917989695528) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 129756532932620) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 7674728318260832927758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351717) (lf 918836583665786938) (lf 1351717) (lf 1351717)) (node (lf 96114251527134608856891438) (lf 837769590141796398) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056403) (lf 936823494652559368) (lf 2056403) (lf 2056403)) (node (lf 17114816699) (lf 9003056033251550101540) (lf 17114816699) (lf 17114816699))) (node (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 8265060179407863906358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 7674701293364533772296) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 8560172052492199690288) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109960357789828) (lf 3162467) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281685160) (lf 7600977379558972555294) (lf 131954281685160) (lf 131954281685160)) (node (lf 8191291231262545068174) (lf 9371954905720602493000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 936856480001851404) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638710399019) (lf 9371900844932887904296) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 950352991003951142) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 828759098391920660) (lf 1990771) (lf 1990771))) (node (node (lf 127005875314855) (lf 1144016570873266234) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260913) (lf 900825483422728238) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (node (lf 17114816759) (lf 9002947947960004640806) (lf 17114816759) (lf 17114816759))) (node (node (lf 33538124898341) (lf 6715371534432717832222) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 8265006138411358617658) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 101164599328780) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 1062947375842558002) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1044949475108126800) (lf 1335435)) (node (lf 96768634470564) (lf 837756396002197534) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 8855392020763685584954) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 101166210138124) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301854223) (lf 3482023) (lf 5301854223) (lf 5301854223)) (node (lf 7852154901) (lf 6715389554328785485864) (lf 7852154901) (lf 7852154901)) (node (lf 6510223433) (lf 9371954909019137376334) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 828755799454334990) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269909) (lf 107215269134382) (lf 1269909) (lf 1269909)) (node (lf 4094124077) (lf 7084387488397454164012) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 1004417077924724784) (lf 5973385289) (lf 5973385289)) (node (lf 16443539668) (lf 828759099465662500) (lf 16443539668) (lf 16443539668))) (node (node (lf 97318121824421) (lf 1144019869408149568) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 1080977167783411758) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843409) (lf 828759097586614280) (lf 1843409) (lf 1843409)) (node (lf 3162371) (lf 1062942977796046890) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 1062963868517138492) (lf 13221568645)) (node (lf 61026049810471) (lf 8264961087021922041886) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 7822338327135587500096) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 101166881308684) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288440841) (lf 3506557) (lf 3288440841) (lf 3288440841)) (node (lf 101717107957911) (lf 927833887449923624) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 116007604027400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 101164599705614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1581215) (lf 900819985864507427) (lf 1581215) (lf 1581215)) (node (lf 69823350956079) (lf 8265060173910305767468) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 950373883335802942) (lf 614427) (lf 614427)) (node (lf 1693419988264583256) (lf 936838887815741476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 128104984289417) (lf 1080976073842098252) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 9371783759039157452854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1044936277747367944) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1062950678941237296) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 4362477613) (lf 7822284265248361283614) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 9371954901322555981888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194637) (lf 130854232637452) (lf 7584194637) (lf 7584194637))) (node (node (lf 116558232961156) (lf 864780749256523806) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 7527136365566029725736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 116008006680590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 9002947934765865107470) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774711505958748292) (lf 927848738104918074) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200686117047) (lf 1008906378532012078) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 1098953083653816328) (lf 2056347) (lf 2056347)) (node (lf 7852630077) (lf 101166210318374) (lf 7852630077) (lf 7852630077))) (node (node (lf 129204227498123) (lf 1080987066810892384) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729796874309) (lf 8855392018564662329398) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 8781587024572645507120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 918821193455861790) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 8855365009061525962828) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1071971067906097164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056275651919880) (lf 94561087356963) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 94905178124558541550600218) (lf 837764092583591980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777875) (lf 950357389318963242) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 9002812830075578630164) (lf 16846348531) (lf 16846348531))) (node (node (lf 1035927981128999074) (lf 900825483422752832) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 175926223028272) (lf 1008911876090232878) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 828752500516749320) (lf 778319) (lf 778319)) (node (lf 17114783935) (lf 7231916403891613597738) (lf 17114783935) (lf 17114783935))) (node (node (lf 59927477723179) (lf 8264898036627138740254) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906181) (lf 7527172404258653405242) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1044913185854963724) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 9002866889763781591090) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 127555697705020) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 6715389548831227346974) (lf 33538393350157) (lf 33538393350157)) (node (lf 7969930299079227113608) (lf 900822188109135930) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 101165002031116) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 9371873817837565493278) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 954875279242330188) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 828752500919402510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080595979) (lf 878307491996762156) (lf 2080595979) (lf 2080595979)) (node (lf 102816351084699) (lf 1008900880973807660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 950367284923760682) (lf 1728711) (lf 1728711)) (node (lf 958579) (lf 1062930883168141332) (lf 958579) (lf 958579))) (node (node (lf 26940786663461) (lf 927848738507571264) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 954873077803057198) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 6272640657369000624136) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 9002803834970951778346) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1099005864776204392) (lf 1089541)) (node (lf 129754184655012) (lf 954849988058660894) (lf 129754184655012) (lf 129754184655012)) (node (lf 59928820162629) (lf 9371954898024021098554) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 801734195516096524) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86871016292486) (lf 3424633) (lf 86871016292486) (lf 86871016292486)) (node (lf 1387172460931465236) (lf 7600833269868454576168) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 132505178595533) (lf 1008922872817385556) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788374734) (lf 828759097989267470) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10551960982613777399830) (lf 123156241842222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 837764096744439852) (lf 4362575917) (lf 4362575917)) (node (lf 794713) (lf 1098994319367241776) (lf 794713) (lf 794713)) (node (lf 8121147447) (lf 801730897652367396) (lf 8121147447) (lf 8121147447))) (node (node (lf 128104984289447) (lf 1008916280780783688) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 116556286296110) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 7674728333653995716650) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1099005860212703292) (lf 1006706695)) (node (lf 61027123585063) (lf 7379535385880762466334) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629957) (lf 7822347334334842257472) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1062946276330831884) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226124) (lf 3441023) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 116009885581324) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 936826793187835918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 34638576082975) (lf 8855392013067104190508) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 738665108095467528) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 7674701308757696561188) (lf 1007731) (lf 1007731))) (node (node (lf 8560118005452542083208) (lf 1144026468625399884) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302181895) (lf 8265006136212335362102) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 882780298319200264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 936845484885508144) (lf 3473689) (lf 3473689)))) (node (node (node (lf 335881) (lf 3375457) (lf 335881) (lf 335881)) (node (lf 7583834161) (lf 7527172388865490616350) (lf 7583834161) (lf 7583834161)) (node (lf 114912858300559) (lf 918844283200045128) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 127550328635404) (lf 7315497005) (lf 7315497005))) (node (node (lf 450583) (lf 954870333990141982) (lf 450583) (lf 450583)) (node (lf 105565532897448) (lf 8265042157312772997160) (lf 105565532897448) (lf 105565532897448)) (node (lf 729159) (lf 950356289404665892) (lf 729159) (lf 729159)) (node (lf 16175177905) (lf 828752501322055700) (lf 16175177905) (lf 16175177905))) (node (node (lf 1368103) (lf 1080966176089964602) (lf 1368103) (lf 1368103)) (node (lf 864796144299327646) (lf 918836583665713198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794717) (lf 828740405888663560) (lf 794717) (lf 794717)) (node (lf 1711431637323710524) (lf 855775192826740774) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8633913990596238000266) (lf 1144037461594194016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 9371954895824997842998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 9002947931467330224136) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 9003074054247129382960) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 936853188446388286) (lf 1335429)) (node (lf 59927477723173) (lf 7527046288075924013086) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 918836586618650682) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642341) (lf 101166075904012) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489035) (lf 3162479) (lf 5167489035) (lf 5167489035)) (node (lf 1089973376418857106) (lf 9371900839435329765406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7583965263) (lf 9371954907919625748556) (lf 7583965263) (lf 7583965263)) (node (lf 110621361578709332567834702) (lf 8707601871202370748430) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 1126004372998078618) (lf 6863008545114027376684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826967) (lf 1071972721200316458) (lf 1826967) (lf 1826967)) (node (lf 958565) (lf 828753601907441700) (lf 958565) (lf 958565))) (node (node (lf 57727649128487) (lf 1080969471201902627) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581241) (lf 1144024264971190318) (lf 1581241) (lf 1581241)) (node (lf 12986944728738600517712) (lf 6494019600652427411464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16175079617) (lf 936849888971980842) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 1062953972912341052) (lf 4630585349)) (node (lf 34637904994343) (lf 1144001175226794014) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 7600959383852160712768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 882798990016725004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113260302033030) (lf 3539321) (lf 113260302033030) (lf 113260302033030)) (node (lf 34638307680295) (lf 774711502937882664) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 1080987063925211232) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 7674638246268285353998) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579287) (lf 8053612590) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 7822284272944942678060) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272277) (lf 134152767570003) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 855785095276511268) (lf 17114783987) (lf 17114783987))) (node (node (lf 97318121808009) (lf 109959216431171) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111478853765) (lf 131949449314350) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 801715504489578504) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 9003074050948594499626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 8560172060188781084734) (lf 10134560903)) (node (lf 35737416622125) (lf 8264979101420431556638) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472298815690) (lf 9371873836529263165504) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846250155) (lf 936846584397053964) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322675) (lf 819747499211669544) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 14160461836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 7674701296663068655630) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368227) (lf 878307492936286266) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 1008900882584829996) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056415) (lf 74770817318920) (lf 2056415) (lf 2056415)) (node (lf 8523833403) (lf 8707800041680603316260) (lf 8523833403) (lf 8523833403))) (node (node (lf 32438747504683) (lf 113262784872526) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843527) (lf 7527172402059630149686) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1071931485487333384) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 1098975073886765104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261111943) (lf 3490145) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607917) (lf 8855337962174994251806) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 9371900862525073948744) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 936853181466918924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 12886417576) (lf 9371864816135868874792) (lf 12886417576) (lf 12886417576)) (node (lf 974931) (lf 122606552842276) (lf 974931) (lf 974931)) (node (lf 132506789224625) (lf 6494019607249497178132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88859811120682653817520134) (lf 102265521111098) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656606) (lf 1080966172666970158) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 8559928836122088685576) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 1071947978161750054) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33538393350187) (lf 139651063988344) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 7527136375461634375738) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 738668406630367244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195179) (lf 1071957878330212402) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 936856486981271620) (lf 1335431)) (node (lf 130304007577771) (lf 774706005379743774) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 927843785873408058) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 1044925280483049484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 1080950780041494558) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192781) (lf 9371900865823608832078) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 7674593210272011567118) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12550660251) (lf 102265520603182) (lf 12550660251) (lf 12550660251)) (node (lf 4362575931) (lf 8264961094718503436332) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002143725928598) (lf 122607358148656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443654356) (lf 765702100633337892) (lf 16443654356) (lf 16443654356))) (node (node (lf 57727112224777) (lf 105564055994432) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 112158239719470) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 7231889363602151653384) (lf 15101305041) (lf 15101305041)) (node (lf 139654084690112) (lf 882798990016872490) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 1062957271447273532) (lf 4630814725)) (node (lf 61027123601455) (lf 7527091324072197799966) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939107644646129676) (lf 900825486644019264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992018976014504) (lf 1071950177184858124) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288457225) (lf 3391869) (lf 3288457225) (lf 3288457225)) (node (lf 11437512780695877238806) (lf 864783491727212584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322191048) (lf 950352988990685192) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913457) (lf 9002803819577788989454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12819095695) (lf 837769597188259894) (lf 12819095695) (lf 12819095695)) (node (lf 35738356211743) (lf 9371810775139363586092) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 129756532932668) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 1071957877390688292) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 8264979114614571089974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 855785093397463048) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 855785096081817648) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 8707800059272789360708) (lf 11208351879)) (node (lf 62126769446959) (lf 7379562407478526738462) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806735) (lf 9371900858127027437632) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194667) (lf 114361557975052) (lf 7584194667) (lf 7584194667))) (node (node (lf 696341) (lf 878301993499017246) (lf 696341) (lf 696341)) (node (lf 135802505322663) (lf 8855274917277769089064) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 129757338238988) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074417) (lf 8560226076996030562318) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88255274378863047984037892) (lf 918841538850160698) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96114251522628260181950494) (lf 864791188308672558) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1728667) (lf 1044909887320064008) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 765703200144965670) (lf 16846315707) (lf 16846315707))) (node (node (lf 90068884532266470469812234) (lf 116561319755860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8560145008904202862600) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9002893910262034235440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812293645844612) (lf 3195235) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564863656) (lf 7822338308443889827870) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297806) (lf 1080973869785677896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 1062957271447273484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 153933104447496) (lf 1144021518340046878) (lf 153933104447496) (lf 153933104447496)) (node (lf 33539064487979) (lf 1008898683561574440) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 116009617293350) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 792714902304587796) (lf 16577896691) (lf 16577896691))) (node (node (lf 127004935774343) (lf 1144021520219095098) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702576) (lf 918839882200645678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810645) (lf 666607515668217864) (lf 1810645) (lf 1810645)) (node (lf 17114816751) (lf 6567833617236861780010) (lf 17114816751) (lf 17114816751))) (node (node (lf 24741897609229) (lf 6862945487022662680606) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 8855301948771138011194) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 78069352218636) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 1098976173398392882) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1062963873617641552) (lf 1597579)) (node (lf 1062946280693907620) (lf 864777994169073694) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 954865383637680186) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 91263491948556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301985295) (lf 3506545) (lf 5301985295) (lf 5301985295)) (node (lf 4093943829) (lf 6862963506918730334248) (lf 4093943829) (lf 4093943829)) (node (lf 7583965257) (lf 1080977168320561230) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 765690006005432334) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1810581) (lf 109964249595950) (lf 1810581) (lf 1810581)) (node (lf 499771) (lf 7527109346167288709164) (lf 499771) (lf 499771)) (node (lf 8120901717) (lf 1044951123838697520) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 792723698397610020) (lf 2023543) (lf 2023543))) (node (node (lf 101716168335525) (lf 1144019866924638272) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336097181701) (lf 113257751363630) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 792708305234821128) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1071950177185005610) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 1071971067906097212) (lf 11074183301)) (node (lf 34637770743823) (lf 8855256897381701435422) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886871749) (lf 8265060184905422045248) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 96761050169356) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435924489) (lf 3539325) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669491) (lf 1008898681950552104) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 936849887092932622) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1843359) (lf 900819985864613942) (lf 1843359) (lf 1843359)) (node (lf 69823350956063) (lf 918828890037256236) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 1062965524495695952) (lf 1007643) (lf 1007643)) (node (lf 1693419988264484952) (lf 1044925280483246116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 128105521160329) (lf 112158239719459) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 7379562420672666271798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1062950676256882696) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1071957878195994672) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 9003074071839315427408) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 8265006123018195828766) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 1080969471739166784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 134152767569932) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7822284270745919422504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 950373880114577422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177961) (lf 8707908115977032499214) (lf 16175177961) (lf 16175177961))) (node (node (lf 1026915284316102818) (lf 954870335869190202) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911309471) (lf 1080963973643681838) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 6051171642093026263048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711434936395595868) (lf 855785095410728998) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 129205167022219) (lf 1080987068958376032) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535120437257) (lf 954863184614424630) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 9002947953457562779696) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406267060242) (lf 9371864810638310735902) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 927853681478058060) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218401956012) (lf 1062977062656868364) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 153937533648904) (lf 94568939110444) (lf 153937533648904) (lf 153937533648904)) (node (lf 105015911276715) (lf 864785690750468140) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 116010826154026) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 101165002358804) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035920284480454790) (lf 900827140743299136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223011888) (lf 1080969471201902638) (lf 175926223011888) (lf 175926223011888)) (node (lf 1040479) (lf 738665109706276872) (lf 1040479) (lf 1040479)) (node (lf 17114718399) (lf 7674638261661448142890) (lf 17114718399) (lf 17114718399))) (node (node (lf 59926403964941) (lf 8855193846986918133790) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 7600959380553625829434) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1062927584632881164) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 8707800049377184710706) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59401f8d79052a37220b2c4d91b6205340b285eb1bce0a5c6e447e78f4a1f9a2e6c5cd0c7a1fcc43ec5a70f5621f2893cd550bce082c6f146f589b236c437a8dd51b76372414b8de7224e0e061c082eaa24f17ac37a8dd521b2369465f8cc11b920a546dd8d79033e06d416182c51b1a08cc1188de51ada1c74887c4d509b6145c204839700b211c430183d48deb43646d2822f1b1a1a0e0cf8dba89b305343418d79007e13640b285e70bd6378c6f3875d1b91173631e81d289b31a0c6bc80cf007e061486c8da5029a07ac26c8d99221e36ec0cf81b521da36341148de1055a438c2fa90690fda1fbc3f885b50b76170437a86fb0eae1e7c3d187a51bce1fd43f288790b9a05b400280450b4e009431f811b1bca0c44893912984d20dcc17551278d5a44963bf86a2a24719e4890c6430c8a157a871d0d921c63692887c4d90d0635e4067814d05120ab46dd90eda21e366226cc6831af2033c0a682191b92378c26c90e721d9136610c8de31b92056c0f580cf007e061486c8da5029a0bfc184830703b2076c6ea837509b2170401280451b76067c0da8d8d1bc208bc2fa86bd02da447e13491158fc622c43fa44d9a1b236946e48dd506ea378c876814d20d23754067803f197e330488a911b0732157c26c871aa237171c0128179223544766aa8de3072a376c226842d1241446e2e380250e6e446607982e0a22b053483480cf007e43646d28cbf1982067c17282bd057e363406e822f09aa247428b85c707a60092341c6831b32445488c85eb1bce0a8c6e45119829a0594005800d22320a3c2dd81e6a233034c1838dc90546379c6ec91118aee048286bcd5521b236941038dc88d0743646d2868303e23552341d111055a44546dd81b51bc2073486c819f045236340c28da521ae179c2f686831bc6376c2168d54a1af17d40a68165001a009c021828d1aaa376c2dd90d7084610b43408de2a22f05342f586fb02ca0034146511582b637241518de722271bec38a51119b760734887c18521b236940cf81b51b1a08a46f085f502d61f943d187ef21c7355403f81f103a1436686c90e31b7544363f2910b91661fba884c64703c9434611c90d11b31441e373867aa20b044418750d1848e09148685103829a0592880c395008617b41dd50ff8efe1e6287ec2ff0d5143ae0a685e102bd43a645887ec88a7191c33e444d88a6151c22650d9829a086c10a8de31b9235546cc90e921d6376c2f690d902c543ee1ca83bf004a15e420c844ea1f3005406e50f7a14e04823dac8650f6943d629890f38aee1382878c7b321df228441450eb9aaa086c6f18dc9042a3664874814d21d6058c2f590ed8eba379a875cd550066086c6f1842d042a366403f81eb029a06140ce81b11b1a37842fa90eb0f3e4352875cde31aaa174c1c9807f0c7a05246e487e30fda21d478281d503ae169c6b6823905e20bdc37a8dd51b620a3c00a801b026e029a874c07f0c7a05240f5814d001a009c021803f1bb635e41c985d3085a02543d887b30f3e1e943f6882903ae0e9417882f7099636c46f390e78df60a3a871c1ad029a05846ed90e302be00fc6bc8d55004e002c1c9814d0b5617242f385eb1bc6379c21684cb074a20a43d287b303ca3664872c07f03fe0252871c1ad02bb05340ae4161829a010c2f68160a1c3222486fc8a10fb94376328808b03cd436e2f586fb051e00340b250d9835a36ea86bc07f21aa1e7c3f187ed02d60744156827b05e20a246d850d58f620252869c7a510f2169a868cd6d1bca433e04290cd8c9a0792341c5c90bce378c31e86bd03a619a43f688b1110919fe33f85ab0d053c160a4804b047605b2775c7b710b7230c3e640af89f61f44454885a815b02b400980ae9bb31bec38c4dab9b02372414f8d789b43368477582a31e7d368615082a51e09366e02485f502d936561ee8dde845736541158da1048236aa115c22d045637626cacd8f1b3608dc6ca50cb821e4326045855ea18f1bec862c5dd0e25430e043855ea183021432381e8a17f0df485ec8a71152206a31bc89d106508a66c68da50452366231ac6370b5218d285dc6f104e942e612c8251166542de2c184c10a5e145a85ac583094a105423a50978b0a425a859c3fd07e2145a858c64d0d4942be32781e4a04b42bc36086bf204942be7dd86bb1f7942b618990ab8eb21d5c2e34115822604ec08a8024881f17d40b74409881e140420450a9872a136c2f483be8c9705342f681648c93192c324855ea14f04340878024a14b21a4851c8b9109d428608a808ca13f22e4434509d882610c2424c41d08f51dd62c385170eea157a3c0c5870a2e1e042af47ad8f5a2122279c4f909e61dba84dc585079210542518474a133160c2549097879211e284ac3c90b0612a423a5093882a1122848c7550e020a3a354c64d03d11a9e35485b30d4d423e07f908d8f9a230c3e0508b8e6a0db2844c58102121d3c09490878ede42163ea88711195420e28b87370b8d0c360f081e50222193c328855e86170c342ae830a822703ac089813aa10309547db507f8bba18ba83ec31706f141ee13d82b4a0f314b439e50778d6a1ac482150758af6146c2b18590a0e703a409350719bca378c3598da4a0df15ec25085270b2541b62b2857b09321636293858ca0d700fc0b25069819e0a32833c14502ad) (ReplayFast.packedGroup 6 0x5a40f582171b32355411c8171116209f20b8c7e30fda07420b4c15320e20aec6c682b90be237548688dc9064a2bfa001cdc920e20aec6c682b91baa16941408153000a36046f1820f1aaa000c86881690c72376a0b4c04101ba3724002840f1b01000e0028d8102a6169483882bd05720a0415d8d8d1bc605a43ec88b10fc635540188145055a372410787ed1baa07446cc87df10ca20ac2ea82bf197e33040ec8171048a35b400184c92166376c1ca804109a61e7c0124003800a36040a29071055a372410781690fb222c43f682bb1b1a0ae46ea87e303a236642d281d902a600041408d550fba22843d98889000610b46ed8395008243e40124003800a36040188145012a000c873816f030a062c13a86ed1bc1439e0028d810baa168c2fa86691bc21ab41dfc1bb04e905c60028d81028a41c41568dc91bc6083c0b487d911621fb415d8d8d057237543f181d11b3216940ec8153057a0a046aa80310fbe219441587dd11421ecc15f911d21ce05c46ed844d085a0c945bb4171800a36040a28041004a01141df81710bbe17d46f050e7800a36040188de30baa372426490b31bb6103e26d840e82d300146c081691b9200146c0820f0baa05140ab818505dd42ce1c9842d0749379e87487d89b57054c37d828c9af3054c380828c911b2194415481182ca1f623f7c18b1b191e8e2f187148b4b00041c685f102a600146c081450f460ab415c82bb1baa36343f788111bc217442fa818b02ae1f6445887e302de05ac0258239048e35b46cc85a51bc9204600087f783760bba3f7c153000a360401a8d79019e439c6e4840f8542379a1dfc0051b02051465f8cc1077e0ef421190b31bc2062c2078003012a35523d1c153000a360414582890df6033c6f382a51af117c66e480051b0208346aa41d184720bd40e981d10b46000c0b844d98bf6171a1aac3cd004908a603f8094800336940028d810002061c6c681850576054c0ca84d8800322346d281531b1a00041188229046608bc6b68de51baa021487e40019b4a000445887d91b9200146c0814504020a846f383551bc617540b4815686ab054c37d87a3000a36040a28cbf1982178c1aa81571b5617642e890691bb6378415f83950082136c85983bc86ab00146c0816980623552000cd8d1b4a41c440887ed0fc6054c0028d81028a0ab43f782b902d217c42cf85a30bee37540008003009637946b690ed02ae07543ed8d991166193404287f703d20bc46e4837504d20d5435687690d4543b600290ed1b0141c60a99071051a1bec86bd0d71bcd43b61008dc8a1c700146d55071800a033c6d547ef800a36040a282ad057636340c3816a84fb01fc0028d811baa051413e81d105ea37223d1c2bd01a20a3213ed0711b1a1fbc3d187e50fb207340028d810062375413e8224a1b71ab4318427d800a36040a290d71bce178c86d90670b3e05ac157827ca1b7178c0028d81197e33040c28187031636946dd8de10dc637246d586310c6a0a4c2da85b90bfa17ec6d890690e320af486cc5310a2d435e0028d8105423722854c4db0e3941c64468dbaa0d71ab413a4abb808242a2446c14f000a36046e48dab05260a846d88de705761bec83448798c8219ea08cc11b023200923f8c8c311451f9e3f887e71e091e763ce800690ef17e436991248f431e8400348298bce19ea3fdc64f0abd1fd60a6906a888f111c21f855e8f9703fc3d7c7af0f951fce2ac844e82c705342f081628f57179c3d2c14d02c51e7e02c85168deb0e541df468380ba145a31cc44d085a2c0a2e6c05702fd169604286a889b305f42ff8de082bf05340af4027829a436a002c027000a0c7c6e443818f5622320b2c8b10fc5009e0a38d8d0d0605246cc814d21ae009c2f3821902bd001686c8da5029a00140b281eb224e057a0b2c005029a05942f38163007e37246bc82a3052a379c13ed1131b61059600280268197053402185ed02c5009e0138de71bc643646d2814d1b92355414b82a31b7636c46bc803f02c616b42f085ed20d237846ed844d05760ae42168d8d04fa3752013cde321b236940a685eb02c600340088027008600fc6aa8ddb089a35e42168165019618e431d863d1bca36646e482951b7636c437d90e7051a171c17f82bb0bf237546c68de104fb063c1178aba82cb378c6d286ad0d7a41c46f085f90c61032e6f185d3085a0e4c33488890f4a20a406b83a4800b36ec37a84d91b62061486c8da5033e06d46c68de10bea435c0b281590b9a08646e48de3052a0a5c2e586bd1af2379c13e80cb000a0e4c2d2816d1bb61f8c854879f08462214334427d84fa05ac3f1879f0fea0c9413440cba1b236940da8de11bc61af42e58d551b92067c6c685f5030a32fc660838102d61f8c3f2879f0f461fd43f987fb10ee09a413f85a706ea02cc065863b1baa35b406e8de505860b148874381833e363415682af070237523f9c7f52251173686b81b51bc2067c6c685f50dea13646d881851b3243b4871827d0fde1e8c3f2816d000a1fcc6f185cb0b991fce0cf8d8d036a37842fa81850dea05946cc90e30fde1e8c3f2816d000a000c00087f10f4a21e43f6879f0f6213646d890ed04fa05640ad90d71b92355414a82971af2379c3f98ddb2152108c04a47f38f62173c2d386390c7e37943668095084619e20b2c4d91b62)) (q (ReplayFast.packedGroup 6 0x474604d8afea33716041a69072a2130f248cd48558c6e1f1a411c87110a91efe41187be9083230c420410182a2442207bc10109d603da8cec803102d463e07d9189a346206a8bcc4c1231d444e2609112a2ef21cc8a9c82106fd226e44e889a955b1cd45569190a28f205c1be512d8956425a867c74b0e462aaa45bc58122591f3639e82db85b622da13bc7cd028209da843c33101c60de489591469563160412a809b23120dea550d07d23c627c68a4881884ef2a844f88ab10f9a1e2413b917905de2abe1928fb4955b1d541b08117219e47ba4f8c7cd028227c2555c34b155315fc8434aa58e162a7e29691d293e32abc55087230afe1f3409f89f1067e038c8f488c3102e467254dd1390e7923e62bf91528f9b2aac47c8aaf0a4a15ec2b3859110ce230c3e68a9b153e04f44f880e30212474254dca9b1562161c47c87550f162ab41c8838f15562abc292857b0ace164443588a90f8a21bc43888ad10d222e445b886711861f34385813d022227c40719177024a03ec3a0853f01ae1d7c55486bd0aee2a9254dcaab155e149447c8723027a27c40718a9b0fab15ec1a9809b23d204ac46187d510ce21c42c888cb0a6e1dba8f7c58901e2045c09d5159882a157a47ccaaf15562a8447c8a9f229f0c6c54ec74b0e162a8a47cca9d22b21cd42c3914f155e2aac55085250af623e43aa878702220c44326879b0ace0c9434c8591153607944378013010a21c40bf881f06f20dfc11a822f1d2945665588aab1542456455791ed8e4614948db514f95562a8454e832b23da2ac41b2836113e22a7c54d81090af6026c8a78128a3db2aac5578525065647ae39191b78af6159c3a291b6a3d31f3446081270a7e1dba552ca9b13e2026c6898ea70abe02b420a8467154a12647dc51e78a5a038c38591d2a3cb434439e42db9172229216cc2d90a2a0b6a8f1c74b0e1645a28d6d1ad0e71421e8438126a3c315242a5830ea3bf12fc38484d0a3bb1c8c1999152a3b7049c8ecd12b06f9475e23480aca3ab44a41bd51d1a2ee04928e6c6af0ebd44e685188a4954f1c8c8a14aa38af614942b39138953b2a9c5578a9d0e4e47444f8858101d2050455585250ace47342c8886f10d621c445488ad0f8a1cf407f87050e1201a45548aa321eb130487a51cd953a2abc296872701a647348e9c0fb21a241e28e8c13d154d201615a82fb100a203645c880c8fe31fc415a48039186200a8e7c8a50e7947363858aae8fe31fc440151cba2be228a42cc8c310b213ea8c5c72f0e66171a553ca9d1542472c2c18573027e0bb44f891cd1562462c54f81110eaa16743c48aad04ee099c7dc8d13091e126c2af8aa7082a2a928c5c337229e462a8e6ca9d15421d141929150a3972a745578727155647262bd85250ace16444378871115a471e3859078a1e7130487951c58a7e456a8e1c7050e79453e3e6831b229d20864118820a2c721bc18d9162a38309541be51bf9192211e44e8846a37b01a407f51bb8e161cf28dcc69d07921054239507b8e4e41ea8dbc76f22c21642867d0cf062146d630a865d208546ce29486150e7d45be2bf835322dd46c6262855ea35f131c26080dca35b13d41f551ab8e8a456a8d4c06901f145568aa80e310e6049c3ebc8230fad201e15a88a9100d469e07d91a590d6468e45487c4a34315cc270512da25a049a8b1d16306f1467e13c830ea2a30ce48a8915ca25344a4460519d864a0de28cdc69d08e545ae2bd81090b1e219c46180e3068e45aa8b6d16d0f99466623486a4a32f1d4c3a885c6a32b13143a88702a3271f548b1837aa323161c3aa83630f0d138626084e0a31f0e9c26e518d8af645528c5c0e9228d462640f91330251461e2ed867aa30b130426e518390e221ba8c0c0cf051145fe84680faa2fb038c8a3407b879a145a03cc079001201ea8bdc49d0b1945e612a8a9aa2ef026c54d5175897e035c268517384ae0df28b8c74b06361d8a8b7c6890ee144ee2bf913aa2db230c433516b8f9a049a8b4c31f0ec544ee2c8886711861f34460913aa27f148425f913ea2cf0de48b2c86f22c721c440f5141864a449a427d141109d4586433915f918623028aec57f0e5a0ce43b7515b8afe1cb41a8876ea2b30cf454d51578a721d8a8aac5270b21454e3b791519182453e461881706f14536084874b0b0203a413d834305f6203445c87cf024d452e1e4840ca29322e445b51478b020cc40848126a28b215443888bd0ec520be42788b9105d21464548850a28715fc3a291270ede22dc8a0c8b9118944fe26880fb227b213c45c87c2a277049c27c876ea2731d8c2c8909fa13e22da89bc09d019144d629f8762a26721c43ea51318e7a44be4378871115944b61bc912b8f9a44a64618816a24f1d143b15125883e157a0abc03702ad4476298857709bd444e2ba83a709bd443e29680fea1fb107484a50ed8c12181c28b50e78c9a1a8a871c5bf0b6601440bf50d1915a42a643887c8a0e317a48544d8d8bb618c2450c0890abd20ae2fc81c6800300046dd47ed8c8e078a3f1c5bb0cf51f7637185db0bfe069c31846398c8208922f8c63f048602040ea45a58bfe069c2e6440f810e11b413ec0a703a3015428b41718bf21a8a0b4c08104760752001c08503c90006000838d21c6372483882bb1b1a0ae46ea82ad000200146c081450006) (q (ReplayFast.packedGroup 6 0x1e6c59885670286042c2938591120a241c2c7886b10ea468c9438b2f166a488494190b9165201a49449291809a4a3e03a8039024142e62bc862d074e14c485c8408a51b10642255283966a2cc42b385270b1e21ac8d1887525062ca4034813b23d62c44945c0e701fd4886078870b24414a0e59a91790e0a47bc9418b10a51336c46c0829901ed42e6889807100de42e2943cb310a4e15e40858b35249a4a160698120a3d70cac1b291eb166d4a0e078813b06ca1e52940c3c308b949fe9298b2ca0af13245958b2900d20e744389057007a0ee293ed08900e949ee38491ad8c2a46b2438caff04e621c46d252798bc619ea93bcb2d013e2bfa93ac39b099949ce20b855e916703cc4595271a26604aa937c85b10ce4872936c5630e1241d4852d0a5099949ae42d8124a4d3133c85188692439499e401907aa4cb11942af526388c246fc3b847ad8f5a227a930c0eb0049497e391925d8e8a1dba92dc65d0d894966293827ea4af17a41dd5255a272133238ec41508e51c5e38e85ad0e2d473e29087090ad6134489f90a309f2473a1ecc7270a4212fc384856b23de228c452885921460f64266525388261172928c53d08b9493e2e89066a49b158c384924b8b1e429426852498c0a060a923c6490d49217e31d87a78f4e217a922c5df0775490e357845aa483183430a8409165148fe89e80f8a23305cc88c4f0b96662cac33f865d1e1548f638491eea47748ec07f464b8086192a91dd1a310d609fa91cc86704fd48de209845aa44347bc588517b8a761d928b5c0410775442621e855ea1f71d148b750cf8bbe0eda85cc44b01b2106401250b387921012844c039007a137a6cdc0f31187014c28b48b98caa1d7a459c0ed004922c62ba83a722f2113422585e3082e19ea454c04121f5229e2be9220822b162408a430d82a20c3244ec109219d224e293916a911f0d2c844483f854620fa443c4ab221115ee2bd917a82af17640ab47ed82a21fb20b4c14702d1220e2e990b290e3095485c45938322366a094c581025109fe2bd859283ab052c13f416d828e05b20b5c14702d505260a481d483af05240eb41d38292074a1d0c39307410e8e1c983a2874b0e4c1d2445d8afa1172268c4bf09a1133625f84cc8edf15fc3b7412d8b0204b2092c581024904ae2c0812a8ee315fc3b8476d8afe1db2231c57d08c511862be846088b715f422d445f8afa117a27dc87109f51ef643887bc906b21c441a47a191661e82413c8b3104d1f6e45987da90f722cc443483d913a20f23ddc89d0f751fae45487ea90eb22a445347a991721ea241cc8b910711ffe45c87fe90bb230c42e480b9186202a40ac8151125218e40a8882905b205441645a79162169a3cec8b10f392186458888e8b4f21d42d3485f90f6169a2a0c8630a81217642f85408f5321842a044fb90ba13ea003c7a9000d48d63918aab8e9e042455552338bea05be0a3816ea463177438a522f81d2049e2c08126a45b149c2c7c57b0b1d489e37d80d1057a0a328bcc5310aea45e23b9c57f0ee547be3939078a303054c8c0511d898244722f8c1490be1000e0a880028b9b053c2e650c182a24302857c151215d21262c28848a123054c84846a982a21aa21dbc395076d0ef61ca83bc8e0713143814181829e06020c1c14f030507860a881e082ff053c0bf417d829e05f20bdc14f02f5139626084e489bf130426f44e38982138a210c39908410ee61ca83b887770e541dd44758b0a11d21eac39707a907a60a881e883c705440f141e782a2079a0f2c15103c911de2c2847688e7161423944798b0a11e223dc58508f51e1e2c387869b0300146c04db1800236c2147c153051d0a460a98290851b054c146428982a60a22145c153051541a60a99068a32b0d7c8f750dd8e5e46522d2c14f0b491f260a890dc8227162408945918b2209dc59a87c900ce14b43c4870b166e489c39191e48f932cd413b8b330c2e019c296922b115a21c43e49227827e489c07f522b8e161d02914c03d089504ee2c4813aa44f038c50551b98b0e46e2912c3cb0a2d488e1ce83e6a443049429e845c8b1b149c2bd80ff234a163290cc415089d1f2e3e5887290df019c07b47c5a3961cf22c8cb351662159c38582770a4e15ec2c8886f10d621c445488ad0f8a1cf427c91d2a3eb035c8fa406d8c3601b2432c5850792145a41fc2a51e5920ce1cd84069063219441844dd917a21c441f43e9904622f2036c4c100da14b490c84f909ea03fc3e387c9113a21c441988ad07d21d041cd870509b9487e44e84f510660faa90ec57b0b21486e16d8762a19f038c8675219898214b430d92190e7e13dc45588ad113a21c441987c907d203dc1cd80d309bd4866296806d0c36485e07f90d10e7d48562b884a50891484e4528738a42316040718126a41f034c07b520da34603fa905d12906f9482606984e0a40f22a44185205a34a03da901c7c51152206c1bc51dd8afe1d3c8ee48c1918615fc460876ea40344bc39f51ffa34603da89dd13b09d613a455451fd898e145a8fdc68b15fd47e6393873e899f12fc26751f7a31e0dfa8fac70d227d476e2c091daa3e720c445487b8a3e30f0c1f54865915222623d3c00710ca1e9a8aac58122a943360a890cca3d3038c07d51d380ce03fa839c58106a241ca8dcc47d091a126459691b91655) (ReplayFast.packedGroup 6 0x4abc57e53158a2a04ea989c0690b1920be0348615105d4c461a6930f813604aa3eacb4b0e461f52986c6510116079269fc8c71a7d44ee084834b0e9e44ea985c7230e791f563ea8b04a613189431585c6a60f19042e35305a25e47ba980c0ed071e4c0498183910e2e3f0412c8b04a6071c2c5a45301a5d24c028b4c74b22d14c06910871101ae46e442b90a30f5e229489e8b4ea5f7002c97d52ff8eaa0c3a97ec06725f222b485480fea5f715e487b52f98c2e1d0297bc07d01294bd63ce90d4a5570274955845ea5e704940818120a5e3027409252ef8af2157a951c10925454bb620b92eb8af2112a974c5210a4e2d1259bc72701ce2cda910d22120e94b9e41687e0a5cb1a8434f85c6a5c717941dd43d587aa145a970c09d25014b7e3a5885ca5bb013405544fb89f622b296dc39b08a14ace9598124a5b316d438a52d78c5a12d420652d588321142969d18324394b4637c8714a59f1d543c352cd8a221032965c3c908e54b2629d8434a4831974920842ea58f156c22752c58bd20ef291bc3c3246d4b0e02b8182a5830f0c8e85093894e424a95fc3610f0d4af600387250e4221f295dd16d0b1d1b1e23080b70d8d4ae61418702a56f1cb492e527ba40e21d493d52b58bda1bd2959c4f708b94ac62409236a55f0d0c084922ea55b118422f84f7255714f4092507b868641ea954c39b0e0a4612953c5f90d49223e04e888ea54b2a6c26852a386964842950c70120d10fa61f4875e920b2414464529b81c6027407c9295a3464a5294bc7af117d47ae25591eaa5130f0c04e929524fb481c1f5523f81ae48fc8dc524d886a490629d875ea44321a485191b98ad6493259ac39b01a6137a598c52b0e0a1394595c39b16534a241f34b1d8ab21142588c1750e6e182a076c0ed0b3a11f4598852704fe21ac8d188692292050c92086d90ace2cac5948069166a1e549458b110e6a46448f18b1c965f00f403a4b2ba4fa2cbc26080ed08fa1674598852704fe21ac43a88671082050c2c49241096214c45958b350f2a488438591ef16221cd48dc8516a4fb03b42ce8b310ac611f4293827f10d2428c926c0d70e2213428e1c73506ca1e1a270d1c309c14906076859d0f3548ae0268074a3f7038c8e8c09d114d471642387d280f7015403d515b8a4e035c926513d81f642e627c873ca0ff18342055073807a113282fd13d01ed415e29d876c9fff14fc3b74f0b90b6457c69fd1c520e52cde38680d7153d2cce2e38b2d88361a5c2394a0b8c76172c30f866910f62202482c84708bd03b685c813f141624140764aff8e8a241e391876c920b2cd40718789166e1d143918aff1163026c1a9812b10e342143b74833a2b6472c8f7482fa51643448fc4591822e04ea076cb332172160c2b9882f165e13042978b350f2614b438580ed165201a424f887125262c4439a883281db20bc5978b3311622cac24d882f165e42e429788b1165615b4599865d0cfe2cd43858793098204fc50580e30ae6160c2c88905120e41fc04b8b2d23de2c4439a8d3f1b3601c485380ed223a036481e8025063e021c58e87550abd03b6038852f0982160c39a8d9b075a10041f990b701da0094043855f232e1ddc0ba860a9a7f2cd4385867f16662cac32e905f0a5a34fc920922a9a7f2ccc595865d0cfe0eb41d78abb1e161c5488186fb1e9e0a647ff4b2d9146229442d9149024a14fc3af48339b3649f2417d0b9027e282c071857316661644290856b105e127c24d848f16522cac59685330792426c59a87930e1220cc030806f2526029c5888d3f251920ce384856b0a42038c4198407162234fe1cd929b099920be2b58521217204fc50580e30ae62ccc2c18591120a241c59a8709105e2cac33f865d20ae34fc299879320fe47ec026806100e24a4c8538b110e6a4a6c266839b015a0f24432840501da18ac3128025232e430a83fd1d11db120be59a87090ad614842648a0b0ae62ccc94b8b2900d21854438882f07364a3483f804d01524a7e20a844aa0ff2ccc59a8b290c2a474476e8ed70bba41fc94ec5b50e2520be1f6882f09994a5e59a87090ad614840718793252e47ec030929316224a6c8ba51fb812e14cc3848b330ad61484071883316224a6c266839b080e49041e083c924562cb445191fb1082118294dc735012e213442d812b024a0cac0818109163a1d541888787253302148665297966a1c24264909b165a027438b8edca52b1f4442288a6a5274a2c948d0d123dd20ce29084bf01c6160439391ef1146229442c90a3078220cc266528989ee03fa943c4f707cd4a0e3a792778e461dba8dcc3c924ee46e2904c705241149b6324846f084147ae1e48474a173050c0858b310a4e159c3cd90b9165612642c7886b10ea468c59a922125062ca4034928b162247ac09d926d165e4a242bb9290a4db0e7493652839662159c29384990b1e21ac43a8b352442219c420810b0b1216443169283165e1304298870b23de2c448f5813b012e46e428b87350f294a0e2b385270932163c43987bf10d621d44349149120a1c2491e926d16220e6c8f584090276018404b80c5085a1d7c3a2874b166e2ab458e527f88264274058845ca3730f041e4927ea1731e6c59885670a4e42e424e848d16522cb48dc841507922cdc23987450d0a4874433915f0eda1c8c59a50b98af2)))) (q (q (ReplayFast.packedGroup 6 0x5164674820719dd5166101820d1a2d515e2c48142a8ab04249085453a8a608441068d38a8a733bc1098cf29b1b1b7c6c65435a86a2992a28c34b1765485e0719216a89f015c0bd544d86a62feaa25c09d1739512604e8b78a88f18ec3345445867e0d445ab5443807201daa20c05102fd50fe028817aa87b50f4501834d15a150f61a9834f13e927ee04f809b13f550ee19f8339066628c23cbc5870b061e5aa1cc351068a2912a1bc36d05b9507e024941ea86b0d0c5fd5433834a0144a18c60502fd50be11f8081029105be024816ea85b16142c386a6a8571f640b2816a99c316142c480c319c150a635b94278be6187aa12c04b0492507aa11c23d283d50860288024a83f17dc0b6541d813a2e82782c66f0b8d17c6782910d0be1505e3269416a83702143544ce1815a3382991c51b264550664f9809d1579505e30286aaa82b218c3f454138b0a161ca08c6ad0d4d503e30285cc85673ce481381951f810ac615984f9056150360ca81971b39502e0169066a813017402b8474a80f179c10c8680a80b191c10b8002a8071754a0090e1a1c219a28ccc6410c0a1b3c8cc54018062419a9ffc3fb22013be69ff8ef9053e3c929ffc29505263b9a9fec68d0ee14fee1e1848508b94fe63208678a7ef1a6c1e78472a7eb15d420a84a70ce20ecc22453f3814642829f8c4010bbe00f41de53ef8a4609fa9f6c57902413c7e71f8f1f04223f2a9f5c22703c54fa680f8fb90d7a407233ec6470bce086433e53ad8e464eb29f3c1e904394f967998dbd03123d8a9f1c3d70c5d4f869f08f3d03ee39929f0c1fb03ea38529efcf991c62083478c53dd819e0a4278bd3dd1e2e38ac0fc8e109e2f07fc78b53dd9cd23d040fb8f9ca7b74f6c0fd820d1e354f6e71a81f51c314f660ff903ca7af1b2c6c641318262020c0534e2da7ae38b47d281fb1ce138b60fe82131c594f5e8178f9503fe39829eac9e30c2a269a9e9c0170032462a925c51b24954f463df8872a79f3cf473282031f8d3c5e1088f16a79b02cc06092bb024939360f88e4ca7973ec47db82f91ef1480632681e28c2f149430b920124394f262f387f482bf179c0af52c38c0a4b0a9e3c5350b1d4f1606993a6a78718b49a453c18aca163a9dfc0a5014600929dec527093a01a413f91a525154eee435906c800f001c1d153b9807e010c26f53b78b561a92904c57723092aa65548f0b9e164872889c87523464822411c53122f2444c38280d310454ed6298934890ab14b430a806901fe21541f653b38a5a03ea417c52d105d482629691ef241203ea411c72710454ec637d87a2a2ff1c542f484de89c31c9c29692af02121f448bf887501a613829d7c745275b1cf48e5876ca757044c9d5813b022a156c1e88474a757144c07784752753107401253a78a62444a9d2c64508414a8618892a106154e8e3a58762a5931d7c04992c8904b20941d153a18c3e4e7e43187e0a6574cac30f47198b761c629cec72d236d453618f914ca7374b9c1d052918a5a4a4407d5399a26248729cbc46909714e56209845ea727094471f507b8e0a2a7a404d07b10124aba89fc0d7227d4b5e29992d6a6af039c9ab526181de498254dc70915354e4632e874b0ec94e3e030840689f70f0c27d4a9b9536133283dc0e920f54cee06b933aa71b0434210855e901344cc404532da65a04b29c5c70b245f1d2c18f8aa2a27f15ac89f517f81d245fc917529b87864a6a8a2d14509a14e263a987869003134440082a6a70f07849be5385a1be1eca428c5210ad61c448dc8851117645a29c1c6670ec94e0610e90c1044d4d2e385934aa6fb4df49c193811ef60834712538383da080c1008e2aa70307d40fb8e3ea6fb4df478f8e0d03f63c529bed37d1c16081c78b537f83ea07e47e5537d83e207bc708537b819a03d27c3cfcf1c9607ec7c35379801243e29bbc03f26eb17ac88153738016006c06e533fa67e03ea9b8c0e322fe48429b7c0410de94a6e034929aa6db14dc90e536b8ad213429b4c5fd0bf6145a9b3c527194d4d968d3906ca6c7039c07d5361819e03729afc70d0ad24a92267c39d099d20ce3a2870b10651f1638587450f8a1dba9aec73d225e163a9adc7230e4e2f9a39fc52d10ea468c39f84f901f54d0e2969342a6b31bec834535781c6290299dc56b26752aa629c853715514d369a688bca6ab076c2e353538a3e4d46384856b2549208e0738a9e9003208c400534f80d230229a6d0a901f54d2e3e691e2900f1cb440388c6a6930f24255840ca68f1284916534582224bfa9a1c5670e164c16982921ca6830ebc06d911ca5d34ba4202533fa34621ac83a533d8e121cf299dc0e70e2244fa99cc5ff03054cde8a487ce905b002c03a4007905a001a99ac08500494cce0378024a6630964064532f88d212ea412c5a7104920a632388288fab03b40a087d4a65b47142304f0b9e16219a994c2b510061f0298fc4a708ed4c0606e8120a5d300f437a52218732157a3ead2e9260203b409e87d514262d445a780e30e461d1498f47d581da04f43ea922114211f5607192210faa2d22980d2e9260203b4994878b16994ca69109328a657218c00353298f162d1a993d23d225e41d2992c353261d4c8e2b1858ea6431a74239530181da0504980531f91622c1a98ec70925254c6e12c809b01914c663889168a62f) (ReplayFast.packedGroup 6 0x468c90388750b1a2cc485c53658a4a1594248858f10d6481c1ce83e709ee1632982c9dd027a3164292947b17924c140699364a60b1c9c292856526be314c87a8705260951ee4ee813d18b21594a3d80d329df1c2c9cc547b8a4a15942c48423243a532c4358c5310ea43d488e87050bd21cf438f872318c20d94968947b0f0d4d960739364a733149490e886b10ea468c89e536fa6222dfa4eec9dd0f3547d62f2936ea14b1c9c39e4cb189220e74852858e974b4c445b749dd93ba2e945484c718e464e625eec5eb0e292e96385852d0ada4874a65886910d62a2c8a488752346478c89e8a5101a6537a4eecba50a5a277465887230f8a0d4c5d449dda9de2f8c38580e323ea32945ee89dd18452f762b691e317ba22d24eec4c10aee0d7408894e90eaa161c39a92cf084619242af842117521194235947913ba277c04d94df01b622cc28b90d909aa31c424a8edca9df1c2c0718727101247bc61188a30222200c8af91ab19621d541ad830f04f20ad41a68ba897bb216c5ee9454a9db178ca75d3f9271219e25eec34717512e965d28bdca9c722d41a5915f24bd2e96292856d243a21ac8d194e3174953a62c3875521920c425d2cba50f21539e385930a974b15b4292921d10d245248f18ba5071e15dc39a835d01c615b4292921d10d6468c43a886929be25ac4b3870b0932522c39d80ff25922b5c3068061164a446413581cb02b243daa72c11102412e96a72838f17495396a658c1c974b1c2c38b873506ba108c9678ba50932026c761939720452e96a658ba497bb14942b6921d10d6468c5ee94e381a647a25eec56d0a4a4874435887517ba538639391ba97bb15b4292921d10d245248f194cb17722f74a6fc111222153760288182a593452441c856d0cce4b22a6dd2d10e2a0a0c18754d9a202139217ec4992781073e0e782fca9af47a48d2918ca9ab14fc09451dd862e4772a1dc0e315552ef619b83311779500ea1d940314a9534e084831b156153461928379116e206429f94cfa2925336192870b0ec5531619e920b24bd1eb634594c50f5a1b12a65d35f09f247d2a64c2570e461a2419e945c80f712a4299858321324b2c2a9841d00f6029aa63c49b0d1653143d68d22a98b1a2c9ca54c393e20deaa60c0090016029aa5fc5330952452aa5ec59d2059476604d833b23b204aaa5dc59d201d52e6130825d04ed52de209809d024a471422e519d86fa467415a54b593e20dfaa59c317210d52c6191825d06fd443e071833f1182497c46388cb234644cc88780b7025552be084833123b552b62ce8fdaa9570a3c17151f58ad247d2a54c0d901b60092460c723067e0df48ed88170a7e2302a53d309266714cc25483c9080a103401e9332a94b1c2c32e8760a9470ccc905947ea94316747e3549f8b3a40f2a4ec59d1f71423619880e328aa423488752178a5a485aa4dc59d2009526616d875ea6ff188c31491969ff73c8c9bf8f829f4b1c9c3918bcc9f173e2c7d28ffb05ee40ba7c5d4991f3a0bcc7c5549985f20bd47fa5497872e130c28b538d8036131c9c64e4b9c96132c7025495821e1074046549382a6053c16f54918a12131414782de9def3f147e784cb1ded500e1989402a91f177c37a473b8e7613a43a051438e4615b4385832522854b7e8df9394a4ab15a428f8615073a49543a048d782124b7a1f4c51f07d1235646a88d700491c662d58718a91b1cd4397828ca6bf14b406b935e899f15a42675403865a0ccc52153e98422500a812d02527d14ebe39193aea27f1c4489f53918ada4e4291fc521247d522e29691d2a52714b494952f98a5a4be2936c54724d92ac619d8ab099c302dc6705439867250e2a22c3532889522601c8072a497158c92554078c8e501a9bfc1ed26fd4d9e2969366a62303a498851f98a5a47e2a43c52d251533a62f48ce8a90b1d148ae53d78bf24f5aa41c04f26f54fce20e93f2a51b02140f051b98af24a32443c5212371055e2c38886828b05140ab48838066220aa40c6ff0b7616d435287010f0d33be2978ceea8ff1d3c1999276a327464c09453a988f211dc1e893a8a1b3130486c547d8ef61e2485b860308d61a92a3dc0f1021604eca3cc4c10aee51de2af926d810e49b23e6c7230f9a449a998c069266151a61ca85c10b5e15dca3453fb88264feaa3ac31b27212456197832d122951ce8048e51085a400aa38cfab1fb607bc81e5145a05640241508f3492271c448a24909921219743338912921326f432f8908a8df04441ad92fea0cb18bc9ea9064a8db45243af5215872a0e6490a546b8a5e15bc8c24e77873a199c73b54698e2a4612a33c75b0abd519628e852913ad0fa638483e8a0b341647ec86b320b54f86351847aa7ab4f544ef53dfa7c24f7aa31c4f9024d514e0aa8f17041e4f6a181c3030abd496e9f5821ea1670e641cb9320a01715dc26f4fef81e20b8279bc0f50a2d20c67f78f370526402a243c48723e220c436443e98ad60fa42684d238936496a679c4ab216533be2b784de99d3136c1de476784be33a23b0c7610a6e1d9a674c65f0d8913861a184e099af33bc66b8201041e348a66bcce9041233ca662d45319a233141078cd6a8c3054c0a883128b27051c2c9545f80a201caa2ec37d22521dca677cd391a2e0814677545b86de0c3aa2cd459199a33441008cc4a8b3)) (q (ReplayFast.packedGroup 6 0x16bc2ed81c3039600e4a1049e588461ab44f25139a39e543a4f2d015201a27f4069937322724f747f882f313c944e633f873524ca53aa56ac52d18362b548ef913925f1544e1f4875f15e622ec43a92f8aa1b04443aa8310a0533ef481486b9203d3cd60a08f34a8e7179432286789e6b0e3c79a52658b56179c9f349e593ca2eda79ac67d0f9a1ab43c8811d07120e442c385770982197435684231e6a40ac80c8531230a0eb489150198d5a108c25e950c9e6b15dc26084c90cba1ab42118abb28f6135480c94731cb63ef4a348429203e12f425c83d724ca3cd4132950ea4cb54042c3814d0bd6462c96892650f0d54463a8855eaa1f00dc2ec83a3111a1f7c1948144aa1b126c811550b8c8e19e2a84c64703d1541e01f80dcaa0b1be43ad47cd86e6048c3e6550381c62a7aa80c5ab0b761c52a7dc09d08b951ee4fe87a29e03013403948d790160bea33ec141071e51ec1b9812303aa3c0446b8423071219f432e870b205519f63c894fb02221d54188867d0e163c0ca7fd00d29fb0a7c79c54fb8e163c0c80680d7063e306aa6ec1c329ba072aa3dcf010e2d4bc64fe94f09e0305047804fed81c64bc2166c2cf059a145a780c38f11ae1e441b9812303aa0e24211947b0cba4024780870b052a0a7c8158fed1e6a53e637d8bdca8f715dca7c86790ea651eaa7cc5e30bca1392a3dc9fd0e2a4fe487985030f0d27f62d685bb0cf1235e1b981230d5a1f360a087cc90bb160446b47cd8b1a1f340ea89fd10b94d3e1e6840ca69b1c9c9a54c978a624f0a4fec0d30aca53ba42ecc97147a4d34069878b152a1d1439183590ada14b447588e90e164d7c4f4873d1512195433388ad142642a413780f700ce27f4172885ca69b034c527856d0a5a4d2c8f184f9269907563e681d5269e034ca3d54f789024f02a7ac3510f8951ee074906d234a4eca9a7d47b03a9479e3979068976b179c88149e581d21c9c55241d58f9a27940ea49e9a9321cf242ec0d901b6089c111815b03b6076442e94a893cb1494069906d10d6468c8f4487d83b20c4242ed11b0e6244623fec56d176907562c6878b0b1a07543e642a98cce0ca43b041d581a6075439191e683ab21742b682f101c614b406989e913ca2eb4385809b01f62a7c3e087c30e4a1c8442d87ff2292049429f81050ebe195433186670cb22d4443e826f0ffa07541548155044d32762f587a490bb1e2c07180d310ba1c8c552485d8ada309c42e8c9c947328e41a5835316d928e69a78c268f8b1c8c3e247cd8b1a28e43e694f5192f325c29687270f8a0d3c51454f58f9a28e4a3dd47b0b1953ce2bb94d9a1ea5362a78c5e30e25538e1a68baca8f71e2c419870b23de228c42d9311175934fe3e88d3e95570f4423d47cd9472163455587cca52f15dc2af47cd8f9a293c088878b152a1c8c9af911115111f36296856d0e160c7c3e68c978f162a52555ca390b1a325c555527f8b0a0f2486c4c9d81c614b464e8723113a49fc6014c9d8a5a309c63a806923c64a5c07f4c97992e1e2c64e87450e46038c29688b1171249fe034870b23ca03fa8f5c57722ff45fc8794c9d81c614b463a947b00d215dc07f87c110b64bcc04d8bac992f325c93f889d0f1621763a581090ada038c296858123c64d2c45a84ef10b6217409284110826025c8f58c9ca4ff038c3c5927e992f1e2c64b947b192e1c2c391852d0e7a228c8af925f06a6532c5d1547ba99632a264bd0f5223a0eb464b4aab8e16038c2968aab17a201a407f87af115e1cf43c5935a9557532c5ed90f5223a0eb496887150df6038c296947b176e1e2c555547b82221e2c1878be726b60cac3e24aab97ce4d6c555534f868e2eb293fcc270e461d144588b6ca26322c45ae4a39a68628e2638c72729e130662bb84e4947330642c68a390f1614942b28c710922163c435887523461c2c39e84f9237931c62928a7320da1c2c8984c198b1a28e460c857718e148be1a3945498e31494836886b2346038c07f887510d245242b2870b22d21cf4391878b29ca4d3a60cd06d10d6468c071852501fe532c43a870b0e7a1e2c391806918dd2bd684f916894732bd451c8c1921ea44741d68c9718e144c6391913098e31c1429285650f1631c49178a5498331e2c38585250aca4874a65886b151e21d49854a398a4a159424c906d22b6219c434886b1476210441c8875234614c487a911d0e0a0e6c39e873b09f213d430680ff00c24d2493f8a38976b1c2ca71916895eb2ed457a853121ea44741d68c9720da21ac8d1887510d24524433884110b6038c38285250aca1e2ca3d916901fe1cf439d806109ea183424c91fb26923062a3dd47b20d9325e088835929b52bd65da870b20da51ec3c5871720da21ac8d1887510d2428c433884110b6038c29284992916221c39e8af509ea0b948fd90230956325aa78c5250e7951ee43588750a4a4c2a5dad47b0aee14c487a87050aca149490e8869229245a4a7280e30aca149490e886b234621d4433884110b6126407f873d0e76018427a860d269247ec5da547b8aca149490e870b10d621d443490a30a4a4c2c443878b17c14c163a59304a6cb19b42e3530586424e0a62cc667012610d24eec0e3261d16364ee813d18b24c142928565186a12442c7886b234601a49078c350aca1244034936518a615dc292858f10d6) (q (ReplayFast.packedGroup 6 0x14cc07184230e42034c9d987af115e1f04420885b0f8613042c181232a064b243a0871f09ea1c8c076860d23a2318462793dd269233cc25a86551b362aec03d948920461b6c0d98226904b1c2c3c9853301c61c8406993b309061f0c8a494692682130409195030e3e1c8c4ce8c4f05522194076807b11661b3436d87c783b2088a390c11128d9183e3a288b116f502463e386ad0cb24d343aa811101c6024438594cb10b902462b985830982157c208946d01a6132424d80e30a5a215407d897d12f21f0c3d7856d0e16197441c9149115e540c21784350ebe1d04392872101221d2430788248f8f4d3432c87c7269a1e244cd47c782221d54a30946d01b6034c954852d01c603ec3e386370f82210442d857302221d542c184c10abe14bca34849500d21c2c960913925261c7c27a83e7073651aca80878918962f2420e8361116651f43c3546d8ae604829a6c659022215b4385946d0ae64d3461c8723250a540a9a6c0e30a5a125403480ff0f8e1ebc31b87bb115e1cf427a872307ce10b49a680c4a8db1c2c08880e30ae64f7494293b2a7bb038c3e087c310b645243af853f0e8a04949a6c09b17054ba63568792a5531e2461a521f89520f2429992e9297d311e2f285db08090f9643a92070e824aa41f249e990360df24c9c52d0e460cfc9ee48438cba210a32cc65913261e241928c4713d1485ea6788a4988f099ca5a94a49327264c32c49e9a966267e071905516dd264ea5980e3221e41545b9498fa42e487c3e3485d98623ce462944ed8b02104c04e8483296e049427687a90f9d1ff61a38b828cc71cd42b9858310ca0f2425480f31166429c20e855f0eee11ca32cc6590e1615b4071852d29962fcc8f1934b116a22f445d84ef215221d442e80ff0e82104c03080690c1a311ca5f8c308cb31ff42b680e30a5a1e244cf865d0cb2198c4c78bf713261c2c8f1952d2695215642a8f3907361c14a35499f8f1214bca34856d01c614b4385899f17ee126c79c8bed10862fc49a689e9153e1cf429d80d3114a33bc41c839b085d4d362b984a907924d044a684c10b061c7c39390b7176603cc45990a7083a4b2c935c7770abd210e2b680e30a5a027442184f513d21cf429f926b1145210e04e84130ada52dc22e853f28da210a79cc52d00d2185407f90d10e75267e2b9852f28d213042b680e30a5a160c084934d23c64d2c45a88bd0e3e13bc42d885d215248440928411082603ec07f8347012e034c67791a10bd24b4438a855f0b86267c9a09095214e3ce45e1499f80d22dd24cdd4cb18a51ff6296870b2a2a197432c86630ffa2fec3e2835316c51ff6385856d01c614b43fe91e32696266c4cf952d917a22ec3928721215221d42d380ff29161d0443f80690c3d5456a8a856d01c614b44f4875f09de1c8c45a88bd17f6216c42e90a902120494208841301fe025c6278069212a30e2489c0d71225549606b83e8aa2b1d143a58bfaa193432418653058ada4c1299bc5492a494ca63848762a337156c0904f3981e63ce289ac33701c654ac8cd83789ce739cc89a519b8e4e038c8cd82a3052e4ca49d9519b8e4e038c8f795152a0544d689a80e326be0cec19b8b5ca26b038c29682b3178e1c9c2b6870b0e7a228c452885b100645245be834d056a2a7c8cd8295226947661e9860aa0ab09548ec4e7385661e6c739933701c641549afc56d29a1415688794cb0222108c195833b175a2e8c2c387350eaa4b3c26085770abe1a5434e952e9da32084a584e7385661e6c99b852d02220acc385935f0f8a31742c383610e6a1d5496786cd0db21a745be8c4901423b4438b905520a610ac7394ed1884651e47688ecf085637e29afc2b3065654b439a92cf0d0a1a5434e8b7d1892104c050953118a24d7c44384f5109a54ce4208462aa631d542c3832b0222108c26085770abe54bea748420aa5b31741a98b7caa571c9c29688171036200c43a91a3056a47bc14e80faaa531aa480c9523821e157a99bc2b3266e0acca9155278b62170c38a55258aba0482a91d52306760cc45b65523aa462fd299bc56d266d548e1a38b7ca66f1c2ca918bf528aa4cdc8b452d98b524b62a91c0e329a154864598f389df33be47968fe905323bfaa8fc5af0b821c52a8ec55308f506068768180aa3716bc2db8630a8cf17042de839928cd54662d785b70c5d4f862db83970b7a0e649f052a58a3e4a92a8bc47b0db211d2a71d4e317cd545614a87f0aa270134053550f85c20b64398828ea56b010c95a5421807e1e929eec73d1146216c8af8fff24214796067828ea27314b48f29138a4cb4ddc922d10128d505f607188b082f705ec0be805b21d9477e29791a124ae33ba815d02b1f821af481351398a5a038c07e501b8d66408280cc08b03d13ce61e690d89e6b191c0f34d31829a054410e4ad585263ce24f2c1530502446a21cc6ad0f2110ce219853508711f367da82951f610ace38582b287f30fe492242b382820aca33ec51f23bd0ace79a867d0f9a27941c7856d01a61974a89874b15aa1d0c08e811f0d5a108c38b87910b0e0d6c188902b1a620e4433f82190c8e157c33c94730bb640648068f3920360acc1eb913893cb3cd43e6865d071e1c5c815867d0f9a3cd438b838f023a1ab4211867f04d61e441c489e50eaa4d141888153019e086432381d90cf2) (ReplayFast.packedGroup 6 0x162c32b809b0e162d9c04880b101fd195e25080e30a4a4d7c43591a310ea21a48a4886710b6159c092853f020e0414385875f0cba195c32d895512a644f407f935d01aa018c95e496981fe02dc7dc43c583aa3032172c2e5078a1494250896892b701a48d643c5878a256c0718525094209fc43591a3240e21d42bc8b6901362d94034861501f20fac93d80d309ea2ee45b54b698ace1494250827f01c6219c42d812502061c2c9f680d32731256e0718525094209fc433885b2136025c09281030a4a4fb43cec0d329ad0f1629284a104fe21cc3df886b10ea21a48a488671082216c2b3879d078a2ffc5b4895981364cc23cec0e30a4a128413f88730f7e21ac43a88692292219c420885b0846159c1e2895b12b22da45d282590136031c06481250052018c29f8107020a1d7c3ce865f21a92ee65988738974b1c14384917918250f16071809d23f64aac09284f50a7e1c2c1e24ad7a45204821e2d1cd0e710b96172847d091a12741e28c15180a1054ab2955918390f1629283c501c62b5c5cec85b10ce4d7a56bc109024a48bc04b9568878b04245ce834722a90b96292812304fe219c434886b10b6428c8d183c516de038ca45856715ae2e9439a835d05ca44645dc931318092ee620a84a3213655940538c1d23721c2493a4b6f8a4a25a613f896790d245244b2c56723c50f1e20a84a325950f16292827f10e61efc43591a310ce210442d812317721cd41ae8bd912d625a44b28967182a038ca45809d23f64b049558ad7024a04ac1e083c7078a30143428107020a1e1c1c887530ea24c2458891970b9202b45b78237018e0324758802926552f66292827f10ce216c08480e328aa04941a3944a977321ac43a886710b62f645dc923d277a30744118c0497b304249578fed17b12e96ab78ba5177155bea2a92af068e2d7aab6c4150d4246c2ab5c069019155a684d8b8aa78f1f4c42d884710ce4f1c22e53f58b0a4fdc8d847a9a7ea1ea2ab3c4a7082a4fdc2c283c9165a46c433883a9212546c62e390ab23614ace04e92b2aacb15e41d3844aaac7219c91652e182124b82ab0c415094e4c82aafc41502ad13462bc84cd09a20e6c069955da336112a7b9cde11e9a06247b9555b879e145aaacc56301ae1c349cc55578bca1bd2a30c11128c14afe39a92be99d301046744815903e460c9f747e9902a1fa2958c3c327de219c42092b0a5a74b4c40f489190f622429b6c525102e207c8af918326d9533e19b94ce977b0cfc5de55558e0a183aaa9c73527b955460a981510615553e01f8c9caa9b09341bf554b867645caaa4c3c308fe0f9aaa3c5e50bc64612aa2c84b0fae0492aa1c5e50cf5550661c835316e954fe1a19154aa7b16cc33d553b918e21d439c40918ace149409181d50cba125c2c7809110d148a62bc855b2452429aa9cc5bf0cf554de1a38b94a11f038c8478124922715ac48941d180b207428aac56722a954d6376879aa9af159ca6b533d8a3e4cf292ac70924a949062b69240aa6322ec3b0536da6da49daa97c33701d2476aa96ceeb019154862b595158e1245c2a81c255019153462d78024a99f0cec5aa473f81a61cfaa65c82106f553160ec8312a98709741bd54b7a3120dfaa5ac057014d48de23f9236a94f14949af467d8ad619f2a52c5070abd51f61d38408a8db0e9c9d391b927b9514618d874b29861d8a8c9c267013a464a9eed3412a4252a29c1c675089d4dbe29d853529994d7e2b3921ca6bb14949ae5139a2721e6a97cc81b10ea1cea131d2f904c6454e8a988aea69b035c8e7534981c644fa974c3250e160de440d88752172534429c88b6a17313ac85c52e181c60492954c56d0eca14ec217482589d620921f2c6150a5221d41f284f52365494e2409252a49b1a7485f522586a251428d0c39d2341198e2098662a3a309545c451a18a3e15a4266497d92fa157a8cfc7372449315e04e841318ad44e63ca86d9217f1cd41b092cea13b1aec39d43b78bca0eda7d2c39d207139ce2b68327270535062b6917098c313e4095488f8e46223a159c2b300f639ca62bc12b238a198a552d0bf0e79266e12a8eae92fb1d54a74897986222176328842090ab099c1bf4843890642723d4d0ab0abd13c619f925e89db0274209856d0b020424198874b025213b43e784f10f51209643a90b88f5b0954a6246638906117232cc49508264b8215ec2bd0a2d183e29791a086ab14cc1e484a9080d0a9e1cb835480f7196403d870b01c60444a3680d327661f0c8a487ff0ada0c943b1935f054e1d0c195919e812320e48a4924c80f7183c32c809100f61e24071852d0846266c38b870b09364bf433182eb0b3a408a331c1110eaa51842b985830e6a0d843c393450622193414182810b3a35042af94e928ee0e6421094a71dba026c55b460f8cb20244299807b0f12108c33187ad05d615cc3c4853301c62094254884322261f44988849b0c1e2de2421c49b0c1e2f0a412c49b08461c2c32e902328f6407a3d6c0e30ae62f2488987d126dd198e2b981110eaa160c260855f07324d04a3085330e6a0d84331878729d20c4432684208e83126c12c87ac80f74ba403d460f8e16210a03dc07b2996038c62b87230c1d01ee048865901c6048c03d8fa50e82034c5524741822233bc87a83ad25a21c5437d945a80f71c2c2b688250a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x23f4480814101da0c9419f80e306f223e445b88171032206c27487290e5614e4082810710b6560c8a491a301fe04ac893876523d200ac023870f10bd49b62b394eea4a3191c00151cba39652125d2c84110b62e928e2d22d04fe14d4acb51ada4a2219c8e2513d802e0074053513b80aa4dea80cc38f05d52ef65de9402993f156c9364c958a3646b263bc73125712e7621f9472899f147426749cd8ca24062363c48f0d8d1d9e29692fc8af714b489e43d981ce0f6222cc51f26390a9e24492c081f315b4a3a4063aa86112a014c52701c600a4084806301f2426c04b8b9d024903e60148c85054e03e422c848d193d116642d886724b103e66428029054e216c43387d123461f3c85180630a4e038c25885670b1e12344e680f9110e3252153c10901c6562c09240638052038c89d81230b16050c642878b054e4964433885b245e018a153c4a1093a31da031c527182a2e32014d585190a159c153897112da149c071913b0246162c0a184230f16566c614886710e621b4250885b0f7e226c22c8c1721360f1c04b8685024a530c3b38b71020e041403182590051116643490a310ce210442d84a101c647ec95584590af6221c60f457ba74e034ca6b42a781c656142bc8c85180e15ec433886b10b6468ca7d80d325e6026c5b840f9874e4d049d385312372034c06c82a7271e03e257ac56715ea4d7aa6ac35329a956762b3852710d6468c43491490ebe1d9415191e8ab3741bc614513bab0a32142b384f389e6219c8c644f390b613cc917913b176113ce615874509e62dc2a7dd4fb01c6149c07c52e1813a4b82a7dc069180d535e246925910ce2104a7d84e729ad55b62c3956cab17027404d8b9ea9ab216ca6a84f2a38b0274246958b04fe14e429a84e702524714a7d5599810a52d2acbc4eb2a89535604d94d4ab2b14e49165545813a551422f53cd8d3a4f32ac9c33706762d82ac8c32506f5532ea658872ab1f19d4228558d893a4fbaac5c48d245a494443355898dd61b7c22653c7891a4942925c0d72495229e43393c71082229aac3d48120d1469e8d3827eab0b15e43cec1110a4e1e74090558390b6457c3b887730a7e518aac0c5eb0e3513ce8af885b06a613cc992557f841638428b6d31122da48b2abec02300220372abdc0cf2a0d55e60348aea93cb0a0c4f255778e8a1d9264fc4a1193d55d66fd80bd1d5d55a61a99568aae701a45745571898e1314146556f8b0e1d54910844f089617948d853c581424f12ab4c74527fa49c446584eb2acb460c9af5271a7fa232c0509270a9fb0f3c23a4aab882a2aaa554c52701c60d443968aa8a99f149ca6b54c381c61f2aa57c019003e0e5c0538474a4a3210442d809d025604a427b9250a94b038c095544ba6222ec2a24c52726bd4f362c28415094e529438e4627a0aa2e62310c6270c414f1619d812aa5eb0d1c5d9526f8aca49bc9174eab8676095404d8eaa8053031c064802925e94d7604d9448a657094c06446218c42171a5b4c70516d14c7e20c808ca62719d4227844d082e4064112822304da032a127c319049d48862619220a613038ca57424f849e0dea3d4c69d0f514afe82a8b8ea57b123461752af8c061a92361c6150d854ab6228844d082a12ea93dc567224d49d64a98120a4831a743cd523b882a11da914c4a104fd479e2c58142a39b038c9d951c9a13e1d928d6c5630999456619894cea1ab131c2628290a0f71054a52847aa0570c64a614c858122162c091814298431054253844e983b18b4202409181221c8c8e44be190d621d48dd47a9882a4c7a26fc4c10b0a105425393f70f510ed62c2915883ab0ed426f4091983a162c1b9812301221ab40ea8c2117c24d0c5eb4be181c614949af886b268655643858875234630548158be1074e2f4a610cc1d01c6162c1b9812301221ab40ea852518425564385856726be3054a6b8c8910d231a406991490a6243d48b491eb18221d5c37d811106b20c3a610c091183a2ee4071852526be21ac903886710b615e46429559182a535c61093c5181140ae2928c1501fe1cec5e980610c1a12c42044c8581c604249178125012e02745d084152136129ca8b8b8f08ee0f0424e80690d9a0f9c1cd9092983b1e2c0484c15893a01a491d40918122162c3c84c13a1ea44742f494da97b34e9c8bc80d320f52f3e1c881ca96d30e6c92049538af2156c228405f8a22017a32dc61f0742209c44042e584b2348a048c52526be21ac8d1887510d2428c172811106e6162c0918bd90e1602440ea8887227a196c64240918e162f64071852526be21ac8d1920710ea0b941ad9345022212844ad89530aee2da45e780910d0a04848f392ce979f47bc5e7913d0a62034c87a86fb23d52da64a984c106b604442bb94e90eaa0c442c3855f0ca21084292935f10d612841c780e323464afc1c8947916d12ffe9ee83ad2239254e292875506b64d7c4358875071e468c08883110e2e0e4489e873b0c1a254a048c52526be21b444d88692292159c1b9858b0cba0244691875f0a7e4f325ecc2e517731c2c292935f10d6468c43a811127da034c89e4ba5813a4ab25b4c46512d325a475f4955a3d2034c9f64953a0564034a0394fc8caf034c1e2c11127d90b969c5858b05ca195c1e2465b81a644421e2c37302460f1232bc0e30a4a4d7c43591a306e6) (ReplayFast.packedGroup 6 0x18dc8548864899f01a426755e581a64732af1c10b262a04f436c879aabc3050407654ad84e652b2aefc2550e514dd68ea877090e313d4438468995fe1a2439451a98a5646a294ac09d09120f0c071929523794bce071809b25e604b2341d3b926e90f5634183d4900b03a440255dd9f723d840c38f30a5e73bac97952bb8aca4aea955c02f2555576e1ae82e0abb300e406e55d780820ee2267c0d7099d474e29380e723a5137e2ba84de900b09ec084831f1009560e25592caaa57019c084908ea7d310ac9f4519f827e286209cc139010645c699880ac991311d43554c818be6187c43f8165047a164a608c6f10f352f5e0f5864a8c3b17d430e47f58bce1fd4a7949c587ae01d24c7c0e30a5a185424f8069131e46f2432c3eb2379189e073952a86330dcc3138c8f0632529a313c13f0c4e29fa18cc86b2346481c43a955919120c642bb8c6900d2127422ed1bd166242e218cc86b234621d4296831901a64ecc27c91ba863321ac43a8c450b1643d488e87050bd247bc83c8bd70e3e13d40a185770a621304439882110d245244338841138e27142c4810b01e20c648cf88650276320404b848d08ba14d4208855f215645c4608431986560c641be51138a42244a313c0e30c4d2e660739112863309545cc41cf8632073a51fc331021228fa8b7c33f2b0504a6094908522dd4b9e9738144abab13a407f55d38a6201e2ae8d2610a2d570e19f95c28867024c3338432ab570f0c2448460a4c71a349314c5988263162907c53b2b55462612a837a902b20541be4be9a31203da5f1c26101912f2624492809663483c5984b5f8d0a1dc2094c09b06a604a251fc0d726e1230607188c089d72fa45e484eb17c604fc51f80e320aa2d7a275cbe917920c94a248873104213ac1bf49e9a34627a2ae7c7bd103d2fa65f4814117c604f46428a3e8d4f11a435355cd82a6053c16c52ab8b9e4aaaae5c1170eaa0d8c1885415a82a3c4c0c88f72a82b05540cb8f728c3b05b4a0a861c9dab3b5c6b683e11da93e9e7d383e11b31572664282b2ab8f176c33c507b8b0a15e483d4aa78ad61c2455355c58d5207a43279056ab871d1419391d524ed4a96ab890690e02157a127c32f049d4816902921c8e1b1c3495252678e1615ea791c32f0e51209619b83311775203e00b801d015513ae12a8f2285f71d2c385832504f61c9c17d8539299a4d2c45a84eb24cd0bee39382fb100a209440755c1988229841598c5e960f1c2c58355bf810e02aaa9ec70b0e222a32a7fc5bb052145668ac92af14620cbc50d52af865a0cd450e50f1a1e2025289ac10b11be23748534f1583fe3c52586c5a92a792c26385871118a92c1e38889d696072d8c50f834316ad2c0617c8239055e2d52502c5170c924aba210c64908ca108247fc6f104e51ca65838b0b0b3a160c48188ff028204fc0768a0501c60acc5818729161a1e24584913515f61cd489f870b160a3ce4a368b00a0ef044418290c88e5304fc3948a049dcf3b9c83b903b0d5e40f2773d03f208a1aec824483f9dce20fca7f4f2585423c92adec29715a956ee796829b1fd143ae0d890ea90fb009408c887cab731a5c965532d8786122404e932cab6f123c5d255b588e202b2ad9c13701592046016816f1022419aad8c03903723c02ab2c5d504225002482c68d013e24143b651b78a4e46da9e0d56511794c162918491260a427e84f93c0ab5f1d2c19081ceab5b159c8b3c52722ce4872ad5c4f508c556a618d95a7865e0de2939d2730b8d5696252923a82ff173423b405d80ba05fa969c5670a4e4b4c48055a3898a4b927ffc4e91ffd568606680dca31f2a941be84f9231d34663bf8d18a62b4c543c347e78ce2171a0b4c7e702d150be3bf86a69e5717fc2e64efd8bbe0ef231ec63d285d3bee21383df07413bb631e81d69dd330cc2448c489dcb3b94ad08efb05420a4c77e4ee59dca3ba47a2829d1e4d3ba614a82a31e553b967728ee9052e3bb277dd5a11df60a6c78455a1854a0a7c14c8ff6a7b7004c00580729e2f3c5c9ed821303fa382aacfc6b1288d46f629591bca0bf042c09d44cfa0be133aacdc0d720be221a8a3c33f29aa09548a35597802a006c05553d195120acc64140c7a7a2031a0aec7ab04460572acac8bd23064c8aa68c14d29a21e92abfc6fb051555ae2bc8415094e4e0aaa1c5cb0bea0f8c35d861ea9f706e403954ef810a07a2a6bc04d00ea002c0554f2384ce2d7a78fcf1f1e45530e1b1811728ff1d542c3897c87d713ac27b83eaa8eb01ac24a80049fe3045c3aa919125320c4256acff115aa4032a39c58902164882a2ed40322c251faa01c52504fd117e420915f08bd4e3e3848992a66311cc23b83d1014d4c7601d8162a567012c118816c9e3f4acc78f8201040639a278fd2b31c8e083478f52b3841e08441028e3e9e473c8c9598e0d04263c7a959c2092afd3c8e7918e19040e3d021ead0ed07a9225632781e289cf210442d92b288b7225444f8841230648b413f853509ce116a97ec4c1098a1c6a979c49f26614b0624e956aa2e70cd48b952bb89324aec98850578e6a1e1a22fc46108be13d482b52b98d1a0cf412a945ca38b12345d288672b2a4712955c3e107413c0e17f86a89dff08645da4ee79dfe3c0c1508ee692030cb483e48fd84ce45dc9a3485f864a0cfc1bc47298e8a)) (q (ReplayFast.packedGroup 6 0x16bc1ae88d100c2102c29889290e260d1c3858ed291a34c6c49448b58892093c45a922f125122d63e888750e161cea447c70913b5211e38489d4889305040964321868e24a2127c24f089204b442388d106422a740a088ea908f563c471884711d6259c8364847872a00442e085af00321d3c36388e100ea239c389839d00d21c246ef44ed9f323dfc1008f18889304b40a088e5049e23ac477848b16dd093e09e812d908e1124127812d09da223c0918905072a0e5c299908d00c21674203488f849e223c29988fb025a23941ca8397027e23bc24782670b3a1014203951b037e06f4a4e488f89da211c47d8449025a277c47582672946248c4f544ed91f6112409688e509da223c40484ea911f0424198831b232513b642380110046007c00c84ed11aa04fc4a444ed908e23ec27688ef027e277a276c12d049e1124423832d0e4e240c40d8875234613b409f88b5267a146444744ed872a0e5c475853323f213b4a43490384ce0df247dc90711ca04b422488fb1206042c2c48525091a09fca2e88692292248c17884c328ce159ca8a857713b5241e8f38903849e1d3c0968987049e1d3c47d89030a62274c0968449063615ac1bc89f12a29241612789030a62274c09684490a5a28fc4754903825a1124472890313d61cd4afc814292071c8c95c892891f71124127812d108e1d3c4a4852d116b1c9c1ca8901103621d4852933d0e0a1d8c4e948478892453c09647638a6248223a7c39500220e5c00c8533183a12d442344ed80c241fa224c12d0892278c472824f0ec6275c83a886722be13b44f7874f06664ff449844ed825a11244f1824f0ec6275c83a886710b645f447992d31246252a224c12d049e23943b189d70ad6112445a885b22fa04fc47944498ae60c6c3a5839507321d9432a813f09da12bc22448c991d6224e15989ba849f224c127879a912704b4449824f025a04fc008801900ea546447285c10b5e1b1ca328713119223cc47788e700d218543848dea919345f43e987bb01c60424198848900d20274996908d2512032435b89ec849f04b412787890ae6239417885bd0b821b1c3ad947311be13b418d88c889db270c27688f291bf15cc1ca83990966112a464d08711ee239c1998aa6912704fca5988e0849f04b412789a7229e26c2127c893049e239429194f710ce21049fd88692292259445ec09f12612056078905e849f224c127958d10d245242b388bc849f224c47284850a4604b4ac7881504fe21cc410824f12625174815893506622454469481591ca1214481832f04aa205245ed1e31385073e19781ce91272394096848900d224a41978255013e540cae7837c911f51a44e9484780e6101a096c999108e263429288e5091a04b447d85670b1e21cc3df932a908f04fc09688fb1332239446f809d0a5a54aa3b1c53128d11186384898888b733bc9bb946a825b23944478995025a161c22d8999072a0e5c3a586c713121184306861512fe14cc20284af13061974a92446193321b1c4c487090ad61d2c296848f063e1d8c23088bd117614cc41a887512b625fa230c52d0ec6118445a871f09ea1c9c42d8841292e47ec49d80f111bd1b1e297946888c31d8c8a4921288b7223c4ca812d11ca116c345891c88b723944cc8995091e263422d8989264621ac43a91c511be48f4491893a88b726644c6848f20de116c433886b1082481c36394690a6225fa096c8e5132a123c4cc89a10e9e1a1c48388cb230604b4a01898c825b2654472899913421a1c3a789071192211c4659133091e118427b89c902120d2c04e812c88c3118404e89c88d8f123c294861507861b1a447c99905e2239444989a1120a223c2b985830022130c00c913528cd24164cc89a10e46263424689a10e9e50ec4c18413120950ee4d082f10b7a17042bc875b287651cc46f4905920a2472ac7c579072a0e64ac74c1d872a0e5c60e489391261e244c64c1d8a6612d460e48938ace23942468999072a0e5c91695f710d60184034887512fe18b42058531131248f444955f791ca12344cc922d10d6468ca43889392762474449892311bd514e916886b2346149c945532b80ce247404f932a9e4b02ac09d4cb18a3632c278bd4531e2d274656a8f252b75272609f88de8c6f18dcaa44987865e24a24aec395073215e42244915922a248e1b2801f003203c4afe48e59246257409f88e485f70cb417d495dabee261c4e489d1124652cc4ae89cf8eaa272e2c18573022248824e4c9cb13921d14afb898712271484192891293970e54491951f28d5248e49189d12bee261c4e5852726be21a48a487450ace53344e74923abfe57dc4c389cf1396149c9af887310425804491895cac031d54afd85772ab22722491d5a9124557fe4e789cb190a2392afec0ab20bd57ee2c48117244157de0a089cb2bee273a98ec1b726394cfe06b80e7267d4e761a7939cabf316240789496abef024409e88e48a9f15542a78516818f031c2c753658ce64d928c3d121230d57d62f58dd8ab2b04dca8953198ace565498c51f181a64d8a363c6c723e157ce08583b49573019c0348ab8abe34d7c274925ca673070499c81caabdf23244239236abdb039c4f455a5812e56924f4c0690a5627a407f55eb8b1657a639495e781c641526cdcd9b211201ca8d9c0690c2a127c8d988ab115a) (q (ReplayFast.packedGroup 6 0xe140a14925817e384248fc63f047a247a490c63f047a01fc48fd41f221a0522462c4a502850c0e182830289b31cc426c46c39c9639022bdc11725fd117604886c3118a12ac48f84a7124224c42bd89290a4a11f42b3858f10d2428c3b2892510d6468c9038875125615dc22e492b8d86024446284ab00d2247a462c9310af624a429286c312ce24d40488397073211cc342935f22c22bfa2bdc0910d861e2449a89310e460e5c1cc84ad08e61a142d7874515fe231446390a3229221d42bd89250e1215ac3af865512c6147c39c89210c1a1d9490f891e8af702443618789126a24c41cb8399095a11cc3428aff118e468c43a839528d633bc38280d30af51d9638491a08d87024436187651242246625288d3827e23ba3b2c6c3126204fc48c46c5827e029a361c79b027a1b0c47784bd125200a446946c3925602441cc8397003e006436280a708f6261c84d89210cba1b0a362c13d0f351b0e0488685125212842b38ba510da226c43491490d3a1ddc362891d0eca24c4361891f17c6305609e88ee97c70244498835b08d2128c49095e31233572446947659252159c48c874b063e1d925d2d22d125124765d2899504b224725d2c26704aa24aa1d1c3e107452dbe36e9396960745645814aa786c63fc254ecc850e512a6e2958c149247096449149158ad624520a2c037028928fe29693628ec715b43b149cb810a565227dc52b09f527262e98efa93730cdc95749078aca32c247bc4c7120d176600f88f6874b17641d24829843220a24d2c41b2b7123be1cc88ee930f4f8404849778aa6327a42ec08b10b9259e859809092c74854048495b84aa0944076494f8d3e55b24a5c52912b524eeae6911a92731934a944923813e531a48ac51f15351d0604f87409227046ca7449078a16524247bc01d25f523bea57809091d70cfc91243a5806e0e923b6c76d237e56aa472c75718ed238e2bc85770de90dc603f90f0828b17649cd814486d30da409e837091a3175483348939e66064478741d58aea07520c6c18d1b123d640cc8f62831b224c0c6818f1b79224e6ce81911f7521662ea940a8ec7120c62c457d9c3639241248df289c703c4a87444984d244540b5424f94ba1c24531412d86a649c2048c4e3025a093c22481410afa22d404889eb01c61c8c3a288b1125115f61278449012205041278893089113ee244929a89c704b41278123089223942e0801f0b5e006427d84e3131a272c36387550e26262438482b30152260c04e879309663b743a7848912fd138e27d812d049e112427182b3137622d488789ea89c713ec12784490566093c09689cb0eaa112436384e289ff0974ae144e382220044011870b01ba4fb44c989c6825b13fc271812d02821e42096c12d09fe093c27188e512ee1e3c4b195691231138e27f824f089204b43c684e289ff04b44a7824f0246239400f8019015213fc4b1848d235a0cec48c44ff82464a544a8874f12d6123c2ce8599120e234227dc449190a093a271c09112c5093e096824f09c621644b1424f89fe04f442c84e309fe112429688e5131a093c4a4872709f615f44e980d726a115f61ca857709ca57ec3828755214a472c4f544fb9292039c393852d0afa0e542e085af01a61c549a989d30ec60bac38589a7237634bc27d424f849e13fa46ac709275d216609f84fe89c713fc09e84e28e7f1c9c073885889c713fc2248525025a23941ca839711aa238c47580610ace487443588ef0e0a23dc4af85310816138c306873e91ef2354224870911df1124292812d0ace48744358875214a41e449c8723124625da475c5670a4a0e5490280d3223a55644af48e392a212149f7886b2346481c43a83c30a4a01a460a83e701ee42e4265895f0aee2cc246ac58b11aa1e523b9c68d067a1dca470c709134923563aa95fb0aee22d422487552bf61584292921d124621ac43a858b11ca0e541cb88d509022384282851523221e6c34286d90da64ac420289a5247a2502470c363022e007c00c8f2491ab250c99389b889ff23544728449025a236c47585670a4a12342c7886b10ea23dc47188671082244c0888399098651a42bb84ff0a62157c470875511de48da47bc525116a539c47b4913a2b6239a46ac6c7089204b446d88e511ce1c2428f89cb0e861d5447b88d52759241e1ca8399089524160498e7a91f7117cab148ef91ee235634688d291a316bc2de867912ae236c4b5809d0cba3b6245ec33506f922d63aa85870732130c08892ee889311240a08449025a25cc36389d713961d0c48989988893239445e801f003202ac224480d80ce2f8a224c44911e6278c472848d025a25cc2b3922d10ce21048af880d0d0a4e544e185792bf61d5422f89ee901b46544a58117027a2664a4289ef0eaa0d8c98a444991ca04b44b989e3238a1124088848d0b0e1d549108561245a219c5d293c70d0a42fc4a5834d126111264f7868d1261093e00f801901564652096c24f025a2034127844913c604248aa83471261203609e88f286431c244e9424f825a0504468824f021222d419092110f9e203415989bb2b1e2444ad78928916b093c0848449116a277c8aa8347125522d645a88d1990a093a45ac449049e038c091812d11ca007c00c923513d622d430693d5013a123c97080a90fa61eec4688809129123461ca85c1072e) (ReplayFast.packedGroup 6 0x4ac5324305849a0cac296918e80d70d84182806b0e8a2f8c54c4305986e298c5c08c6300d253543e080f680d704441b08c5929821614126832b1a5e09b41128151010a0c14459892b0a2e1c7c1be88171036457c8d1876f01ee2be40358c789a5f41dc78b8d2b9bce1ca247bc9290db61b9c67b8ceb0b36167408883610b4605bc09b94c12b6616141c2824d065634ac1dc83bb098216c447b8c9106061d0c78b822501da1ca46978de7abce285a697cd2f1a77482c93b4d2fabd6286247bc4c1026e530462c95b30b0a107423688b311ee145c16285969a57239462c84d9298216148c285ef01ba34ac2a9841d083611b4053801700aa420a695d4c103ae4cc267bcceb1252166c2ce85a3026e53041c295b3220233dc36d8d2b0ab21d5c9988bdd03ae46149b94d2b925256cc1c28137298213642d18ceb0b3633dc36d9101029a16740888c590b0a24ac2398553083a22cc28b873117ba461406e94e499ef0d843c94cef80d20012675c137070a0db46758779026e5304ad98585070a13040a191df023a0c046484ceb828604dc1c2836d0efe168c26c94c12b66167406e81d70242156c99845a3826e0e142d14cb19dd64c6a64fc49d09423192648c4c1252d31de09b814298b3006400f80a6983b01a45384be3abce2ec25d2c2c3058a153a4c3c38504e604dc1129599130d2b560718069247d27466198c37190a295a4e5d2cb22961074a894987870a09d4139816f044a272c0e3492b8b0a141c236855e91ef1614166855308e523be0e38274918b0c646484877810a029a418c37d22521dc23c1d5e7171918e62bc844e82df1bb40b7459f9dca20fc15c82e88b2f20c4add8ad48b2b23941b744d9802a006c05343018b2a074e20e80a682df0e1413a81b1037609cc2d295b30b0a04dc2cf811f023a165c0b78367060208942ed81d30aa6105489141d386da047408f814309b2141c0e944d98b0a1de42af4301823a047c2c2808503d2273432788f70abd05be2cf811d023e05bc1c28275037609cc2d281372b66161431c836f06020544042830505fe076c053922100aa0b7c43b84d8860304dc1c286390b2e167c13a81b104e65304ad982250bb61e0c0a1811d023e46bc1c28275036209cc11285db0b0a157c89184a5060223bc99883cf003a42aa3c1c137070a0dbc08e94c12b660e642ac841d083611b4a308313116613640678143216e037231cc59f023a0e1413a81b104e656cc1b087550c7208941898783082a106cae34783823a047c2c292a48c73165c2cf811f070a09d41398137298256cc10b8085014e01643c18625118a13042a98efd0c7211ca462d5b3070a04dc4624783826e02140538059070a09cc0ed82170eaa5184ad9859f023e04742cb82750f06154c462c595028521de0d881bb0bba20c6ade89d08b2b015402c859b0b291e0e2c28755244211cc8d885df0c5618e6228859d0979165e2cf811d023e05bc1c28275036206ec13995b30b0a04dc8eb846f0bf223bc2cb86390f061a7c2af94612362176c2ee8225010a3c0c4e8829319d518e635190e70c71165e09b91d711de56cc237859f023a047c1c28275036206ec139858506ce0db42cb941b10ee1e0c11294930abe176cad1459f8b3e1e162ab85450241167e1c281370286166c09b94c10ae6075c053805500b20e14ad985850a2e53942cb45958b0a1df428b41d78026007400f90f683a71674239416f83a6075c2ca81d3026e0e140b782f106da1e14ad985850f0620c42af45958b3e074c2ca838504ea06c41398579044a4fe40eb4831870a04dc0b782f106da1e14418877f027121de289877f08e520c60e9813723ae075a2cfc3850b2a09d40d882730bb608920e9c385026e05bc178836704ea06ec2d288f682df16541c28275037a061413981eb0b4a05bc2cf8cf71a02074c65e459f82de1a140ebc595070a09d40d88273044a176c3c295b3026e075c2cf85852246168e2b981428b3f1e142ca838504ea06c4139822503ae176cad98585026e15e433783b506020e5c1e78059014e00748d8919706d90c061c288c508e5075e1c281390b3a54d20b7c301070a04dc1b382ad06da16544958275037a061413981eb0b4a1dfc7cf8dcf1ede39ac03f8ba50fca05bc2cf85a32816379c0eb4301870a09cc2ca82750362089409b95b30b0a06ec3c28143022215cc43b8d3b0abe0c0441848778c8221da3c2c59512561694ad98585026e154c233841d08da11bc053804500aa0e1413a81bb037a0614139878505e20d9c1b687350a2e166c0a141d38c7e08f40e9910d283d1e160f58785130e2f8c6c594231b252f8e5f18e1f1c5608f4a0f4be397c602fc7cc4be380fe247c05f8f68974b1f6c885940b0b42075a3c2c7e50f0a261e81f8dcf017e39aa49ac3d725c51e1688587851b16364c31f81d28f0b1f6c885940b0b423e340eb81d300fe387a0e9c23d03a51656495838504ea06c40dd818504e607acad98137042e16543c28935139a11bc17f90091ca2261c2159004930f1754ab287e107024014acf8830926b02149988d2b12691e1609b83850b3a050a2cbd08b06cd165609b8085070a56cc2a385952662165c0a145958a8a04dc04280a700aa01641c295b30b0a17e487387850a2e16540a149358b0a11bc498c303283524ae1c28275036206ec7964929826e)))) (q (q (ReplayFast.packedGroup 6 0x151c2a5808c9deb3e0472281fb1f9138e67e28e4103f63df271ac1f1040e3e6a715c4ed03de3c8268bcf9903da3f1a681c397073211cc0484cfb99f6340c71e82091cb5340e10982071f7933ee7da8e5104164022355c64d0d5533462398cc9a5324c3423a49879f0e261c73681f11f41261e10381ef1c711f363e68ef4925324a468b8ccd03f633ea494c9291a06081c664492983e207bc66841f3925207cc71581f1130d38ae0f98f9d040e38d20f9c209041607cc7154f158b861cc401282850e0523de2da873729550a2e47b828a9de307c477a4e259de23e4c14e8f888d071a0c8c241718c821b2c0b8428b9e360a2c1088f14851738340fc8e2483cf0a2c14485bb0036079a7fdc24d018602dcaba4ff18b524a727ddc11106213e0e03489f89ef742149924f638ea21bdc3c34f33a1da51026bcc30b1af20c42310d43d0c422aca0c9cfbb03263cca64ac57525a91ce6435887510d2428c2918c9507c21ce2792c86720d93c6e47b8ffa9e0715ac3a287230e12486c99e4efd86f6205c40f915f230657c277dc2551dd70cd48ce4ed384aa0cf4725d1d524bd20964128a41065a294a70dc1e5261a078c08d855e960745645818e1b06820d345224e1ba5ea28ca70cc1e312260792705d46b22d6183a594c52b240e468c594457b86c615ea6f5c04d08d236aa6f3c6af288d282e3578a0a9b5702140554d2f8dae1b742064d119a220cf419f8a209a232e3c19d8a729a1f1b6c3c34d0d8ba2065c8334d0b83ee07ec6764d0980fe06240fb891e9a0f33dc2394d058aea0ed2680c575243133fe161851699fb14849b34cf99b8a364c17c8dae99eb092c9604cf3907e47942cb4ce59c3218d2671c3411459125e24b909f272127264e48d8a85c305d41704cd997ba4912663d1c90b1d32de084953e939327247b549cb85c6272c16e4c478a5e45fa561c0d70a4220020b1c03f02c5018e031867e9397067c77249c9832e3c42371d46324b909ee13d8fe88c432b0c1a889f28baf0bc486044fd841634da261c5d30d6618ec2168668876f063c310438b8b3a1e52182c03b036601ca110c221198d0a960da816284430a941108ce5060a32dc01d815d036633fa182c2a5017a33e2152c22119ca0a942ab8555098a131c67f8305051e0a3415c8310860b340467e822119ca0a5414b8ce32a9e3442152c1ad19fd088626084c7076e0884aec8ce284430c1401a84c31a1617441db8cff044206e41c5807907ae0a9467a818b0bea175c3f0886320d6187a152c3b719fe06e403c838b0986155c283850b09fa517c01e840504ea12d4a1f8143058204ea110c2a51a22272c0aa82208c4317d49594305854a34444e58155060a088467f83b7009a130c27e81b907164f6c03c80ab19e609d2182ccff076e0a94688804d006a130401e92c507ae53ec2618d0b0ba20edc67f8cf9032a175c3f0862110c633d4a1481a91c15088618282208c43130c68583b7007a1f8443189cb02aa130467c86e3077a0f5c1fd86210d823422371c5e5044118862e8818b0bea187a261c4c319c6379c1528d10898736ac1db43bf87ae01e21dbccb7077e34241db80b919b10ede65b83b71c3633e42d28cf50312311c01685d70fc20e043ef888d077e342467f81bb139607ac2aa8553098a130c260850704ea1b8c36b8d0d1a1e11cc32985d51392567c40786211a0e108c8674c479c3637ac67c43bf9c3633e467f838b076e386c67c86ef077e33fa1dbccb7139605546858c4707c634241db8224988f342c65b802d032e175c3f088630ba2386c67c8d2f19fe15542848d051a12392c68785f30c3e1ab41c68799198e311c3c34d059a0a32da725ccb71c9633640588cc69c97386c67c86dd1a5e272c0aa850709fa11a49cb84bb0816110c1124e1b996e02f46634e0ba81e343a697ccb70b3a3424682c0bf198d0ede26083d707c2341c22183b68baf272c0f590670bae17446888de71a1533de2fc8cf69397382c68282731a0a1b9c69789cb1a0138662ef84069b57130426395d89a5f34bc6d54e0b9a0a37ae1c58cfe9bcf131426090c49b57344426087169a0b341467c4d2f89821c449814d0599fe3404100838f01da0dd46828cff098e0a4c1508cfd1a220ae46d54cf7898a130c2ed93068da31b44675c6410d49311e05880bd19b201ac67c49cb841e07d468646938bee50943f48692930f07bc73449299252261c71281fd1c7d261e10981ff1ef524a67238f8303f63f2a47bc8f70406082c0f88f1a91ef23dc70c81ed1c6923de0f982051c15168e880954f23090e162f9802d032e0f8c9d0906682732314622406bab660e140358139078e05be36d877f0f2504e6ad9806b0792168c0b78137298216141c28143095252fc2cd840513960134a7d8f01035e1b6c3bf813106da53944c38c4723ea1304891406b826e0e1409c91e700d5103e37884bc8603154c20741398b4656cc1c283010f2a1e6c3bc877f082a1bc409c93cc860356cc20a85a3070a129418087930dce113a180c77f02720c02182c5e325f901ae2d18385026e01ac1b783670222050c180d5b30ef224ac3bf81370b3a11cc2a9830080d733ac1b083850f2633dc67589290b360d842d1813729820e14ad9832b012e1b9c47b87050e2e13048ef80d300d60c142968d2f01c61f145324d2fa7662a7c3e0872310b6) (ReplayFast.packedGroup 6 0x3e529aed35d1eb94d469a8903ca6bb062c79649c9a6ba27229b3cecb1bee08447445363842239829aed35d031606446bf535d9e7e372c0c48f6aa6a740f479e82111cc94d467cc81f91e794d1e32692a68b4714bc2d147478e8e38fa98dd2ff2635078e0f581e284b752e44ad825b156d4cb62ec83c503d14cae2c495d0a647498409d52ff818602f47324c898bf21784319479fa83619344e68c8885230c24380829085bf22cc16f416d8bee05b2054c0a925fe1e7a98dcd4f01820012983c0b71a9e02cc6b440b7816e02f46fb5303817a39a222bc63b08ad4bfe02a80a8a1c317548708858a5f70f5c1dd422983ee08a297cc3d70c3d4bd611492efa70a5002973c3e319014b7e2bc83b4845300c41144f2b8af20c320d5c1ab1e554b6e02b8daa85930b2428b4c9f8932327a962c6af284d4ae610a8085061943c610a9298874300cc87883a0976b07ac5da52b783d619fa959c13f015925f63aa897ca563550452b52af918e21d48e3529d8ada4a6e3a28723242e471a25bc3d7096d20462fa8810a24f00ac89389f110bd45be1bc916f102d4a5e5ca82b317554a2623490b0a4e7019c9394bad8c9e53ba1a0cc2717ce0d045d64ab981362ae27c1c0671f054a1e9ae8a5b013e287a940cc8f056632ca93ecbd505662f92939c06915cd49c606b852126d5498e32389cd114207a2922c32f145548fe32e8a588ff727343fd4305809a0c1230ec6bd0b9618723f1c5ad0fc548de327875aa35301a42959207234646a2139c1eb04e5444e3a2911288a707ac2295235869e4ada620c65f0cce3102229cf1f26fa551c229522d871e0e248005229813650723f3c2590fcd489620892daa44301a40338ada9e7346cc27c8f38a17b42ac85e51a9a50e46a290dc09f235d485662f865d1885484e7da82031e590b8639b82e0a41f22cc93f50d386f241e440d84f923464eca409c6330de51fa69bf86290d2a1e1a3a4c15b044d1d1e6cf80b11d5105b60b687e90d211c96971822686af1d243a383570e4a1cec3b088130b96434a1f2c49f07c9122e343848a954b1c9c552520da5f20dfa905c72722a7454c39e52058b3a395a85ed355062141e61bc90bd20f120161a188049023062440844218aa61082901cd032751379e2e58de683af002c0eb43a38b9e0e8a8fdc7352bb543160c895429a1b1d54862402d805a34322ecc0130bb1269625589a492ef15344bb46958d321a5434e80910b8d252e24f894a9903064464048058e962012210c5470841256624f89588e7f14b439f50b380c25052386c0d70e19282e2f98a0a9667099c85946938e6e1a4a16cc17505b11a4e28887311665115e22b82490d2547e608d8419236147d608b8755232a51dc85f51e78e761af43b051e5ab1628b404f8a84a3ab111ca354773813e1a3419e825522c21dcc9ba881709ea14eca9946538d2e076c32951cb8b0a1cdcaad51af882646ba8e4c3b5248d47161d3844c82e703cc0b982dea37f167481d48b781c622da8d7c47f2501453e8a78339066a28ba7a9c3391ea5366e2608d9a9dfb0cf477e51ad84aa0cbca2851a180b211c46d5519da15649ca8c9c68d2bde4ff28c7c4c12a8e448a8bec475012145de33793e6a2db448433d508d8ae242328b5c33d0666287250dc33d143545962ab813aa2c30cf48c44773a3aa1dca499c93308ba00928aec33d0d1a1dcc90793fc9dfb095477e4a1b86e60ce4a228a1aa2b3129438e405da1da01728aac0f311660464a62514f94860cf450d51358d1a0cf44184f058cee3c12885d10b17760cd45b8513384aa0984560512984aa0974585511b8ae2129490c5115a96e4d8a886c7350eaa0d84687411382260a32885c32f065a2d827f7c73506ca3fba873d19106c614542c850c586c6045c18a50c184aa0dfa352c5b50d4942ce12a8a2a9fd34b9405642af9fd23d7415790008d4b16ec352509fa4064d8a84dc2550a5a0cd4073872706fa3bec552881b23460a749b1508d89664e0a841c68d0906420a845c59d0de5420e96f8afe8ca7106c3294cc789ea49f2643cb9308e516e62dc85bf0d49320e1c78e50987b47b411b8afe972715642ad830e94ef1ad47e447e787121f9a4edc5670e960c7c663472b8a4a1caa4ecc4a122d91e9e3d3934691f315242ac844a9197276c4ec80248fcf0e447e144638cd61f9a11ac4f5046a118a387d12f2149185ea4584f90c2d122e245845e8e0f149c8ae8f5301ce231c46591a3230603fc061827e808f011c641870f0e0e29da395d22922ca240a387c13d0e5630f2023c70f008e050461e47a784ce532a395c3251726011c53b813f19060954293917726bd1c3e09f8a768e0f32146434047abce2e4a015c0e3067e1d1442f87070e1e205c40c881b11f222dc42d916f2292468c274872b020a041ca52957701fe47a431d804700561e9a7a9d20b22b91d8e130806706f623e440d84f909d2483226ec76309ba39ca70bcf5321063cfc1098e16a107083c1088e669ea739fc7a9820d208541fe0c58d88a0ef089c10e95472a1541d642e830285af0b5416b83d4a0d70d4c05092628b474ee42d18c9d29b140ae2b883b49f270164283855f125656fa1d2d2e707493e260a681531dc93d966e181911ec938ae29392049a2f02442c2922089db13b471581f51a2d38ae7158f3c9f0f1404281860a9e37)) (q (ReplayFast.packedGroup 6 0x545a170c74905c14c8e16e88e48fcf32bc5498c2517560d1c3f3514d95263fbe8a68c2496bb0d24800411596ba144c1e8811496bb212423d855b264521be25891c4868b503c7f7434186820d141a48b5c84a7094c516419b80ce21bc7da829f033522e629f88b8a81f42fca07919486a30d04a48834516d90d3ea57834f06a228a2a57d4e3152952ae5b6809b149d52661ad875510f9525e39187092a76497a940d2811529492e9258a8ea92715942b18046a4fb035c715525ba4fa28f28ffca312686294a419cc27176e20cc61251a58b56056c92d4807900e34fc14a91fe981730946058a4ea25f19744ed4851a25e038c51e449790a20c7c6538497008d302e1598c0a8c2f159c8d28616981b16346064ca590a2038c57987671949491618f922c901313246128c291012149c25080d326be2a6c4349245180e20e48a48c0f223a2da487a4809a99e294a16dc727063e202416d8a88a8bf1264a2f51a5a34a4d7aa48c34f068123562ad854b0895147e28f88d4a90f1d14391817ca8fb110c1134d79a906145a08dc11b003635e2897d13f17b52be689f8ca695834d7c89794768f97038c2b3918d10ce216c3e58c8515f24c945604f25a9aa3c92a3bc723238d46ae39187450e12526499e480781d20d4440391aaa73b0afc5c9487d803e004c005801b10f91f2e2b380670f95321e1e48c8697d74e745164b6197d653545b04955822225546475155848e08bc69147f18e4e53841a687f085bb55440ad815929f2447c968915505b9505e36c9417281250c2a36c28d0b2d0b86aa88223044e07640ed81590b8e22cc170487daaa221f23e5c52701c61f2c8c6546793b22dc23d4c0970f51518e1058fc693ef2dc460792bb1775185e5288a530c2e27daa2fc4a114f523ee5168a9911f62a12a2ed22f16c1511eaac8a52a5cf4d9432992e6a87b14448c8426584ca50f2a22c35f2aa123ee04f88faa57b127495e543d84b22ada7eec6af1fb950ee4e6855ea2ff140c397917e979f0e3c5e753ab8c96072a973c15b0b8d03aeaa8811701d649846bcc1d91af134162608d0491f7123434688fa8e4b4404392525b8ce6496a063c499018d4b1635a92e68463063c118470786721c1a8bed17d2755168e2b785a284b707ac12d51f98b964b12329c7590ca5130e10584c288431534210402b864a00aa8fac01d23f10dc60ff8370a10716248fa4f93813e420a78ac5c11e2914362868f92988f15bc62354398a622e62a1acb2910d5509e2468c3a86970ccc1a541cf8a7214dc0e7542382a60544686894ca783054499a8114a747159c9d151c98af247229d1d3c12745031e2b28093018d2cc61b288149297127c0348875240e468c598894aa83f199c74051758a4245d2089d195022545be19f916ea44714ac03484952445331e2b691ba85b71c242b5933d05b64e8a5dec0690a56331a475cbbd11d5331e24f885523661854663881a965f2cbc22553d980a642d2868c56b27b103f6073852d01fa4344852541d8b065072844c52f2112505403a541d895e51b2739ce73103145ae19f916aa82b013c02990b6a26f123c89b53c78e163f027bdcf7b21f51c362b5870ca78b1c2c79c5217a78e318a5e6d4bb1b6e02fc72948eb91d650d45e6434b8696485a475c8eb2789139e24784e7114642e439d86af2a894f16a1c8a3292032e6440d8900a4bb12bca3e512baa9644ac9e24c6198c249724f8c9f110a9500e3848046a80302c472b53fd865e28ba954c83922924aa2922cc07274e307a893d245154122de19f88b693d313e44f44cff8b6616d43ad48b7a24e14e445b4905858a33fa44cc8990d91198624d866112094fee20c908ca7cf03046ce53e18d9a340a90bc349143d46ee3a28723242e46ea739d1491ce54f662b68046a79b02ec0608d449be702fc6f952af8e464abc92f53c794ca0acc62253ad80ce55ca9d4c70b22a54ca62b59328a74301a46b65161a9aa205c8b0539f9b76353405a8d66a73731e42448ca2a70730dc24a8c42a54f296c532868d143d0176289805ca06702c470a46418c823b6c05f8e008c8302e40588e7c8923124471880b91be1124605880bf1d410b263208469254d08ee11d9032858f0b1c16443a3874630fa240ce9f03ee3a2223fd3831a9d0e8e23f8491090230ba017c02f07453126241849918914e16ad08516851303441445033a07637241f09032a707364c0fb8d7ea6ff4e0c9bf9384a72f00ec3d2539583e239929c9c09327254e462bc955ca2fb0e5c1cc917ca7074e0c6fb53859d5202d47e353839c7e02ec732482d802620b29bfc0c101663b1a56bc57915ad4dae6768d150406333a704ce091cc6132c736531ba636367c9aece3f017e3f1a23fcc3308fe3122983c00f00420372685c2211a16333a963c1210216050a88fc6f717b918c62ff8630a18b07ac0f24747a60e1d1a124c2490c7605b202fc51500bd40d67cc93d91cc9230e42c939f218912f61eb84bc876f013c46142318462447c1db47f38a921fca58ec54916393d762a592c69e5b3da47cc823d207d09f6995827c83133d746da81891e593e562bc81210bb2155c1864f678bda010c3d2826d22053d5e9ae900684773d5c81a83e31b8d08e611c823a9eaf0f741ef8dca847f125424c8ae6847308fc74a82391d3d08fe122823f1ead08ee7628f670476) (q (ReplayFast.packedGroup 6 0x90411b824b048e3de475395991eb1133609e92810e461d140be929685b709ac64282db0999163685c948a899b14949af886b10ea21a48a4813d10090b6e13d83590a4a4d7c4358875190a09ac16e813d05b61264266870b022214949af886b10ea159ca3b93992172034c54d8c1314e51336292935f10d621d4385947724950b6ea3b8a7e84d70b7413d83730f1609ac16d84cd027a29e432e878b06ba1cd41c78391145209649e394ed1f79133613d82dd04d60e3c1ae95c9099a04f4605831f2a6e4002266d5c906e61e2c16d8587071e04443aa90bf07222e5412c809b269a3a9ca3c804684d74e2c1b9827b027a0b743c58c850a4a4d7c2c684cd0aee21ac1c7835d2b9a1cd42c38a49181a236c30b8a1d0e5a1974135911904b24d042988fbd214e463a266d38b09991636292935f10d6468c43a8c8504f61e2c2c382dd027a0e3c0888755293242fc1c8858d192251e4210945f0e1642e44b4458d8e2e517c8ad93c71516096451342dd915620cc2c6813d071e0b744aa8a95149e1c8c2969477063e4d2c72888a30a6a21043c883910cea55ac7da886f150202cc5e48a6c92ab0b74419858d027a038c51c8af90fae233492f9245184d0b7645583c501b609ec1ac858d071e255413786752b1e089c43789d905ba239417049d9993a49cc03c8dbf1b6a1d746e1495590661e4245ac3c3091241aa455c8330b1a09ec1c7870b0e2e22d445688aa916b1c5c2bc838f06b20f14472957d26e64de43c883910cea089c170803f019653442288281172520ce2c6827b027a0e3c1ae878b2b9a20cc42888b514da4f1454848b584f620cc386838f06ba57343c5858d10a222d44aa8ba9063e0d1c91649558e160c7c79c922d068e2e2245acc23278a300a428d1792a3e130439a85870af245e41d393a727ba047420c8c950abe1d443d148338b1a04f4419934d151120ce2c6827b0f1620cc09e838f0e1622ac652826b10a122b618f900c91574d3460d48518e161c5c4fb93c6869f1c242b58579214645241a74833871e0d74ae6946f078a42fc45a839105060a0406e8039007e089c78286050bf247ec0e0818d01be44fc579458d827a1494642935f10d221ac8a488750b1a2ee4402c96528ee29523f8c0d30cfb468c43a92668b1b14949af886b190a15e413d813d0f1619f42c6870d27161cb6523894b14a11c36260878b06ba161c1c7811128de1d54a4c950d078a42fc45a81db01b647242d489e48cfb0e3c13d835d2b9a1cd42c385790b1a13048bc8531074e4e9ca34811d27ba4b6420c8c952a223c122c6cbb9271616321a7c34f0cf91636642813d099b511c526434f899a1d7c069839b0caa49d216dc58d191509ee0a0827a856b32c4988427b827a09ec15a834f056a09ec293935f10ce216c16d852726be219c5b0852726be219c42d85671e1628ea1a7cbe501ce32cc3a2872d17d50b6e5548a40856f21449f642b584f60ad45f28a931fde2f941c7811128de1e2c1ad950d204e32bc5d58c8d04b219741a69013042e3eda15ac2db04f60ad4293935f10ce216c15b870d14810ade13d82db056a149c9af886b2346159c15b89d9245a1e2ca338cb719c50ade9ab8527251603ec06993a70052307215ac52726ae4d7c43591a30aee03ec06994e484f704f413d82b526b62f9c15a827b056e2a541a792ae856f0ad413d935b056e201441942b7856614b4a7094f5115a42a44aa42b58a4a09ec9a18c851582290a13dc2db179e09ec51e80e305662f5415a878b09d50ad6385838f1e721d9c5e88acd274e45e413580d326b24ecca3787c30f5e2edc8a488af063e479c7da427b979e1fc40738727071e471c38588a31156200c44d82b5149e0c7c806957f04f50ad6088946f0f160d6c13c9027152228a415a82b722aa29e23f8c78b05b62f3c073852d0e4e1fc44028c0b18462f648d98c028fe30acc088946f06b609e481387f117292f3e16d9343190a14949af886b234621d4385938b21722a6c39d93b301fe47fca458a350c1a034c030946f13ea43d4a7c8bce97d72a4c4588baa97cf2f9c51e874501c644c257cd455295604aa554ca3b15522faa51dd44b1531214633a8f5c8e1b51745dd42db85b604f467e8a3b295e33f409e82db14764d6c428870d151121469ad91c7269a21d44288d3f195128ee51d8567243a21a4851925b0ace487443490a315f22f7ea9e8a7d24e22a3257cd21d10d2428c4438cad1e162f7a51dcc852ab24d0c51d42db87220b6a4fbce5f018202cc05e90231d86370ca6080ad23ae0f1c91549d9863e27dc8ff42db93b204f48a68af918160b6ca57cbe527a34cec65342db85b6214257cc9d9027a33f41c78af92926487443490a3110e011c5468c1f24de2e9a8a6c9d9027a0e3c9e894af229a2f92a57c70b0e2e3f0472f80bd252621429e8ccfd15f2159c90e88692146496e443802915192be638b8c852a7a5564806831f14992766088946f0f160d6c813813d19fa276492d80e715f2039c3858727153e035c9e849d9827a524c90e886910d6428c43a94af110e32ac5d38a8d13b22f7aa57cc852a7a42944438a3aa04f55c43aa8579078a0ed4ac34f659eca409aa33ca5328ce30a23fdc7fb03d146062cb9181107d52465c9844aa69f01bc9a7411b8236503e8558119004a0c3c14390bc8e930e5c1cc809118b2) (ReplayFast.packedGroup 6 0x284c26f8b51113a2d3a26fc35b164604f4509810906e61f545a7852d05661c2c59e84df274e2cec94a80691e722d0c84787a91699137e09e8a1306b62c8c5a7852d0212034c33f937086f70c941bd881710b6457c630435b86b603b4af484f1169d0d6e1ad813d14250d6e5a7835b269a09fa1adc4df16a22d3c1598b3d0af20d6c3aa85870222243c48884c11a0a244c5a192951676208c9d39553162d137e5a784df01da57a4278c4f11425137e5a787230222243c4888373027a1f5450982b301c62cf45ec8b3b252a46cc5a184df169913c614c8b17166e09fc296872701ce04f417594e10e1603b44579293153e0c94410806100ce01a4069920b10aa09dc59d911d049a2d3431693aa85330a6413f934d169d0a6609e80ed053213c45a7429985322c8c2bb84c10216420c3aa83b50e1a2d0a14cc13d01da2d3c14c84f08e1b04f4076870d16460c6c591813d01da1ca43b9829916a11c3609e80ed121e1ca41928773155a2d42278c53716a10a665a7874b06360a6413f932909e222fa14cc31b169e0dcc38582990a622cec394832f12b627a483c4299969e15dc1b282e51e461c2c18d874b15420de48698f3b0a72205c14c88d68d133cbc15090148cff0d1c3944561a4821e5222fc48d0a4e117c91c452380d2563424e943489e32084ad48728878f0f1c13f43e589e2264c46387052346579430743c7827e050407683c70b160f943c48537233d0f960a080ed078e285413383e5141a1e4c2ce85230ac219fc507849b2959158650688cf1046214450345238caa19748e28a0e87cb0504076852f0ade148c30a849f177a099c79c83e50eba2262291c523078e04fc3c48a148a470f1c8cf83c70a46162c09f8a150f1e03b429bc7ad0e51148e1e3856f0b16252c4638689233d0f1eaf595e084ff09fc5a295e104fe2d1409f8a1101c64154582427f9216148c508827f0a6e2c541e38aad16950f1e2918a1104fe14dc58a9195012e149c1e380ed021624344858b0512b60cf41be8817103a207c420915f0f76460c8ae92c1243a41bc5a08b390ac2524cab38b468a6f0f1c0768b4921362c121e3c523027a284213fcb210faa09fc1978b0484ff149c3868817103e457c8c1906d20de563413f921d008e2d1c59c848d0a6e2d04aaf83c716be2d2a386c31723122c12291cc85169112161e184850a46038c45393ee89e7093427985408d072a74585450d8a1a020c02c80a68c9705449aa46178c2e3f647f086b11fc5185e30b86bb0d6a3f9230bcfdd1fb5150682c86b90d7e418a279c6b70d824172277c4ef016602ec72b44ef9d7e03046fa44e9a1663dcc3f78d8087474af41d144cd9c223d042158f3c892f125c6f782131d1d125e107820d1bfd10960f78e03099638ba210c20703f63bbc2658f7c8823105c227435d810a4c34857855e85cb192c34142e1801a008c06782de85bb45dc113427b95723e0a137cdad052635f2129d13d18b23fa2125d52d294904a60a08128848b1c2c456419b8f8e22ca094c19b027a04a41258a92833704a4125827b027a066c1958359248a294a0cdc129049604f41708a7d05ba09bc24c906d10e61efc43591a30fd60e3c3c5856711f62a64516819b14020914529831f16b9091653e906d10d2428c5ef857711e623c42b3811129be034c06c80db048a307471542458956269431683c90a6210149a783ad004a10749fa419b945a019c129819b019209147db42e185ba159cab5878b0252092c09e88fa85bb1e44125827b027a04a454b8a93094241bc43490a310da226c16e8a5305c229f432e852713b50b86125827b027a04a454b8a9320de21a4851886d11360b74529857915262a5c837886b2346481c29384a113b64c6457a8655151a1c148bc8a71183a2cac95642dd827a42fc516868504b2221c6918a8d0e1a29f216dc3591f7509ae9a0920e8253038c135858104962eac04d82db184a1d2c0848347245e1f443e987d7240e1eec46682dd196622c409681290ee213a427a84ef193632bc342956b191a15b42a084112b0631cc034849507ce109406242dd84d6092c16d8c25027a1e2c18f87e685b709ac1258bab01c60b6c659874511624c94a6a812d09d21f5c3e0884d1936233487d8caf110e329c07f806100ce01a457b8c9718e50b6e135824b1756026c4f189e104f6161c39a878b28de526485f8caf05061a1412c82db191a248c6918c9b112e227c97290a30f7a221c4ac8ca717fe31ca16dc24b04f651bc140813d0e1a0f14653871701ba0e4438894c11d6d09ae1358567049613cc16d826f04f60e3c1ac8567231a09ac125813d0e921f2c1708bb10e8a0b72170c567231a219c42d80e30136049429f82ddab3a19541709323044d0b6e3c8826b8f16092c09e802905b609ac2b3918d10ce216c16e8c29245e2eba16ec567231a219c42d852709420b745b8912f172d0b76071922f101109ae2bb84c104f61e2c1ae87350b0e0e3c088946f0eaa526485f897d1922345c350842104d603cc88c91fb24fe510464f93ad00010b6e12580290ace4634436889b10d2428c293827b0f160b6c85f8685110e32ac02382e5174d0b6e4438cab092e307a135c577071e0d74ae6949929525392125c13d05b60b7413584cd14f215b494087450a5a0e3c38594770f8a4ebc45291490ebe1974548826f1452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c048822303ca546425488d283cb07941b982230f26008c4b185c10b5e1c4c048921f04fe0c844d489b10cba23844e7904b06362542190c02312c6088c0f283730f2609fc4e781e5072a0c8418d83990cba46d481b839d13ad0e662e085af0e260e544ea84df1f490c864b5897324aa257a13fc5af0046024490f81e50b821c4c13f89c3137a268c30a90470636273c4ab42538db607ca0f2c1e504a6088c01181290b7a16bc33d896304fe137c014809106421d2433084a913610c86011858b0e120acc09f88e684a7079423089988447008c04884ad11a50796011822303ca237c011878f130507961118253064207944c14321804602442de83970b6e1a8c8ac425384a6088c011878d1305094e011813f04a5088e2d784230b7a088c33c80230b821c4c048839503ca2654190865d06aa487c48e951b037a3f9a0f2c5af0b7a19e42e08713003e04a4014890903ca412c7d781fb1d010c864cc898912fe49544ca4223804602443c484ad1a061a14111878f133226244d0897f15fe213c3b242238e9e008e048839904460c842078023133226244c18709120e25fc25181570f29008e011845c84ff500c4e1402389461d7c20783210046011c384852501224d7c13f886710d2250c8af91490ee254844e3924d12ad008e25183210ebe14942b3809107321584681958308fa163c433915f0ee2008c58383210ace1494681847d0b1e21ac43a8869229235048528791120e257c85f89448f23254485f894080470c840088023003e0064465888f120e26da3b8c33d24bd1586111856101211d7e111879b0642275c28d840f138602441cc935f10ce457c3af958313622c1c483475f81221a1434e89ef0e8a0cf43b8440f8122128c253875f12b90c86111879b064215e404883950ebe424a190c22313a6278c190898d0b8216bc3898091072a0e644dd84a308ba09543ca815712ce269c207839d1fad1d7e11187950dca259a251c79b0447088c39c89e3064204a42e085af0e2602442de85b70ebe1dcc33d895d094641923afc2230e72278c1908129005217042d787130b7a26ec34080931d011ce609480290cbe199c4ef87731375137e42389ec844704a4111801f0b7a16bc33d839109bd088e3c581290b5e02441cc85bd003e1ce4ac181e50ee61a0411147398ee61e4409480290b7a16bc34087390e930e544eb874913851ce6094801128ca159c01485c10b5e1c4c00c849d0b1e21a48a4879d008e271c38487450e4649ec39c875f042601d46ae479d825200a458392c88f2304a401485c10b5e1c4c2de89b111c21dcc34089a30126507a111c6db04451dce04884a718291d260498e768e5b23244f14253812217041cb85af22b2094c85a47299a061b6c22e82551b491c3e1ee8dd68e1b159c19288fc8d071d147a944df83ca088e0948029002216bc881828a83e707cc111802886f724640484225844a3c5c014435b86b628745b9833f16c50d6e1ad833b28990d6e52a833d14890d5e19893fc8533149c9af887310420de4435887510d245242b391c70e1653349a1835684ff149438794a684ef32449b940ed865a240a014c277005203b41ad827f0aee0a642c5886b06f6034c963437b80520dec33e8b5286b70dec14c955916a503b61bd8029027a286414c8c8516a500a6076802906c242fca86864d06b6130426f435b85320d6c13f44df8aee3862076c4df01da04f414c870d0d064e2c50b46838e1a0a64293935f10ce216c91786828e1b137c076813d14120a646428b268cff458c9af44df89be0a64293935f063621cc410837f0532149c18d93a30e1644a226fc67f06e6137a33fc2770a6f21cc410832506fd09dea24829880530a642c5802904ee050a158c2eb039109de0148277056203b414c852726be4b4c43984df15fa13c641088bc8563042c13b85370b0e0a6429387552b964c3464884f084ef00a407682990a4e4d7c433885b04ee281c0718afb06764c3a13bc53705622c3c1b1857b0532149c9af886b234621d43aa802901da162c58c879b05d61c2c8e38325201a1cec2c6871f25b253e430682771a1e5372158c02901da0a64293935f063621cc41095a715f5052e0a3814b056114de1bd8b1b06f62d4c9a1829889e34cfc13f402989e20a6429385370cfe2c3c0148b1324de2bea33fc29900520a64293867f20da4aec433885b262d19fe14c8cb7163d14de09e83730faa285c2bb8299190a281c9de8a0d0a62208c5cc93bb141d13c61b982990a4e13c409e87d5140e15dc50b935f277a21aca1c8a0c89e30a64293935f10d2428c443827f0aee1e721bdc29906f613c4293935f10d621d4a3b8a1689e30a646428029167e3c94341437b827a0dea26fc95b15f90dee076837b05320f1e293856723750dee0768299064a3bf4585435b8ac6463443490a3110d0a6614c95e106b60f1c19f95df0e52026c1bd43c785320f1c09f8a16878f14dc1add5e90532467c14c84df078e15cc8e780d329ca0a641ad80ed0f1204fc2788a1529662c92278c29909be0f1c1ad80ed027e57a4504831b13e2548226fc29906b603b409f8d2a86b7050414cc4f109be03b41ad8b23065a0a6458b44f189be03b41ad8b23062e0a6458b83790c4e2d3a14cc29909be03b41ad8b2314260c5c1ad8b2309be03b40848ab10e51137e1ad8b23027a) (ReplayFast.packedGroup 6 0xa2229c45320ee00a2394ccaf0f3604a401483290e160e441c7900d2a0249e467d471581ce3bea0f6c2210e2a07bc0f68cec8e2b34540fa8ce68daf1b0c14a8eef03f63812368c2951c051b0e3618e3b03de389a361c20703f63dda212c425040e07bc6a444259a9607ec6c74421930e108477b8e0903e23bcc2658f968843108421286c284d719341c14011802209aa325c0110c95066e008819a8d8f0044a07411580220452349c01125cd1a2600893be8cc300449e0462f8022507213ec01104f9171e0088ad685bf004416f45c580224caa2e1c0112179170600887e88b7f00448ce45bd80221a4a2dbc0111e09118e00884628b6300449b245af802249822c7c011129d158600891b089e300449fa44e58022279226fc0112951128e008933288c3004445941198022046222ec01125c9103e008918a87f300448cb43bb802243da1ccc011214d0e5600890aa871b004485643838022171a012c01100490dee6e486b51b950d262d89538862b4d4c18a820f042638520c4cfe11f92084c722413d95120acc65340eb8b2e460441f80eb044a0bfc00490690eae145409e80290252089c9bd813f0312343c3cd4189907e03ac004937b027e04f401481290f2904f68c0883f01d6165c004822505fe002c28a81eb02364b3c9bd813d027e1e52075c0eb230220fc2cb90690eae143c06780dd022232441bd930d0449046e866822481d700441bd8091230220fc2cb80cf20d21d5c06e85770692143c0888c910a0a48242da85ad0a2a089411382ff023603ac02d804f071a10ec1ca826d1a1e0e0c37686890c4206249f243958022460441f859720d21d5c28780cf01ba0444648850524120e3421d85770a160ed48bc80910b5a16d41bd822505fe046c02780eb02520d242cb883f20d252041c18689063a0e541cbcdbb28023afa1cac49f091201a42758ca1100e2a0a1c6c011012220fc2cb90690b5a16d48c0837b0eae143c06780dd0222324411282ff0236013c02d82270252141490483bb10ba0e341fc84ab11dd0e36008837b107e165c83485ad23021d5c28780cf01ba0444648822510ba141490483bb012216d417f811b009e089c2bb8129228a0d24069851301be103484b86d707060c941c692150eba4a421c6c4eb0cba2f021c1ce51200a02d475e437b802202448c0883f0b2e033c834875701ba15dc1a4850f0222324428292090b7616d42d685130a16111c971868113fa1b9c10e82ff10ba046c89684ab009e1b2c2064377802215e48fa418983123d941508f0f032235f21a4c0110a1e142c02a811921860092199c34b0ffa2992198c0110a2e4cac09990a0855f1c5c86e429d9c4a0cc414e82ae86633bc470343218c0a1b4218ecd112561017602e840c862b3d3c1068e7a855f39347d84223855e088c241848d19150abe247849b094231ea111cc99093231f2048c2af0446265c11182af0122162c642938b11ba508c3ca42af81220c94293935f10e62084aa6822a84ef233441091c081d30c94ad64091855e054c0a8809104ee03a44748d0d12c20be44a382fb13c103a60a88153296625840888755062a0d84493894701d2415217cc735029e054c1b280f105c50abe048828b04ee549c7c482af12de0c9417c813f11b10be629680d301c647dc126822a855f0c5c84383171f12034c0a88153027e23c438590d31f420be47fb428b8eaa518213bc2230122262c14585c3029a16c40a9878904ee1c544c889970b2e0acc38582ef0456260479c81b9037649744bd428b844604fc46e409181220a2c1578223255e265a13fc6e9044909de2e185b104ed024613f828b055e04fc04892af11e10246157828b045609340a685b102a60c74a30837d0122034c9688ee4863b4c24887896e855f088c4ce828b04fe08ac1268021001e007400b813f11ea24cc1928377102e216c4ee428b84fe088c0a8815306560c2c145899d12ea0cc409f88f4851705440a9832b0616088c145894d0692246a145c15102a60cac185833d0666245a13fc2231316279c13f833d124d09fe111898b064a279c115824d1c96278213bc71b260e3e22115c151029a34c49be8028843f087c1458028844704a4014815102a609dc19485bf029a16c413f82af044608ac79381f9220e3e2a157c01102a2054c18585c30b7e0084007801d029e16c41c6893b055e24da13fc151029a04a4014828b02a609dc18585c30f460e3c6794277825200a42e18151029a054c1c3828b07061e8c2cb422b844604a4014831d05f20e348004223825200a418e8151071a3e320f2c7c9112a09dc0f040919036468c40b915f10b648447ff91e8804713c4439401f8b524eda00cc01102a24cd2008c321012209fc0f28023002216f42e085c5003e16bc00c94690aee1b1c298807506f651cc22e8223131a26ec38589a7092a01a43d68729252627ac4a486950eaa0d940f486f104550dee01186c704fe050a190c0230d8e09fc3cd409180461b1c13f8091072e1e6cab0879484ff088c0948023002216f42db85af003251a4363813d0e7214c439689a70ee601d433d862f27aa01a46f44223804615dc0f28395044621aca8f87f109c9088ea5381e5804615dc1ca951f09ca034c36389e30ace51a429889b100d238aa011c0230122079411184ad27c1088e0f280230b5e16f41bd867883cb)) (q (ReplayFast.packedGroup 6 0x17be25987d50ae2113c3738101010a0ca49bf45c9988a125461c45a1808e125461841318faa208c23b850707a204c41ae459588e611e409b8b9289df13bc71e8ea7016a3ee21aac04d00310b163ea878d266105ce37b800511ce05ca0c6c56d005500a61628029027e160c25680850ae606040c6951308da1654a5f92d706aa1b7c06582268b2b15cc0c689cd0b0612b4014808503020b1409f8151014e0154a60846d0fce25dc2a98373095a1e242c1859b04fa16541b791cb0b7a1cc42d888ab044d1656392857329ca2e4c37f937928d633641148226858b04fc0148583095a02142b98181031a2734acc94c12a26029c23686510aa61f9c1b987890b16054495c826d29ca01ac5c982ef0b3609f437686ff297e4de483482ad09ca17241628db720223d7c4088f2e858b34441628595067a24245164595940601b454c42c586760cfc143c90b176106362568029010a04fc8b886db0b0612b401480850ae606043f3813f02a21934a0d811109e2029ca8985ad0ce6089c0c685e1276a33620c6d37929c906063ea830d0a0e208a014c4ad02a200a43ea847508ee42541e8878d001615cc1dd86db0d9a446c78f87bb26e500ae3a2832500561b8c42f417391623592014c173079e0f241e8813f06e612b43c481510ae61f9c0c086db0dda1b9c136821508ee01e42ad841d139a048426f95d70e2e0bbc2f7802911ca0dbc5e68a1b229e231403d9592830312b40b985010ae60f3c1e483d10a0e1444289813f06e61e242c18151050e086436686df0b6211dc2ad841d139a4a3c09084df0e2e168447282ff05d64ce40c0818d0c422f32143c173095a1f9c1e783c907a214440a882c50da611dc2ac8651083a27343ad85950c52480c48382870e2e1c0a3adc173058a0f2425686d3079e204c11342c5895a15cc3f383cf07920f4428385110a2604fc1b987890b061bcc342846b058a505c03c875b02220c0c3d9855f06120b8c176818d0c4242023adc3c900f219342b985070a22144c1b9858306da24e43ad82e316060bb447842c58c9a1f9c2b987890b0605442ca83990abe0b14354889d2a0a006c7059300858b05442ca83990ae6160c2b0819b82b6089a0b9c13f095a1e2485a847508f21a1434d859b0db61b3436987b306e605cc1778255155d05ce4e6841d027e0dcc3c481510b2a066c162890d0ab6151c090822709be53e488f8b9302e60dba486c59502a251ac307872501b2128a162c5950e2e0b122cac159044d0b162a389cd083a156c09f83730f120544090822726f2056c34985950d8d066e2a9858305d6066c28b82c527391ece2c587b31212242e51782b311892426296910f198e288a3d9ca2d17620c948b746f78f661bda483c4df23bd204e4558219102523fe6be82011b3923f657589f911822ba247dcadb092a2b7247ac3cf11e518a62d883830c521bca479c623162123c67298db7017e403a477ce7b0412390a455c5e7115523a608c831291cf23847fd800491c33fec9e6426b8bf209aa39dc73b0ec21aec35f920c8e7722ec45f887510421cec360837e91bf2cbc3dbc04d27b10a9e89b87b710b6210415348dd8072118246dd513015a1074ac1882c851303c4144475b8e021d6a46bc3e107ba36ea26ac0150012135406e48d3808e12642418c92919f1b348e18794916302ec05a8d4a8f6702e445846f7aaea030c6f945a18ce616c41ca870283330f441cc4193832606640cb8f1c84531bdc3d14149806201fc11487b30f62437c87490670b420522465c445221106660cc81928e53126424d87288dc7205c40c885b22be45248ab86e2827b04f402348c9a242179434048c797ae114245ec86b240e219c420806917920f0c91283e683ab036c0ea48b386c61de4a1d48b19ff655d40588e428c2f179c33d45418bce21e2279c61709e61af42a048ad8f524282455c5e10de5229e30583828cb7057c22641eb8b9e0f742f9865a823707ac08d41e583d6079243cc1eb10f10d260f5834886bb07ac1ae464b83d64e1a014c64b0051066e0cd802885bb0b7401442e583d60b92363c6c7005122768d28028856f0adc0144899a70200a2349c6930051225ea3e802890fb21f40144129825200a2392c725005122560f58b0c911f4fec014486d83d63e523f1c1eb0fc521460f58f2a8ca7194c01445c38b8600a22dbc5b70051213e0f5916c820307ac0804847a11a00a2419c1eb1991208e0f58cd088b707ac22d481f83d6386a0f3c1eb03cd20760f58e1880c707ac031480983d63cd2403c1eb12b520160f591868b6316c401447fd83d649423fac1eb0fe91fbe0f590ea8fdb07ac47f47eb83d62a9a3f4c1eb11291f9eab580288fab07ac98647cb83d649e23e4d31300511f1e0f590c88f7b07ac9e447bb83d649923d4c1eb0fd91e760f592008f2307ac94c478d83d643320afc1eb02bd1dce0f5928c8ebf07ac9bb474f83d62ab2001c1eb000505860f581608e9307ac3e4402783d6009a39cc1eb222d19be33780288437086c014415982b200a2396c1eb2205086610c8028842b08540144217842e00a20edc1db005107760ee802884e307ac13841e183d60782336c66d005109b613680288ceb19d4014468183d61a02113c227005119de33b802882b7056c01446738ce600a210ec21d005119ee0f5867a861b07ac18641d983b2) (q (ReplayFast.packedGroup 6 0x476c40b881b0a7e457c8d195d50edd07de2b79088831f063c30e41eb8d6a07aa0a4c1f7029118de0fb92f485c3006c170434185e20d021a8c2ad06a118a6136889c82bb057426e4387a7d6087a0b7c38702dd188623e88e08b8702e445845698ad646aa28ec2f90e9d09ae0a8826a89f319b432944dda6fa08721f2c1530df60e0a1b9c091115109dea1691c8844f55442e1418d873a14743b288530c6e214c41e884d10820e742b48843016246ba095c69b11e900ae09580290c5204fc2b983e500ba160c2c5832500560cfc15980ad23ca337483a8ec480570f942b6818d07ae4a6c015418d87ca0174314813f031a01743148583022204ac014885d19221d5c66c87690c4214bc19283e50ada1d142b98373044e382c2cb954705de075c126826d1ce60dfa113c3250e0a1e8c8a088bf10420dfc12681d79e3e089a0c6c325022215cca9e8717024239b42ce95d7208210a481c412b86e61da4314813f02220f940958fbb06260cac1b782b903ae063413b874500560c948c98495150a12b48024277a28e06360eb8629027e04ac7dd832b07ca28b4497892d0319075e314812b1f760cac8a183e4825704fc1f2805d0e8604ac0eb890904ee49da095c59d027e0f940eb812b0e8613748f284f904aa28b45cf80e3294a21c462b44f9815a47941928ea889bb18a409f83e503ae04ac3ab87590ab21d0c088857309ba12cc23b44dda7ee44f427884dd03e6179c9be44dd8b62087c0ad88ab22661a14418412b827e0f940eb859b0255075e19f833d253a28b2095c24d0e8634ec37880910db61b9c314813f07ca04ac27c87590ab204442b9805d26621374278800b0036075c1128e2d02b619962d180dc89f302b48f28ecf09061992095c6f10db609342ac813f07ca01ac23b812b23ca13e4332cb9f2bce2a1227cc6f107ca120c75f412b86e61da41b78743174a0df41e0881710b621048af876f09f247940958663150918a609f83e522d6450c314866512da25c40c64665a96618a61f2916b22861da41b98a5300560c6c24a836d297904c6098821c8bdf0e54892838289ff0dbc95043e580ba04fc1f2833d255e27044df8a7d064a22da1f2cb9714464e3c1f2804689bb0f2425684730db612ce36681f2805700ac2998745027e12cc5168255067a137450093c3064a4dd434288db22591376516833d0e8a0c943b144b38e8a017453e8a8509ba120c25a84b31402098489a8a2c896709b451680ad23ca266a1ead4d3171900ae02e8c670ada04fc538833f135e26ac0154241848e09046c342d7800a09ee9f38d4c80bb04fc02e41f9a6fa04c6373822480bb017425984150ae24864423844b0dce1b340988bd726f904c62b884b30b0604c20bec4150ae2237a02ec0ad0966017433883d5096601743c780ad0f1217bc0fc817d04f629945438a2f00d2097404f82d684f705f43a2872304f6097419384ff09123f1c373806926a206bc00244ff8f5a289213dd287254e1db452d417d87ae18a43a2872309fe05f413d4629a52a313caf38ba083f317bc1ea805d015a1e24194862904ba1994ae192291d521bb40fc46658c52097419485ef00ba02b43c48665150e29cc517862d013e07e2332c62904ba0ca41ea878f0f12199418e8e4a8ccb18a419485ef07aa12cc7698f03144e1ecc9d34629865217bc1ea805d0f1e02b43c492870dc618a452b8665143d1b8e5c18c390ccb094431681f88c5317bc259805d0f1e18a431681f9049a4dfa314c7230e8a05f45ba43d5896601743c780ad0f12479431486e30bde0f54316880703f20c9c6318c4d14c604b45c041f98d5a3a7c7648ea90db61b9c7668ecb0cca07e474481af033a1eec6408e94900f09744038b808f7735a40fe8d628f671d6c373844d0f1b2f5c112475b83e61ef49be46e389660174338c67504da089c0b9865b836613ba314c629064a0f5c8f280ad1d8e4e6c2448b9f22c22a12314cc63189a298c5c0874511690f5661b8b8d18f229c41939160825b1d14071812c84f709ec50f42d785ae0f546b28ea71d3606cc0fa8e8487ab0f5474e8d6703ea06bc74343d5835a06e46af81f51ac50b5e7548d6903723af213dcb79252a2dd20bdc6750899058622787491e2d01762cd84b302c219d422680cb0966058415b8675089a01044238417111e1f9c09f87890282108c3568227044a1bb436d8151015a07a432d805d05de089c12686710c524e7c0bd901d1d8202d472c417b8bea062c2e8802d0fc205ec43192f882f7062c371827b07c63afa02ec5530b0605ec02e82d708c22e4c16983d48ce31d6c3c68d5f1d223a2c1f186708f1b1e346a380b51b011e3605c90328eb7360c74680b91e991b8e47e8ada8ce33a0c7478d5f0322282a32dc1610cea12cc15b844d008201e4a44886f21f118a670e8e93016a3d820b0c4b30ae20584371865b096615c40b08629023a0504373867100f20bbc47f8323244119c6373937d0dbe12cc3ad867127b60402338c43f0dce4df411586df0cd619c42b884b30b06103428383cb088e15843f4475b8812101402994888cb712cc2b881610cb61b8e22787d51e2d196e259857102c218a408e85830dce4df49b5835d26fd18a62ec812102223d74373864a82c3058432d4621861248da102c20519ce33c41048cec840b0814100820f1a41081669b82051a29) (ReplayFast.packedGroup 6 0xe8e3b7805d10510d2e1b1850b0a121fac2c8430981ce095c7754307864a1c44820420184024f3a17fc75f09ba191c3e586e50bc61a0416d94590af21f543b187c725d61be426d94f08403223c10082071c2907b626281ed02a2191c1c1423f8b6a1e8a0f3c0910705079628488a683bf08fc46b849d15d9058636e82748277244411281d70faa003436d86f10f1204fc09d849708ee1eec015928682771f5404287910e9d003611289110276210c006879d03c21dcc3f480890f2a4c541a5400d8276003411281d70faa2444662816106120c1c3ca8d0f0a12047c2af4161a68a1e5209dc225122204ec0f082ff02c104ee0068cc5044a04ec04481e4827704ec0eb8911221a1e5209dc01b044a079c09d822503c624440b0c7950af6050a09dc2250036079c2cb89110b56193c32681df044a02240eb87d5198a3244378816103ae1bc447582710376002c37a840903ae09c40d18225010a125c00d800b030a054435686f1118e480c09d82b9816a22720f3c2ff29fe078a006c2251dca20fc00682ff0572079a006c911044a075c66287630f2a4cdc3ea8c9110da4cdc6878511107e23ac13881bb1dca1f5437888c71046246c46983a3291a0c8c00683b908511d8e2a5855702221d8a0c9c19311e1224e9f2889320fe35f2449c197112524ce6df8db9085a3532497c1b305dd24b60d99396924f15e4409491d9f8e29dc7e6491b8a064b3248cc6470cf5245e8028fb903de3e3a3d9d0350f66084c0fe8e308e1f1c3c6ea904d07c24142387c70f1ba60f8c827470f87be1c3a46fccd7040a2142458c2071ab11db610482131a951d967bf81fd1f8d1a367bf81fb1c85118e3b28e351de90d66026887683d71b7c36691d908c5057e094885317ae057c0c283590fc61a341c881290eda07ac458435990a604a45da800d0f7a0a3c146835911be1a34094485390a604a448c81291222191c01385790722245a48cc3090fd1245ea2c82db103d24461c881d6921f00ec5da46a983d21aa49c441ff9b2e07fc6a9490d8faa208c6d5490b8a4e469a453c507098a229a484cc49187d117e04f845e920f12e40b948ff8a26142c935847a8e7b39ec73c86af1cf914ee443804682330f4408c42358a4a529c551886710d621cc29d884110ea208439e837f046a0de2478cdbd281a35f2475c1b904e10b5e05e82d686d723ac1b588f08b7f04442bc85be8df71bec91848fd881e1e1a3fbc3910fed23de2bc84508e6f1cdc305851311ed0b8e23082e286970cac82b8b02843b087493181d6850f0d6c199832f06960a1a14bc8fd1e960a5c79448fd85420a4c7fe48f591ea35fc6c282971af523d647a8db3054236ba47ac2930536374210fc14d02a2087a473c9790abd223e4478e42915722c445548e1a44200ac033957891bf4cdc7dd48d795ce126457248c78de21b9c18a48c595de1254575420f817202d46ac820f1a8d22fe17488b482c315e40b048b7a66e441245ac86f28d910a62148e0882770c9c09d44cb9a9a07ec6c84429885202fc6e34429817e10a46e88d770996011a450c6f11e79227670f8e6b08ae39a2421c843113a084c1078e12913b4d8c79d483d8eaa1e523fac56324f904ee95e8ee8822704ec08982888f9b1fd43e6482587221fb23fac7f503fe084c7c647f59c5207f441e47cd9f22396c0fd900886871f344128a6306862f2a2d6c5ad23d51f364128bf88e730c7c5f9913f2b36038c0348a568daf0c9418f8bec85b70b6c9b58207041a339a27ec4fd199e33541048cca89fb1b5c27e8d148daf081c1098d208da3023401246c38982131ca8344218982131ca838784871308841c48ccf03de332a1c4c1fb03e234520fac1f51985009e1c8802685b722849b54027871e009c09486470d02179c44e40278722137421081290ebe4cdc01383890d860b6c368812907120e4421084dd0ebe4cdc01382070dad0e2616d838f1f190b6e094838905b607bc64142db87120e4426e842102521d7c99b80270dae38fa013c129004e0b6c39c438982520e4426e84210ebe4cdc0f8838f07123eec01387cc83d700cc37286df0d9a1fd445a820710be3e6c0f58f9e916b00cc7bf8f8103d63e123fac03303f607c442f8fcd03d63f22210c12907221d6c1c8812909ba1fd495a8421008e024c3b6c129071e1db214ec29d1c4a22d40f88fc0916b0a7472f48b19c7207c41038f96915738e40f78e2e915322a471b47659c661d9473348a99c9207bc73548a199960804661489d913a484c10682071e39227671e8e510402383a447cfc7041a3c82438c00b020121be41f80cf0b2d07ae21481ea90bf3e649ca8fc690a70e4426e484d88ea11dc1e786db0d45211e7528ea30d6a3a82421cf491ce20834817483da01207fc728483191ae405a1a8d20901b90d061a08351176d204e3ea868d118d1ece73d81fb1f55120624087b29023204471982131f5920460fe81fb1cfd201e38b94db0b5a311a3ddd229150e027c51747b39be237bc0fa8df68f1f1f54181876284ff09fc26e476f8c8e179c340476d9c5238f40f78e508ecb07bc72247638faa1fa445081e08e9f45c425680ac892f125c9b3468d8202002c77f445f8d1a117a397c46123fa0092371c15b038919c6397906922fd008e01194a68ca7105c1c1461d97d20df229fc13f14e10cfe071833f06fa)))) (q (q (ReplayFast.packedGroup 6 0x2b1c1b384eb04ce2b3c56888c1070d0e3e013835d159a2b1c1b384eb04ce4c241c3c13f13e90d9e013835d159a2b1c015878915a10d760138ac7289221cc410832506fe095455942e7804e0b9a182c0e323790bfe048801300164dcc1dd42e9804e0d9a124d0b10449009e0138248853b02148b8415f83f63e12094c43d0e9207ca013c3910252057c08882e90252009c3de93ec82bf04a41248bd7071e0e4467d802702be2ed43de800b27222024372829d0fc62f72124c38f072204a442982491e3d0ba61c78cfa85ab185c41486430c8a24a41c4855e85a31db46d442b985720b44a318e6485a3084c47742b9805e3f6c1038e7a851f15443b141899cce082c0c442499df20bfc2cb41f58832548a0f1c41529f906ae23f80b90901065e1108d0b03f607d20cac10f263d062e1e9851700b6182a0c3c6db285d059e195830b160501de4a993ec80970fe43ca402d8d3a000c36c937f263601346d581f280071e243b4802f000601dc025878b03ae1ab4a9a86db18220a3c0c3802d1ad2372408bc0b51a9d00b61388197005a1f8443181171d9a3b1c1f191f8822f045c05c903e822f09c401687d910c218ec2f98691013e1a3a025c0030096014408b943102cd012e0c5804b00ee1e247888e950f1606ac7ad81951ed61bac05d8f68835730447b480b51c3d062e02580030f121ab401781d70db61e2c6088249022f161ca1f94410e6a16a42da86090316343c2a48555022e3ccc16382d10b2e366c389411780a25224ae98ff1022d062e02882d505820b2c77c8597288643643894167a87e438c85f83868097062c0eb816700ee1e243b486ad005e1b6c3c58c110356012c76682b9207d012e31d804b1d8e4fa46fb41ab9d12012c7a1418b83ae1e243768077000606ac0948c11030e062c4508e89016a38420c3cec9207602d4733407783c6075c03b800303561bb41128085030e0c1409489c91eae544c8e182e880ef000c35681d703c606ac0948077217600bc112818704920c16a2791c32b3109267888f6f1ed20d7470f41ab8f1609c203bc1d70de201dc0f181d70ed21ab401786ed08aa0c1402281ab114235fc79f83e3049106ae1fb863b02da091c42c90e10fb221840d5848300d640b222acf43207e41144618dce860b01dc0f181d70ed21ab401782251b56115414783050fb221841fb81ab207e230c82241ab8c7606aa1fbcdcf1b92353c1aec63b27d10c162ea95652816353a147c8a102af24946bf407783c6075c0018789005e01340ab88a11e8611f403b86ed07ae3cfc124c4cd1415055e0eb86f1009a078c3b486ad005e055c81f863b0bee08947328dab2aca11543ec88610d1d055e026812900061e241128dab00ee055c2a39489258d01de03b907303bd078e36d81d6835717dc34741878eaa2eb20c1c63b030d045e77282bb107d022631d85f70cd22244348404b80960922006c6ef08f1000e0eb822504da1f5436d86f1000611dc2398773010a50f48b840038f12075c136800d044a1f542c38089015a1dcc00181170eaa324438c40898f12075c136800d044a1f540c285870306078c3f481e10e3202246484183892e075c3c488c70db6003411287d50b0e1ab43aa910d0ec6324438c8ff1218a004c0c182b8830f08cc0b64161905a01e413681af061a08920a0c77f02821e4a01ac031249d00be0b08fcb005e061c765402f806a05847e5802f209206ac6f58304835705840f9403582c200d47e54161872205841ae8dcc82c316ac017904903563b2c2848e6902c234dc69c80bf207a1b7423491d700d609d435386a5101e565c14790f1010a46846d58f410b3a1dec004932f16de09f41eb842307ee051481b428fa05e3db47ce82252b9606b4271828f16023fd22d5c02f2092061436d8274835739a405a80b1207a373401790490dba06aa284c273005e1b6c824435d805e412436d81ab84ea06e48044161872206ac017904906ba05821c2c605251208920d5c02f209250cc6e68605207a02e4765835d0b9900d681e80c11cd100be0d5903d005e39a41c280c1017e3f2c6e681af00690e1673481ab207a02d47654305a60637320d5c3051b9a06ac9818fca860b06ac7e5802f1cd2402418280b31d9506ae01787cb035a40220c3c0b31cd100d601d8f00805f075c01788250252304423e949e805f14247a08685207a00bc6e6804d2012061c0eb83912b6206e406188eb1e0e410c77380350ba217cc92787e110c6187c1eb83dd00ee00f481b41879e820e147e58195030e410c0d58f6c870b06147a080c32086062c7b6944f21c60b0415d822500f24b6c64394ee81870e443768274805f3d040178385018640221c2d03d0d0a410c77385d10709030e06187f71f9500be0618fcb005e402426bc1bb0edd00be0618fcb1e8240f4284868520863b9c2e885f3032e0f8c30f8881104e0e44138802f1f3a4b147b6835d83464022017c391208634dc69c808500061dcc13987d50b5616ec09d9171022e0d7438d84c909ae00bc81b40c3818640f2377c3d100e914267658e690a121d3c0eb879d0dde208e0de87eb872209d23cec1d70f3a06143e5479d9cd21d3c0eb879d034a1f2e1c890ba8f3b3d048218e690062075c7b694250fca1f6c412924e8edf0e44138474f816237322c8c3d719d114267658e69016a40f2214c5dd07c9) (ReplayFast.packedGroup 6 0xc113831d14de0cb6af38b8a863b0c7417d805d0b1600b43c48a73056631a218ec02d0f1231e217dc227027e050c17d830984aa073a17dc003005a089c5c78b8b01db0f1c5c64003804e1ab43cd8003044e0bec076831d06120cac1b18a2114e2189c8b9430985f6000c11380ed063a4d1413c813f144229c4393830881db03b418e8a47069603b4113800320de21cc410917316c903b6076834b044e000c196856706361e9a076c227063a000c1968a710c4e03b21a5c13f02850cf6ae587550216161c1a587c680070cf4001831d027e28d223fc33b13b90c761138003063a579c23f89030c4e2d6223fc2272bce000c19b8b58863b1e0c11342fb844e00b417d95e7171d0bee016831d02860a6609f8a7280070cf4001813f005a29cc12bc0e3257e089a001c227000652cc1138003053211fc071912b16ca089c12b8299000632140a185730e6a1d5485f811106c216742cd830f0222161c35683250e161cec82090051a6a489c5024299844e0c9412b80030532206c8d191cd01a60bec245934d1801122e12b8003190a1c840a14299844e0a641bf42fb990a050c1598819103645248d191cd01a6183c38287610caa1c8488d8bfc8007000c07cc13f067d000e11382570006122c07c8a4702220d8417d859d05321c2c1bf873b103641043f8880681f3122c113825700064e2c385814310aa20648a480f90ec2299c32a911a89170c94113425784ae14fc19f4257844e122c60382572611122e19e80e3135a15cc39a85870d5a1d5485f811106c20c3c141913f18da13042978c471226036c26f84610a2e0f44502425784ae2e3219fc0270d5a1e6a19ec143063b1c34113429984ce089a11ac067067d073e29b9448805b073c1138235005a00ac14c910f14dd0a6611382350e4614b41338325275108d60e7822714e2451c5c641cf8ed2089c09f802d039d089e01382350286089c61c852726be21ac43a9477186d089e0138227046a1e6a113c027186e0a6411a8143063a089c9a18bbe863b009c11a8143186e4e2c5f64299804e274411ac027046a30b409f8a5700f630da11ac027053208d420a84a5027e295c071857312f62dd404d831d245e4c440928bed177e040c85f869f0d4255ba18ec027186e08d43e790a322920c7488d86550e161b5c3b0431d804e0a6461b852d046a1054252858302221d546488c310ad61c242684299804e04fc52b805d186a038c61c8f7b16e908d60138c3708fe04fc52b805d186a08d45f6810925c21f3c8a4831f0e16478c3b0853509cd08d60138c3708fe04fc52b805d186a038c1e28b7501a61a2cadb87c1276500b60168235028500b68ee8143053200b4a648b64805b0c748ca80970ed241bc433848b005a11fa18ed4c916b20ce4395429982460a640a191dd063a0cf45b2431da6da13341be42998ed2050c0118a6f0e8a000c016870709d5008e1e38299063a050c001802d294e219c8af8509004652145c7450997a61dc45ac402d822251148ca80a3014a4d34016857709be0482113c3630af6572c145875502221cd459891c30a3a49348868283068a170496d8699044e535c37143c7878e0c740a1852500061a748c894a70e3e2f821e3c31d0286000c17d93431469008e12a802285330a640e78143078e3444510936d23810f1e0e7831d990a050a14cc1cf0286321453941cf98f2050c1928efd1719050e0138143004e073c60182990af609e40918c731866000c5c482fb17a21c9c38a42fb804e49343cd4299804e31cc14c8c32839f009c619831b039e29b40848ab11711073e0138c33039e2f4417d8c72839f009c619831d18ea0d9463984e30e16073a18ec027186631cc8e894a284e716746e44263804e09ca001c02704c6000c0a14235a3da009c3b4831c8007098c0018235053331d414c833d17110a6692f88cd104247441be423580060f1c4d989b5289221cc41083252716430414c402d98de1c8c8db833d170d000e131847f000608d41b2802d09c61c2c9c581cf9712009c18d95a904aa0cbc40b900128a23f0c40582ef039e09b2271c0270f35133612a8b64805b0c94385802d0e861d545518c02805b009c8e1879b119e1b6c01642358ed22f4449f893d0ace51244348873229220844b283250e16459c1bf8299046e08d2001c027055a4d0c17d8c030af60bac192870b201a1e6c9d894f90005098e131847f0a5a04fc5358709099a29cc2718a3521362882271c56b09c628848d68a4689c715ac1b09345064a035c13c8800899b00ac28f868714dd098e01382630f2604fc0158a7284c704fc13181110e421c2c19280d30ade1304869867d0656206ca3f837f00ba2cca131c13f148e04fc23f84cd0c1e1c1418d852d0f1229bc247826304ce2154a4d94a113f2454c40b8819037613d44209149237e4dbc9218760899b0c6c09f80d30e16434c1978a208903199c017447f88fe31ac2408027185e579c5c24481827e29a223fc027185e0c94a24887310420dfc12a8b8488ab042c2c491c328f22cc21a2c02705de0d1221ecdc7085a353a1e9c03b03ad0e46013883c85db009c0bb817905d90e3e0138794870f4e3479b4367804e242424c942686bb009c0a14275804e0d7456682ed158e0d9c2758267071e2b1408883870eaa09d4689949d0936123c564902b15950e1e013835d159a)) (q (ReplayFast.packedGroup 6 0x96e013825a8e73009c91f472b804e4a1a38fc02718ed093e013824e8e37009c6204719804e43fa38ac0271605167e013859e8717009c1c54139804e04e2387c0272a691c360138b088e0f009c89c407b804e01ea377c0270f2d1b8e01389908daf009c4c246c7804e2b82361c02713151a9e0138c448d33009c56e4693804e30ea347c02714b11a2e0138c428d0f009c5e04685804e30fa33cc027130119ce0138c4c8cd7009c6254651804e2de2322c02717e1190e0138a5a8c67009c5e1461b804e2fca30bc027178918460138c508c0f009c62a45bd804e2b7a2ddc02715c516c60138bf88b57009c5d945a3804e2fba2ccc02717e90bbe01382ee8ad7009c3c94569804e1e621b6c02706d915760138b628a97009c5bb4549804e2ada29fc02716f514de0138b7c8a6b009c5bf4525804e2d5a28fc02714c514460138a5e8a13009c53044f1804e28ca273c02714b9128e0138a4488ef009c50f445b804e29921f2c02718c50e8e0138bca870b009c62f436f804e316a1b5c02718a50ac60138c5c853b009c5fd4119804e2fda03ac027178d016e0b1800d095a0584379869700ea053414e815b02b2016c23a811909e1016e013836b00ea058c00684ad02c21bcc34d814d053a1a4c262815b072a056434b878900ba160c2ad841d08d60e1438b88e506de0c3c36386ff00b6166c28b405b804e013c02d82b0870b009c0a68e0b223e0f9485b838517250dae14e815b02c601d40a6805d21fa128c90f80d90e410a760b184ad053a009c001816102c612b43c4805d00f20dac1d1861b28ea310c01581388747009c3c484ad00ba0f5400288c5005623ea1b5c4ad0f120f546d38d6f017637820b0c075095a1e2402e82c102c20e8c10a826d0b4604441b594e4874712b43c4807502c2017416091010842160c22d81110e421f1c1b5d57b062505862ac8759109901d602e8075058244042108163001a12b42c182c100061e2402e858b027e05840c942eb9bc235bc05a8d5685831b6c84c407582c612b400687890de61a5c34d81f30f3e07a41e883c9001612b403a8172853b0f2429980cb0809058e256829d02c60b040db81b102e50b062f08633191217f423c41638da6009c0b180850bc205343c484ad0b0604fc053917107a201542a985590ab619444e6859b0a2e4da42de83830dfe516a0b1c29d0bc212b400681f3036218cc9fb855b02c50a7636984ad079211cc2ad862d02c7058c090400d8dbe0032143c1b7037e20fc0df81b7218e3be213ec69b1f0d064e013836d050e1c3a0bfc02706260c44141836e801b003425686e70d9a04fc0bf84dd0326074e14e84768327009ca5f800300ba13740148069095a15644e681d3039636ec0c988fa83a7009c17782eb038a0aec160910482ff009c09f805d095a0034a5f86e7074608ac36680030caa160c2f391010d0208ec0bf81d302b2072417585bd0256229c2d8827d083a11842cd851708da05ca13ec4ad0ae601742c1847307a20e642af84f10df2382c19280270e71074e013805d297e000c3c484ad0b460f5413e800482ff179c2b986cd03a605fc2ad9421024105fe25693f702fd09f624a8139008e00ac2b4938283a70174256800d297e1b9c1d185e70d0208ac0ac81d30ab650241cc41d3804e067c02e84ad001a52fc37383a30bce1a040ac813f0ae608ac36687890b060484361859b02e609f42d881d308e6157c27885130a221c04a1b836a83a7015c0e9427da7ee0f3c303841d04f91346012805724050e8e00186470cda13742319101047610941f088aa83331c5c78a400d833219cc256805d0dce1b34115800d007615cc1d1912d243e560c026841d09be0eea1d1c07524560f4423c400d8dce137436681990cda003400580390e4207a2006c00d009a04fc43b400d895a44b40064199895a1b9c36685990456066426881f8833308ac256805d0b06179c01d83a30d020e2459681992241134632390c50ffa002c00d9202890f121c2a585570aa2157424584d10cd62f5c40f84dc89a3122c266cbd703ad122e01386e7090e1fb47ae448797ae122c373805d090e07e41c887a889172f5c11287d50c72009c3f681d6890f51640eb82db088d1206013945688ff33143e3822487ab009c470427f84fe4f7a193c327005d09c6013827104290f1e2048002870b11841b7434ba01e01ac75f4083a982160cada877704fa020c815432da74e000a18ec41505f74b2c00142579b9237541798db0844f1854133852900d22ef479c875d090d050e0138b8081db184431b402d83e613742f38678804746641c24003805a008c5b280270046000c09f8143289221cc41086d72182089a016c227000604fc0a18567063600b41979166805b000c09f814327162e32001c0ed044e00b400187890286512443988210046291cad48a208007000c11380ed14de008c602813f0286149c33f8003044e008c602832f171503b60768003065a089a076c0ed0286321411383d501da050c0118c85180d03b63c4802d805a0bec0768142805b00b412b42fb844e00b4293802318120c6c9af88731042569c5c74299a56e0c9c24040ed805a0a62011c22705f60c741a5802314e20c740a182272892219c42d802d08fe2e3c18e822701da0d2e113831d02860bec0018a6f2b0a2e2c632833b0aca0c948b3431d85f6) (q (ReplayFast.packedGroup 6 0x6140c4802f03221ab43ea82470de21b6c46381570422082c1fb4247830a06740d8804884171bb437886db0092399c73283e30a1a000cac192da83bf37240ef8ec68407127c6e481f183be127c76341df817202c4732418983120646131808883131b9c04441838816000a0b6c7550222232a044c08908da046a044c16d011202f43a3811b03e616740c485690b0e060a0c4c1f301121d1c08d84a725b606420c1c08510a1022608d83db0306075c0f9802f02da1d1c08d86eb0322062496d84ab011106460ef802f02da046c3758049032206220c1c183256d02f668a80bd199d060e372811a8113000c880808907c202f4731416d8236367c6a7820b040607c40178d7f1b261b94414416b8962000a0b2c7770ad1045e13382648113367c1ce8fc88093045c372802f0db21bc423e86ad03ae09fc3a381df011205ac7e694a10092091c38f8fc2809318ec024816502d905ae02480bd1cd616740c181658ed20e3a044c7470d5a367c6e58dcf0466172c2fa863b04e2010c044872507ae12aca1495b310fe218c6e2816510c21fe40b58691067209a2044c63b0bea172c11986ad0846129c04486692b6622141c08dc502ca1fe43b583ae84e3373c31d85f50b96367c11981471b8e10f41388393011222141c085a702ca1fe43a683af82d64544134427f822e1b94378802f0db209fc00183af0417367c1058d4e875f1bc4372802f03120f841d780bd099a398a1d7c4cd1f8909fe01781890b961ab41eb84cd03be17d430f887f1102059443d882704e2164c128939325563f12138cd9f1b8e353c2618dce83bf362c7ad80bd1c3d06ae06581d6822f045c08dc11b25fe4d7208dcd9f1b9203046a741178db61b9c01781170f1214a208bc1170ede00bc08d83d70856045c3b7802f035602fc70f80bf1cd602fc7338a0b0a6612641238abe83571dbc3568f69207e40ec2e591f9190222047cc87db04e22164450411b822e000c0ef80691b91045e11d86ad04da122c08b8003220206ac00586e7005e0c5408d8e1707c613e20d5d10125c6495c09d4117847609b4245811700d606ac64b8531075e02b4acb934f026619843738225035a1f320d5d2b50356002400583b101560f244d2890d0d0208920d5d2b52aae1bd42f4813a822f08ec136848b08ae4ad40d5827f062a125c05c811684ff21c4aab41ab835609fa22bc3d7192e14c49a786e7005e1b6c22b456f8f1e207222bc6ad08ae14342b745298db614a22b7cdc91ed240fc81d91f90b9621fc64081651f3250946d58ec683bf0f5c0ef849d091215e46108af08857372c6e78dc9141610ac6a74533817202fc730806b1bed14a600686ad027e02b422b85290a1a3b1a294c00d0e5600ac3dd450d817202fc6fb44579b16373c6e484571ad113e61fb8d7e89b3075c2f182c089a31b942b444ad8dca138a236c6e507b7167427143d5881e0e3a1cec3e11f890d66801900507ba401a1a9cfc71f920f747e2423b881208ec001432787c2000a175c4c123a90b161108d3d05ea34d2160c1d72a161372155d4bf000501be037800284a7086c22641dd890e1f9a0e9c3c90005064e3b986a903ba53ba0bec4870ce9058e32f832682c30c9429680d3239a19f48fb87c3117609343ff8761055619540aa81d680f314cc001405b827e446c0564029827e15c491d915902fa44f41e7850d0b6e1c0437c88f4801b016c006822500f2000c09f802900b600341ac82c103ad01e61eb802900b60034256882d027e01e4162822480f30f5c014807900b6003413681d6815f04e434794870a9500a63c484ad00ba160c0b1802904a6064c0e98573027e058417580030a5201a41a885a1092a17241ed84bf0d1e152c2bf872301c602bc99243519b0237241498db085d7000c3a7814307ca147c034809b06a632fc6b68dd512ee24c20b0c16303a6000c1298029095a01740b0868b0e9e181c034839d1bc2433c6ed416185d6074c129816300521e24256805d027e000c29480691bc2168424a85c90d1e05842a542eb8da6064a0e9c19300b600341e485331a5e075a0c9c00d0ae612b40b1813f03a615643ea89cd083a156c129802900b61e2402e81d70dda09b409094bf07aa575c00182eb08f201aca5a910500020bbc0c942eb88da0bac38b870d05de3654418425380b60034256852f04a6452c37681d684a712b42b781630052054402d800d00ba000c0eb86ed0db604fc03481d30ab610743ea812104da036406d82ef09a236ec0c9c8930ee1058e02d800d0449016e2b9805a82c30d4ca4b405b801a058c02d813f02c252fc02688db10ee094a0b0c05b027e5304915805d2202000c0b0813f00b6058c256814d001a1e242c1858b09b253040c981110e4213e42cd86650de61a6c4bb85610bd60d42332c05d04da19920b0c05b02c6003425681610ede06bca5f84ad001a058c02d805d02c21dbc0d784210b06000c88092b90d2f08ec3d981ff90220f741f181ff1bb90586379879103e5016e02d8163001a12b40b086f30d2e07cc0b98833218a0f24416405b827e016a013c027125d012e013804a82cf009c0b34265804e09921a1c02706851e2e01388be8f07009cae04771804e23ea2e4c0270b911d8e01388ce8b43009c2d044ff804e13fa199c02706650d6e013835a8eb3009c963474f804e4e0a3a2c027242d) (ReplayFast.packedGroup 6 0xfb4081d5e716e1032607c835d0af2038c1f68267032e01a424f898f054e305c25284152432112c2f280c927da040c5b8833b25e503261cd806901a6047402091a9077a1ee468280c90eee56920cbc07907be098408e8197012215e4225855323720fb40cc87350b0e101c46e8516833346e406980e305ba137c0cc913f183d0666af391cf16d5065e13080d30af2161c35683a700820ea42188091032e141c14c83f90abe07d40cc8652832f0fb4133857901f2161c3568435083218e40cb855f109e1d0c3a887790962195420c80ad05c2085c7558b7107d22daa0cbc4190c7213142108197096202b417082170977346c66580b519b512c622e8472832f24640cb44358e6a161c39744318e6a161c009801701e60b7428b84c50aa6108431c816104c61fac2db806f0856000a130c5790e6a161c2ec809102421e149c8810d07560094230826087db03e42d884a30862052c15985a3024a10d42968069093e185494a8645094a4e441cd855d07da47cc4ac443580f212c421a44b585ba01bc20344b1874e402a092c5b101a610d4385867d1e721f4445d83df074e04942268539117104960718fed024a191404b81d3216912be1de8078886b4d2430d44318b6203e464284a287b310540144385a15220d4432437d8e1212fc39391ef25262454451806107b20e6c39f83c1080d0dae02e8010869f4fb4085835c85d319d4008426185ba145a11ac3a702d61132074c14b26860ab488580e8829730942cc8b6d2bce293c0858255064a4d341bf8c1b103615dc942867c820f206c8d1928501ed04161308234813309b4008406585321012003c0e720aa2db419b826706fa205c42d94a50132200c0a5881b2346206441c86272a5e041c082853d0a72040caf68123055a0d3c8f4861d0a42019405c80b1000e303c1ef82e91cdd001e21a84310ba60e4c003434f8ae64a12182c1d308f10b3e1e58b988503074c00140c784ba031a0eac003291e101a08cc2cf0dfe0a32008c01101f704fc271402983a611d2008c35d0052075407d84eb070a004429a834d05024c4408c87d12346195c51f42818ae21c9ca2a87d110ea468c182807909c24cf41b541d58b161e0a07dc0290dc615ac2c580fb023242fc0ea866b0d421a7c2b987830222129420a956e83ab00a4008858b252a1e0c03c856b005203ec08c8361070a1b8c39a8571268a0a049a6836b098207544898461004a0b7485b40fb802200a41c280e30a5a162c3a58783095e19ac97092950f9e1f441ef91a301f6034c1a79391074e0daa257c58b0f0615cc3a5801102120e1429684a5082a14d404d922f211e1f3c034844b074e0d3c1b541eb802e07aa255c58511fd12a608088de841f083c04444a78ec6138a147c28f0f8d122e76a83c68913161c2b742eb8b060baa137c26f1b6905fe3ab817e8283050438c442589960222102c7350ce1064628d819083db07b410241f58af207d2170c10f011907e6212808880430084170413183f204c218cc3190d4d0f5e1eb84ba877b0f5c1de43b987ae0ee2206c3d70c69000e2068002880b10140014407880e000a236c4ab00050fee1fd8002874f0e9c00143ab8756000a1fec3fd00050fce1f9800287e30fc400143ef87de000a22bc62d000501c603880028857189400143ad875a000a1d4c3a90005100e315800287eb0fd400144018806000a1ffc40100050f361ff8002879714c400142dd879a000a14cc3cb000509ce2c388b283ef50b492341618c960b72036d1e1292100a62b58011005201b4af38baf0107038c89f875502220d84187828300f61c2c2cd816123d64fb4023406d802213ac19b92e90022579c5d740298022267ca5980118a122a5c008842b09d500462b5873511da1424014800306ba15cc0368a8b098218bc53d8299010629443aa811106c221f4008947e810715ac1ae8a9711da00a4001873500da2a2c3178a7b0ada449c284406da69a2a5a014c06d0ad61cd422b8a8b00520d72036c3250a1100a62b58509152e15dc297806d13fe0f5c0fb8323098201a44768db504e6167424a84891a9e046c53d8a83016a06b46808d69010600a222bc0692b3510ae84d8a2a881715642ad885d06211026283951c87ef12d400143e3a91a4642124cceb04910f8632a81d687bf12bc00143db87b6354405a8d6a87b702e405f8df887933b3c73780b11ba90d064858340876304e452a807b18550ebe6c08f611f1e40844908e56873b1afc3588fbe857f154409042bd8b0e1ccc28b4207857e0af20f7c85f0d1a081c0f78e3086b7395c72a83df1a990626204800306b60e740c48da4873b0f741f18da286b710240018fd91b4e0f7c7ea42d185a202220fdc40903f6000a1abc48b0faa4baa19cc50b22c90c9e058873c83f7022419382df03f63e9a193d03b1cf207ec7d441ff836206bc0ff808886470c8c04442d185a21db445842df9cea355473c8409064d0a6e3b29470852f12a40014285852e40c479d829b1fe5067e0cf82ee80771cc401d801b050a24b416f43338b3a35b213fd1a316522cd407b4271801a1e246514265ab2e5232123c1110625082e105833306b5084624388f8841745ac1ab835a8323158c934416d8ad2161c0b641899fa60f847ec415781121d1c10a931e8113064404486f10112055c376823a82af06243c680890ede))))) (q (q (q (ReplayFast.packedGroup 6 0x564210801b0b520244271856b030e1ccc0b38125033a0dca0b3c5791eba006c271813f0ad6113c20c93ed0356056421085b50122180c0a082bd00b61184a418173070a41a410a8166830f01e429783bc82eb006c2718583035605d42bc801b0b6a16a40488f5d03ae089422792190242154c20c89cd0082068c2b5873306e6061c1468a04834712bc29784e282eb16d40ba8605024a068c45a41ab80361fac0d543fd808210341fe936908630e9cad04373808216a4305818b06e50a3623080cd051a2e4a00dc43500350dce14c84df0779006e218844d1ece0894243826d0fe601742da85b30b524b641c7878b221a1ccc3c381e90f92167c009801b0aea0dca21ac6db086301742da85a9012210c40928695071d10c631181ab835611321ced029073a406c7dc44019db63b5c3578ed887db36ec0588ebe87931b6423483d684c736848238f0d053e3d5211ec00d0021069e1fb83c6820b1ab43f540c3827e1e240158a87056609c205dc26704b2194205ac47d0022127c247849b09420f240d380c3017602d411e86b10d6a041473f88231c8d041618282630fd639146658ccd07fe10042ed86310afa19445c88b9b157a04fc9c892ed144a00e4082807317424f4c1db4263830a098c72283ff080606dc72084dd07da3832131c18504c6069410b81bd1c4638cc2fb85f0847b02d405d8e490fd606e472e40c388fa00441e481a70936030c70080c11d6a1fac13181af030a06f47488ee10d7617447718637042e211a061c0110792069c35c86b10d6a08f476f8eb3037a030a11ec0110d6a1ae423e849f0792069c24d823d0fd60bbc277423d830a08f475883ff036e100c75684dd1d0a0fb648c8144847b06140088263034a06bc10b81bd108e3a346fe823d1d310f26008847d017e02e437b86410fd61ad46fe81bb1be9069e00883ed0d6a069c05a85c31aae1fac0dd8d4c834f004435a86b10c42126c6b28d451ae235bc3f58263042e086c0d381850792357c6b0823d847a05221f6cd5b016a35ca1f4c31b0ca10f6e6a780b51ad10f266a480b51ac50ec600381df1b6232fc17b855f139a36621c2c3db07910c861368ceb064220aa19dc693065b2e44af38a7486130c7c00341ff836206bc0ff83c685fb0ef417cc29900050b863568262859f0bc444c42bf8d9e179c22193f884c314142898404846b125424e8684844f5434003421185ba0edc001419988ae00420c9d0bf000d04aea0d8472824b13cc3798010821b150c15f41039b620a4c6c040e9877e074c780807308ea154c1db40c98a8e466a063c3252935015614b8280800f049402a80c701d2162c06480070021032609280c9018f031c02a81252bce2d5202ac12503320154081878901d1040e0638a31024a031c081825516a9015609280c70022015451882670207043409240558022040c092852d01ce1c9c133805501a6098454f875d22290156092810301d200444178079027e06642c3812b0326126c2478a4914960cb42ec841503a62934239847508b20df43bd80a700aa02fc65a85168327040c09280e904ce20bc03c813f0ae6064c5268b99065a43cc805883b11762da452441938a5a1c244dc8aa4825700440928103105e03a409f83df052e292452589231439040e0638125177603a4081813f14a5040e0818124819304ac07440c7818e03241ae414b83a611b499040c981920044095c78903310326064819881f31fcc1088674818f0494063813f0296149c9af8ed110e5031e07d8199018e15e409f814b0a4e2cc404b810b27da19d43f380d326be03e460b848d117a05ac11a817b183e0e6c0c840f9827e052c29380c702164fb4069935f0cfa21aa063c125018e04fc0a5830916cd031e0cc8365027e2cc439a80f90022064c0cc82f9027e052c09285271662025c06382fd01f2004424c88730f7e2034435887510d2452443388410aca03c439a85870aaa1ddc095822724a646bc1e084f50a2e0f2c16788f30c520fe2167cad9267a2b4a095c1990ea61d442ac87431662025c092880d05f204fc0a5812b070618a4a668ad8825704ac9fb8ab508da095496042278e860494a668c16824b06642d8812501920044113814b294e21ac3f88199024a0b3c2518b3106ca16c40648011044e1cd499b8193894e343c0c981f2859f16c40cc8125019200441138c8502950496167814b0b6216ac09f84a30566168c02e80110b020b8403c83df02490b8602e882f00210b3e2d885ab277a0b3a092c37d024a0cb430d42cfa64e0b3c2bb861a859f14b49af932710d60b3c30d429d8196402caa7920883330e3c0cc8197002204fc02e802b076106660cb80110b620664113c58b027e017425182b30b4506662d8829d0a5a2b040a541978d5a15aa086c13f039e052a064c33f021a03241f68227021a162c1598196821b0fb406480f91492294c0cc87350b0e0d741308573143a248c525810d00f20a5c0e982a78f0a04842ad810f0a2e11d407980a6821b495479c9555149903261f680f90d5a15e406488d914a60664133835d04c21764090855b021a0a9c30a8069093e1b241c2889e854f15e403c83df089610c41d5802484c3034c192870b0cfa54c20ccc65d07da03e40cc8a49044f579c5b3419987da195407c80c906ba446c525822707be3d7422693ed074e034c8e78a4c832f) (ReplayFast.packedGroup 6 0x162409983310816001c372831f26fd03ee00c80ef1b5603e600c850b021601b442e8589023e157c327813f01de14542898505022603ec07c8abb0df204ec0a981730f46075a0a9c4b70dd6060a09dc03900e6271422b84050dca1b640eb85eb0342182c0f340f981f6044c00c80cd01e2142c085806d10ba162408f855f0522054409f80ef0a2a144c06f850501a604ec01c85c500e6271422b80f926fe098432d81d70b2e1b3446485e50352182c0ec83f9000e0a1418b8367068103e600c80ef0072271428283fb01f104ee07d811300320334078850b021601b442e8589023e157c1488151027e145428985050e8e04ec25b86e50dd6060c0eb804117ae17140ec830882771bdc0b988f4822703ec00c80ef00da042c285885d0b12047c2af8113019a03c414886e70dda1bc409d826d02a60b9c2cb4153803203c40668291027e2aec13083bf04760e441df8385000e0bcc173835b1d7202c46d6413b8a160c3418a813b092e002c55d820f138a0982089c505007e08545eb875f01f34824ad0406d803203c4066850b021616240368153027e04cc07c85af008200fc1448113254215e4186817b290215a207cc1f505220652036c01901de1454289850b0a0a16240518181045601b402085c503ea06540b3848701f207640b58007138a0c7c3a341678032141428a80a3027e0604036850b0a2608ac02085c50b1207d40ca864f073603bc06980110482110c0b685690dee4dfc0ec8777000e02d412b81ff138a0ffc12c826702ce14fc0c885368483006409f806d008209041eb843082db179433d406d827e15e403692d5095a46e2036c10b030208ac09f85790032142c2c485af007e13740eb87fb020201b433a816c830304fc0c084e28533095c0ef838504fb0bd424842418af2006428a85130a1614140858589089a1fcc02081f5061e17143fd814d044906062bc80190a2a144c28585050216162437886e701f211340fa830f00821fec2e2814d026102f60a683490449028e0998019a0be022401c804d1e02271405181b32b6213740eb818100321b9436680cf017a074c2ca812a8303417c04480391e02028c0d9804d027e042c26e8019019e06020ffcfb305e63f420fdc91d20761adc81f4181810a15a480c82412b89028e0fd8181014507ee82f8089009a00e44e28f01027e070e22b84e28303417c044804d00723c0409f810b0342069426e81d7010a0064a8480cf0481028e82f8089009a00e44e28f01031604fc2c481c3029a55ec0d780fb017a028c0e9846d165a06040ad87e7256a101413e8383055e0e3a0c0c11f03021d6a0e1c08920be00e478081c30b12047c02680fb0de204c4136808500320604acb408981f607fc044818b027e042c18482412af6075c36681fb071d09061c8830e83ff022409f80fb071e1b6c09f810b061207ee1c8830f019e0f8a095c9cd025502f60c5937926e657f2044c18b26f24dcc08f813f20be042c2c480bd197a37140ff80ab0112157c96f846f08ce373c6e481fb00221ca4358837b094200bc2d28b95280a09020fdd37926e607ea044c0890ab2138c37886db0dda1f9c239823b03a601041dc41ff817a046c65e808903164de49b9811f027e417c08585890156119c2af81ff0eaa1d5c2b484d10fce075c01792b52b0210f46e88711008d07fe65e8089000e1fec44c957b19f102f60c5937926e6047c09f905f021616240ff811b017a02ac233855f07221fec11fc4ad03e507fe0c5937926e604fc82f84e303f7022404886f10dda09b411d80ab01960bbc02087e70d122aec43741eba6c20c3a0d5d0192049066e136819a831704fc27180d920be024406d86890216130408f813f0b12062c0d58131010a0c340f5817b82f619d40f8c6f103ad06ae0c580d920be036c08f813f03560e3a0f5c0850ff60e4447341ab81221a24260810b0b1206ac042830d0ff651fc9a2817b291a1b648c841abaa1a06ac8c282e5053a2f7413684b31ec506ae28183cb03561e1c68784b28357001c2ac90910356179c2f08451096e07ac177831f06b107ae2f381f30bc218a40d781ff03f506ae3bb87510a06140404887a50e5a012c13685c1162207cc7c390190dca06841ad82d72795062e06c905f0122036c344810b0982047c09f858909a606ac0988bd701963d9c0ad81f30cea0e3c0c592fb19221dd414c804a835702143fd801907220744187948d071d062e42e808702624e947b381f282fb018424f81f1070a0bcc75d80b11c9d05e6034825682ef006c0bb817d02eb05dc26983a702ea036c06c84c10036024400886ef09c615ac09f8733023a0bac24f87770eaa1de4848800702f210349b4818b036a06fc3fb901909ba095c37b808508c1062e16c948322760e5a0bcc49f031627140bc873720324074a5d8615068505e630490ed0e3a03d41639205015a0fb20bbc17501b615d400d809128d646e48c284df0a0605dc27181ab003505de2da817705da05e43d588b4835716d40f54175847e006e96c801a82cf0e9c202401b889a05d40b381ab012217ec215801b002216a42bc81d7037606f41468f5d044a18e409089cd093e07642a9854d00820ef426f84d303a20e5a146c329011105d60b385f90356006c00881b1036a0e720b3c16702e9068e2e2835c82cf15e45eb844f083215347ae93ed0356)) (q (ReplayFast.packedGroup 6 0x10c2f688e3029a0eec01d83bd09a6137c2108443138a05ec28785130a2a044c20c814d042a0654198805b06b9044e0a684df03e60764042859d06ba04d4089417b829a010c2f688e3077600ec1de84df0886032c0bd859d029a010c2f688e3077607cc1cc842106ba05f604482730ad105ee10a81af032a016c0d5835c8077010c2f688e3029a0eec0be803b07be138a01dc0430bda238c0a683bb074e56840be803b043619bc0bd82ff031d071e37e85b6831f063c0b941ab826e02220c7c6c509c505ee2f68421029a0f341f9805701f7162407d403b808617b4471814d07760e9c0be801101ba032c00d817b2432063c0d781b7034200ec0d5418f802203740c781b1054a07cc858839c831f00443529597016a00140c0c327080105f61d3957b0bda010c47180cb029a09b402e867502d6115c0f9812502f61fcc32683d520e21c0a0bdc01b089e105c0f3416d88da00420acc363000d054e2bd8006823f19243008382818307cc04281728157127c30c8fd880af145c022c40f0ad500ce1b08006804736d402280231b8600cc02b821b0eba36fa02bc02302a500ce6da80331afa08346a64033884a01146da811f006636fa011cdb5018236fc011803384263532011c0231b22011410a8d7d1b6a00cc0c040378de20042019c0231b22011410a80330bd2136c02b403380661f7c44680231b22011410a8d4d018236fc6dc8883099200dc02bcdd904dd00de0118d91008a353410a8d7d006200cc3ef87b5018224cc04a807d1ace1f841c08dbf0b5217746de80ab1bce370436e92888067008c6c88045042a35f46a68031018236fc2ea8db5053e55946ba818504de1fac35680331b8218ec01b8db9126619a4444888b21de1ed44418095099201f46ec8d670b5217742e68892806f17a426d8dd880674d640c280231b22011465d8cb903061b7444980ab28620b4c2c884d50421008e01b80230bd200cc6be8db5053e376426d8d74806f00cc1374023806609bc0608dbf1b72015c2138dbb006635f401b8db503fa011437d8dbd0de200440ac86af030a071c6e088d100461f646b390e9010218f47768db705e20b2c3bf836880af00cc13786fb1b72011405580570de205663f5804480af00cc6be80c11b7e36d40fe8185074a132438b40338182015c6dc89330065015e0ac8db51576015c6ba4159a9f2108c0198db91b6a17ac0a681cd1b5a0bdc14a80071aea136cac081110b6a0e32019c0c11b7e36d40fe8d4d00fe00cc1b890e511061ec426490e92bea05ec77640c1808a030410d8425023f086c41494070dd20d5a060d3b104dd01166ce804502da370413d8dbb018236fc35986eb0021030613d8dbb0b3a011413d8dbb0dc2138a022cd9d008a0302055cdbb1b7a36e41ee83c6808b36f46ce81cb008a1b94008882904be1adc6c88dc11a9a0afc059807f0b3a36e46b385cf08d20f2425c8423074101160e58045030a36fc6da875d1b86553c6ba8db500af53e414a8dac808b36d41928d9d1b7a36fc6da8209039601140e4815b02b236746df86bd00221b646e08db5041232ec65c805702d6282c8fc846d063e218c00387f904d208dc1168db71b2241d4471893280af36746df86bd00221b646e08d4d03e605f46da8dbf0412015c04280ab014e1f9c09b92fb1b6e24cc11b854a808b36746de8dbf0d7a004402286d9041d01166df80451b3a1af400886d91b8235340598d670a9208dc1198db7023e3622022cdbf1b3a36d412a83751b6e35340f980b31ace021409b811f157e27cc0538d89190a01140c741cb839607fc0eb420f9b3a36f46df86bd211600420ffcd9d022e06463728010830717e43268d7d1b6a0a8413784291b85060614f8d7482f70bdc6d6416d9b3a35340bd8dbf03e606040b68dba830317e436a928902fb02cc6b3417b82fa05ec6b3417d9b3a02cc6a6417b8d960b246ce80c19a9a03046dd416d8d7e059e369801082a7370c6da82a11af904ee1fb8010823f015c09b80a7001602140ae40fb8b060d72077c6fd246d03ae3bb8cff0d55006600c851301de04fc08a8007014603ac2bd8b932a2e15a2075c10b0146047c07d8151027e03bc00c80f1019a144c285858926b20a4486585af007e138c09d850b08fe075c075826d05cd045600c813305e2044e07780190a26142c08f811301f604fc28a8505022a059c378815282cf273423a41538216047c07d80ef0032144c285858902a621243fd41538032142c07d813f023e16240b28938822b05442c481d7007e17148be811521961b640b2411381f603bc00c85130c8e53bc089813b8d9a1b9423c4113803203bc07d810b023e04fc32394ef139a12ac2b440fb827e03bc00c809127e616bc01f813109c503be07d80ef0262047c07781130032141409d829d05ca09b209dc03f2b4103be00c813302261fac036813f097203ec00c80ef0a26142c282810b0b12047c09d8039104606bc4e28225080a1794891413b8216047c036813f0972088c00880fb003203c428985050b1204ec0a98041080e4a94950800702fa095a0a9c0fb00321454289850b0a0a1624048833082770e140ef855908160ec413e8006822703ec03680190a2a144c28585050216162411584dd007e1714089813309ba07cc2f38f1b2245044e07d84dd03e600fc115806d00321454289850b0a0a) (q (ReplayFast.packedGroup 6 0x160c02293a100af0edc4e24021827e160c0088423019600141d5807907520c7405680b50042137411581d70dee191c02280571d5e3b6c19986b707fe3b5a02bc0cb015a012c37b800500a636947218f2107fe0edc03e80311fb201cc04a85d1030a4bba029c2590176099c04e404b9a36337c0598cd2804302440028057044a19bc21f813f01960c7405680b500a61fac2bc83a900f20eac2c1802103be012c2db84c50192044418440c98abe15843bc836c804301e40dc81a5037a01bc1f981e50041015e3f583a90af201e41d585830196054410b844f0aa6106420b80c902aa01bc1f98025019a015a0aac13f01960c7405680b50af2085c22780c9082e10642a9815107520e9c03c83ab0b0600449bc8025019a011428b83f108021cf40588de31bc21abc6f24053874e0eac2bc80cb00a6085c22787f31eba27340f580c880a71fac1d480790756032c0028225032a10fc33781550372069403783f302ae001c1628091004304fc2c18053008a048c0108d7882af1c84185811109ca4a820aac04b0532001caa883951f7502067fc902d05ee3e8a03fc6410922055448f808100fe37ea0aace9701623882097c5df000504ae37a92fb07960fcc482412391c60eea089c52f06b904360229414813b027423b40ef840e4062065c59d00bd030623b868f1246190a051c0c11029017e271805f000a07c2046c1370145017e02f808d08da138a060c577021604cc090408d88861b9425c408b8672145c097855e80bf022c02f80050dca075a045c6f100bd021e2bb806d29c9017e2ce800507ae12f4221844100be225a036c01906b9017e002835d0216048400c806b0216048400c82250ad209cc3bf840880ab104c1f0842e809f0c94806404b88560be2021c1fb123a1b0435c9044801b048c1ae40058bda010c00d92fb019600340e1800d000a086c00d9407029a010c2f688e3256a022c97d80cb0842012c9fc8b9d009e014c16e806f08f6241a029c3990da1013e02783990902448a027c3cb05ba01bc001835d014a12e2025c00500364ad42f6804325f60f2c4718421029a03ec02594d9077608a437282108097047400d80050cda003410d814d008617b447192b501164bec1e58421009e1b9402185ed0842053400182f902e60b7401280870096157a027d2fb07e60d7400c813507aa145a006c0050436006ca03814d008617b447192b501164bec06584210b0604fc02783f7001a1e2436680ad02e64dfc03783f306120e641dd802509fe05fc47985ee809f160c4fe9123023a311a01dc58710ba0444181947e800b00ec0a680430bda238c00d92b501164bec1e580cb0842013c7b38215036206740298055000a52540e9802500be068a002c011029a12e4111800305f2001416e839903ee060202ac3cb00aa12e405680030216144c0d5812080ab022c344835c80a7032c02781b10076006c95a85ed00864bec1e5813f00a6015405640538036010c2f688e3029a032c95a92fb0076013c10a81ad036206747b3808b00da043c09f858308420234a4a841f018201141e5805301d7160c008851307de28141848ee68183043c046841f0ab2525400d80430bda238c0a68013256a022c97d83cb01960614210815510fa23a408c80c10a260fbc50280b5075d030616683868117005406c83ba80db0f2c01282dd00a71674001404f8076006c95a85ed00864bec1e588e3019610840a681f3009e004c16e805300da04fc045859d02e5022e2c1801b256a17b402192fb079610840a681d1015a0b7414b812b03b60112036c01305ba014c1ae80130b5e042c0be812080a7115c00183f708da21743ac80fb06ba014c181801880a7047407d87fa809f07cc01d801b256a17b402192fb0796238c210814d07320eec26f80fb0116076404280c12196001c1f7804f07ee0d7408a813501dd013e027859d02c9013e23d859d097100ee00d92b50bda010c97d88e3019610840a681af036e4ffc03783f303e604941dd84df01f6022c0ec8085219611d4075401b8196010c2f6803b00364fb4085806d00de014c027835d077a42dc88f860e80db01b4086821b088605ca086c01b27da042c1ae855b0b3a18e2036c01b27da042c086806d007617b40218421029a0d740c381d102260ef488f90f282270f7c7ae866f0089006e08e803b26f20e9c269806d002617b402188e30842053407d817b027e16bc0c58137003610ec1eb855f07a22aac0898516803701b4008803b26f20e9c24f84d30bda010c47180cb084205340ab8415082e10fc00d83d5076e00140b981f7036206020abc14d0c72086c0b983b702ea055a0bdc06d002200ec9bc83a7093e03ec08e85ed0086238c210835d023e05dc677814d282a055c20b804482af18e40e3855e823f16741ae41138dfa047a036c03b02264de403683a6822701741a7406d8bda010c1de8675019609b40f9805d00760054036835502660d72036c675019609b43f3803b09a607cc02e80130bda010c4718421029a04740898053009e03ec1ae851700da03bc20b83d481df145c2af83030f0203ba089c11d00ba17b402188e3084205340b9835d0b5e0224139838a807717b402188e3019605341cc83bb00760ef426f811304da19d40f981d9010a2714003831f02ad044e021803b02262714008849f19dd04ce09981aa8227) (ReplayFast.packedGroup 6 0x234054403f83e200fc005811b863e046a0f8c00b0af207c42258167043200841ff81f7893e01fa0f8c1e1007d075e2cd833e834700e40228057002e0fd426f938482cf002c00a803f001607cc0e186388043068c010403f807e059c0dec36b06b906c600581b10ede055a0b3c091007e059c0eb81a3041a0dac152800509ba05540de41d78016176c2ef844c82cf00fc0b341bd871e0f540e3403f807e06f42fc800b0af2025408880c902fa105414281fa807f00fc24f800b063a02d4056808d03f10706005800504321132089c00b022207e40898638837b00fc05ec0bd0266127c005844d074e4fc4170825f0016075c1688173017e1e4472386b11c9102f605e81710bb6094c12b82e1071224a41604171844a1fbc0f9403f801600fc12f82e11a3a346c0b884ed053605342f0825304ae0b020b8c03f05c2002c15c81338bb60a7a03fc00b200a002c79882a10526408c37d8fea807f057c01f807e822715e4005808d015a10541da892b1a0d00fe2bc81f70222002c0a682190436006c01f844b01ba23e48dc854d02ca04a498e80cf02e6009408c813303a2044cabd407f8af204440af800b02e2112c47c8415037a085c3ee8165025201ac0058105059603240c2807f000106f6005817102be176c0de8117059a09a4aee8144837b002c0b888f903fe15e42258415237207dc0af85db037a0b4c2ff81c125ba13ba0dec185001646e40a281bd09be0f2c25a41458016108c79081451fa506f638b800b04ce1c3481141718af207dc0af866f0bb610fc0fe809102e207c40de41fd8082002c1698175077907c60888579001610ac1ff81f11a3a338466041bd8bb6002c08b90db1a3a346c16a4171820a04442bc815f0bb606f416d832103fa05c20afc00b089a005400282250af248640af82db801e1c3a124c0790809005e356801682bf1ab49a3414f8d5a053a008c15f0021040e356824881931ab406440878d5a040a010c0210021016e178805a801f1ab40074007810e001a01dc03b000d03ae17886ad01d5011635680448107020c00342d985e20ec216bc6ad0979030e0618010817b1ab405e414b8296004216ac6ad07f902d635680b485a71ab49f142cd8d5a10320bac6ad02e9066e0cd801085971ab441141a7834e0042164c3570021091e123800683bb077400842c78d5a1362105c2f1041509c61388010858316fc00342bf8d5a0b02016c6ad005901260248010856f0d1400342af85e233fa152c487002105063568140853f1ab448c401f8d5a007a14ec721000d0a5645b8006805700ac00842918d5a16e2098c13100210a3e356854085171ab467542898d5a4ada142c28b000d0a0e35686a484fb1ab443c427ba88a001a0b0c2f102c109de15b801084df0bc486a426d90fa001a135c6ad04ed09a6356863084af1ab444a42538d5a1f8a121c2f124c50906356871a847f1a54008423380224934003422d8d5a463a114d0e7000d088e3568452844341d4003421d85e21c5210ac6ad19c9018e356806284270bc4a0d420f8d5a448a106d589002108263568804840f572c00342038d5a50ba100d4c3000d07fea30800683fb163c00341fbaade001a0fcc3c5000d07dea72800683e3158400341eb8e0e001a0f4c2f11271079e35694ea83cb536c00341e185e227320edc6ad28f5076635692f0839b4d1400341cba32a001a0e4c51d000d071e8c8800683870bc43a441b78eaa001a0d5c7890021068e3768010833b1b9c00841958db600420c7c6d90021062e366801083031a74008417f85e207a20bec6ad0d4505ae36f801082cb0c4400341298626001a088c111000d047e1418006822b0d7c00340778f6a4bda02ecd3304420bdc6944017802e01141db400b8b3a002a009c2430291002e005816b09c5002e2bc800b0196004c1eb841508a20d7408593ed003204dc26887790efe41ea009c6f10016032c33a807711ee0d740f989cd00320d8c1c7400b904a002c02e81f9002608fa02ec92709ba075c222864705b612242ce84d0802701a41ef400b8af2002c0888121007203ec02e84dd05b612a43c78013003227141ef835c80bb002c0888579022a017416a8164822b15e400580fb06ba0cf42b4848709a215e458e84fd051e07ca005c129000e15e408f8013001617644e283df07f60d742288115026e22b208fc57903c2192c0f9811f0dca0b5208fc10b023d05ee088821c82cb15e440981f282bf19d400a4157800a094a0aac1db000d053e2fc8cea8193007c35285f904d633ac064844c821b057c4544103840220a40f740dd8a8a154c22540cd80f2101a00ac015089903260028224813b133422640218dbe0084ac4408187560f1a039cd1b1a3e1ad4692405b8af2498c0ae4021890e005600281d6801f008400880cb093e003c04b8069002a040c1014015804200f44e2801501960254002805b0bca0ecc11280dd2659016e00b803d021a0ef2007c0110042127c09f80cb000a016c0398017029e00740078151014e27147508dfb1d163b6c74b8d091ad9016e2f285df00b61002039c0110042127c09f85830196025402c859b00e501662bc923b0e3a10542838059079e029c1c18085021e07d41bb87010ea20324003820b010102562bc866f082101ce09f80ad01960044010849f00e600f49d04073827e02b4008849f19be)))) (q (q (ReplayFast.packedGroup 6 0x8400a866f0cee08ac03680a900b1004e00f80210036002c00e806d016a004c007844d004a085c00b8edb1d5e1adc76b40178042002c00f8013001e11340128217038215e49c8801d00da02d42c1803d007219dc06e813f012a061402981450b36005c4e24025803e006c0058025006a00c2012c00b0af2007c0108013001e4e4400e806d016a160c01e8039089a19dc8dc80dd11f2025412381ff019e00942cd8016806b007c0c2801d00da02d4005802102ae15e40098583001e00f40d2831f00c5004e00f801d00da008400d800b08720d741148013024a18e40ab81e10449004e00f801d00da02d421c802106ba01043bc8229008a15e40058013042e012c12140138042007c00e806d06ba10e4114801b0016004c0ab8031863e010a009c01f003a01b405a81850036002c211803120b639e47a68fa900263b5a018c4dd003e061400e806d016a10e4010835d00821de40858229008a15e4005803500623cf478c8f511d160bdc31f85f3016236c40b481a51e2500d60c280210016334c7188e7d1bf6111c31f85f3007a05a40d28e2080631744010801b0016108c01880350c6e1f7c03b884680db02a4056401d8016008404a8579003e161491d831d0e3a4864054849f07a219dc053801d00b1018e00584231cca3cf47cc8f2d0291007e00f80630081019600d800b01550106036834e803f504c010800b0ae201c404e801f0082019424f803d000a021c081817500e215c40209413013a007c032849f007a021c1418c4680cb010400f801b00160f1c1d380868083007c00d800b0102007c04e80710ae2504c010849f007a001402081030042504c2b8809d003e127c01e8005003616cc302806f00ca09340e2811680cb127c00f809d0016019437b8da480df4cb41124065893e0274005801f0042085c14e8141053100f6010801b0016113447c844b09160b7c2ad80b301620b640c48001042e04a200fc00b003e00f403f401f80e25044a09801b0016007c260852f0ef6022c1d3844d00ca0a2a00fc00b003601bc038844d0516180c12494110522007c010866f081e0374a09808b8b36015a037c09d00e2007c14894110ae2504c010800b000a061c1de810307e616cc30082030eee022c05d806f057a005c23094830b8d01be00584c7004a01bc08b8105097502ee03882832822007c389809d0ae2504c010800b083209b422781f50aae4c7c10b804b26fe123c1f480bb1a32349c1a3832f049d022e19c808b0832171204ec0712565021e038801f00420014081801b0016061c17e407180e2021c0058571082a112c01e87b7138a0f62043c00b0ae2105422580710042446c33b87b7282604fc053801d021e065c3bb845d098a111a038c09d00e2021c010800b0ae21054225911b0cee07e402081770779021e2b8800b00e21a8401084150896001404e849f0036181427481e322360b3c2eb82af00d6021c16295f3041501c6010911b0cde504c0be8071042e0504113809d093e002c0bc409d8036002c03c8280810f00840058571082a112c002801b070a021c23880790005021e00d800b0846127c8288e6f1f4603b47a340718042002c2b884150896001488d8677045616dc1fc84c502f60ed2031c77f0871008601082e1054a006c00582c900c60f1c0ce869680c700843b781af00160b2409840218016008415291b900e20404031407180160084152844d00420a9400d800b00e206244878021026101c6010836b00160974038814d02a2087c36184ed03161274246831d0dad01c601082a50036002c0388329047501c612e802106d601c4128853680e30084152800b013a021c12e8251237215e412d865100e201bc2468025098e03ec18680bc813b002c01082a52372027424e844d020207ba05ec4ed0366245a04ec02104ba09441b58536810f002c01082a50af24a7a010c25f0036002c031808700421374231828f0d6a043402140218016018c2bc802080c7002c04e40218c8e1f54031401b8016006c064802101e6135c15c863902e2070c05e40f38042057c064c16b032e006c80c816b0bb6006c005811b0192144c0798133037e044c2038091074e0eacad081228267006c08d80c90586176c00590db27ae095c19f9057001e23e208dc133059a046a099c113023701e419f4113803606fc0dd85db00160b4c2fc811b0325032639a85870bb6006c0058133093e053c28b854f0aa634d406481bb037e32fc048831f02261bda0a7c5fd05a504ce2ed800b026617f40e983f12372436c00d81b50376053c0b0819282671cd42c385db0036145c26280c9037606d421581ed012216da064c00b1b1a0cfc9eb8257001e0372011c067004500fe0ef850d07b5006e010801b007e0412054c10b011a4fb201fc021003600fc0d881f6807f04cc010800b08560cfc09f803f015202b406480b48153008419f8079032e01142bc800b082a0c741ec921908961dec3bb83ab012233dc054413380360b8401040a984d607441cc407f80724e4201fc01b036201fa00dc03f0042059c2ed801b04fa02d40058086807f00840228167003604cc1c4803e808b160c2c38438807f059c01085db003609f42bc800b0412042c056831d093e021a00dc1670bb615e4010800b012a08ac022803f09ba006c46a91b901ba23e42259391076a15340eb81a302e6) (q (ReplayFast.packedGroup 6 0x8bc7638137205900f60058025077e026400f8037896e06441e989c5014a2cc41c7402b801600540088013004a01a400f82350ace435c02f81910056006c21e802e8057005400880691bbe37b42168d5c804b002c034801f002608d42938567243a21cc3df8093018a025c98281ca80370a8c715401780a206840d489c5007220fa00ac00b002600442938567243a21cc3df886722be152c00a86a70d162bfc8f68c3d19e9005600885270ace487443490a310ce216c00a810b06ca006409085770035005600580130a96005c347922f0465004600585270026159c90e886710b6007c011801106ce12640a581810ab2005434381932386152c917868e802b002c009801109324d0c3454011804a008c00a8b31005606540c581f304260042015c023004a00541b28019266e470a00ac00b004a005401185270026159c90e886b234621d4434852507461a1c015870b0b1a4b2413a8099007a05b401b818f02a608a413281c6807b3b7409b90531fbe08dc117906125863dd2015c013012e027c3198181005500de009801527160e8a00ac01f06ba149c2b3921d10d6468c8f8800b055a008c0098091007e53cc01b8041203200f40ad8159040e1c340aa801520450106005803f29e6149c0098567243a21a48a490a30e1a0aa400d403f855a406441f403d8016149c00994f30e1a2bd201bc5270026159c90e886b2346474c43a85bb247a16f201ac0130286117c339402b82da0c12011c01f071d004e01180130aee007c3ac402782160482009c01f06ba034c00c832b026e004c126861d00c2009c192803e804f00dc009c02301b6009c2bb84c102ba042c00c801f0025009e00f802701320d740158035011a0c949bf4035803e0d740859111004500ae00580fb003e0d740138099004615dc26080cb00560f2c0b6900b01a6023400c832b006a1874030874703220c5c11081f2806b007c1ae80270196008c01583cb20160064195808d01a60c941bc80b717d100ae00f835d0216008c2bb928500d203dc8d1881b003e0d7408580230aee0c941bc832b00320482013c023003e0d740858577064652c403081068047008c00f802700564f42013c023004e00ac1928023003e1c5c653959b222644fc38880d706ba018465980df1e120d94044402b804651240e7886904aa428c4438ba6804f009c00f8be4804f51240e7886904aa428c4438b5a8047008c38b90190e16013a011c0250016008ca2488692292556402384990e2e0c94385896500564102011d34d01e2009c01a801f00462bcc01e8ca90e6a0d9438b870b13960c9480682bb1ba2012403481988047009c0c282ef004500f600f87ad174500d6296801f01a600d48e7803d00320cac08a836523ba19fc654403d8016473c00f926d027900d600f835d01a6473c296801f00320cac01a831b0cfe427c5ed4035803e05641c740278a5a007c030802701a603dc01a87af115e00f48e794e117b500f6030802701a603dc8d1881b007a0064195907d0229009e0308717064a1c2c949900d1e12009c80c82ef01aa3b947a282bb030a0a1c0dc8f7104c63f3c2fa85d104ba0954a159066807b002c00f8035239e04f201ac00b292638aa018c00b06ca115400c875123d500ae00f81ea804b0d7400fc031005600942c5801f056606ac5f140318b16007c0188025056606ac1f2812d0285009600581ab027e04e401580af0d15007e005813f003e1a3c53e802b03560c6200fc13f003e06ac22d801f027e147c0188f9308ed007e0188483003e04fc11e802b0356009403c856d006a018403383231406066404c8003034e0f041cd800500aa20dc42087bb0cc500d601581ab027e2a6401884830e16007c09f802b153208f40568a2f0f7635b412a95031d7e3abc3dc81b910ea468c2c68a02804b15cc09f802b03562a64018848300d2166c0c68a8f04fe21140124031801604fc11e858b0062190c0618a748063002c11e858b006219cc0618c7e8063002c11e858b056600860188692803f008400f802b027e08f401a81ab150d00d600f802b0042162c01a82b304e100d60058021003e04fc11e832c8063579c5c840218016007c015813f004200c40d58a7e806304ec034801f004211f42b980310a5e09fc422921b005604fc0d58a2e8063008400f802b027604fc26781ab151d009690d8a2e80434a5409d401f801604ec09f823d003e1a3c94a8692803f08f400f858b027e190c1598672803f04ec09f801f0cb2486c23b401f8276212c3eb802125c2007a010c021027e06ac22d4021908a481c43a813b078604fc010852b00d2488caa484e7073614bc90487052616147a010c84b0fae4a8c00fc4fb01a60a7200ec00b1269003e00785108037002c29d401780161a3c2a586930142121200ac1b7031e23f2008c27b02a60adc0c981c9023e062c0cd823e801f002c34282b306dd002e005800f0379002e010800f05d2002c0088157044a11347ae836b0af2077405482770c7203e42a9801384e60e3a007c00b003e003c24f80b5063a01b2007c00b0026045c08280170dee369400d801f1a3a008400a8073001e04fc21c8041069e08a43bc803900b5003e0058013022e041472180171d5e01f400f923b00363f640108423003a019430983a106ba003c7e9401d93f6506200bc013020a002c08b801f1a3a) (ReplayFast.packedGroup 6 0x240378071037606e411290d700d20aac00180850075009e2c5813f0e1a009c01f86070566139a013c07722ea035c2908857027e1ebc9a691e90a3d000600085dd005a06ec96c8026805b00042ee92d9004e06d40404001802a15cc2c182ef002600040a685eb035a447ca7c819f25fa4b4438b9501203200b429790cb27720b8c0bf8032800300542ce805900260054112800100c6406418f81928003020400985730b0605bc3bb859b0e2e4b64260800103d204440e6855f08d603ba007c0830196003a02ac5e300aa13040364017866e0cd400b400182060002005c0010016030201dc00b0075021607580008107002c16b80008103000400582c6805b002c016800080ff002c144800080fb0ad400040778016434203ac00b0e8901ce0058739000101c6000800b045901be000800b044501b6000800b041d019e92a800080cb4bcc00040639dce000202fc7410001017679c800080b7000400581e680b3000400581da80ab002c0ec800080a720bc00040518ece0002027d0fb0001013613380008097197c00040498cba0002023c00b0d4d011600586988087002c6474041801628da01fc00b008d00f6005868e8073002c53c403780161a2a01ac00b0d0d00c60058bd48057124c000402989360002013d0db0001009612c8000803f1b24000401d8016152a00bc00b14450026000800b00120a2400b824100370ca401740178012004600580010512058a004c0010016128424d8009191a00040058009093604fc00f40098002002c00884a1093600243428bd5172a45cc19a86268013000424f8013027e00740e9847d00f200243bd82fb060a106c20e80a727a6013409780cc8013002c0008013027e127c03c847d003a15cc01281d30022161c00b87770056002400d80290aa6156c28b8211076e037c06681d5000a009c0b29019030602fc05c8df4804f0004005849b043a009c3478901146d006e005800903a2013400d402b800215cc23e849f00f2004c09f801d004a005c3bb81d30022161c0158029014e0214087826d0abe0874137805c8057000400592490b0e126c2a989770a2e037c07a80d1039a08740f080270d1e288c18d8238804f042409387d10002002c2c0849b08fa52cc3438b9906fa011a00bc0170f0d00960008587093e11f40a0877d0049004600080130b0e127c24d847d0e6a005409f8079003a008c0088141004b0bec18083048047002c00fc68b14fa579c5cb40118002002c00a813f093600443478001064a1c2c39d40118002002c0098015027e11f424f801d0022126c00f854b004248bc3e787d1229221d4000831f0e1642743b04021801619e40e98193039a047c9a6845d008e100c1d68248803f0004133930901050076000800b091e126c19d40118002002c00a8013027e123c24d801114ea002c000848f09360082008c00b0002127c03c847d027e15cc39a858703a604141538011019a000c10a8005057d006e26081d4802f156417d4015867e0002009c1970001004601c80e88003007c000835c801f0f2c80540018016004c007801509321a2c008801f046a0f2c08580010e0a159c9cc938b2686034c34385ad022a079200ac00b0022003c29380010e0a004c92c886b10ea0054345930b217231c43538a9b002e1a1a00ac00f002215dc08580010e0a159400a928527310056005800f0aca49644349149002215dc26080010e0a004c8b4801b0402005200dc011003e006c08a80068037003c92c886b2346004c1d180e723a6514c54d85bb00c206641e5816d0501005601a83e4801f006c03080010e0a004c00f836f001e042c00a86110aee04840698019011a4a4c19580f700ea1f0459881cb22be4a0c158401b8016004c00f868500021c141b7800f002a18442b6801b00ea47bc4529149003a002c2bb84c123c608040a981b702b206041028786803b0004382801f00260dbc8f788a322be0ac491a85368037006c009801f001e0dbc00e8365255e0ac200ec01d0036004c00f800f002a18440118031079601a418f8dc4803b004c00f80150c22003c08a80a28037004c00f800f002a184419580a2802f0f2c01840158992004638b80018026007c00880010c224d341b740018026007c008857700020184034806707961b1c8799185051a032c04c835d011a1bda000c013003e004400a80d30002482428c836f001e1c2c00c80fd065601d43e2836505610006005801501b6034c009801f00221a142b6839b002e03dc3e18839229200043338329012645ec21b4001803e0d74005800501960eb426980d901b613042c48019026a00042cb88f502564062000c00b0026007c08c851703a60fcc1b38000802f002c97d801d0016007c0098235073600443428b29107610cc065835103360efa00ac5770026007c0088027001d004600a801100d2004c2938567243a21ac8d1928b0fea38ac291861701a60e6c60c4015803e0d7400580150022007c012802b077e026401b800b0022005401583bf002e006c0128099030a0ab4034801f002608d42938567243a21cc3df886b2346481c7ef8f7501fe051c27b80e501c20fac1f3823124660e4c1cf80c50fca023c3d0401b801600941df8099030a0ab4034801f002608d42938567243a21ac8d1920701fe006c27b83eb07ce18341cd803d06a63da411885f50892))) (q (ReplayFast.packedGroup 4 0x409f800b001e147c0db81110ae61614015806709ce14bc64880710022014c278401180e6002c0c984650006407a007c13f00e6147c18f8003048a0164017400b801e002c0008049002a162c159867300be050a007c13f002900362c3901f1a5a016c28b85e50bb60982004c0490001001e3b48012800b0004303807b09cd00060028023001a001c00080390082159c026918d10e6208400b95908003001402681cf000200141928009009a001c011801d002200c4341933b200a010c01f81590032003a003c023003a00141928027022a00640038295007e01dc13c87111585009e011835c801b0034011c0010012031c002401d800a0c6c00dc01500120004a4d4005802a001400d804701c600749929085009d006e004801a804304241a380648037005401b8003027e00f4a4d831f003a0094a4e809b0e16038c028804500ba167475f834b00d602b41a6802100690006000801b0aee000c192801101f60054a35860f0a5e04fc065811d001201c4820802f0e160124011401b80060c94000801505de1674026800900363f1c0dd81b90475006e00880cb07360c94026800906fe0c1c40c803f00924aa2001c0030029001609f803c8007004c07d8027000601fc025801a800714bc000860f28d6130480c873505de15cc00280cb023a) (q (ReplayFast.packedGroup 3 0x1e40a180090006000404d8025005248bc1a387d3001e092a008c00100d215cc014800707ca003439a800b0b0a01240088607098214bc009811d01b601c402b8de28027001414e80210285004656a8004801b00041d1800500160054024800d0052050c012931100fa1f4c007c06111360aac306801e801b000400283a3005601a403e8142800b0054003858b000a04fc03a40058002002c09f800f00e6004403c829703a600a400284f10e6a000e019800300190016000800b002200a414b8079027e003c28f81110ae61614009805500e200141278d4306f9004e000813f055a002c0088029052e01cc80c901e8023) (ReplayFast.packedGroup 1 0x1064a006a000c0030002321400240018002000c1598004800700542ce8001000a00a400383e5001a1cd4005801103a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35024 : (runProg 6 (evenMask 217) (s35024,get4 s35024 0) p35024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h80 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R (R Z7733 u28 28) u94 94),(R u1 Z3 1)⟩,⟨Z1106,(R Z5205 u124 124),Z1106,Z1106⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z6898 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,Z5293,Z1292,Z1292⟩,⟨Z2051,Z5822,Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R Z7032 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4315 u87 87),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1505,(R Z5422 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2228 107),(R Z6414 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z7253 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z986,Z4558,Z986,Z986⟩,⟨(R u80 Z1657 80),(R (R Z5548 u87 87) u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6787,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3250,Z7573,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7756 u28 28),(R u65 Z31 65)⟩,⟨(R Z1144 u70 70),(R Z5226 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1939,Z5742,Z1939,Z1939⟩,⟨Z2660,(R Z6953 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,⟨(R u26 Z1325 26),Z5317,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u8 Z2069 8),Z5849,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2830,Z7101,Z2830,Z2830⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4392 u87 87),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u62 Z1528 62),Z5458,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6478,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3002 43),Z7428,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1018,Z4588,Z1018,Z1018⟩,⟨Z1754,(R Z5571 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6821,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z7603 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7785 u94 94),(R u65 Z70 65)⟩,⟨Z1163,(R Z5255 u124 124),Z1163,Z1163⟩,⟨Z1980,Z5764,Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R Z6975 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3880,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1391,(R (R Z5337 u87 87) u124 124),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,(R Z7132 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4480,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1583,Z5488,Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z6666,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7457 u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1036,(R Z4639 u124 124),Z1036,Z1036⟩,⟨Z1784,Z5664,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6845 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,(R Z7650 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7840,Z141⟩,⟨(R u8 Z1218 8),Z5273,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2021,Z5785,Z2021,Z2021⟩,⟨Z2750,(R (R Z7001 u70 70) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4220,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨Z2204,Z6148,Z2204,Z2204⟩,⟨Z2878,Z7164,Z2878,Z2878⟩⟩,⟨⟨Z932,Z4534,Z932,Z932⟩,⟨Z1611,(R (R Z5529 u87 87) u124 124),Z1611,Z1611⟩,⟨Z2329,Z6734,Z2329,Z2329⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7525 u28 28),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4698 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,Z5697,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7678,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R Z7737 u28 28) u94 94),(R u65 Z19 65)⟩,⟨Z1110,Z5211,Z1110,Z1110⟩,⟨Z1886,Z5724,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z6908 u70 70) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),Z5298,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2056 8),Z5827,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2796,(R Z7073 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u45 Z634 45),Z4340,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z5427 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z6426,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2958 62),(R Z7263 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z992,Z4568,Z992,Z992⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5554 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6796 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3298 128),(R Z7578 u28 28),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7763 u28 28),(R u1 Z36 1)⟩,⟨Z1149,(R Z5230 u87 87),Z1149,Z1149⟩,⟨Z1956,(R Z5747 u124 124),Z1956,Z1956⟩,⟨Z2667,(R (R Z6961 u28 28) u70 70),Z2667,Z2667⟩⟩,⟨⟨(R Z348 u72 72),Z3861,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5321,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2080,Z5856,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7109 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4404 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5464,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u43 Z2250 43),Z6502,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),Z7436,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1769,(R Z5577 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z6825,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R Z7791 u94 94),(R u1 Z91 1)⟩,⟨Z1167,Z5260,Z1167,Z1167⟩,⟨Z1990,Z5769,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z6979 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3884,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1395,Z5355,Z1395,Z1395⟩,⟨Z2155,(R Z6052 u70 70),Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R Z7140 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1587,(R Z5496 u124 124),Z1587,Z1587⟩,⟨(R u109 Z2316 109),(R Z6718 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7464,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z1040,Z4652,Z1040,Z1040⟩,⟨(R u107 Z1815 107),Z5668,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z6850 u94 94),Z2522,Z2522⟩,⟨Z3437,(R Z7655 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3759,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1223,Z5278,Z1223,Z1223⟩,⟨Z2032,Z5795,Z2032,Z2032⟩,⟨Z2757,(R (R Z7005 u70 70) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u43 Z531 43),Z4234,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5387 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),Z6304,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R Z7193 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z957,Z4539,Z957,Z957⟩,⟨(R Z1620 u87 87),(R Z5535 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2334 45),(R Z6739 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7533 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z1094 u87 87),Z4707,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1861,(R Z5702 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,(R (R Z7688 u28 28) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z1890,Z5731,Z1890,Z1890⟩,⟨Z2640,(R (R Z6937 u70 70) u94 94),Z2640,Z2640⟩⟩,⟨⟨(R u8 Z260 8),Z3820,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1306,Z5303,Z1306,Z1306⟩,⟨Z2060,(R Z5836 u124 124),Z2060,Z2060⟩,⟨Z2809,Z7079,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4352,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1516 u94 94),Z5444,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2238 107),Z6442,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7402 u94 94),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z999,Z4574,Z999,Z999⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5559 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6808 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7593 u28 28),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R Z7774 u94 94),(R u1 Z41 1)⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨Z1965,Z5755,Z1965,Z1965⟩,⟨(R Z2676 u124 124),(R Z6965 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1381 u28 28),Z5326,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2087,Z5865,Z2087,Z2087⟩,⟨Z2843,Z7113,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4412 u87 87) u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1575,Z5468,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R Z6562 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),(R Z7447 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1028,(R Z4612 u124 124),Z1028,Z1028⟩,⟨Z1773,(R (R Z5585 u87 87) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7803,(R u65 Z117 65)⟩,⟨(R u8 Z1204 8),Z5264,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1994 u70 70),Z5774,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2726 113),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5362,Z1400,Z1400⟩,⟨Z2178,(R (R Z6068 u70 70) u94 94),Z2178,Z2178⟩,⟨Z2870,Z7148,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z5502,Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z6723 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),Z7476,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1063,Z4672,Z1063,Z1063⟩,⟨(R u107 Z1828 107),Z5675,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z6854 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,Z7661,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5282 u124 124),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2041,Z5807,Z2041,Z2041⟩,⟨Z2772,(R Z7012 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z557 107),(R Z4242 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1466,Z5398,Z1466,Z1466⟩,⟨(R u43 Z2218 43),Z6334,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 Z2886 128),(R Z7217 u28 28),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z962,(R Z4543 u124 124),Z962,Z962⟩,⟨(R Z1624 u87 87),(R (R Z5539 u87 87) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2357 109),Z6744,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z7537 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1098,Z5193,Z1098,Z1098⟩,⟨Z1866,Z5710,Z1866,Z1866⟩,⟨Z2575,(R Z6888 u70 70),Z2575,Z2575⟩,⟨Z3521,(R Z7695 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7750 u28 28),(R u65 Z27 65)⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5737,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,(R Z6942 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z305 8),Z3828,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u26 Z1315 26),(R Z5311 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2064 8),Z5843,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2818,Z7090,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z663 109),(R Z4380 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1521,(R Z5451 u124 124),Z1521,Z1521⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,⟨(R (R Z2996 u90 90) u124 124),Z7417,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z1008,(R Z4580 u124 124),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5565 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6812,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z7599 u94 94),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z7780 u94 94),(R u65 Z63 65)⟩,⟨Z1159,Z5251,Z1159,Z1159⟩,⟨Z1969,Z5760,Z1969,Z1969⟩,⟨Z2681,(R Z6969 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1387,(R Z5331 u87 87),Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R Z5990 u28 28),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2850,(R Z7118 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z764,Z4472,Z764,Z764⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u45 Z2301 45),(R Z6588 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R Z7451 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1032,Z4628,Z1032,Z1032⟩,⟨Z1779,Z5659,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z6841 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3394,(R Z7646 u28 28),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7833,(R u65 Z127 65)⟩,⟨(R u8 Z1211 8),Z5269,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2008,Z5779,Z2008,Z2008⟩,⟨(R u62 Z2742 62),(R (R Z6996 u28 28) u70 70),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u78 Z492 78),Z4210,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(R Z5370 u124 124),Z1407,Z1407⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,⟨(R u128 Z2874 128),Z7159,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z921,Z4525,Z921,Z921⟩,⟨Z1599,(R Z5523 u87 87),Z1599,Z1599⟩,⟨(R u109 Z2325 109),(R Z6727 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),(R Z7502 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1076,Z4690,Z1076,Z1076⟩,⟨Z1841,Z5689,Z1841,Z1841⟩,⟨(R u49 Z2532 49),Z6860,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z7673,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3769,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,Z5287,Z1254,Z1254⟩,⟨Z2047,(R Z5815 u124 124),Z2047,Z2047⟩,⟨(R Z2781 u126 126),(R Z7022 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4254,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1477,(R Z5416 u124 124),Z1477,Z1477⟩,⟨(R u43 Z2224 43),Z6402,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7238 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z982,Z4553,Z982,Z982⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5544 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6758,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 Z3241 128),(R Z7568 u28 28),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z1102,Z5199,Z1102,Z1102⟩,⟨Z1875,(R Z5714 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z6893 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3551,Z7706,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7734 u28 28) u94 94),(R u1 Z8 1)⟩,⟨Z1107,Z5207,Z1107,Z1107⟩,⟨Z1883,Z5720,Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R Z6904 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1293,Z5294,Z1293,Z1293⟩,⟨(R u8 Z2053 8),Z5823,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2786 u126 126),Z7068,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z618,(R Z4316 u87 87),Z618,Z618⟩,⟨Z1506,(R Z5423 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2229 107),(R Z6416 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7255 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R Z988 u87 87),Z4560,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 Z1658 128),(R Z5550 u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6788,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3252,Z7574,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7757 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5227 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1943,Z5743,Z1943,Z1943⟩,⟨Z2661,(R Z6954 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z341,Z3858,Z341,Z341⟩,⟨(R u26 Z1326 26),Z5318,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2076,(R Z5851 u124 124),Z2076,Z2076⟩,⟨(R Z2835 u87 87),Z7102,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z724,(R Z4396 u87 87),Z724,Z724⟩,⟨(R u26 Z1530 26),Z5459,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2247 43),Z6480,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z7430,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1020,Z4592,Z1020,Z1020⟩,⟨Z1755,(R Z5572 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6822,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3320,Z7606,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R Z7787 u94 94),(R u65 Z71 65)⟩,⟨Z1164,Z5257,Z1164,Z1164⟩,⟨Z1981,(R Z5765 u124 124),Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z6976 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3881,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1392,(R Z5339 u87 87),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6042 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7135 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4484,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1584,Z5489,Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z6667,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7458 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1037,(R Z4640 u124 124),Z1037,Z1037⟩,⟨(R u43 Z1789 43),Z5665,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z6846 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,(R Z7652 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3741,Z7843,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1219,(R Z5274 u124 124),Z1219,Z1219⟩,⟨Z2022,(R Z5787 u124 124),Z2022,Z2022⟩,⟨(R u62 Z2751 62),(R (R Z7002 u70 70) u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4224,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1412,(R Z5379 u124 124),Z1412,Z1412⟩,⟨Z2205,Z6182,Z2205,Z2205⟩,⟨Z2879,Z7167,Z2879,Z2879⟩⟩,⟨⟨(R Z933 u90 90),Z4536,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1614,(R Z5532 u87 87),Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z6735,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7526 u28 28),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4700 u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,Z5698,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6870,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,Z7679,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7738 u28 28) u94 94),(R u65 Z20 65)⟩,⟨Z1111,Z5212,Z1111,Z1111⟩,⟨Z1887,Z5727,Z1887,Z1887⟩,⟨Z2626,(R Z6933 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),Z5299,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2057,Z5828,Z2057,Z2057⟩,⟨Z2797,Z7076,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4346,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1513 u94 94),(R (R Z5428 u87 87) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2234 107),Z6430,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7279,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z993,Z4570,Z993,Z993⟩,⟨(R u80 Z1668 80),(R Z5555 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2435,(R Z6797 u94 94),Z2435,Z2435⟩,⟨(R u128 Z3299 128),Z7584,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7764 u28 28),(R u1 Z37 1)⟩,⟨Z1150,(R Z5231 u87 87),Z1150,Z1150⟩,⟨Z1959,(R Z5751 u124 124),Z1959,Z1959⟩,⟨Z2670,(R (R Z6962 u70 70) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3862,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5322,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2081,(R Z5857 u124 124),Z2081,Z2081⟩,⟨(R Z2839 u87 87),Z7110,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4408 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,Z5465,Z1572,Z1572⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6534 u28 28) u94 94),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 Z3016 43),Z7442,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z1025,(R Z4609 u124 124),Z1025,Z1025⟩,⟨Z1770,(R (R Z5578 u87 87) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6826,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z7619,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R Z7792 u94 94),(R u1 Z100 1)⟩,⟨Z1168,Z5261,Z1168,Z1168⟩,⟨(R Z1991 u70 70),Z5770,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2719 113),(R Z6980 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1397,Z5356,Z1397,Z1397⟩,⟨Z2175,(R Z6054 u70 70),Z2175,Z2175⟩,⟨Z2867,(R Z7141 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4504 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1588,Z5498,Z1588,Z1588⟩,⟨(R u109 Z2317 109),(R Z6719 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7466,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1041,Z4656,Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R Z5669 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R Z6851 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,(R Z7656 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3760,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1238,Z5279,Z1238,Z1238⟩,⟨Z2034,Z5797,Z2034,Z2034⟩,⟨Z2763,(R (R Z7006 u70 70) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z551 107),Z4236,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5389,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2214 43),(R Z6310 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2883 128),Z7197,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z958,Z4540,Z958,Z958⟩,⟨Z1621,(R Z5536 u87 87),Z1621,Z1621⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6740,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3226,(R Z7534 u94 94),Z3226,Z3226⟩⟩,⟨⟨Z1095,Z4708,Z1095,Z1095⟩,⟨Z1862,(R Z5706 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3510,(R Z7691 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R Z7744 u28 28),(R u65 Z24 65)⟩,⟨Z1115,Z5217,Z1115,Z1115⟩,⟨(R u45 Z1892 45),Z5732,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2641,(R Z6938 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z263 8),Z3825,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1312 26),(R Z5304 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2061,Z5838,Z2061,Z2061⟩,⟨Z2810,(R Z7085 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R u109 Z657 109),Z4356,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1517 u94 94),Z5446,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6454 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7405,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z1001,Z4575,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5560 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6809 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z7595 u28 28),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7776 u94 94),(R u1 Z42 1)⟩,⟨Z1155,Z5248,Z1155,Z1155⟩,⟨Z1966,Z5756,Z1966,Z1966⟩,⟨(R Z2678 u124 124),(R Z6966 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1382 u28 28),(R Z5328 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2089,(R Z5867 u124 124),Z2089,Z2089⟩,⟨Z2844,Z7114,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z755 80),(R Z4418 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1576,Z5469,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R Z6570 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R Z7448 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1029,Z4617,Z1029,Z1029⟩,⟨Z1774,Z5653,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6837,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,Z7806,(R u65 Z118 65)⟩,⟨(R u8 Z1207 8),(R Z5265 u124 124),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1995 u70 70),Z5775,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2731,(R (R Z6993 u28 28) u70 70),Z2731,Z2731⟩⟩,⟨⟨Z459,(R Z4200 u87 87),Z459,Z459⟩,⟨Z1401,Z5367,Z1401,Z1401⟩,⟨Z2196,(R Z6078 u70 70),Z2196,Z2196⟩,⟨(R u128 Z2871 128),Z7150,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4521,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,(R Z5507 u124 124),Z1592,Z1592⟩,⟨(R u109 Z2322 109),(R Z6724 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),Z7479,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1064,Z4676,Z1064,Z1064⟩,⟨(R u107 Z1830 107),Z5679,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),Z6856,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7667,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3764,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5284,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2043,(R Z5808 u124 124),Z2043,Z2043⟩,⟨Z2773,(R Z7014 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z558 107),(R Z4244 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,Z5403,Z1467,Z1467⟩,⟨(R u43 Z2221 43),Z6336,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,(R Z7218 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z970,(R Z4544 u124 124),Z970,Z970⟩,⟨Z1625,(R Z5541 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6745,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3236 u64 64),Z7552,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1099,(R Z5194 u87 87),Z1099,Z1099⟩,⟨Z1867,Z5711,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6889 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3525,(R Z7697 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7752 u28 28),(R u65 Z28 65)⟩,⟨Z1134,(R Z5223 u87 87),Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z5738,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,(R Z6947 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z308 8),Z3829,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1316 26),(R Z5313 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2065 8),(R Z5844 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z7095,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z664 109),(R Z4382 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u62 Z1523 62),Z5453,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 Z2243 43),Z6470,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7419,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z1010 u28 28),Z4585,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1731,(R Z5567 u87 87),Z1731,Z1731⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6815,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R Z7600 u94 94),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7782 u94 94),(R u65 Z64 65)⟩,⟨Z1160,Z5252,Z1160,Z1160⟩,⟨Z1970,Z5761,Z1970,Z1970⟩,⟨(R u49 Z2682 49),(R Z6971 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3876,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1388,(R Z5332 u87 87),Z1388,Z1388⟩,⟨(R Z2100 u72 72),(R Z5992 u28 28),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,Z7122,Z2852,Z2852⟩⟩,⟨⟨Z776,Z4476,Z776,Z776⟩,⟨Z1580,Z5476,Z1580,Z1580⟩,⟨(R u45 Z2309 45),(R Z6590 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7453 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1033,Z4632,Z1033,Z1033⟩,⟨Z1780,(R Z5660 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z6842 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R Z7647 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7834,(R u65 Z128 65)⟩,⟨(R u8 Z1213 8),Z5270,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2017,(R Z5780 u124 124),Z2017,Z2017⟩,⟨(R u62 Z2745 62),(R (R Z6997 u28 28) u70 70),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 Z503 78),Z4212,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1408,Z5373,Z1408,Z1408⟩,⟨Z2201,Z6122,Z2201,Z2201⟩,⟨(R u128 Z2875 128),Z7160,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z922,Z4527,Z922,Z922⟩,⟨Z1602,(R Z5526 u87 87),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z6728 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3153 u126 126),(R Z7503 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1077,Z4692,Z1077,Z1077⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u113 Z2549 113),Z6863,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,Z7674,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3773,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1255 26),Z5288,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2048,Z5818,Z2048,Z2048⟩,⟨(R Z2782 u126 126),(R Z7023 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4276,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1489,(R Z5419 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2225 43),Z6404,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7239 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z983 u87 87),Z4554,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5545 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6782,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3242 128),(R Z7569 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1103,Z5201,Z1103,Z1103⟩,⟨Z1876,Z5716,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z6895 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,Z7708,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R (R Z7735 u28 28) u94 94),(R u1 Z11 1)⟩,⟨Z1108,(R Z5208 u87 87),Z1108,Z1108⟩,⟨Z1884,Z5721,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z6905 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5295 u124 124),Z1296,Z1296⟩,⟨Z2054,Z5824,Z2054,Z2054⟩,⟨Z2787,Z7070,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z631 45),Z4330,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,(R Z5425 u87 87),Z1507,Z1507⟩,⟨(R u107 Z2230 107),Z6418,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z7260 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z989,Z4562,Z989,Z989⟩,⟨(R u80 Z1659 80),(R Z5552 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6791,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3255,Z7575,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7759 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5228 u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1950,(R Z5744 u124 124),Z1950,Z1950⟩,⟨Z2664,(R Z6959 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z344,Z3859,Z344,Z344⟩,⟨(R u26 Z1327 26),Z5319,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2077,Z5853,Z2077,Z2077⟩,⟨(R Z2836 u87 87),Z7104,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4400 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5460,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u43 Z2248 43),Z6482,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),(R Z7434 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1756,(R Z5573 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6823,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3322,Z7608,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R Z7788 u94 94),Z88⟩,⟨Z1165,Z5258,Z1165,Z1165⟩,⟨Z1983,Z5767,Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z6977 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3882,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1393,Z5352,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6044 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7137 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨(R u109 Z2314 109),(R Z6713 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7459 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z1038,Z4646,Z1038,Z1038⟩,⟨(R u43 Z1801 43),Z5666,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),(R Z6848 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3434,(R Z7653 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3756,Z7844,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1220 8),Z5276,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2025,Z5792,Z2025,Z2025⟩,⟨(R u62 Z2752 62),(R (R Z7003 u70 70) u94 94),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4228,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1444,Z5382,Z1444,Z1444⟩,⟨Z2206,Z6298,Z2206,Z2206⟩,⟨(R u128 Z2880 128),Z7191,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4537,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1617,(R Z5533 u87 87),Z1617,Z1617⟩,⟨(R u45 Z2331 45),Z6736,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7529 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z1091 u87 87),Z4705,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R Z5699 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6871,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,Z7682,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7739 u28 28) u94 94),(R u65 Z21 65)⟩,⟨Z1112,Z5213,Z1112,Z1112⟩,⟨Z1888,Z5728,Z1888,Z1888⟩,⟨Z2628,(R Z6934 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R Z244 u70 70),Z3817,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1304 u90 90),(R Z5300 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2058 8),(R Z5829 u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2807,Z7077,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4348,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1514 u94 94),(R Z5430 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2962 26),Z7285,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z995,Z4572,Z995,Z995⟩,⟨(R u128 Z1669 128),(R (R Z5556 u87 87) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R Z2456 u64 64),Z6800,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3300 128),(R (R Z7588 u28 28) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7770 u94 94),(R u1 Z38 1)⟩,⟨Z1152,(R (R Z5232 u87 87) u124 124),Z1152,Z1152⟩,⟨Z1962,Z5753,Z1962,Z1962⟩,⟨Z2673,(R Z6963 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3863,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1360,Z5323,Z1360,Z1360⟩,⟨Z2083,(R Z5861 u124 124),Z2083,Z2083⟩,⟨Z2840,Z7111,Z2840,Z2840⟩⟩,⟨⟨Z750,(R (R Z4409 u87 87) u124 124),Z750,Z750⟩,⟨Z1573,Z5466,Z1573,Z1573⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6546 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u43 Z3018 43),(R (R Z7444 u28 28) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1026,(R Z4610 u124 124),Z1026,Z1026⟩,⟨Z1771,(R Z5580 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z6829 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z7797,(R u65 Z115 65)⟩,⟨Z1201,Z5262,Z1201,Z1201⟩,⟨(R Z1992 u70 70),(R Z5771 u124 124),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2720 113),(R (R Z6982 u28 28) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5358,Z1398,Z1398⟩,⟨Z2176,(R Z6056 u70 70),Z2176,Z2176⟩,⟨(R u128 Z2868 128),(R Z7142 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z5499,Z1589,Z1589⟩,⟨(R u109 Z2319 109),(R (R Z6721 u28 28) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3117 45),Z7474,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1042,(R Z4662 u124 124),Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z5671,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R Z6852 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7657 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3761,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1240,Z5280,Z1240,Z1240⟩,⟨Z2035,(R Z5804 u124 124),Z2035,Z2035⟩,⟨Z2764,(R (R Z7007 u70 70) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z554 107),Z4238,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5392,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u43 Z2216 43),(R Z6314 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z2884 128),Z7200,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z959,(R Z4541 u124 124),Z959,Z959⟩,⟨(R Z1622 u87 87),(R Z5537 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6742,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3232 u64 64),(R Z7535 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1096,(R Z4712 u124 124),Z1096,Z1096⟩,⟨Z1863,Z5708,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6879,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R Z7693 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7746 u28 28),(R u65 Z25 65)⟩,⟨Z1122,Z5218,Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z5734,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R Z6940 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R Z272 u14 14),Z3826,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1313 26),Z5306,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2062 8),(R Z5840 u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R Z7086 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z659 109),(R Z4376 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,Z5448,Z1518,Z1518⟩,⟨(R u107 Z2240 107),(R Z6458 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7411,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1002,Z4576,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5561 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2474 80),Z6810,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z7597 u94 94),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R Z7777 u94 94),(R u1 Z43 1)⟩,⟨Z1156,Z5249,Z1156,Z1156⟩,⟨Z1967,Z5757,Z1967,Z1967⟩,⟨(R Z2679 u124 124),(R Z6967 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1383 u28 28),(R Z5329 u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2092,(R Z5879 u70 70),Z2092,Z2092⟩,⟨Z2846,Z7115,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z756 80),(R Z4420 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1577,(R Z5470 u124 124),Z1577,Z1577⟩,⟨(R u45 Z2299 45),(R Z6578 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),(R Z7449 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1030,Z4619,Z1030,Z1030⟩,⟨Z1775,Z5656,Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R (R Z6839 u28 28) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3378,(R (R Z7643 u28 28) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,Z7813,(R u65 Z125 65)⟩,⟨(R u8 Z1209 8),Z5267,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1996,(R Z5776 u124 124),Z1996,Z1996⟩,⟨Z2734,(R (R Z6994 u28 28) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4206,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1403,Z5368,Z1403,Z1403⟩,⟨Z2197,(R Z6086 u70 70),Z2197,Z2197⟩,⟨Z2872,Z7152,Z2872,Z2872⟩⟩,⟨⟨Z883,Z4523,Z883,Z883⟩,⟨Z1594,(R Z5521 u87 87),Z1594,Z1594⟩,⟨(R u109 Z2323 109),(R Z6725 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3147 109),Z7481,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z1833,Z5682,Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6857,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7668,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3765,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5285,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,⟨Z2776,(R Z7016 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z559 u76 76),Z4250,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1468,Z5407,Z1468,Z1468⟩,⟨(R u43 Z2222 43),Z6350,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7228 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z971,Z4550,Z971,Z971⟩,⟨Z1627,(R Z5542 u87 87),Z1627,Z1627⟩,⟨(R u109 Z2360 109),(R Z6754 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3238 128),Z7555,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z1100,Z5196,Z1100,Z1100⟩,⟨Z1873,Z5712,Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z6891 u28 28) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3545,(R Z7701 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5224 u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),Z5739,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R (R Z6949 u28 28) u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1317 26),Z5315,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2067 8),Z5846,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,(R Z7097 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4384 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u26 Z1524 26),Z5454,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2244 43),Z6472,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7424 u28 28),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1016,Z4586,Z1016,Z1016⟩,⟨Z1742,(R Z5568 u87 87),Z1742,Z1742⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6819 u28 28),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3317,(R Z7601 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7783 u94 94),(R u65 Z65 65)⟩,⟨Z1161,Z5253,Z1161,Z1161⟩,⟨Z1972,Z5762,Z1972,Z1972⟩,⟨(R u49 Z2688 49),(R (R Z6972 u28 28) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3878,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1389,(R Z5333 u87 87),Z1389,Z1389⟩,⟨(R Z2101 u72 72),(R Z5994 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2853,(R (R Z7128 u28 28) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4477,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1581,Z5483,Z1581,Z1581⟩,⟨(R u45 Z2310 45),Z6606,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7455 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1034,Z4636,Z1034,Z1034⟩,⟨Z1781,Z5662,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z6843 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3397,(R Z7648 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7837,(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),Z5271,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨(R u62 Z2748 62),(R (R Z6998 u28 28) u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4214,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,Z5374,Z1409,Z1409⟩,⟨Z2202,(R Z6134 u94 94),Z2202,Z2202⟩,⟨Z2876,Z7161,Z2876,Z2876⟩⟩,⟨⟨(R Z930 u90 90),Z4528,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1605,(R Z5527 u87 87),Z1605,Z1605⟩,⟨(R u109 Z2327 109),(R Z6729 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 Z3176 62),(R (R Z7522 u28 28) u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z1078,Z4694,Z1078,Z1078⟩,⟨Z1849,Z5694,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6865,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,Z7675,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1258 26),(R Z5289 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2049,Z5819,Z2049,Z2049⟩,⟨Z2783,(R Z7024 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4313 u87 87),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1490,(R Z5420 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2226 107),Z6406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),Z7246,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z984 u87 87),Z4555,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5546 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6783 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3244 128),Z7571,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z1104,Z5203,Z1104,Z1104⟩,⟨Z1877,Z5717,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6896 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3561,Z7710,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7736 u28 28) u94 94),(R u1 Z18 1)⟩,⟨Z1109,Z5210,Z1109,Z1109⟩,⟨Z1885,(R Z5722 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z6907 u28 28) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,Z5297,Z1299,Z1299⟩,⟨Z2055,(R Z5825 u124 124),Z2055,Z2055⟩,⟨Z2795,(R Z7072 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z633 45),Z4332,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1509,(R Z5426 u87 87),Z1509,Z1509⟩,⟨(R u107 Z2232 107),Z6422,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7261 u94 94),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z990,Z4564,Z990,Z990⟩,⟨(R u128 Z1660 128),(R Z5553 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6793,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3263,Z7576,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7761 u28 28),Z35⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5229 u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨Z2666,(R Z6960 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3860,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5320,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2078,(R Z5854 u124 124),Z2078,Z2078⟩,⟨(R Z2837 u87 87),(R Z7108 u28 28),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4402 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 Z1534 62),(R Z5461 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6486,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3009 43),(R Z7435 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1768,(R (R Z5574 u87 87) u124 124),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6824,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z7612,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7789 u94 94),(R u1 Z89 1)⟩,⟨Z1166,Z5259,Z1166,Z1166⟩,⟨Z1986,Z5768,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z6978 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3883,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7139 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1586,Z5495,Z1586,Z1586⟩,⟨(R u109 Z2315 109),(R Z6716 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7462,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z1039,Z4648,Z1039,Z1039⟩,⟨(R u43 Z1802 43),Z5667,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6849 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3436,(R Z7654 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3758,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1221 8),Z5277,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2026,(R Z5793 u124 124),Z2026,Z2026⟩,⟨(R u62 Z2754 62),(R (R Z7004 u70 70) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4232,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5385,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2212 43),Z6302,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2881 128),(R Z7192 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R Z1619 u87 87),(R Z5534 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6738 u28 28),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7531 u94 94),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z1093,Z4706,Z1093,Z1093⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,Z7683,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨Z1113,Z5214,Z1113,Z1113⟩,⟨Z1889,(R Z5729 u124 124),Z1889,Z1889⟩,⟨Z2639,(R (R Z6936 u28 28) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z251 8),Z3818,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1305 u90 90),Z5302,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2059 8),Z5831,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2808,Z7078,Z2808,Z2808⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4350,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1515 u94 94),Z5443,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2237 107),Z6438,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7401 u28 28),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z996,Z4573,Z996,Z996⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5558 u87 87),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R Z2457 u16 16),Z6806,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3310 128),(R Z7591 u28 28),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7772 u94 94),(R u1 Z39 1)⟩,⟨Z1153,(R Z5234 u87 87),Z1153,Z1153⟩,⟨Z1964,Z5754,Z1964,Z1964⟩,⟨(R Z2675 u124 124),(R Z6964 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3864,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1371,(R Z5324 u124 124),Z1371,Z1371⟩,⟨Z2086,(R Z5863 u124 124),Z2086,Z2086⟩,⟨Z2841,Z7112,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4411 u87 87) u124 124),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1574,Z5467,Z1574,Z1574⟩,⟨(R u107 Z2269 107),(R Z6561 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z7445 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1027,(R Z4611 u124 124),Z1027,Z1027⟩,⟨Z1772,(R (R Z5581 u87 87) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6830 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z7628,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,Z7798,(R u65 Z116 65)⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨(R Z1993 u70 70),Z5773,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2725 113),(R Z6986 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,(R Z5360 u124 124),Z1399,Z1399⟩,⟨Z2177,(R (R Z6066 u70 70) u94 94),Z2177,Z2177⟩,⟨Z2869,Z7146,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R Z5500 u124 124),Z1590,Z1590⟩,⟨(R u109 Z2320 109),(R (R Z6722 u70 70) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3121 45),Z7475,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1044,(R Z4664 u124 124),Z1044,Z1044⟩,⟨(R u107 Z1827 107),Z5672,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z6853 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R Z7658 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z177,Z3762,Z177,Z177⟩,⟨Z1242,Z5281,Z1242,Z1242⟩,⟨Z2038,Z5806,Z2038,Z2038⟩,⟨Z2770,(R Z7010 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5396,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2217 43),(R Z6316 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2885,Z7215,Z2885,Z2885⟩⟩,⟨⟨Z960,(R Z4542 u124 124),Z960,Z960⟩,⟨(R Z1623 u87 87),(R Z5538 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2356 109),Z6743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R Z7536 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1097,(R Z4728 u124 124),Z1097,Z1097⟩,⟨Z1864,Z5709,Z1864,Z1864⟩,⟨Z2574,(R Z6886 u70 70),Z2574,Z2574⟩,⟨Z3519,(R Z7694 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7748 u28 28),(R u65 Z26 65)⟩,⟨Z1125,(R Z5219 u124 124),Z1125,Z1125⟩,⟨(R u109 Z1924 109),(R Z5735 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R Z6941 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u26 Z1314 26),(R Z5307 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2063,Z5842,Z2063,Z2063⟩,⟨Z2816,Z7089,Z2816,Z2816⟩⟩,⟨⟨(R u109 Z660 109),(R Z4378 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1520 26),Z5449,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2241 107),(R Z6460 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7414 u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1005,(R Z4578 u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5563 u87 87) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2476 80),Z6811,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R Z7598 u94 94),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7778 u94 94),(R u1 Z45 1)⟩,⟨Z1157,Z5250,Z1157,Z1157⟩,⟨Z1968,(R Z5758 u124 124),Z1968,Z1968⟩,⟨(R Z2680 u124 124),(R Z6968 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3874,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1384 u28 28),(R Z5330 u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2097 u72 72),Z5978,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2847,Z7116,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z758 80),Z4470,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1578,Z5472,Z1578,Z1578⟩,⟨(R u45 Z2300 45),(R Z6586 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),(R Z7450 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1031,Z4620,Z1031,Z1031⟩,⟨Z1778,Z5658,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6840 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R Z7644 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,Z7819,(R u65 Z126 65)⟩,⟨Z1210,Z5268,Z1210,Z1210⟩,⟨Z2006,Z5778,Z2006,Z2006⟩,⟨(R u62 Z2736 62),(R (R Z6995 u28 28) u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4208,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1404,Z5369,Z1404,Z1404⟩,⟨Z2198,(R Z6088 u70 70),Z2198,Z2198⟩,⟨Z2873,Z7158,Z2873,Z2873⟩⟩,⟨⟨Z906,Z4524,Z906,Z906⟩,⟨Z1598,(R Z5522 u87 87),Z1598,Z1598⟩,⟨(R u109 Z2324 109),(R Z6726 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),(R Z7492 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1067,(R Z4684 u124 124),Z1067,Z1067⟩,⟨Z1837,Z5686,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7671,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3767,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1253 u72 72),Z5286,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2046,(R Z5811 u124 124),Z2046,Z2046⟩,⟨Z2779,(R Z7018 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4252,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1471,(R Z5409 u124 124),Z1471,Z1471⟩,⟨(R u43 Z2223 43),(R Z6366 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R Z7229 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z972,Z4552,Z972,Z972⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5543 u87 87),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6755 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3239 128),Z7567,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z1101,Z5197,Z1101,Z1101⟩,⟨Z1874,Z5713,Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R Z6892 u70 70) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,(R Z7703 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨(R Z1143 u94 94),(R Z5225 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),(R Z5740 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R (R Z6950 u70 70) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z310 8),Z3831,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1324 26),Z5316,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2068 8),(R Z5847 u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2827,(R Z7098 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4388 u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5456,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u43 Z2245 43),Z6474,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z7425 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z1017,Z4587,Z1017,Z1017⟩,⟨Z1744,(R (R Z5569 u87 87) u124 124),Z1744,Z1744⟩,⟨(R u49 Z2490 49),(R Z6820 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7602 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1162,Z5254,Z1162,Z1162⟩,⟨Z1975,Z5763,Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R (R Z6973 u70 70) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3879,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1390,(R Z5335 u87 87),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z7131 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4479,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1582,(R Z5485 u124 124),Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z6658,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7456 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1035,(R Z4637 u124 124),Z1035,Z1035⟩,⟨Z1782,Z5663,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z6844 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R Z7649 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z7838,Z139⟩,⟨(R u8 Z1217 8),Z5272,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2020,(R Z5783 u124 124),Z2020,Z2020⟩,⟨(R u62 Z2749 62),(R (R Z6999 u28 28) u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨Z2203,Z6146,Z2203,Z2203⟩,⟨(R u128 Z2877 128),Z7163,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z931 u90 90),Z4532,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1610,(R Z5528 u87 87),Z1610,Z1610⟩,⟨(R u109 Z2328 109),Z6733,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7523 u28 28),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z1088,Z4696,Z1088,Z1088⟩,⟨Z1850,(R Z5695 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6867,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7676,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z5291,Z1280,Z1280⟩,⟨Z2050,(R Z5820 u124 124),Z2050,Z2050⟩,⟨(R Z2784 u126 126),(R Z7027 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4314 u87 87),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1503,(R Z5421 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2227 107),(R Z6410 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R (R Z7248 u28 28) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z985 u87 87),Z4556,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5547 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3246 128),Z7572,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z1105,Z5204,Z1105,Z1105⟩,⟨Z1878,Z5718,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6897 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7719,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35024 ok35024)
