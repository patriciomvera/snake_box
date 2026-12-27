import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25975 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138551887888456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 7449600039) (lf 127552744914956) (lf 7449600039) (lf 7449600039)) (lf 1744981) (lf 3211529)) (node (node (lf 44533509398537) (lf 7822320301741961707564) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091735) (lf 134151156957264) (lf 105015777091735) (lf 105015777091735)) (lf 1826971) (lf 3375457)) (node (node (lf 10551816850382935736334) (lf 134154579869812) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592315) (lf 13153894448) (lf 4362592315) (lf 4362592315)) (lf 15638257831) (lf 7084261372214724771856)) (node (node (lf 31338833158153) (lf 6125057697579801018376) (lf 31338833158153) (lf 31338833158153)) (lf 44535120437257) (lf 8389566565) (lf 100066161770526))) (node (node (node (lf 13745036271623) (lf 8264898036627138740254) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416572945) (lf 828740402130911246) (lf 35737416572945) (lf 35737416572945)) (lf 1777875) (lf 3440927)) (node (node (lf 46732801155093) (lf 7527136373262611120182) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 9002839860469435924516) (lf 4362543159) (lf 4362543159)) (lf 14832804045) (lf 3482023)) (node (node (lf 123708011454623) (lf 1004407181648838694) (lf 123708011454623) (lf 123708011454623)) (node (lf 516151) (lf 129754720993336) (lf 516151) (lf 516151)) (lf 7449976939) (lf 100065759117336)) (node (node (lf 128104447385737) (lf 101164197019656) (lf 128104447385737) (lf 128104447385737)) (lf 15772262603) (lf 1135041812513849524) (lf 113260972589096))) (node (node (node (lf 110512261243017) (lf 7084360464600666636328) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 9002839851673342902292) (lf 31339638579237) (lf 31339638579237)) (lf 6510288981) (lf 3522871)) (node (node (lf 100066162573463) (lf 122604673695752) (lf 100066162573463) (lf 100066162573463)) (node (lf 101717107974297) (lf 1044926379994775590) (lf 101717107974297) (lf 101717107974297)) (lf 1892581) (lf 3506557)) (node (node (lf 10773348923201055662114) (lf 14161477688) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 175926223028272) (lf 129757942218856) (lf 175926223028272) (lf 175926223028272)) (lf 15906726093) (lf 6641602569237720039448)) (node (node (lf 26941055131685) (lf 6789041407241773760524) (lf 26941055131685) (lf 26941055131685)) (lf 1062962225558880396) (lf 1007723) (lf 105565196386356))) (node (node (node (lf 113810124972175) (lf 9297996775047603634216) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 93469226172458) (lf 134702591025301) (lf 134702591025301)) (lf 761939) (lf 3391821)) (node (node (lf 7969822190145161576596) (lf 1044957718626762766) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957909034) (lf 104465013653546) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443580645) (lf 6641512492847125954576)) (node (node (lf 126456052383911) (lf 720652915320127496) (lf 126456052383911) (lf 126456052383911)) (lf 125908377215173) (lf 16040960233) (lf 9297978751853001097240)) (node (node (lf 129753983303820) (lf 8560036924712169029644) (lf 129753983303820) (lf 129753983303820)) (lf 1071978770998050958) (lf 1139548161054703836) (lf 109963645616186)))) (node (node (node (node (lf 1613961) (lf 138552156323916) (lf 1613961) (lf 1613961)) (node (lf 11142328850567661961254) (lf 882782498147827724) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 102762974726248130400632852) (lf 3293453)) (node (node (lf 79724190736521) (lf 7822239241346715402292) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 7010510435711887654948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056347) (lf 3490145)) (node (node (lf 105014166282383) (lf 14161313828) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 15972810800) (lf 35738356211743) (lf 35738356211743)) (lf 9076870068535266164902) (lf 7379454313390888255504)) (node (node (lf 57728186064937) (lf 7231862342004387381256) (lf 57728186064937) (lf 57728186064937)) (lf 99135164195684672269221896) (lf 7852433461) (lf 112160789856286))) (node (node (node (lf 40134926082057) (lf 7379472335485979164702) (lf 40134926082057) (lf 40134926082057)) (node (lf 92484965266054652776169490) (lf 130851414065166) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1777815) (lf 3195173)) (node (node (lf 14295441557) (lf 9298086854736732602422) (lf 14295441557) (lf 14295441557)) (node (lf 35737953542185) (lf 127554355527716) (lf 35737953542185) (lf 35737953542185)) (lf 1827023) (lf 3408249)) (node (node (lf 864779649745617040) (lf 14161362986) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405471) (lf 1071957873766563896) (lf 106115691405471) (lf 106115691405471)) (lf 15906726059) (lf 112160387203096)) (node (node (lf 1044936279962468488) (lf 9127460872) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 59928820162629) (lf 16577880247) (lf 98967589650476))) (node (node (node (lf 1207006482650996746) (lf 9297969753449839362088) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 64324987412517) (lf 129752305074196) (lf 64324987412517) (lf 64324987412517)) (lf 6510288969) (lf 3375425)) (node (node (lf 10330428896601853558792) (lf 1044957718224109576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 107763280150566) (lf 106115288703145) (lf 106115288703145)) (lf 1990887) (lf 3441023)) (node (node (lf 125905692598437) (lf 14966833214) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575609) (lf 8560172060188781084734) (lf 12953575609) (lf 12953575609)) (lf 15906676909) (lf 9297933715856727310360)) (node (node (lf 59926403964965) (lf 6789068428839538032652) (lf 59926403964965) (lf 59926403964965)) (lf 1695823) (lf 16980598971) (lf 116560312827956))) (node (node (node (lf 113260302041231) (lf 7822320299542938452008) (lf 113260302041231) (lf 113260302041231)) (node (lf 1098979476296319124) (lf 104464342564912) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1007699) (lf 3539279)) (node (node (lf 1269787) (lf 14966489108) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 129753781469226) (lf 105015911211163) (lf 105015911211163)) (lf 15906676933) (lf 94567664025616)) (node (node (lf 31338833174565) (lf 7231754255613330292744) (lf 31338833174565) (lf 31338833174565)) (lf 1026937276964864197) (lf 15973843176) (lf 7527136356769936703512)) (node (node (lf 4228259883) (lf 76971183046668) (lf 4228259883) (lf 4228259883)) (lf 44535523155985) (lf 25636487230) (lf 123157785346106)))) (node (node (node (node (lf 1351829) (lf 123159530176596) (lf 1351829) (lf 1351829)) (node (lf 3288703017) (lf 87970460336142) (lf 3288703017) (lf 3288703017)) (lf 8117540287063797563540) (lf 3178773)) (node (node (lf 720655664502898824) (lf 7527136372163099492404) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 828752495148138532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321741) (lf 3195235)) (node (node (lf 8191210140627843104910) (lf 122606553006116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 127550328799280) (lf 4362592287) (lf 4362592287)) (lf 7047028777) (lf 7379562399781945344016)) (node (node (lf 101716168335525) (lf 91268592222216) (lf 101716168335525) (lf 101716168335525)) (lf 128107668906181) (lf 139104664576181) (lf 138549069316126))) (node (node (node (lf 11342585993) (lf 8264979101420431556638) (lf 11342585993) (lf 11342585993)) (node (lf 133602945179827) (lf 93468420816916) (lf 133602945179827) (lf 133602945179827)) (lf 1827015) (lf 3457327)) (node (node (lf 1237015) (lf 7822338327135587500096) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 882795692287361060) (lf 3825639465) (lf 3825639465)) (lf 1585320401323098192) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 122607894986800) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105565935583390) (lf 129755123646526) (lf 105565935583390) (lf 105565935583390)) (lf 16846250155) (lf 138548666662936)) (node (node (lf 32438613270539) (lf 7231979435594699227144) (lf 32438613270539) (lf 32438613270539)) (lf 100344237589254090412032012) (lf 206715971502168) (lf 109962706092076))) (node (node (node (lf 112711552868493) (lf 7822239234749645635624) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 765702107344224292) (lf 64325255864341) (lf 64325255864341)) (lf 5973286937) (lf 3522881)) (node (node (lf 10330573028832560988168) (lf 122606285078542) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7084382990303170461848) (lf 8560172046994641551398) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7315726437) (lf 1134990677302861848)) (node (node (lf 1026919682631073957) (lf 15839420524) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 565315) (lf 139104127393965) (lf 7379508360984463310872)) (node (node (lf 59926672416781) (lf 747685508469276684) (lf 59926672416781) (lf 59926672416781)) (lf 12322920481182758551566) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 26939175854093) (lf 7379508371979579588652) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579666835947558) (lf 12349341752) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1007643) (lf 3473749)) (node (node (lf 12550660251) (lf 14966587440) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 11945787440) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369543845) (lf 105562780467216)) (node (node (lf 26940786663433) (lf 9002677715489687502856) (lf 26940786663433) (lf 26940786663433)) (lf 13893181639) (lf 16846332147) (lf 9298059816646293913624)) (node (node (lf 3288653839) (lf 97865930522636) (lf 3288653839) (lf 3288653839)) (lf 53331750395977) (lf 1843393) (lf 113262583201856)))) (node (node (node (node (lf 2617319431) (lf 6862945487022662680606) (lf 2617319431) (lf 2617319431)) (node (lf 3288670225) (lf 9529851918) (lf 3288670225) (lf 3288670225)) (lf 729159) (lf 3424537)) (node (node (lf 87970662154376) (lf 7822338320538517733428) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772813353) (lf 6789203550022498926628) (lf 31339772813353) (lf 31339772813353)) (lf 8389369933) (lf 3309929)) (node (node (lf 106113677910169) (lf 1004396186532397094) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 134152364916786) (lf 4228341791) (lf 4228341791)) (lf 15638241481) (lf 86871619387416)) (node (node (lf 128105521160359) (lf 9127198728) (lf 128105521160359) (lf 128105521160359)) (lf 1044953874296258696) (lf 139104664330421) (lf 102265856147496))) (node (node (node (lf 13490266249) (lf 7822284265248361283614) (lf 13490266249) (lf 13490266249)) (node (lf 133053122248883) (lf 9932505108) (lf 133053122248883) (lf 133053122248883)) (lf 1630359) (lf 3359031)) (node (node (lf 3691241495) (lf 8265096218100487585864) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 828753594659766310) (lf 4362543129) (lf 4362543129)) (lf 15101304993) (lf 3375485)) (node (node (lf 417827) (lf 14160625712) (lf 417827) (lf 417827)) (node (lf 35738356228145) (lf 130855037943876) (lf 35738356228145) (lf 35738356228145)) (lf 68726792478765) (lf 7084306412609045069848)) (node (node (lf 15704883371) (lf 8560172030501967134728) (lf 15704883371) (lf 15704883371)) (lf 130305886822541) (lf 2056315) (lf 123156845821996))) (node (node (node (lf 2080514063) (lf 7527109343968265453608) (lf 2080514063) (lf 2080514063)) (node (lf 99517816152213) (lf 1044925284241702948) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 3342661)) (node (node (lf 101715094446217) (lf 1004403881503293454) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495894168) (lf 6789203553321033809962) (lf 864792845495894168) (lf 864792845495894168)) (lf 7315693637) (lf 13825064995)) (node (node (lf 127005875314855) (lf 1044957721847988286) (lf 127005875314855) (lf 127005875314855)) (lf 11953940561512800755778) (lf 909391) (lf 8264952076524132401176)) (node (node (lf 130303739125901) (lf 10738565132) (lf 130303739125901) (lf 130303739125901)) (lf 131405532717199) (lf 1711436586065690716) (lf 116560447045686))) (node (node (node (lf 44533509398543) (lf 7527109346167288709164) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015777091763) (lf 15570567272) (lf 105015777091763) (lf 105015777091763)) (lf 1810635) (lf 3424599)) (node (node (lf 1288046537603203086) (lf 116011631378500) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1126002723126591642) (lf 101160438923312) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047274535) (lf 116557896908816)) (node (node (lf 57727112241161) (lf 828750301493657608) (lf 57727112241161) (lf 57727112241161)) (lf 57729259987013) (lf 16846315699) (lf 9298167903037351002136)) (node (node (lf 7449485327) (lf 9002839847275296391180) (lf 7449485327) (lf 7449485327)) (lf 12396576851988690042896) (lf 3285391) (lf 112163608428616))))) (node (node (node (node (node (lf 1155209) (lf 113263388508236) (lf 1155209) (lf 1155209)) (node (lf 7449403407) (lf 129751768203276) (lf 7449403407) (lf 7449403407)) (lf 64327135043605) (lf 3293449)) (node (node (lf 10035244958226898321416) (lf 9298059827641410191404) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 747687701318516772) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 3408225)) (node (node (lf 88521357615247) (lf 1004393987374891044) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244511) (lf 655408) (lf 35738356244511) (lf 35738356244511)) (lf 16040911015) (lf 6715371526736136437776)) (node (node (lf 57728185999397) (lf 738665108900970504) (lf 57728185999397) (lf 57728185999397)) (lf 57729259970569) (lf 8389566549) (lf 102265185058846))) (node (node (node (lf 22541666230281) (lf 9297915704756752678942) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132547092496) (lf 104463134605326) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1827033) (lf 3473695)) (node (node (lf 1243022086067363858) (lf 7822284278442500816950) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 31339772715033) (lf 104464611000356) (lf 31339772715033) (lf 31339772715033)) (lf 16980353237) (lf 3309941)) (node (node (lf 106113677861009) (lf 1044957720237375526) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228309023) (lf 134152767569976) (lf 4228309023) (lf 4228309023)) (lf 16040960235) (lf 102264782405656)) (node (node (lf 828755251310133384) (lf 8560117987306438590472) (lf 828755251310133384) (lf 828755251310133384)) (lf 15772278987) (lf 1103514964915290292) (lf 116559507521576))) (node (node (node (lf 900812294652559497) (lf 7379508369780556333096) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339638579221) (lf 104463537258516) (lf 31339638579221) (lf 31339638579221)) (lf 5973385289) (lf 3359035)) (node (node (lf 1253401) (lf 1004403881100640264) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 828753596270444582) (lf 106115288719529) (lf 106115288719529)) (lf 1925349) (lf 3359103)) (node (node (lf 10773348927599102173218) (lf 14966784056) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1441187619047669808) (lf 130857722298476) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906726061) (lf 7379472332187444281368)) (node (node (lf 26941055131661) (lf 78074720927756) (lf 26941055131661) (lf 26941055131661)) (lf 1062970472097464460) (lf 1007675) (lf 109963242962996))) (node (node (node (lf 10604380303) (lf 7527136365566029725736) (lf 10604380303) (lf 10604380303)) (node (lf 134702322458773) (lf 11409817642) (lf 134702322458773) (lf 134702322458773)) (lf 761931) (lf 3457357)) (node (node (lf 7969822186296669536392) (lf 1071979316391034894) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751532957909018) (lf 107763548586026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638241477) (lf 7084234350616960499728)) (node (node (lf 15436529831) (lf 6124949611188743929864) (lf 15436529831) (lf 15436529831)) (lf 14295834821) (lf 1958125) (lf 7822257240352062128152)) (node (node (lf 1062944631225090188) (lf 93467883945996) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1071978770998018190) (lf 25636585582) (lf 112162668904506)))) (node (node (node (node (lf 1220749) (lf 116562057658446) (lf 1220749) (lf 1220749)) (node (lf 11142328850567661961230) (lf 8560172032700990390284) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 134705007206549) (lf 3375377)) (node (node (lf 88520417992845) (lf 8264961099116549947444) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651925158) (lf 747687703466000420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956932425629850) (lf 3514795)) (node (node (lf 105014032031887) (lf 14966620196) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592311) (lf 16375513136) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 7600815242275805528080)) (node (node (lf 57727649128457) (lf 8560027915313891016712) (lf 57727649128457) (lf 57727649128457)) (lf 99135754527527676485877768) (lf 68727329169461) (lf 113260301500446))) (node (node (node (lf 9740205152083120300038) (lf 8264961087021922041886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92487031319406406334308386) (lf 90169885884436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1728711) (lf 3309861)) (node (node (lf 117110136316053) (lf 9298113878533520130106) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 129753378816036) (lf 35737953542169) (lf 35737953542169)) (lf 1826975) (lf 3424633)) (node (node (lf 1008894837821472912) (lf 14966669354) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691372703) (lf 9003056044246666379320) (lf 106115691372703) (lf 106115691372703)) (lf 16846282987) (lf 113259898847256)) (node (node (lf 1044936279962452104) (lf 127552476479496) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 44535388872717) (lf 16577781943) (lf 100067101294636))) (node (node (node (lf 1207006484530069517) (lf 7084369471799921393704) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64324987412501) (lf 134150351650836) (lf 64324987412501) (lf 64324987412501)) (lf 794713) (lf 3408193)) (node (node (lf 10330573011789929414664) (lf 122606285062156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 11140726822) (lf 106115288703129) (lf 106115288703129)) (lf 1990891) (lf 3473791)) (node (node (lf 12148088997) (lf 14966882372) (lf 12148088997) (lf 12148088997)) (node (lf 12953575585) (lf 1044939574134571070) (lf 12953575585) (lf 12953575585)) (lf 16980484301) (lf 6715425574329711493144)) (node (node (lf 59926403964941) (lf 81373255860236) (lf 59926403964941) (lf 59926403964941)) (lf 61028331806735) (lf 16846315707) (lf 123157382692916))) (node (node (node (lf 13825720463) (lf 9298086847040151207976) (lf 13825720463) (lf 13825720463)) (node (lf 1098977826827436180) (lf 10738073648) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 679963) (lf 3244369)) (node (node (lf 2080595987) (lf 122606553661476) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 130853293113386) (lf 138001528610987) (lf 138001528610987)) (lf 15906676901) (lf 98965710602256)) (node (node (lf 22542605918217) (lf 8559919828922833928200) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 7852679219) (lf 7822284261949826400280)) (node (node (lf 3288686607) (lf 1044912086343614476) (lf 3288686607) (lf 3288686607)) (lf 53331750412361) (lf 210014909087806) (lf 138550948364346)))) (node (node (node (node (lf 1613973) (lf 138552693194836) (lf 1613973) (lf 1613973)) (node (lf 4362477613) (lf 90169483231246) (lf 4362477613) (lf 4362477613)) (lf 9003002018649834406036) (lf 3277077)) (node (node (lf 79724123619464) (lf 7822284277342989189172) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 11006246948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389402717) (lf 3260771)) (node (node (lf 8191210140627843072142) (lf 1044957720103157796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 101167015591986) (lf 4228341815) (lf 4228341815)) (lf 13282128667113555558440) (lf 7527136352371890192400)) (node (node (lf 92919941079177) (lf 7010510420318724866056) (lf 92919941079177) (lf 92919941079177)) (lf 1044953874296258756) (lf 134706483601589) (lf 94569274638376))) (node (node (node (lf 13490069641) (lf 7379562407478526738462) (lf 13490069641) (lf 13490069641)) (node (lf 133603213615283) (lf 9002776801278559600660) (lf 133603213615283) (lf 133603213615283)) (lf 2023647) (lf 3211569)) (node (node (lf 2080579607) (lf 9298077853035035983936) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 8560172045895129923620) (lf 3825639449) (lf 3825639449)) (lf 193520556802136) (lf 3539321)) (node (node (lf 1008911880453030032) (lf 1728560) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105565935550622) (lf 13153992772) (lf 105565935550622) (lf 105565935550622)) (lf 15772246187) (lf 6641539518842936737816)) (node (node (lf 129205167038635) (lf 855758701360300040) (lf 129205167038635) (lf 129205167038635)) (lf 100344827939109294114947084) (lf 206715971502136) (lf 112161729380396))) (node (node (node (lf 13758734477) (lf 8264961092519480180776) (lf 13758734477) (lf 13758734477)) (node (lf 64324987297813) (lf 90170691289124) (lf 64324987297813) (lf 64324987297813)) (lf 729113) (lf 3547567)) (node (node (lf 10330573028832560971784) (lf 1004393985898496014) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495992488) (lf 1044926379995037734) (lf 864792845495992488) (lf 864792845495992488)) (lf 7852597349) (lf 1134990677303123992)) (node (node (lf 1368103) (lf 15839518828) (lf 1368103) (lf 1368103)) (lf 581699) (lf 9298226494919463764140) (lf 7527082313574408159256)) (node (node (lf 59926403915789) (lf 765699906978791436) (lf 59926403915789) (lf 59926403915789)) (lf 12322920481182758518798) (lf 14020088513050675347548) (lf 109963377180726))) (node (node (node (lf 44531361898509) (lf 8264952087519248678956) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579666835947542) (lf 855785095008075832) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12765696388744587329562) (lf 3490133)) (node (node (lf 12483543195) (lf 122607895838776) (lf 12483543195) (lf 12483543195)) (node (lf 1126004372998078634) (lf 1098976173398310960) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892455) (lf 109960827043856)) (node (node (lf 57727649128487) (lf 738678308946083848) (lf 57727649128487) (lf 57727649128487)) (lf 15503794375) (lf 16443662515) (lf 9298086838244058185752)) (node (node (lf 7449485351) (lf 9002812825677532119052) (lf 7449485351) (lf 7449485351)) (lf 44535388905489) (lf 16913268928) (lf 116561118134336)))) (node (node (node (node (lf 4764803079) (lf 7084306415907579953182) (lf 4764803079) (lf 4764803079)) (node (lf 4362477585) (lf 855761998687109134) (lf 4362477585) (lf 4362477585)) (lf 729111) (lf 3490073)) (node (node (lf 3422724115) (lf 9298113875234985246772) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 97867541135396) (lf 31339772813337) (lf 31339772813337)) (lf 15101305045) (lf 3342697)) (node (node (lf 123705863954585) (lf 122606686961702) (lf 123705863954585) (lf 123705863954585)) (node (lf 516155) (lf 104465953177656) (lf 516155) (lf 516155)) (lf 15638241449) (lf 92369177608216)) (node (node (lf 128104447402121) (lf 855758700152225800) (lf 128104447402121) (lf 128104447402121)) (lf 1044953874296242312) (lf 134705544077493) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 9298023791147809767454) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053390684339) (lf 1098959680723877908) (lf 133053390684339) (lf 133053390684339)) (lf 2023575) (lf 3408183)) (node (node (lf 10671562903) (lf 9298167936022699835476) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 11140464678) (lf 3825541145) (lf 3825541145)) (lf 15101272225) (lf 3391869)) (node (node (lf 1351717) (lf 127558314950704) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 15570108496) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68726792233005) (lf 7600815246673852039192)) (node (node (lf 128655344107691) (lf 1044909887320621064) (lf 128655344107691) (lf 128655344107691)) (lf 130306960629901) (lf 1024123) (lf 138550008840236))) (node (node (node (lf 43432789811215) (lf 7600896320263237877800) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 91270202916902) (lf 134702322573477) (lf 134702322573477)) (lf 15101272265) (lf 3293511)) (node (node (lf 101715631349897) (lf 14966439950) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845361676440) (lf 9002812842170206535722) (lf 864792845361676440) (lf 864792845361676440)) (lf 7852564517) (lf 13825065027)) (node (node (lf 12215189671) (lf 1071979319612260414) (lf 12215189671) (lf 12215189671)) (lf 11953940565910847266882) (lf 16040943823) (lf 9297969744653746339864)) (node (node (lf 130303739076749) (lf 87970326118412) (lf 130303739076749) (lf 130303739076749)) (lf 131405532684431) (lf 1711436585663037532) (lf 123157516910646))) (node (node (node (lf 26939175837705) (lf 7822257251347178405932) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 15839002732) (lf 101717107957927) (lf 101717107957927)) (lf 2056413) (lf 3490135)) (node (node (lf 1288063580369010710) (lf 10738098256) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 9224227823600260169882) (lf 1044936275599491120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040927463) (lf 123154966773776)) (node (node (lf 31339370061861) (lf 10738532360) (lf 31339370061861) (lf 31339370061861)) (lf 57729796874311) (lf 9224480056519836713138) (lf 92369580261406)) (node (node (lf 4228210727) (lf 104463000387596) (lf 4228210727) (lf 4228210727)) (lf 696403) (lf 3318163) (lf 113263120072776))))) (node (node (node (node (node (lf 1220745) (lf 116561923440716) (lf 1220745) (lf 1220745)) (node (lf 7449600015) (lf 130851279847436) (lf 7449600015) (lf 7449600015)) (lf 102762974726248130400632900) (lf 3326217)) (node (node (lf 10035389090457605750796) (lf 8265096202707324796972) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669479) (lf 6789149506826970382372) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 3440993)) (node (node (lf 105014166282395) (lf 122606552743972) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 15570108464) (lf 4362592315) (lf 4362592315)) (lf 16577781927) (lf 6862945479326081286160)) (node (node (lf 57727112224777) (lf 90169080578056) (lf 57727112224777) (lf 57727112224777)) (lf 57729796874249) (lf 8389566517) (lf 105563719991326))) (node (node (node (lf 40133852274697) (lf 6715389548831227346974) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 9530114062) (lf 1466419) (lf 1466419)) (lf 1777863) (lf 3490079)) (node (node (lf 1243039680132456466) (lf 9298023804341949300790) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 3825655849) (lf 107763145932836) (lf 3825655849) (lf 3825655849)) (lf 16980353229) (lf 3252619)) (node (node (lf 123705863905425) (lf 1071979318001647654) (lf 123705863905425) (lf 123705863905425)) (node (lf 516127) (lf 855785089639366712) (lf 516127) (lf 516127)) (lf 16846266603) (lf 105563317338136)) (node (node (lf 1044936279962468516) (lf 104462731952136) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 128656686547147) (lf 9298262528114529304756) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 7527082322370501181480) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 107762072190996) (lf 64325255864371) (lf 64325255864371)) (lf 729173) (lf 3391803)) (node (node (lf 31337759301653) (lf 14966390792) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 8560118003799113007142) (lf 106115288719513) (lf 106115288719513)) (lf 1990885) (lf 3383707)) (node (node (lf 99517413531813) (lf 1044957721445335096) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926222979120) (lf 134156257230956) (lf 175926222979120) (lf 175926222979120)) (lf 16980484325) (lf 7822194189957278826520)) (node (node (lf 59926672416811) (lf 639588118269378572) (lf 59926672416811) (lf 59926672416811)) (lf 8707854107422429315212) (lf 16980599027) (lf 112162266251316))) (node (node (node (lf 113260302041231) (lf 9298023796645367906344) (lf 113260302041231) (lf 113260302041231)) (node (lf 828761849185206420) (lf 101165807632432) (lf 828761849185206420) (lf 828761849185206420)) (lf 1007709) (lf 3359055)) (node (node (lf 7969822190145161576584) (lf 116009215361044) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751532957843482) (lf 11409162282) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638241445) (lf 86871082516496)) (node (node (lf 1384489) (lf 630578717843881992) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 1958121) (lf 9297996766251510611992)) (node (node (lf 129753983254668) (lf 828739301008605196) (lf 129753983254668) (lf 129753983254668)) (lf 44535523156041) (lf 25636585534) (lf 113262180548666)))) (node (node (node (node (lf 1351821) (lf 123159127523406) (lf 1351821) (lf 1351821)) (node (lf 11142328850567661928462) (lf 1044912086343876620) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 134704470204565) (lf 3457297)) (node (node (lf 88520417992841) (lf 9297978767246163886132) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653869361651925142) (lf 8560036937906308562980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3539297)) (node (node (lf 8191075032088930599054) (lf 1004407181514620964) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 107757508788272) (lf 4362592287) (lf 4362592287)) (lf 7047274569) (lf 9297915697060171284496)) (node (node (lf 57728185999369) (lf 747672308155727880) (lf 57728185999369) (lf 57728185999369)) (lf 99135754527527676485861384) (lf 112434676543674628493180980) (lf 116558836432926))) (node (node (node (lf 9740205152083657228297) (lf 9297978755151535980574) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 92487031319405306755432466) (lf 6567806583544469602324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2023635) (lf 3326245)) (node (node (lf 14295670933) (lf 7822320312737077985344) (lf 14295670933) (lf 14295670933)) (node (lf 4362543157) (lf 130852890460196) (lf 4362543157) (lf 4362543157)) (lf 1843297) (lf 3449251)) (node (node (lf 1008911880453079192) (lf 1004407181917274154) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911309471) (lf 107764890763326) (lf 105015911309471) (lf 105015911309471)) (lf 16040943819) (lf 116558433779736)) (node (node (lf 1400875) (lf 129751499767816) (lf 1400875) (lf 1400875)) (lf 59928551661581) (lf 135805928259766) (lf 102266124582956))) (node (node (node (lf 11611021453) (lf 7527091329569755938856) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 1098959680724140052) (lf 31339638464533) (lf 31339638464533)) (lf 6510288921) (lf 3440961)) (node (node (lf 10330573028832560988180) (lf 14161117196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973658265) (lf 129753513033766) (lf 101716973658265) (lf 101716973658265)) (lf 133056612319460) (lf 3506559)) (node (node (lf 12148121765) (lf 1826896) (lf 12148121765) (lf 12148121765)) (node (lf 12953526433) (lf 1071964470836330564) (lf 12953526433) (lf 12953526433)) (lf 16980484269) (lf 6862999526919656341528)) (node (node (lf 26941055082509) (lf 9002677717688710758412) (lf 26941055082509) (lf 26941055082509)) (lf 12322920481182758551622) (lf 16846250171) (lf 138550545711156))) (node (node (node (lf 1187857) (lf 9298113868637915480104) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 127554087092272) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1007691) (lf 3375445)) (node (node (lf 2080595979) (lf 122606687879206) (lf 2080595979) (lf 2080595979)) (node (lf 102816351084699) (lf 134151828045866) (lf 102816351084699) (lf 102816351084699)) (lf 16443547845) (lf 100065222246416)) (node (node (lf 57727112241189) (lf 720654014831771656) (lf 57727112241189) (lf 57727112241189)) (lf 5302198343) (lf 8255332403) (lf 9298023787849274884120)) (node (node (lf 7449485355) (lf 1062926485121531916) (lf 7449485355) (lf 7449485355)) (lf 44535523123217) (lf 2072801) (lf 109964048269376)))) (node (node (node (node (lf 1613989) (lf 138553498501216) (lf 1613989) (lf 1613989)) (node (lf 3288702993) (lf 93468018163726) (lf 3288702993) (lf 3288702993)) (lf 9002984002601856041108) (lf 3293461)) (node (node (lf 87970662170764) (lf 9298023803242437673012) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 855774093315014692) (lf 1515577) (lf 1515577)) (lf 6241820749) (lf 3342691)) (node (node (lf 8191210140077751713934) (lf 1071979317867429924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 104465550524466) (lf 34638576148511) (lf 34638576148511)) (lf 15638257865) (lf 9298023783451228373008)) (node (node (lf 128104447402149) (lf 8560036922513145774088) (lf 128104447402149) (lf 128104447402149)) (lf 972888033719779464) (lf 139104664461525) (lf 98967321215016))) (node (node (node (lf 11342651529) (lf 7527136360068471586846) (lf 11342651529) (lf 11342651529)) (node (lf 133603213631667) (lf 801722100888240148) (lf 133603213631667) (lf 133603213631667)) (lf 1826967) (lf 3277107)) (node (node (lf 3691192343) (lf 8265096213702441074752) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 1044925280483409956) (lf 35737953443865) (lf 35737953443865)) (lf 193520556802128) (lf 3187075)) (node (node (lf 303139) (lf 1826864) (lf 303139) (lf 303139)) (node (lf 105015844192414) (lf 127556503011396) (lf 105015844192414) (lf 105015844192414)) (lf 9224444023324234301610) (lf 6641584554839210524696)) (node (node (lf 12483657899) (lf 8560145008904202862600) (lf 12483657899) (lf 12483657899)) (lf 130305886871693) (lf 206715971371064) (lf 113261241024556))) (node (node (node (lf 112161729937549) (lf 9297978760649094119464) (lf 112161729937549) (lf 112161729937549)) (node (lf 101716973740197) (lf 828752502127525924) (lf 101716973740197) (lf 101716973740197)) (lf 15101272277) (lf 3195205)) (node (node (lf 101715631349911) (lf 1004396184921784334) (lf 101715631349911) (lf 101715631349911)) (node (lf 864792845495992472) (lf 11408900138) (lf 864792845495992472) (lf 864792845495992472)) (lf 7047258181) (lf 11274616867)) (node (node (lf 3691323431) (lf 15973736558) (lf 3691323431) (lf 3691323431)) (lf 1613893) (lf 1957999) (lf 7600869289869380583448)) (node (node (lf 95119232770189) (lf 87970325856268) (lf 95119232770189) (lf 95119232770189)) (lf 12322920480632667160590) (lf 1711436586065756268) (lf 112162400469046))) (node (node (node (lf 26939175854089) (lf 7379517379178834346028) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437233557518980268054) (lf 12751994942) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1827037) (lf 3359063)) (node (node (lf 1302559) (lf 1826976) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 12348489776) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449944167) (lf 112159850332176)) (node (node (lf 31338833174537) (lf 747685508200841224) (lf 31338833174537) (lf 31338833174537)) (lf 15503843527) (lf 16846348531) (lf 8265096191712208519192)) (node (node (lf 4228259855) (lf 101164465455116) (lf 4228259855) (lf 4228259855)) (lf 53331750395921) (lf 3162371) (lf 123158187999296)))) (node (node (node (node (lf 4764852231) (lf 7527028273677414498334) (lf 4764852231) (lf 4764852231)) (node (lf 26941055115281) (lf 78070694674446) (lf 26941055115281) (lf 26941055115281)) (lf 581655) (lf 3522841)) (node (node (lf 3422740499) (lf 8264979114614571089974) (lf 3422740499) (lf 3422740499)) (node (lf 3825655861) (lf 101166076067876) (lf 3825655861) (lf 3825655861)) (lf 15101305037) (lf 3178861)) (node (node (lf 106113677910161) (lf 1004403883113906214) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341791) (lf 107764488110136) (lf 4228341791) (lf 4228341791)) (lf 15638012073) (lf 94568200896536)) (node (node (lf 101716168319113) (lf 882780298319101960) (lf 101716168319113) (lf 101716168319113)) (lf 5302231115) (lf 1135041812513980628) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 9298086841542593069086) (lf 110511187435657) (lf 110511187435657)) (node (lf 133053390700723) (lf 97866467393556) (lf 133053390700723) (lf 133053390700723)) (lf 9076798002143725928598) (lf 3424567)) (node (node (lf 12282175639) (lf 1004392885984198664) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 855775192826642470) (lf 106115288719541) (lf 106115288719541)) (lf 1013431976714764448) (lf 3416479)) (node (node (lf 29140078370853) (lf 130856849883184) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 15838576720) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13429788191944845590572) (lf 8264898033328603856920)) (node (node (lf 15704998059) (lf 720654015100207116) (lf 15704998059) (lf 15704998059)) (lf 1062970472097464516) (lf 8389615675) (lf 100067638165556))) (node (node (node (lf 5301739535) (lf 7822257249148155150376) (lf 5301739535) (lf 5301739535)) (node (lf 101716973625493) (lf 828753601639153702) (lf 101716973625493) (lf 101716973625493)) (lf 15101272217) (lf 3375433)) (node (node (lf 6789122479188201341064) (lf 1004407180038225934) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 101166478721066) (lf 1531963) (lf 1531963)) (lf 6778560549) (lf 954862082686615587)) (node (node (lf 126456052383911) (lf 1099000917779185732) (lf 126456052383911) (lf 126456052383911)) (lf 117111747322053) (lf 16040911055) (lf 7084369463003828371480)) (node (node (lf 95119165653132) (lf 90169349013516) (lf 95119165653132) (lf 95119165653132)) (lf 1071978770998051014) (lf 16980599021) (lf 138550679928886))) (node (node (node (lf 44531361882121) (lf 8264979109117012951084) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 16375873652) (lf 101717107957911) (lf 101717107957911)) (lf 1810587) (lf 3359067)) (node (node (lf 1288063580369010702) (lf 127558315409512) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1564735) (lf 1098979471933243440) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 138548129792016)) (node (node (lf 26940786647049) (lf 87970057682952) (lf 26940786647049) (lf 26940786647049)) (lf 57729259986953) (lf 2007157) (lf 94568603549726)) (node (node (lf 7449600043) (lf 107761535320076) (lf 7449600043) (lf 7449600043)) (lf 1745107) (lf 3350935) (lf 116561655005256))))) (node (node (node (node (node (lf 1351817) (lf 123158993305676) (lf 1351817) (lf 1351817)) (node (lf 11142112670088564097038) (lf 134149814779916) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 102762089264516544363790356) (lf 3244301)) (node (node (lf 10035389090457605750792) (lf 7084369478396991160372) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 91270471270436) (lf 105015642742935) (lf 105015642742935)) (lf 1663131) (lf 3473761)) (node (node (lf 88521357582479) (lf 1004403882979688484) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592311) (lf 15838576688) (lf 4362592311) (lf 4362592311)) (lf 15503777959) (lf 7084306408210998558736)) (node (node (lf 31339370061833) (lf 7010501413119470108680) (lf 31339370061833) (lf 31339370061833)) (lf 99135754527527676485877828) (lf 7852564565) (lf 109961766567966))) (node (node (node (lf 40134926016521) (lf 6862963501421172195358) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 129751902421006) (lf 32439284441139) (lf 32439284441139)) (lf 2023641) (lf 3522847)) (node (node (lf 12147957909) (lf 9298059833138968330294) (lf 12147957909) (lf 12147957909)) (node (lf 3825655833) (lf 11006509092) (lf 3825655833) (lf 3825655833)) (lf 1843423) (lf 3375481)) (node (node (lf 123708011454617) (lf 122606955397162) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 882806687403638840) (lf 106115691405495) (lf 106115691405495)) (lf 15906726091) (lf 109961363914776)) (node (node (lf 1044928033423917192) (lf 107761266884616) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1679437) (lf 1135041811574325428) (lf 138549740404776))) (node (node (node (lf 42334217707533) (lf 8264952085320225423400) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 9932767252) (lf 29140480991253) (lf 29140480991253)) (lf 5973385241) (lf 3350935)) (node (node (lf 31337759301641) (lf 1004410478170505224) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 104464745218086) (lf 101717107875993) (lf 101717107875993)) (lf 1925351) (lf 3408255)) (node (node (lf 11611218085) (lf 1071979319209607224) (lf 11611218085) (lf 11611218085)) (node (lf 106115691389089) (lf 882809985938522174) (lf 106115691389089) (lf 106115691389089)) (lf 15906676941) (lf 8264916047727113371672)) (node (node (lf 24741897609229) (lf 6567707499954620760076) (lf 24741897609229) (lf 24741897609229)) (lf 1062970472097415308) (lf 16980599019) (lf 113261777895476))) (node (node (node (lf 13825605775) (lf 7600959370658021179432) (lf 13825605775) (lf 13825605775)) (node (lf 1098979476296319140) (lf 1310768) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 761883) (lf 3457359)) (node (node (lf 7969822190145161560200) (lf 1004392886789505044) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911276715) (lf 127554758180906) (lf 105015911276715) (lf 105015911276715)) (lf 16443613413) (lf 92368640737296)) (node (node (lf 26940786663461) (lf 76974940848136) (lf 26940786663461) (lf 26940786663461)) (lf 14295867589) (lf 1941737) (lf 7379562404179991855128)) (node (node (lf 3288686631) (lf 9395634188) (lf 3288686631) (lf 3288686631)) (lf 53331750412365) (lf 210014909087806) (lf 116560715481146)))) (node (node (node (node (lf 1613965) (lf 138552290541646) (lf 1613965) (lf 1613965)) (node (lf 11142328850567259275278) (lf 87970460073998) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 9003002018649834406084) (lf 3522833)) (node (node (lf 88520417976457) (lf 7379562419573154644020) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076626847213796245654) (lf 93469494558756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321749) (lf 3162467)) (node (node (lf 8191210140627843104918) (lf 1004410480049553444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 532543) (lf 1044942872669356080) (lf 532543) (lf 532543)) (lf 7047258185) (lf 7084369458605781860368)) (node (node (lf 89464347826477860678582280) (lf 6789149491433807593480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 128106595147973) (lf 139104664576213) (lf 123155906297886))) (node (node (node (lf 10268844169) (lf 7084387480700872769566) (lf 10268844169) (lf 10268844169)) (node (lf 102816619602099) (lf 6789167512429386874900) (lf 102816619602099) (lf 102816619602099)) (lf 1728663) (lf 3457321)) (node (node (lf 116560313385109) (lf 9298059838636526469184) (lf 116560313385109) (lf 116560313385109)) (node (lf 31339638497305) (lf 134151425392676) (lf 31339638497305) (lf 31339638497305)) (lf 1585320401323098192) (lf 3473785)) (node (node (lf 1008911880453079184) (lf 1071979318270083114) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565935583414) (lf 12751339582) (lf 105565935583414) (lf 105565935583414)) (lf 16040943787) (lf 123155503644696)) (node (node (lf 3959791659) (lf 130851011411976) (lf 3959791659) (lf 3959791659)) (lf 100344827939109294114947140) (lf 7852597305) (lf 105564659515436))) (node (node (node (lf 13758505101) (lf 7600878305864728363048) (lf 13758505101) (lf 13758505101)) (node (lf 64325255864357) (lf 747687708834709540) (lf 64325255864357) (lf 64325255864357)) (lf 729161) (lf 3506497)) (node (node (lf 84628054252196339615170568) (lf 14966423564) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288604825) (lf 882796791798988838) (lf 106115288604825) (lf 106115288604825)) (lf 1876069) (lf 3539327)) (node (node (lf 125906229502117) (lf 15571083368) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272032) (lf 8781695121958818873412) (lf 106115624272032) (lf 106115624272032)) (lf 15906480301) (lf 7084360455804573614104)) (node (node (lf 59926672416805) (lf 738678309214519308) (lf 59926672416805) (lf 59926672416805)) (lf 12322785372643846045710) (lf 1135045111048913082) (lf 102266795671606))) (node (node (node (lf 9346855575561) (lf 9298167911833444024360) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 97867272945714) (lf 1499191) (lf 1499191)) (lf 614427) (lf 3391829)) (node (node (lf 3959676955) (lf 122606956314666) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 828760191729549360) (lf 138001260109995) (lf 138001260109995)) (lf 16443547813) (lf 102264245534736)) (node (node (lf 31339370061863) (lf 78074452492296) (lf 31339370061863) (lf 31339370061863)) (lf 98531217785703672605851654) (lf 16577896691) (lf 8265042148516679974936)) (node (node (lf 4228259879) (lf 6789203536828359393292) (lf 4228259879) (lf 4228259879)) (lf 53331750412305) (lf 2072769) (lf 112163071557696)))) (node (node (node (node (lf 1006706695) (lf 6715371534432717832222) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 828740400520232974) (lf 4362477609) (lf 4362477609)) (lf 9003002017000365523092) (lf 3375385)) (node (node (lf 87970662170760) (lf 7822320306140008218676) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558581) (lf 1044925280483147812) (lf 35737953558581) (lf 35737953558581)) (lf 8389369941) (lf 3211625)) (node (node (lf 88521357598865) (lf 1099000915631702052) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341815) (lf 129754318340146) (lf 4228341815) (lf 4228341815)) (lf 15638257833) (lf 9298077826646756917264)) (node (node (lf 101716168335497) (lf 828737101985349640) (lf 101716168335497) (lf 101716168335497)) (lf 1044945627757707400) (lf 139104664461493) (lf 100066832859176))) (node (node (node (lf 13490135177) (lf 7600923336363444011038) (lf 13490135177) (lf 13490135177)) (node (lf 102266796671155) (lf 828743699055116308) (lf 102266796671155) (lf 102266796671155)) (lf 2023623) (lf 3326259)) (node (node (lf 2080563219) (lf 9298113881832055013440) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 93469628776486) (lf 4362543145) (lf 4362543145)) (lf 193520556769360) (lf 3219847)) (node (node (lf 319523) (lf 122608297689136) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 129755526299716) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 6715371531134182948888)) (node (node (lf 128655344107691) (lf 882780299124572168) (lf 128655344107691) (lf 128655344107691)) (lf 130306960629957) (lf 206715166064696) (lf 116559775957036))) (node (node (node (lf 1171471) (lf 7084387486198430908456) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 11007164452) (lf 134702591025331) (lf 134702591025331)) (lf 14564368585) (lf 3227973)) (node (node (lf 88520954912905) (lf 122605076348942) (lf 88520954912905) (lf 88520954912905)) (node (lf 833265998702641304) (lf 855777391849898026) (lf 833265998702641304) (lf 833265998702641304)) (lf 7047258149) (lf 11274838056)) (node (node (lf 6912663591) (lf 16376389748) (lf 6912663591) (lf 6912663591)) (lf 46734412161093) (lf 909415) (lf 7822230218754297856024)) (node (node (lf 130303739125925) (lf 828750301762093068) (lf 130303739125925) (lf 130303739125925)) (lf 113813078204559) (lf 1711436586065756252) (lf 113261912113206))) (node (node (node (lf 44531361898505) (lf 7379535393577343860780) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437260579666835849238) (lf 1310800) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1810643) (lf 3408215)) (node (node (lf 34636696870935) (lf 122608298491966) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126004372998013082) (lf 855785088431358000) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047274567) (lf 113259361976336)) (node (node (lf 57728185999399) (lf 87970057420808) (lf 57728185999399) (lf 57728185999399)) (lf 1646665) (lf 16577880243) (lf 9298113859841822457880)) (node (node (lf 7449600049) (lf 828739302619283468) (lf 7449600049) (lf 7449600049)) (lf 53331750363153) (lf 3260675) (lf 138551351017536)))) (node (node (node (node (lf 1122313) (lf 7600815249972386922526) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 1071934784022118414) (lf 35737416605713) (lf 35737416605713)) (lf 1540279456575832086) (lf 3359007)) (node (node (lf 1220629) (lf 7379562420672666271798) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 8560118002699601379364) (lf 35737953558553) (lf 35737953558553)) (lf 16980386013) (lf 3285391)) (node (node (lf 123705863954577) (lf 14966636582) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228309023) (lf 127555697705016) (lf 4228309023) (lf 4228309023)) (lf 1049465172316979368) (lf 98966247473176)) (node (node (lf 128105521160357) (lf 1044909887320358920) (lf 128105521160357) (lf 128105521160357)) (lf 13893214411) (lf 1135041812513980596) (lf 112161460944936))) (node (node (node (lf 110512261177481) (lf 6715425583125804515368) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 101165002326036) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3506487)) (node (node (lf 12282224791) (lf 1004393985495842824) (lf 12282224791) (lf 12282224791)) (node (lf 101717107974313) (lf 91264834207782) (lf 101717107974313) (lf 101717107974313)) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 10773132750418941878306) (lf 12348710968) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 175926223028280) (lf 15972810832) (lf 175926223028280) (lf 175926223028280)) (lf 16980484331) (lf 9297915701458217795608)) (node (node (lf 1417261) (lf 639588116121894924) (lf 1417261) (lf 1417261)) (lf 990904631520952460) (lf 1007731) (lf 102266661453876))) (node (node (node (lf 5301854223) (lf 8264979106917989695528) (lf 5301854223) (lf 5301854223)) (node (lf 134702591025317) (lf 11141382182) (lf 134702591025317) (lf 134702591025317)) (lf 14564270233) (lf 3424585)) (node (node (lf 7969714099905612644488) (lf 122605076611086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834533905444192282) (lf 9002839863767970807850) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906709733) (lf 83572547584016)) (node (node (lf 15436415143) (lf 1071984269629177960) (lf 15436415143) (lf 15436415143)) (lf 13758963909) (lf 131407344877774) (lf 7822239225953552613400)) (node (node (lf 129753983303844) (lf 747674507178983436) (lf 129753983303844) (lf 129753983303844)) (lf 999912930287337614) (lf 16980549869) (lf 105565599039546))) (node (node (node (lf 44533509398541) (lf 7527172396562072010796) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 107762877595716) (lf 105015777091751) (lf 105015777091751)) (lf 2056415) (lf 3318163)) (node (node (lf 1288063580368977934) (lf 130856850292846) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35738356244535) (lf 12751192112) (lf 35738356244535) (lf 35738356244535)) (lf 15638257863) (lf 6198817656675055681552)) (node (node (lf 57727649128485) (lf 1044923083607834632) (lf 57727649128485) (lf 57727649128485)) (lf 57729796874309) (lf 8389566579) (lf 98966650126366)) (node (node (lf 7449436175) (lf 9395896332) (lf 7449436175) (lf 7449436175)) (lf 1990867) (lf 3547567) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p25975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c18e8c08985312ac1b88c2899bf0a942db4c4b88b2312a32ec6650cb9101e1fd840698b7316c3554cdd842e1e4a66dc5550721336615b8342996f099c00882688c3f0c4415b80b308a632dc30f4c4b8b32312a66bc0b30199104e1fe84a308253356344868b0c9e0adc65c4cd380460342668c22f04cd333e1fd809f0811333606e80df017a0b4a665c44b0965332622f803d0132003c00583950ce710e406f46538d1619ca307c6530c1d331e15a82a90e8119963628664998b172460940d3865a304a064c0d308360322661c3211969330631c8648984b106c13b4bc587fa309254ac3fd17890cee183833a881f0d84207499b93362af40b58a9498970ff42518c4a997f02ec08b8cbd805e03925b8cac1031a2dc265dc6890d16193c65cc217068932ce15b8cb2996f1b1432486a70c2e0d0c2db818b01a109c60aa8270996b055413b4cb3842e0d0a318c6a10c6132c62a584a50bc132be2de8ca2995b0ff46254cab857232a62dd830f17d9329e2da828b85161aea652cbe50c95328e18e8c888877114c21d4ca198de16d264fc5bb1935327625580bf01e2045264dc5850c7532662e1831b0bc9325e1cf848a992b16542c784cc9927112c5ac858917a51b0e24985bb1811187e30f86c3192303ec647c4710bc910ee0668bbd0b690a2e35e86a885130a2421d828a991b16f4645c5850bad32265b280fa990f02f4642c45901c1320e15e834e990311ec23e82f498ff0fec2c1840897e712ac5f94c7d860a2fb263dc0fb18f32f341a14c7797960d0263ac5c30bc9302e23e8475181531ce2c18bf098e300f45c74c6f97161aa2636c5890b6931ae1628c6981ca319e00280e097b3160c5ed463b8896124c5ec42e384e60b8c31d8c658d7a191231cc6c50c7117fe2ff863898c72ff435346758d8a19d420f4c61844a09ca62fc47117e9104e22c841298bb15f42da4c5b8d5a1a1425946518ca6194262cc6cb0ccf1a843334c578a960f0a621c3231885315618f8b5698a716142da4b5f853a2d7a628c5c3062e3022627cbff0965313617f833e989702ac2094c4987fe122a623c5bb17e929fe1ab8a7e988b13940a84c3f895630fa621c5bb186330c45ab4c4188920fdc2584c3f86522d8260cc6490c9e1b14345861f0d12306407d4bb587fa2ed261ecbef016630ee34680fb0c4f194c3134c39893a12f261bc3210bc930d6139863d8d5a18f2619c6850c331ab430c4c3185e62fd25e7cbcf01f530be324864f0d8a1a2c30f868901f630b623384b297d70c2c5f58bf897972f2c3614c0f981e187a615c1ff161130a603083de984f0ff42094c2586ba103a5f1c0b917c5308e1fe840e98431a2c3444b6b96d6033260fc21b0681307614f83429837016407f4c19883612ca60bc22f05e130562de85d6982708bc17a4c11853609ca607c6c50d013036255832b181702fc0874c098966301e3408c058d8a1b0c2f246418ca61902601cb59067e3006344868b0c9d19be5ee866e97ff1a045fec6c50d852fee117828c97f30c2c2f24bf78d022d625fac3230bc92fce19680bf16c12fc61888bda97df11342594bed8bca2fae36186c517d3192419f4be786e20e625f2c6bd0d752f8e18180ef01f52f86339868b0d82175a5efc3fb088210245c68b5897bb1af43634bdb8b762f2435d86bd0d8e17925ecc5d709662e265c486ba97af02f40704bd58afa175a312c68b0c492f4e2da8bd18d121a2c3584bcf867e2f3630f8bcb8d8a19225e4c5bb0bad2f1e05d8b60974f129c5d34bc589420d742084bc38572114c06845078a0e141421e4bc18a0e05825dfc2d3050a10f4283815e977b1ac430dc68b0c350e3e271838f0a3d2eee29481d9037518ce3198628977314040b14bb78a5206da5dac49b08251a8e12b8bb08d3b0ed41dd848a8d2b13f4266468f88ae10f230ec543099917fe36286a68beb17d400045fb8a62122a2c6c0d10bfe187229ec58d014a17ec35145218a4213d429e84bf0d3a1ad434746338d6e18ca2fec4bf0bfa1a525d9c5250a4e122a5d8c57304712ebe2b9859e8c6b057c26381b88c2b14a40dc45f98bf218d22fdc5fb0c290f1e214829087830f1c23c83c08d4b117c1cc46098cfe1822303c6070caf1a9432b4bad8ae608ea5d5c53303752ea629781b8974f126c22a84bc974b1b1430f4ba38ae6096c2d14ba1856e0a8415c8736973f0a9415d875c973b15cc270859c973714a40de4b998a06148c2af4b978b6e2e561a186ab0d5a19325c9c4a708b612f25c8c4a707fa115421e4b7b82e6059c4c54b77894e2dea1c8c4a916ed0e3e1c8838f087915d629881b88a5b15d42d6439b8b9a172c2664397873610941cb452b8a5a14ac2454b8f88be03925c6c68317171af43374b898d7a1a0a5c3c2ad06750ec61ce83b0970b049c3c24b8386e22e0628e839896ff0b3405580e296fb12a41b88b7b873e0f7a5bcc4a716ef0dc41f14b758b9217825b9c39f07792dc64c6899702ee267a5b7c52f03792db622980b3057203fc0688b6b8c3e1b1430b4b6981de170c5b3c0fd16cb1794179c6250d161b32073c53309150376073842901b90bc6179848905e12d8e156833e96c303c40874b5f844e09ca5aec453054e16d25adc30916ad2d66220848f09652d5e05c80fa96ab12441fa83b096a712441fa84af889a12ba5a8c1350281) (q (ReplayFast.packedGroup 6 0x11942594def8bd22ffc2584775888a114c3ba4ded89fe13f421e4deb980e12c26f4c48f173d379e05a80cc9bcb162424a8b9e880f0d5c2034de399da2f2269dc5bb0b0a34ea6f0c5851a1f16ec68785e497a316d45e884b087630d5c1d841d983b218526efc46708ca32226eec1b30999190632086ce97bf11145ef4ddb816a10ea6ecc31716bd375e5ae8c6317b937566538c8c986b30d43644c2f861202e4617833e9ba7010416380bd171d374600483929b9f152c5b94dcd864e08bc6404c1b8172306a6e5c2bb004603226e4c4a50a960ef26e3c5830b6937162c185d69b8701643484dc186361b0a6dfc32b1a911d163d785f10f5e17bc3a24dbd8566324a6ddc233099936e62b985a29b6f054c0d44cd38576334a6dac57d0cf22d726d9cc5f0d0134a631c86168e8b1d143db87b90f76123c2dd8b590d021a0c3428bfd17ca19e42c18d289b63142c6d7c5550ad136b65e88b589b570c8c3614da9891e12c26d3c6811881369617985e89b4702cc6d0c5bb16c9367e2c58c149b3b16ec61b4c1b863e306a6cdc48b05ee366629981b897f710a4213832717f5359e18c80fc998b18fc31e86250d9231525c2c0f11989221602d8d6707a11d1e34286190d0218e405a80cd01a2027c00f8269035208940a982748e8b1d1c3a2844d11091d1e22384410e8d12be01184ae8cc702e45c243b1892a0ec433184049b2f10146cacc6f0b61364e32d86b09b23016407e4d8f8992167a6c6c0410a3a11745c08397002635ba6c5cc21096536262b8859e9b0f0a742da4d858cf216d26c1c0bd01c936061b883dc9aff15f42d843b388da0eca6bec487078532f6247844107e20d5c65e4d7b8a22337a6bcc6790b6135de14a85b49aeb00ec06e4d73807603926b8c2350af535be212843901c535b61328b9d04d91a1e33386869ad702ec0724d69862a03bc5ab4d6788de03e26b2cced0ba535166a286ca9ac71ad40d54d3188a215f420b8355071a34c41c44d61883a03426afc1590b5614225c2c0ef170935762dd8d329ab7171c2454ccf8afa333a6acc2b30b69355e00480030781354e3328bfd1aa535562d482310af5354e1e68d5188da178a01cc03906c60e5262fcba517fa315662f8c549a9f0acc2c480a1087535362668d4b8746156c1ee4d4981e208bc6a3c2f505e217340dc4d458cce0f426a1c5bb083e196c36486bf0d6234a26a0c50b0ad134fe2dd85e29a7b0bbc2454b6580b20c945b280fe9a772fd46318b5c8bef0fec1cc839706d60d542fb8b8b080934e607881149a6f000c1df4d35899216725decd2d177a2d72699c3231a4a2fd2698c41d0b5e0342679c5590bd114ae2be8cf287b314ac1ec83a49a5f0a9c2db4d2186ae3482696c0b5054e034234bc36d079d19de33b86969a5700fc28e8099001e0e5a694c5e30b62174c2aa850b1a4f14dc2b44d258d9a348e31280fe9a43123c2c18b59171b2e342024d1f98b20f32331c6630ce134761e98d1b98b2179a65ec40717161a0c2584caf8b7617922d3c39f07b916862d384c50b412f7e2c18497173f32842044b858b860c54644463396a2088e319822296ff0e741e74b7b882e0054136461188ae309a2fac5f50c212da65d286c58d0212da35ec22f05111aee030839f07bd1ade1b88392895f0a8c25746b5800a002420846ad8afa027c20a46ab80221052350c45919791a7e24986ba8d3703bc6574693891e2f7a348c31d16d1050626e81408d170adc5cf467f82e22dea33ec45916fd19ee08d8b84845704e4115422d827208b2114c13904510d661a8835886b70d441ad440987f61022202c3fb0809050e09a8142827f04d409f465b8d16196a33bc6b70ced195635b86548c531adc31446638d42198a306c6a10c1918be350862e883f1ab420f46798d5a1aaa330c6bd0cc111ce36284728c871b1432146478c8e1a6a32cc6470cb10dbe33f836e8c0719fc30146138d3e184a2fac6b50be912fe34984be8cef1a4425f44738cfa11ca20fc679083d196e33d841e8bef19dc20f436f8cb60dba000c5f70001328e2e180ef194509f612b857304fa08e25e2c45709422f1268cc0bb021d103e251840e99cf117c6734bc789562f1a5d1c4ef1745345e12d8bb08af70ffc2bd44bd894e12f220bc3fd082d10461fe8410882b0ff420a43df89520f7a1f0c4a907c10f7625483dc87c712a41f141138956044a086c4ab02192d862558b60821f12ac08741118956044268ac45b187132761968c9c822b12ac08a4d1386e610f2257c0b5089a034461984ae9a230e7c1e1458d8b1a1a32687cc630b69343624985bb0d75165605a8276881f0ff42ca840e9a170c843614d0984a2094c54e4d07803e0d541ca4d05865a02fc1464c39894e30e2676c6530d811a265f786890d161ac422982bb19d91aee22586ba9a0716f431d4caf816632ba680c453057600a428880d1177a16da67fc11b01c133f6243853499f7046c5f94cf9894e046c5e346bb8b6a1aa435e86bb0bad33de35485b099eb12b42f94c87858202ac64340fb816603ea679c09f184d33c604f80e099df2f2c19e4ced8a2216da2e3c5c70b8a1332675ccbb16b1197e356865e99d3151429f84cc99cf02ec08b803d01bd31f62e18c7c99cb16dc60286a699c72f442db4bdd8b860c5c2f2464599322f743224c099812106c6444ce18896) (ReplayFast.packedGroup 6 0x2da649781eb11c521be436886f1269237e1a588fe90df12a4255895510b2247c0f8806b11b521b649a81f910d7396c46d486189ea144a427c4ab109e0cca2b6c34b11e102762b6809d01d6322242ece5b040a235a42bc8570622206242dc2c101c9213e427833090b312a42978e62909b12a429784fb0abd207615e829083b7076c0ea88ce8e0b129c2f941db83b6233a381c0e30259076e49a8e5f028a12a473281db10c2207442687030d22213c38280510116216446f83e710b5213e240847f10b921362fa881d895212ac40f86ff00a2022c435881c8e0712a4381884f00a2022c426886b87ce237a430c145094e1e920edce651256399c34881da90bf112c25b4851888236a20edc1db028a120423f84a708ea214442f82f9045e096c42985e101723574437485183b605140f4885090bb08bc17c48518952214442d83ef10ba218424985bb180e12d242ec4a910b60fbc23f84750bc2166442e844b091e2da42388dea90a312a4240847f08ea108c17c822f04b2096c2f08c2710a221ac42a886d07de02e42208da9181e03fa428c5bb0d86106c2208d3310a1399e25581450ef539960f5892a9cc7140c2af4e6183e2246272fc1451196075447788f103da23fc47881e711da3976281815e9cb712a4255806a95432a844a2893102fe241a595c24d155d2a86550893b03062412550c17b0312244a0fec937124e07f449e482795422cac0bf8afc8c0f0c6c1928826881b099c206826480930d6430380489cb317bc2a946598cb2181272bc45d024a30e25b4c05b07de2da407e4e558ab2179a729c36d07d60f3a728c55d06ea0f72727c4a1073e151c1b283bc9ab712946ad4e4d88920fac2584e4b88923902290c449096d134626885209aa711241b683eb0ab212dc6a986809877106420e8c3b0961392605f832b023a044a6efc6870799376e36586cd0cce30841e684190961263622c802f0152037a4c5c9e71526074c583498193022a7c5468175131526064c08169030226524c0c9a302d62b12370c6e102fe05cc0c589808dc31b840c2816d13191b86370898295cf2b9c55481c1160928065548a01039a2c123aacddb0eaa278c0e489dc8eab072c3aa4ddb94062aac0e38ae89a9f122c54cc10300c5297657f8aa3039e2cc24f7c4ef02a1223637780470fc51d6e37680470fa91d560e98a8e8ea71d6416b474d80720b5a399c1c103862a6400689ee8dc305e454146ad82aa297227ec4eb02a1118627e85ac80731d6416782c905860a542f88d4f111a11843a5873308960d341a485ef0eb6124c2dd86ad007215f435185b518c61a9c354855517fa2f945ee85d30e9a14dc07882f50ad2146c6c446ad88c20b3c16485ef0eb616ec2f88d4f09260b0c3a5844b064237aa01cc0390ea62f143a883f707d61b843aa80610062025a01cc3e707e21d543a8837108ae00e2230c6ad0be2353c3ac82c90586118437587bd1c860d8c3e146ad8be2353c226875905920b0c14a8ddf00da1ef472180b51bb61f0c34284570cf218645ae86ad0199391e24884b09c8b15f45e24e43889a0fdc01284b7186634b26efc2c908c21baa27bc35309ee0dbc34cc6990a2519de33b85129bb7113425984b70dd612441fb87c502721f0a6d9c011082d338e0088015082130de67184b088c30b2416187bd0be2353c22682c902ca118469686191bb51186036844d052a376c33c85b7089a0a546d9846109661a045fe8c369bb71a1425984930bde1f326d9c0b5089a19e420f85b509ee006c1be84d31c3536ae3238512986f11a461b4a9586ba38022fac0b908960c8c6ef852b9b6612ca052c0fb01fe11ac07680eb002e107c05283530be909d633c86190a5504e622b8bc5152a15f404f8dda826f04dc09c8274911b17c46a7844b05920b0c6d585ef111a0c943614dab8bde1f342258daa9c83124c2584e3f88a60332295c45316ba14ac0664e3d88aa126c5d88e309c7715cc71cc4e70b3d38de22a849b1c6138d60098c269c6703c40954e31984e004c6114e2f88f611f417b4c638b7616d463185e29c5b141c0b14e2b87c60f8421c8487022938a622b8a948a4f149c1d24e258a1616da6a7c2c90f95347e005800f082117ae2ac836d073a347c2f547599a9e17c416487590f95222600a81a68eb30b246a78e250bde226c3ac82c31112389e2268d0a9c4b1d64226829516b21a1433c8dc70bde353c16487cc9c4700fc04b4759859217bc6a785f1059e0a543ac87570eb61dd42c18dad0b6938862e18dea9c3f0ca407882f4822303c40884d4f9a9e387c14a8c929c0300fc7004e1f8bde387a6eccbdd0c82376270fc2cf0be21dd46a78295102616142498bd3096538762da828b0bb5353e2f882cf0e5e17c416188111a9e02d43ed4e1b8a2600ac70cc6030d31385e1f38e15873a0f42709c57d08752d7e5af8e0b1ad138461bc84049c1f364c2db4e0d8b063286650840496bf02e45af4e0b8c4a18fa681c5851a052d7e18a8b5e9c13124c6ea4b6b81722dac5ab4e07892e160c5f0cbe10811381629d85d89c0707745cd81e49c0314741cb4dd58b0a37526ffc5851a1937f62a681e49bef37dc6ff8dfd15a937fe0e081cd13c537f60e389e69bef2a4c6fb8a8e9bf707040e78ae89bf307245834df7838627723bac44b0ee937d62a681de9be717a463185b69be3))) (q (q (ReplayFast.packedGroup 6 0x1204111847f03de08fc49b813f1219088e303853f090207bc11f88eb11e204fe111813e886311942388c3c884712a4255806b084604c42188ba911e223440fc88fe886310c4211c4230c0f0d2c23a44238016136c23a834f0262120429f87930846023c04581ab0aca238a211c4db08ea0d3c25384350956108c095800301c515b613684e70a8b09942b9859c8a7f13cc45e81d910d513ce49a88c91255136e23a834d11e9120623a8819057a0d343824475926a11d4485813103de1ebc23a88bd038221ac0ec892a88eb108c00a847509020974208825f03de129c25588f5025a0b0426d88e912ae100c4a544db894e12ac45a88390bea228a240c011000e217447a447f826212ac192847f10b2181a23fc4ab06422092219c05900ba20f20f7c8f503de20cc19b84a7086a12ac21188c5011e002c381443191e223440f588ee83df129c0f78337059a12ac46141ef8866136c218882f066e120412b822f05b207bc06d870483df0cdc0f7847f094e11d42f985670bc107be2b681ee8903120423f84ab11820bd226dc00d106510c60988793086620bc4198337047e10c42538475084617cc68f8003001e002c43585670bbe0e64135822f02c213cc29f84db028618b4323894d129e144c1c2837f118d14fe48b891311ce243c488840306fe21a2219c82f10660cdc09884310866129c001800d0016234c3c985f310d614fc2b185670bbe15142848dbb04d523561a18bcb0bd1233e1098792905f0cdc2558331105d23260e0890a918b0cdc46a486b92a624d40e7890a905f0cdc417894889b7137426d800f12b920ce419886a918704b447a48c184fe0cca116c56b045922fe19982f4917b233c45e890a906720cc47a833700ae129c255812f025a036c04948bd839a24d2437c50104fe0572427c4e10a3d20ce47a8057066e20cc427485d894e10d425584230e05213e47a894300ae233c19b88d50262129c255890b126a07340bd8793109b04b401d80929067235440ec0070125180e01586030c55206e462817d12151bfe3c888150bea1f722b6c56d119205f4489456d82fe22f21a3c7d9062e1f9a0f7c9051182061449d41e990720d5c41941db8a020582098c1db02ca04c40ad81e9026224d40ed84ab068e07bc490817303e6079c4ac895b109a24b20f7c1ef123d0d1e1a48332826324d40ed8131057a15b4461816503f239740b281fd068d15b60ed893502620af440e86fe868f257c0c48946826307a4160813083d315b40ed413183d204c4240847f04aa09fc17a886f11ad07a60f48433086a0a44147893d109d07a6098847f0866129c21a847504aa097c149881b109d04c649a81db03d22364098816710b904c60ed893510320d1c16082bd11b222fc25384ab11da04c404788dc868f076c49a88d903d212ac46f8167124a0d1c19988e0868f24d40ed88d911be059c0f48925068e23860fb892091bf076c49a88d903d221721a3c347103123660b288d902b522f60c588bc91b320640b282bd04fe2164417890d02fe07f44ac48d791ee20be18d882e8a07140c0ae481d869623b40b788f28dff10cc21a881c8adb24d42b686ff1285230e0b284a90956230c46b806902be056c28082bd127624c40c688c1011a23c2461c165118623640fe88e091b305940c488d9057a056a461c165095212ac034815f02b6140415e88c3011a23f40c488f29187237c46188c891bf062c0c38944905f0c3c2558325105d234e45f891b118205ac48248bf917e059c0b888bc917f22fc0be8902918706240c588c290df129c255812c90b3120423f8c1290332a844378859126205a440c486f95420594482890702de07f4481485982ca059c0bd81fd123920660b28aa103fa246a1a3c3470e0b23c4475816502ce056c47646ff82de247a2b6c165126a250c0c4894f03fb14040af41e983fa077c426885903d107f62548561173207a60f481fd120605fc49141fd82e6059c48941e9920a24ec0b6891a83b7076c38281e90ada07f437f8e5b0696011404a46ff895212ac03486ff0e16017c40c41fd895212ac03681fd00d2206242ec90303e624522b6c1e90e0a076c022814503ca0b240ee88d31cb615b440cc34b11a115b62b681f911bd07a638281db008a07a40a281e5059207744698e5b11c507a6240847f03d20bd411788191291207e2fa877a903312ac40bc3250642205a0f4c1e910322dbc42e895a90330c94255831b103107f625484ab00ba016440f41e983b601140f081fd03d221bc49641e9895207a40f781f712322e6449741fd895224dc49381fb03fa2e6448d4d5d88ea108c12c825b184d301e25384ab16d301b409547058e0a076c02288dc927b12ac173833091c7217447148d38ac221640d2485d91a607dc42e48d391a624da471c8e312b607d449e49559bb6179a46ec4a71bfa17ca46dc49319c1235625384ab025d21b603488d09037075c2f085f28e0b206c240847f0e0a213c17b470588fe11d443681d70bc21c12436c81b090211fc21984350956097c12d82f905ea0ccc1478e5b10b2255449a81f911b5206e0a2881b10da252242bc48f19c1206e255885709560c1418e881a91a707e472d88dc90df07b4254895b03ce2e64490486d89560cc20edc86d126a076c25484ab10de077c03584a916d22e6460388d503ce234a603c1eb1cc1) (ReplayFast.packedGroup 6 0x1ace35985a1125a39fc2c18a810b06125422287bd062217541508e909cff0c346e985830f2a085c15b8e7e925b1acc2d0858315020c341568583092a11144968e9187523832424c3370be51ace35985890f991ace42486b30fb921266e98e9110920adc18882171cfd3a461568d848e970a8415682b90e953a3e15082b90ec13a3615b822106852dfe1f38b7e9d170cdc67a4e8988960a846174e8786ae3a0a742c3111cfd1ace18482a10d653a0e222849508091ace22285b50d66194419f4e8180822e0a73fc919083639a273ec0b91231344e2d58d129cf70164192890c9cf31ad4071436989d20da273bc0bd058e038a445c0bd111539d633983dc9b0b0c4448f833f08363612739c2c71ae9381624c8e049ce314446cb45978b2e16442664387889e12541ab84050b5e0e1a6c2cd850c99365e2228d969cdf0ab463e4d7f8a1635fa075cbfd121a03ac2f44e6d8622086c02c8343121a1922735c0b9123d39a65ca85b4874b14cc1d2408584360212493c21b054202e44934e67862232ba732c22f05c124be10d892e91a7234c09f4e638b0617525dac4551769398622d83710729397e0a282d89cb70c3470ac213068537461be841e9b270acc15388868c270fec22986130b6a0dac6c94d0788aa347a677c37108b63744495461388a616d435486b11716186c2028d0701a1162e326834281db0ae4229831119dd03ae02b855516f1028e28e8568803b02842c54001803a03ac07680010c26028a703c2a10b6937e615080b9179d2dae24c8b6a925b24b419f4de9864a32ba6f2c27703e20d0a49ec3110d4e1acc5d28bfd0ca217a42f2834303f224f2052c2b90166114c18885bb0bca244c36486cd0d4e185c31285b5178603342c180a49b77114c324864d0c7219e430c827316ba092c0664d8f8982363a6d4ca9d1626091c51f4bb983462ee40d54d65888a2e7a699c291051216a411d4d2f807a0262696cbfd0bd13486662832304e533be2da86a712272e945fe891299db015c1c84cd7828a09b2669c23d04cd329e2cc8b7a994305140f24c7f888a31fa647c42708520a32645c5710b9d10ee059843a98f7130c265859e8bab16ec2ea4c798986132c2ce4c6d8ab2318a62ac163034917562ea8cae986715cc4ad4c13873a0f9c2ac8ddb0bd130262ac805d1c29301e17e8dea97f70f9c7234be9853a378248ec3231239251e192894697c30c946f04bd389ce16725dec2a70cf218f45ae82730afa0894134468f89520dc43474b998b7632bc29d85d48d331834041436f86de1a6219ac335069d2e5e2c28bd2971b112c248858912b925664ac86b8970b0c6c6f54b6b8b7a38121e3c427078d2cae18e8c7495430b241a7495f8b7637aa4aec3f106ae2e34258495b89de167a4accbfd195d235e15988d692af36242cf823505e9254e5fe8c98929f0fc46f5494d853a324a4a5c5890811252622980d10b6e007c28581a885cb06bc1724947886217924a2c49117dd250e66b8c3317dd24f623880fc92771ad406f4751855a0ae43a849378166328a498c33f179e192c2388be5191524be1878cef195d24b6652813e9257116c5f3492780b20c3463c80fe924b0c4448c841b172d248e1a18cc104e5246e188891b122b2e945fe8914868b087c1a24921978601d407f491f86222f3c2388bec923b02d40668b6b0c2e11c45fe8bf4876711941d9491b85722fa248cc311068631ec324891788e2301248ac3111227179423880fa92230c14487ccef105d24365d28bfd191e03f2485c453057216da145c28b0ba5225644a85850b06224a44ac8950b1222da482c90507ce1fea483c14b035524161f283f11019240e26184c70a3d23fe2b3800d035523f65808b0b080628e2339c4250ce523de22f80df01c2010416948f3888a31b242dc0bd10b523c624c858517b523be2f488ed98b23852475c0bd00760b1c07248e9859a35d2473c26d04ca15cc11e48e3889e12541ab85891941238602082cd01b9237e182849517b123762c2870491b312641ab8e0c91af114c0508de491a733b420248d197fa19d423485e4919712f4212842907be121c0864407892a101a464c44b1bd1231e2298cd2918b114c5de48c38892348245ec0b91a6510d61648434916b0944595486d838237e2434c4531a5d21762298d2c86df0d4c1b7483d8b762fe2419c2bd17f505061968b84826b04d40a0481981762062111c4550445103e22b840e905f170c18285e4904b16ec1888c089033046461f468f87fa1a3a1e6c3eb06da0f321ecc3d909151c166538bc88a8b1514136470381e2043233fcb2113ea0eb458e462d96422d141278aaa851f057c147458b8b162f82303c4411c0d176e165834e8bab1b1c5f285d28a7f115424d8c2289b7123c6f544758dc211d433f8a8d02fa2652174c2e9091512060de81de88ff117c1ca44758dc2267c54b816b158110d60a281aa88470ae471f42e1828a099a16fc4971aca1022111c49b082107be170847105bd04fe2ea84650bb504c609884ab0a7e1df426d847504460d3c0f78131090214fc3c984a7086a1ee409f87b1008219f43db848f0bea338421187aa827f04fc254853f0262088c3da805b094e1ee41f785210d022e945fe8c550f561a44211c8590f59088e09f842308ea0d2c03684a90956232c478807110d907be603813f8a7e)) (q (ReplayFast.packedGroup 6 0x1ff45ac868117fa24342f4805700be15541f187fa86071cec42b8a730fd2117c01e830310b6222c63e4303860603bc6fc87da94e71cec42b85f716f230f4670848f14e6312c7378c2e94e7112c53982a10fb130f605e8c71052a31f25bccb790bea1f3a5bcc44b007a2de4156831119261f9c61e8465092217943f186c91d4619e47124c3d8622112c25988a98d0222a44864c2f889630bc24784910f921ef43e28e451d3530be2598681174a35a43de4a73985e0c0c07787d9091e29ca5bcc03d08be216c3df488b852a0a84156888b18e1215e42b8b79055a1f0a42bc73b0bee312c3f088570ffd2de663e87e090af215c3fe4a7398320cfa39dc5f70bda1cec3b7c91b0e5d1cee3b787570e760c344a18a73055a1c7a539c3431cb6085c38d844b007e388c02b890d0d0212cc38e84911d3e1ca24a1c44b0c92193c114cbfd184208a2492c4650bc91cee3ab844b0ede17dc49286810d0a1a345fe86790ca20c344868943056e015c711873b19b617a24a1c0570bee388c1868343128615342f48db10b6d250e72d8cdc8e77017c39d492588962d64259872d092216645e287288c23128c30848e18946329a424cb590d1a19443408bfd064a24342f481f906811dbe424891b0edd22a602b809690931d5c3934613909202922fbc0010fee17dc454861291b30a542db48a99cae17ca424c6a7054a2122453c54f03c9215619280fc8bef00042fb87ee909318e43b945f78be6184c24c8e7f000221243f98583088a17dc3f68357080a19b45fe8c470fa117de22e8499007a11142c187d10172311c2fb86c90a1635e2424c5f30c26117424c8e7f000202f44758849114e21543f648a7807a31c406f8295013e2f7c3f9488f86da0f941c448558fe61e6c1ab8e70909339fc00085830fe5184e00086130e491de65fe8de88ee702e418f8cb48ee313a42738c228ec3223c42080a5110d19a62c28d8681f319a431380f88c27184c00087f68d5b056c356461399ea114c05980010ec22e9c3098d150fe61fb41fd84970b06350c19289130d4e19b470885b08c2733d43b08ba70002184c14a82b305761fbc22984990fe61e6c3e085830da20c943f6891306ae1d9633684048c27000467a8761174e1fbc22980b309321fcc2c188d90c261fb23b0c0010fe91c3638686b08e9335e4364473f8076026236eccaf0cde1b72386cc210d651b4e1b383be803b125c00e46d1807e147448345f98b26355227ac493187912fe249894281d711146e340b7856e0a843cb40a5889e35ea000c0eb0002029415087dc814b029425f8337016e0b34075831101ea0ccc53944bf81d60004747891f016602e43b040eb816e029415f8c7301d60ae4000873081d702dc05282bf097e03ac53244bf816e029415f8c728457204c4008357101103ae05b80a5057e0004075822f123e02cc49e82131d2a1d242be82e081d70cdc05b80a5057e0c444708a72816f000405b885500021e9c42480b70622000410b83431232249432480b90a222ff445385e901d6156445442299be2179205bc0010e1a08ac1888001014a0d0c48889191d0a2494324864f083602cc05b84d317fa243461085e50bd211942e085bf096608a41608a64845313d42aa805704de08fc3bc873f0eca1b443698511045e12fc3b885f916f208a453783cb0ee508ae000822b0e1b0adc3d3447b97fa24340fc85e884570294115884908ba216c00082171cda00bc38642f9897a11ec17c422b8002361430f87a6813b08a404e822a90ab0adc15088549b0b085c39f4c7f80762ee2639c035014e03725adc2170f4d238607a833086a3125c2c18c1481c3164c2bd40019092029411f8c730186117473386c70d922e2c33c835107f6111424b858318fe101400085b10b6a027c14a82b717ae0384058841f0f2e0de447087d286a3399c36786510d9218f42dd831106a22e9c3ec82a10172379445e435188ba029c5eb40018b06125c22283fb05420c2405c8e071c1a2f7c3538351174a18e433a8b5b01fe04dc0004bd785822f5a639cc7305723612754c21f068131ce6398ba70e5931ce24b8c729d4f1c740a2871a8c27116c3094e9186c610423abc44b062202cc48a84310e2f1a046168c88814b1c5c3e68337014a17ca359c44b1d2d029638b86b3014a117461c87c48dbb125c63f40a58e2e2e9c05285831d21029636e80a50ead1c5e19b87170be53a8e1ae803d072d1c5e38b849d1d3a2a04752471795023a8c15686b31cda1c5a751ca811d46395c752c91b0e613a8e54086b310113a86215848a9d3f014404c4e9d88ba12f21b2c3650a7d3a6e70386a70d622e946108c2d16b53a662d0848508f636241b284e707793a5e24984b29bbf11b41b683eb1bbd2f462498bcf88962f422d9c5890b6524c62c282ad067e193433c8e951262119c5e74e95883616d2741cc7d0fd50ece29d804707663812359c3370d6639fe5d385f2925b194418683428d6724b43598e7f09321ff43e4844f11b939fe409892d925a160c3598e7f0f860d5c741866d17fa399a496c6b312593a4e10b8924925b20043e682ad11c51ace35987c90d662a0440946b38d6624b42c18e7f1d2303b438f4e7f892a111446ec2ad11b924b63e688d70e611ace359892d0f91361618885bb17d924b64968a81855a16146c2492d8d66204a47bc09f11ed) (ReplayFast.packedGroup 6 0x37fa4ddc39f07c125362548c96928b0d9c20848b189520e7c7288b730a8e1504458493d9c522f1404f8e12922b0e840dc488580b6221420e83d289eb0c6427a489181de224247dc39f1b0123660128086919f162474348c989523944458c4cd07363122449c4670961224602c8d66910f0dd41f147618a2a0e5a04ec47b005e02722fbc4a518ad02762fb809d0a96129407a876101220f0c1cf806a90b726ec55a816b15a51d86027809c871b3654204410186ea10f204ec5f7013a04042f687f482030274464838d02021d84450894d11611d8608088c9095a216c04e88ce82030e3446484ad10b60ddc080844b08f602744488893110e0fc424883fb197a0d5c05c84b1013e1a0434286750cf21d8401d8d75052a16dc1be89b7001e02621c6c09d0fde027423d84ad0202216c464838d119f2e343f948418a220ac42db438d8896224444983f1092232f41ab84b1013e1a1473986790cbe210428888d90719232604e87ef11920274248844b0a561f42464c09d0fde124404e847b095a216c05e845911d6040446483f1119e0ac43cd48cf889612c43428679119e16da464c44b09220fc425886850cf211ec04e88410a2216dc14a86a090b702743fa885b01ea11ec08088c908be00f447d8e23170601aa47dc45f05a63334072843900260e52464c8fb020211ec01e845f017a037c04f8c71052a02743f987c10b12232247dc5f7187a11ea474c4911825216e04e87ec820302743fa8101013a1fbc23d85f710b60274227849107e212c4342865f0076007c62587f306ae233c1c6485b813a216c3f748a38a22170c672485b889e11ec2fb8c4b013a0fc424884b10d0a19e445180a50f36216c47448a3889e12441f884b10d0a19e423d85f7189602744518cbd013e037414a82c10b6e1444474884a9147228c160885b01b9236600f88d901b9233e288879a90b7027c3f78cbd0fe51cee1528772820317dc04e847b119e11143f787f50fda00f422f885b0fa202e408086a70d021cec723850b07ce2f9c3f84101864a2e945fe85e90bca15542ac84710fe233b4080473b99be16dc39d879a919f312c3f9473b852a1b4236ac03f1d3d11ee2fb873b094a02743928453016611ec2f6854b0fea233c3f986d516b1233e54a87ed119e1fc41f5836d0a4223ec20f8684919f0d9c5b946118afa184239dc09d0fde1cec392476f86ce105a23dc47b013a22a42fb87250f821e6c05985ed0fea340464987ed0fe61dbc3f78e29178a027c2be843a915322a439c82b10e9d22a615982bb108111ee2fb85ed013a1c943fa847b0166114c65187df0b921dbc3f784a50a9617842be85990b6a36b43f9476f813a1cee2fb85ed0fea251436ac68117fa251a358c2a7109511ee39282bb0f350c0e00f81a883ff0ab415c871e83370a8415c8720813b027423d819b00760ab415085f70bda07fc3de87cb11d60c4422c87c911522d620ffc09d0a1a066e2fb85ed013a11ec15682b90606113c397871f06221ac439185c90daa1a045fe890d0bd2015c101855503f207fc04b809514b629840cd86d783b215a236ac4b716b212cc1f8872d091a1ca42cc854b0bc11ac62f6872f089e33844178691091a123c24886cd00ae1cb43948c210b3212dc1f5872b015a0e7c613842507bd14361668c7288f7027428685f70bda329c23d8e6b0fb511ee2f688eb08b211ec3e58811127a23ca2fec5b504531a9c11486b08b8317d4390450d8bee17b4653876e88f70afc538409d8bee24542f6809d0f4a17d43cb409d8bee0c0c39d8915061a17b4227826f196a0b743d2847b055a233c29086810d061a145fe8b8b0cf2197c2f2847108ca17042df8c3b0dae1b543ca8c4b045e1e8c1c3879f094a152c5ba8a6f0afa02742d886370a1e14342fe48cf87d60fc43d0879f073e12942a5804f078511ee18685ed0f4a250c46783430a4211ec34048cf92860fac1f883430f421e7c1cf84a50a960f0c02888ce996b1cec2fb85ed122a32d415687a50f321e546708c4b091e1e8a65ac5ed0f4a329e1868c5b92860cfa617cd8b0c9d2e7e67285b708ca316a5c0c4a500a21544688473b8bee17b439d49158606144415b8e928c2f0ae4059844f122a0c4464486a70c2e03ec23485b717863744310473b8e76246c38d872f0622250c65c488b855a0adc15c87348e770adc15c871a860717dc2f6873b06062e04617888b173e374c18885f70f961f6c05c8c3d102223cc3538ba50c722ff413b85e50bd211c41018100973f00f422f8c2f199a027c44585f70f960c4461e8811088a16244798b9f0d4e32462328c04987b128c42b4c2f88be00f407a885b06220ccc53a4b8186061cec5c08c2f062217d44a18b630f7930be5c0844b017a374c6388295185e0c4449e89430b6a32e43d185890f2930be05e898c9703117c01e85f71896216c5c08295054231c43ec80b106222d643408ba517fa32425c0c03d08be216c2fb8c4b185e0b346388439170130be2fa87d919d61e5a539c2a1055a1ef242bc45f01523a42181c7ff0e760c0c01d85f710ae1ff43ce8cd516b1215e625844b0f3a1f0c18882a910ad0c0e18185f50fa50c0e1818a730ffa1f0c5bcc2ad192529ce39d80bd08b223ac072829508961e741888857997612cc2328bec86071cec05e83030bee312c42d82c1045e1094213828d05fa)))) (q (q (q (ReplayFast.packedGroup 6 0x44148c3910fe21c417e8305178e21da438c49911e22f645ed8871110215f4779474398161d0c2f887af057231f443b85ed11060004761882917e621d263bcc770bcd302e22d85f10f5e17b45d384bd0e3a1eec15c84530f6e0004687877d05fa0c2c60587aa88d70af45f542fb88d6107a073c0e705f5373e2528dce854702d4151423b899216ac11d828c9ae7048c6b94f07958a05fc55c4a4f82fa293a675c0b519d5382e3b98e0b18353c161fa84ae9e0711646114f0194c60714533422d894236ca04dc09b04593bfe39480470dbd3bf62b58a519dfa299a4e9c6eb0b0a1bf24e7ca5113a607044e74a51839a070c5284efd93b2070c5314efb8996154a2b5c1bf00a914f604d856b049614f277cc12501393bde00a84149deb047c5f94ef381562ed2778c0b504e93bbe1888d2c9ddb15542f44e53857224426d9c0151b650f4e1b683ed07a534762ac8d1c9137123c249889a924b112c1f58eed1ca6199433386810d9624942584eed889611b42318dea9dd7086c774c2a11dcf250c1a14d55888a343e2c18d0e8b8b17146aa4d519c9a1564340866517fa35441e6447b825a11ea765cecb19953a4608e834e9a7b03c42454d3185da34f2065c0ad1d21031e698809f0192032c2d780c69dcb128c2454ee38176045c38143b1889e160c1d84ee1806a038a76fc05910a93b761aa857d15a536461868d909db70c3c474491981660ae448c458b8c32162a4aac49107ce255276cc31b1bc12a2e243847d06be013c1df485b8f320c94190877b17e61e5a09dc13b151605e442d413b8276061442d4ed7856e144461b4df3861e15646f94ed589420d741de4dfb855a16246b24bd9892e2f626acc2bb15e930162dd8c04971f01045c74c73860231ca668c14b19a12fae193834e951f16146ac4a6185422faa0e3ca5314c2071c4ea434192860d02436ca8f1bf621b456a4a8f95262aac0e28a8e9c9301847244b1386520cac11e4a3f947e34245914249849209141278a9a84932a741248b129da7156c6c04bbf977e056a6a2c55900ba35142f14ed1889a1b0a65cc035014e052c65c4ecf864a1c5a3bcc6b30ef21a0214cc2990ee53b362298ce48c8b0c6c3228ec89d97254c3404dc18896370227ac0ef09e93b262de82e492ab15641ce89549d8f112c3614ec58b763af2761c5bb1d7d31361508c4c9d830ffc21e4c198896313c41749178c92245c60c40cd816a0a9c0664ebf853e2faa75ec2b917d93006155844d18020cfa75dc2b918f93ae62a384cc9d6f126c35a43f9801e105a1acc3a907020d621e5c3cb07f10a0e1418160977f0a0c5df4eb58a9e0f0258cca5714ce059c52f425384a628ac557824b1535094e1298a3d0492292a129c253048e2c62759c07313a9379e14f8de69d6302e407f4eaf824633224eec06113b93ab615e822f0d7a0a34282815e9d57128442b459f89c2167a751c48f09222012697c04d1a5d30de2258c369d4318f43648de89a5f048c6974bd18b0a2f4274fc11f17252f565ea8bb48cb313541c1802d0cb20d620f7cc6503dd136e2e184da92771164054893a93bb00bc04b438b815a2ed20e9c1d313b9031e228841d018e0e2a656c45919593a4622b8e909d37052c1178e95815a0992749cb19155e09045914e8f90be39fe5ff882e9ce716ec1888c05980a0d021e8c66517fa0f42738c453057216d2735c15504191496294852505ed2a4603183e093172a4454f81731509074e0e9898b039a280a0e9c1d3039e279a4eecaab13ba262a72dc0bb02322e3a722c49107ea12d246cc3f711b11d363a682d487a335441e84e2984f6051c0d348cb80c2232c08f847908fa0f7c21c810c9b630b1463843d58bd231641ea48d58ab20c3c10d88d4910b1a045fe868d0ca218e415c80b5061609dc2f481f3068503e61f788850d0236c407c4d1b81fe03f420e846f08e2346c1ea4dbb816a36ec19f4e0988963822712c12311d535a66b48c0f0d65388e08c80bd058a00dc5c74e138b0618ea6fcc3111219224e07f80fd0836224a442c665174a221207cc4b5096e118c07c47538ea60b52465c11f11952b4e2208ad29ae316a46b844078886101a6f2c533037909d615382749ab3114c6ac48258926209209cc2a7027117ae1f285ea9883124c62045a584b615cc2d24dd19cf61a026e3cbfd165533761cf85c90a96337445885e109da232207cc41b01f136c623384b481f3016c07c83d09b2b0fdc2904d938ace0f026c5c05911790dce1b98392980b30143244d8589de16924eec1d113b935ee34084b49af30d345484d6d8b7617624e2c9c500f628726b3c3ff0471348e6108e9699eb3954366805f1a45330e34383ce85470a8c6614ceb804633aa676c44d01660c8c295843108ce322225fc44d097d33ae15180d099bf0c9472a4cdd8b9a156c6664cdb816603fa66ac44d1d2d3336254839f1d42169a4a5c0590436082a3aec44b12951d3e6c9874f053a1d72600cc01096d08a622582288e2f10c4059844b12261c5a042c0590109325e28c8c96997705141324cb99ada06aa65ac2bf0355329e1868cb29947124c6464c978a2a133261dcc3b070d31ce109834098af153c1e14a95952a1b32624c493179130f62a885e09297123c4a544238166108a609c5bd09263a5c5c4cb890bb12b4e2478404952b308425b4a6f8566) (ReplayFast.packedGroup 6 0x37b66f6851e885f141c6f68168885b10bc216828c9e8706546224f41807206aa79fc08100ea271269ac4c11a693cf62dd8d8a987b129461e4d33864a208211dc0bf1a6608ec0af4afb89462dd254fc123005e037254bca9f0302061c54b4a9f95f605f454f4f3b86423b1a79cc77b0f321e946b48796988703bc6214f37864e0b14091834e9e0f3ad400a88a69e0b121c23e804f00c20efc00480909dc30b3c01a80dc9da70c2c6f5492384360c1c4914eb78c32268c04f80cc9d27086c1878c049ac30b34770438988a2197c30c8d61071138364b689a9142201d4535496d9c1a01e4040896c9c1b25dc03b8a0e974329ac4be807b13b51ac63588ba10e711ac65d086b096a3135c0c28b509b6312844a64d9f8b36309a148c15905210a4e28382928e1b112c2c2870d1b0d308e161871a8cd719ac35944479a061cba00ec4470039028605087f294830acc05085891481138e27184e1184535c609180bd1b6118ee31d88109a431dec08d87a48c87190c3244d0784421bf266ec2c101c518261ff83fd0c11316613685df0ad9303e03f86329497130c0dc404381b6010a51fc1bf0c29273e0e889508c13177c2ce404b8c12012a45bc1bf175110861fe842b08420da400483988a27064c0af416d89ae05b427c8512916b005c03a802a86b301dc1d4835883972c1c4f381cb15a9101e04f84068cd7303c448465788be01045f345e787e626da1e5c3431796179a13cc23f04a6093c13c82d2849f28fc45a8a2b049e292a175c8af06ae22da174c2eb05d10d661ac83810cae19ac1e546958b521a520e3c9cf038d2ffe5ff8d3e977b160c74349178622245a5cfc4a519b92dc62258b9e932b125c4ca40cd88a60332562c0f51d252b062488f0489b3115475b435989b20d62546c29d1c112576248895c8137092c04d40898112018a542c3a31da521be0cc886e8b3f15bc2cf40018ba20002541c21b042a1eba4d1c0b5177923ae4758c7e871b11141c64995888a3832420c44f1081263e05c8d20920b12b448248a780a2229a4c5c4971b3d22a644588a88bc7126c68343d38bc631641e94945834a036c0d341778b9635c20bac4a1128905be0b7817516e206240c3899482eb05bc4c78ab903162b120b7c16f02ea05c40b989a282eb05bc4cb817915f505be0b7817702ea267a0b4ca8302d2262c0b78177152d2a0e5418f0702f6060c5604a83950a2a0c0c48a8c82d3059c0b68168939312ac245842f021d06ee0a884c30375271e4e489cd048a271a79ac45f006e037a699c0bf1a6520e641d858310713cce19480610221339e04f8ce69e63051416681a28c4f189c3678de89ae70b1405e84591ae533d61928cf49ce7087c7394f2f842639ca678c29519e13cb6611826308213cae12c825b082d3ca61878ec69e4f1a045fe8f258ab20c3c2f44f238b7618ea790c30f17b135ee1e88d7a930706240c189829bb712441ce8ddb0bc5307610d83071839215602f885490bf1a0442f4f1f85420d0a67bc58319ed3c760a281a69e37045c638c0bb18e13c662478c189d6b014475a4f178a9e3b525c2c5c308962e1278ac11f174d3c4e00882229d2712b40964cf78bae2f9467b495d88822572124c2491d253c462dd8f0f861e1792786c30b0d853c2e22c8410979316145e44bc788b22f1a4a9c9530d713c260278ec3806602624f6c53b13d9223e2518c228c3b152430e45a589de169232ec10900c50f3e1b68357073a223c32e83ce990b02ac6424dad8b8617945ff8cca9a5714446724c01930a05c45434a8b8642378213ac7ab17e60c6c3d642619a5633143dd87b904ea09843d48a8b0e3a17bc3d78c011b7a1eda600c3fd094a39bc3d685c917e603c45b087ab129a0bf460081390f6a0fac3d84a8b84ea2a2c4c687b6951709843d484a5151633362f787ae95171624247844b055a0c3c6fd85b5013e1a9c6738bfd0f6220bc2f485e51aa21eb42aa85b90f6a03c4666426184ea152c25285ef0f5e09845ba87ad105e1b2433c8ebb0e3a312c3db848f1d860b0416687ab065e1e4c08780a515161ec2130c5ef0f5e09d42be85990f6e098438e8dad1ce10986247857d08963b0c14a82c1059a09842da8bcf0f561e4c67386a90d5e055410b87b1171618bc28884050702063a761ccbf18e210943d88d510d761ed2608c317182109d605f87ab01761c740588429094a17bc3d7830b110a332c5ac84650f6e179413a86c8982330445ee4d2b998a34ac3dc87ab0f66112c05f8bf309221eb42e1831b12aa37ac3da83f100c21ec4614c10d090e30a2695ccc50f721ecc22584911a561eb419088e90f6a0184381843907c61554627cc4f0bd134ae3d9849108962f742e183170d9237ac31e83e707e21ed43d88061185234ac2438793021a0a940aa80b104ed162e05a802508a20a7c068c58b01a10d7e1af839682d305a457d45c58b221712687c2f31dbd33162f687ba923f02cc48f4423813e108a608c641016a089c6084c0b8b522fde11a828c978f02ac20a48839dde2fda440c45d023630e243ac5f10f5d20a605c8cc504ed1d0e2f888290e8621d43d785ed000121d63d78d1511023a7424f849b10ea1eea440c77d19f233ec17e87ab0bda1eec5d382a11aaa1eda43fc2ad11e521d63d987ad11be1eda438c0bb065e043a414c5f10f5e1d0c22e85ed1106)) (q (ReplayFast.packedGroup 6 0x1b3c610865105ca1be46ca8e8d1d1e1ff43d183ef08be01045c1880a85cb1d8c3c687770fe620bc36786510d8e319417f884b017a0c142e1811712921edc10982e5067a03a414a810d1e36015c03087fd124a202a3b1c6910ec61ddc3f9882f01de209440986cd0c4a1b1c63280ef060a170c42a82e510162e043db484b8eee1fcc18285c31d7a1cb217fc7d910961cb43bb87f305fe170c5fc86c70d9a31943128be30f1a277477586f893bb02ec2e187f30fb20bfc16e811712920cbc3db810f01d20b92425c7770fe6170c75f477793ba2a843c68ac30bde204c71187fd09261ddc4254aa18bde236c40949dd958617bc40985bd09260b743ec8aeb0f1a112c54687c90596046405d83471bd6277437c83f70ffa117c6338e5a93bb046478d89dd15412bae3ec85ef1ad2204a561c5ef10261cb418d8ed08eef39243bb8aa1901635443fe49499d6a014408b80090131241e03d8a648c870d3453a44ed9d92190c639435f900a13b43f389490fe60d7c48386f904362a843c6830f12863b1c1a18813055a05043e44aa18fe61be425680f5061a04bc73d89430d023a346ca87a31ba61ff2483c35f120e1e34511c11717e5241e4a487f3061a0d7c2258ec7128608a44098cb3094a152c3d182c700760cfc15687c916ea15f42d8850b120d0d7e4a487f30fb20c1c775835e92d72ff4776435f860e1be422582a11d121e34771805700c2202c4928df30ffa142c01e835e929320642f7878d0ef2204a44bc5411d711d7e18382290896381a1a0c213068113b6402875f0fce1cb427687f305721cde1878c5a89db1cb422685ef1026221c74b86850cf22fcc08e8c9d01e202fc1938a8f0f9208bc6e682bd1b7e1af460b82f51d5a1cdc0ac839b19a2076403384ed16e5221e4b5878c90fb153c6ab476380b21be23afc7630fb21d7c713881290f702d415389488eef0474784475f8ebe1dda43cc11d154121ce08e8f328ebf12b43ba875e8ed70d34533475f9a161d7a3b1c8050bde1d8c3f987d90e6b0a7c39a47638ebe1d8c3b584a5095a152c5ba87750afa0a8418585fc8e6b0c2c226833f0e6a3afa425c6f910870fdc5c2483f864233ca3a0cdbf00161cde193822f085a216441986bd01e202fc17a850702be0e6c66884e719411cd62328c2e8ac30a8473e4503802a3cb214bcce31ac508ee5f9823a851f0c9402f8d1c84f3117408d80bb01bd08de2558239046e359c2bc8d3c81230a3c0488737023a0b5413c806100621d04575828f052e09fc2b18e2a852f159c0d3428f80c209e43a0803111fe024a13cc0610e821cdc08e8091109609e416888730e6a15842818847051e0a5c3ca473580c221cc08e82d1119626ec1c883e317820a3c2b38847052e20fc4218735053e2884561820316510a5e168824f052e2ec46d44873800a002c049427981221cdc3a0811d04f10b6e2ae8886851f225c27e427980c202fc46585670ac638ac1f083e308f2109421b837502be0b6c14788471c621e5405785f304f2153427e484b81221cdc3a0811d00c2159c2b183e306ea057c3cd82db108d0a3e64e8bad051d211e0b4800702dd1d0639b809110961d04423811d00c2024c006856507c20e441f18479084a0dd442782db1c6202bc1278873009a3662439c86d03be1ea2423c11d011e001400381d303ca159403087930f5e331c00388cb137638ac1f0839107c60bf423c842506ea213c35a82db049e211c439474180620184049800d00c21d040df886d1b322ea41f0474190960184049850b0e6e047404888cb009a1ebc3a087b9055a0c3c5b8474190e61d04187887785722dc2425c061109615a42ad8877180600c4049804d037221b43d448779096300c03080910e6e212c2b4855d0ab621dc43d811d10f2023c0058d7490f704744658c950be521e6018809290ef212c01880610e6e047442585691c36300c2be855b0122232c04981ab034e0b5464e827f16de1204027800f10da1ebc700887706022bfc57081eb144521de43e887910ee257443d4e1b8e6e04744258091015e00c46018d7584a6093c0d3827b05a9300e0308aeb8062226600680929097024439b884b1132225e003889691330794047889690970474425808f000e15a40e9855d0f26057c16d81689097212c2b4855d1752057c006847510da1e4a425c0610125028605087248e730fc4290473780c21cda048c061022e02ec086848707be00bc048800b0ce51cde04b800301290a6e75184b2852f0a6c15582970e6d0a6e425829b0e71225e030804d0125211e19f864f18423a8c60184b5112e0fc444c4845955e2c2c0e68a069087211c42183f110892b6656c8aa68b5b15bc2d64adf82460b3c6ba4adb803213e470d4a1595d607e450a4ad995ca07045814ad794ae2ade53181c114cd2a2657a89f503a22c8251bc2330ea527ae5d483dc93c32a7456e81c115e9277e55b81c1157525ae767872c90630c6c41849659616281c0e18aec92c7258c0b9817112d5258e4b1818b13c1171e4b289df02f227aa0e5c4851ca2171a0e2c1cb038a28dc0e18a02946f2ba40e2c1d1038a278a51ac3fd1dc9261e4c38171151120c61928830946706bc18d8ad6945f070c51a8a3b048a28da213c0bd01c6109c1464a2d945a28bc56f824b15b128b65168a3304862b6a516c251048a28b27a2c7170e3d) (ReplayFast.packedGroup 6 0x3b7676e87a69dbf12745b94edd82aa1f7276ac16b133135866b089e69d9b01dc50c4d079a0e1fda75fcecd0436085c3734eb99d7e3ae2766c79b04321bc272dce5b0fed06de0df81b69d7f020403d89fe89f713ec272851e9c3338644d4807912dd3af600181aa875b27fc59e83ad16653ae64b3807f13512c7e79f896700e225ba514ca291356061c58f4a29831606244d04a15942a07b40f58a2895533ae44c2818b15513ae60bf817d13553006600817d02ce2642757ca57039e29ea430c38310c1386604080751449036e06d813287530ea43fc486189aa22d470c88609d230a140ad4889807e380428e88889ccb3a44396483780ba1fc2380c30f1cc9016e02d870100ba20da756cd550f4d3a6e6aa88089d2335543984e81860a170c15c8ecc9cfb24dc3974e6586361f7a02dc6f100b61fc272dc5830fe538ae24c8d6c8bf737942fd4cf78b7633da70dc09d107507a60f4883499ff117405d8cfe839b073452b4e178016001404c401d8b7600726f3c1b5002237dc47f886c9887001c00880dc93df27bc6214de386563a426edc11d17e513162628efa9ba3116414d4c6b88b2338a1eac32500be0f5258bcaab04822c5a538c119017631aa420c5ef0f75190e3218a708bff17fc42046438692190a56ac12317d507ee0fd8ad494e329c41a58b1a98630c8c618427d987e10a413e8e309b970e7c76a4dbb869a2fca675c39b19d536ae195811d0475227618d8321113935fe194834e9af70ca47484d058b5208d46824d759de21b22667cccf0d1d23be2ac83e900ba23ba1eac55907a935c622c8c689ad32bd40e68a9c852316ac14843c589420f1257dc59915f5164615085b6894b12942a58dcf001e3442170c59105c1359e0fc890c9acb013439f41a582a606925aac35716a9358e2a68b74867b084c19e4d61933201bc50c4d5793de11646214d4d8382070c52b800d13b113b618084ec995b12846564d3d828a251257dc54d15f51dbe05684a10edd343e68785e485c308cc17042798012004c13c4d298afa027c6b24d1d8d923c925cac2a1172a381a679c897077933ae6ee82f699d30c3c4784cdd87ce376a414c3231051334615f8cd091d70b2c475460989ce1822619c25b18651fce14d87f298e3116463840c7889e031a65cc2cd1971196e15f8e9a8c7f0ab46dd461b861e3baa1f2c3271d5904ee00f813a87630f941d845f9893611542e5cd1f03c9155e2d58cce88d33bc41b7c64d0d92006e5fc8469061617a415c8343016a114c6598f250aae07cc13b863f0c72186c32d86a710ba006c4858e7106fa134c1b740e781e2126c22a84a707fa08bc05f832d01ce172c2fc4ccf886e16a46a64293855a32a2073c0e70b560a4a663c0bd19b9330633c8c5c86cb166c1b24c83815a05d22adc0570d2114d62ad81b30a69040625485ab020131de1f785591af512d62ac84b48d2f0e7434b420982a60822073c39b01ce1332639c125174d2ec65d88df88d2f0f9434b4c71815205d211cc23905e1319e3468651178112d61f384b51c2d1a1e6608c24896b1a1c25a4c57802a0e5a621c0150d550f3e22183e5079d30f624e8c56985f0b041974c2b857e399260fc02f1807029c13c4be3987a3b746e74aa19542099a5e5c45f1d012f26053814d04c92f061878c1e976307e47774bad80c23b8a19ec33d17963c92594c15515d7056c55c408587e60212561c14505c22a866678264953f141c0af49dd860e307a204cde3081105660ac81a48bd7117409282cd0bd5248e260851b18a923b60538d608c6f28646158ad48b8b296c536817912ed06060c08a928b2f3ce4411458b8b8a165c6748b7482af018464e409b8436114c15c8307016a162c1a189231cd2192432686390cf2186413b890b1bce33ac0ab84d30c6e026a42ac55907d2215231bcdab0c6d21564768d3e8c77170c63b43479afe06aa172c0f50252000214dc855053618ec3c688190fce04641728805093216f44ee87d90be220442258a8d0f920b2c1a38deb07ea0fc437c8c710ff9277614d863b0f1a1dde08c82c506560d3a31dc5ef0c7514d61d185348c772a8437c88130c763cf43ec463b93ba204c14d85bb153e1ddc3e485f10b0a18ea54fc813064a2a7a4eec7e710260c742f889dc95430a6c2f8881110260b944028eaf15421ff43f383f11c961a043418bfd17ca2b0c62387d895870a6c09182e5100a12643bb8bc90f912a864098aa118861f62550c8130b7a0a6c1728805093235c43fe831d089e17c44a78810953f0a6c09389dd9d8e2042146c5a9051923ae0538a9e910f0fc45c247419ba239122f5c14511d50a6e2f8829a89eb0c6c2f5429b8bde204c3968811089a13d4443829b1a161f6214dc44d05ca1d043e489dd0535221e443881093bb1a1433c8a8f10252526095834e91773b1c0fb8d3e8e8302fc1948dbf045e0af475681450e820992455c485090e0bd2361cceb1a520a8a27ac4f50d8617bc45548558bde204a361c6c305ca20142488eca909704741af46c389ea17bc45d44f58fce20443ba84f5068e1b0a27ac72d05ca201424c84f50f1a212c37c83f51709212e17288051c92202c18d88e8904b027c6e546278c4e3b7a3bbc2cb17d51d8e59081cf15390b962f883a705ca20421afc32b19050bfe1a58afe85cb20141af87770fe60c14425882f0d9a))) (q (q (ReplayFast.packedGroup 6 0x2e5e249871f08962e5c6654c31903236ec16b428b8b760a2a5f0c7910e6233b43ee428b8b060a2c07540b981720c8c61a8c4693a71cec3d242998532205c5f0429993a634bc78382988c87112c5f445ff84fa17fc32187a5052a1cec15e8f748c870d3413e82dd1efe17fc58a8643057a1de438c878117eb0a8c190863d0d9232ba58acc310f21190e58a8f07069a0a543bc877f0f122f441f88c910f0d17fe58a827d1a5e3c1c2ff82c5052a190a5f0c7a70f2a1dce2258de08bff0b1439d82c505960a5414cc2990efe1e443c38f810f110a663b987cd0fba20042ff82988ee716ec3b987bd08962f823b9cbf50d9218f43b94f8187e22f4258ac27d162a1e9458a827d069a0b747bfc85b1c173b1c3d34b1584fa2c5470582bd1efe1cea361c4530d853dfe13e8b151c160af42258f791efb1acc3408bfd1bd2342c3c04f798fba1bf436187309c170a547058f758e5e1f2c3c7881508a62f82750c2190ed5382e70587190efe29bc3c84e0b8ef230c67678730962b0a5416582c5162a190e40b8642903f207c3cb4b1593a61cee3c788151d421cea4e9c44b162a274c613c7811a161e424e9c44b04be1a1433c85b513a6161470587dc84bf112c25986b308ce119461887dc84bb097412f82551902309a4bfc97902fe05f44bf473b8fb61cec3c74b158f7a1dfc70586ea848f2a8c1238b1484fb17c43ac8f7501e20ca47bc84a30b9209f27bcc2cf00720b0c14a8f790fb61cbc40a8f7b88a62a2a7bcc2cf00720b0c7bc87dd14de1c827bcc2951eef0c843214f758bde0b3c01c82c3052a3dd438c87810f1e1e442268a8a9eeb34ec2258f7519da29bc3ee4d3b8fb61cbc69d88149eeb1c845f4873084fb0bd41a6827d0eb13dce0d5851b19f905662b381590c3933f62b285670a2e1334675839b036633f27b8c14703c93dbe16580ab08b208bc663800704c93c8e2be8f229def09b477b82688b1b1134059858d17dd3bde12c8ef6897f0aec25f4f6d857a3dae117814d1d293b961de81d9077d36de0208db696eb02b41364b3b83a22c0a235c12b08d5144e0538f6901b9098e59d851316ea098c6634347829600d41a38ee49ed3001c002826c886b010421a4f598c3a14d47ac4f6788b223b2772c0a71dc92ca610c8b289ecb027c36e4e4b87e2392a63bc05d18ed3d867b080dc90e3045c4384c2980c230a27b1c219054a2992669cec705fa0d3a62acc550b3a334a7b0c00711cd3d7e08c835e9ebb0464162802f01ba002c04c4f5b869a06aa43dc87b02a616527acc149099936c61fe8db09cbf09ac72f82689cd702340994d49865a3522146c2111cd508c6118828c9eaf130c0a784818a921202795c0151e553b960a5826c98ab13242658c550ace1202708c57d013e09b23a3c6850cf20a9c434850b0e8d2e262498b889ad7116435a474f893a38422cac2a70b291d2e3a5874e90c3126c77245cd8316218229ac5cd0a6935762f88ef895b7046c6b54a879aba04c225ac4910969258e0bc8ada90ab017442a42e5866e0b922e3c9630b8d277e4ef8a8684e30a941384f55817e0f927a9c14517712416482879e87130e243424e3f85421eaa48bc311122d14f671f8b590a793d462a78051134d31a605d8c689d933b243f04f4f8536384e2dd8e129d87113468587d09923013476149178c92324448b4f4d8e6224dc3c84f4b8246321a642c0bb19090c6607783188c5f02ec79a418f854a029428880270d5e18bc0c7433f85720cfa562cac5000111ee07a847a995b15f42c18cad05351dbe2be85830ede0a6a7a4c8d90fc13b2601283f7018d0c6618c8ec88227018435d843902252e265c486b29e8f19b45de4f3d8b76170c3f5464b91de203a1a2c64b06893cce398809b0fb918ee182863a9a6f002469b49bf892e26fa708cd110ac6169a325cf330c9537163e489310f1933de6558e1c8ca7016450740c587f6125c38285830812371467b80c50d721b0433a86531c213ce667a87f09e5b013c1e04d6b88ba35aa536c77f053a1e024ebc7cd053a1f7227ac5c309e925e64bb8a6d030a294a483c979120e275a520c7cd14821cc25e6cbcd19b5387619b8f2c999f161470e436186c2333a5f4c32317d129fe1f98a7e994b38146528ea8867b0c3c19e4f3397ca38124dfc499100910262228583092e102248fccab0572247c3c846b180fa26fa345c68b0d613cb639882e50e31371624b8dc4978339ec3248bc09e132f643964efb9df60ae404d892f0fb93bee74987309ddb0f8c1f0842508f212f2775c8011e421ff276accc500021df2382c4970b0611143824a25870a180c5a8424d849a2892766c4c1098e154a59dc52903ae06e2599cae31462100c5764a25967626a41c18b329387270c5128ecc9d73070c4ff49c39d72270a766ca1900e62c0a75cc9e700f227fa512c07f00e22892600c9cb13fa100c5034abb9d7226644f3807d160528f651e8c0115752c16045865c942b15bc4ad4637942a18da514ca29160a2bd40c6899895532aa45498999030a2c1259ace19166a26626b0c1bf03712c7e58f8d609afb00944bd4b359d9a2c0a54dc08f14f5292e38a8027115d28f66008ed5152526ae5258150934f11f46be424d849a2cd41c289a6849b0dfc1c089aa8483090454d824314550906120824d1479072659e8ae503922a9a772c45519c5) (ReplayFast.packedGroup 6 0x1e5255cc2010f4a1de43bd49058be22412545c3210bca3adc364490584021e5c19085968433086437e487d91b6046436f4447905a046438f8723088e1cc2416c78f0f221dfc3a0cd030f051a26194839b19d608cc70f42018be208021f2cd951c8a2d6440088091e2e0a6a10cc6fb0dbe29bc3754201840208ec12e83e502561d0441686890e62008c10c82bb132e2be41fa887d101120b639782191ab11a2611d83e5040204ac249882d0e8202fc63b868891b3027c2a24689892621cc2268e970d0a19e476582bb0d1203ac75087e50fc20a6c7ab85570d1d21ce7658722905b04ac3a08c9d1eaa015c575844d1d2e1a3430786850cf21a045fe80230926086463b88d9010e0fd469f8a8f0aaa1f1c3e188fb0f891d0637e86fb0dbe124c3598ecb0d0a1bbc33c8f55151e1baa1f2c3e504011cee2498ce10fc239ec6d343e5847604641f2878f0f22124c359844b1d961a0c3428783171619e418988210efd0f9611d81190e7602f41f288151cf61d04340880916b220b21f2c3e5064a370c35643e584ba0c9c3bc832504322bdc15883e50f9520861588c528e771b9437e87790df50c4e12e8f6b045e0534550829a840317c4100425f82720a6a100c25f11460c4c39d8da30e42113474b868117fa09740ad8ec7057634fc1008ab88e77097c4518f3b06271cc42268f7884bf08ec08c873b0896097c613423b84ba21cc11d8313069e0cac482871a847717c4439825d10420cac1af823a90432a2c5e7825d11b60aec4104bd19a561efa46dc6ef0dca1bf446d86fa95172a2c4394bcf90e60c4c398872f09262a2c3918ce10e320d7c575c71f05622e5a545c25d17d521ce2f888730f4a21cc189871b0f4e389c3cb4a598f321e9c3cb8a8d0f2921ce52c887314d21f6a439c31304ba3d8c4394a5984ba0c4c451834f05fa0ca47638b148b2f382c3d243138be20c4c12e859706563d7c11d4335866a1fa2421c2b11bc11ab63f48ec70fd5165e2cb86ad10571e446e186fc8d5b1ab46e0878e8d5b03bc46d86270df5165e35687e90f061de43f543358f7e0ac461a43138be20cd4356825d0626165c3d287a70f2e1e645468795190a176c14d82fd0dba027c7b04313866a1ab412e83130f9e1f6c3c087dd0dda20ac634482d98e20a6a415c49308be210c3e94313854a097418986fd1dba0864575431384ba1ab419a882b054a2ca43728f870dd60c4c6428d55053520ae1528b290ddd0cd6356825d01ea0cd2411c2b1054a1ef2410c21914c91ab612e8beb103209742f8834f05fa097c35688231d8e2082356c25d103217c412f834f05fa1ab44168ec710551ab612e82a50d59097e4e9825f0d022ff42fa8de90fb91d262c18749195d12062488bce85c712446d642d789860524240418f8432063a12ec25d05ae059416182c900720b3c2f785f1052a308c2298a591bfe0b8c6ea4a598f9e2a2c3f542e38b7a17c423384930fb602d4113889d05c50b5e2f885ef05ad25fe38d89370ef5228e4bf87a485af097416b8c1114b10b5e5e88a59052a228c16b8f7f023a39246068d51102a1f2c397880d0b0a114c6364d519aa2203c18d88e91ea220226a8c4931c121f1c6a88c910f853dfe4518bd11efe20543e5872f0f1e2a3c6e386a69eff3d342498d031a5733843bf48a397a2296412e8295058a34bc45187db1efe1ef2451c2c506363e1414a88a3102a37643e548a3889634ac45188009a57112c2de8a8d1a561f0a7bfce090fb92f4612e879917a20b2c15e8f7e982305340268e0297a309743f4825d0fd63a8412e87bf14b20a5469787e117a20fc478387e294b317c46088a591f121e9416187da9f13304412e8f89058600e43e78d030bde1f727c4cc1114b209743cb8799057a1e5468185ef0f4d30467c48a5904ba3e2c3d2803918221fa27c5c5ef1f1600e47c4825d18221c343f54f8b9f1229642f7825d0f321e9c18b8ed09f1317bc52c825d1847308c16482cb0e353e1e37e86fb1c121bba611cc231f0a1cc4397871f0e462a343904f85859e1e643d387950f4a2a343cb4c23858a308a4cfc219133d29662f78a589f071e3c33187da9f031fa43e785f50f0529662f88a589eff1c8c3f58bf50f9d3dd618e83170f01376618b8dd908363782750c72314de1efa6ffc7dd0f9a30443984dbb8f7a1c7c2268c5098631fac3e7870d0f7d296652c825d18623a8437d4c358fd637fc3df4c31857a0a5461a8ea1063630c261acea10ddd296612e8a5902ca1bec3ed889d02aa08641a4815b157929661a48a59186a0b2c10c887390e61b7a61acda3064230d26d1c2190dd930d614a821918631bf43b986ea94b3097452c8a698fba37043e74a5986420d34534497f902a1f6c5fa872e92f325e44bf8973031629625c6c7950f4a1e7c5c6879c84bb17bc12e481f903e1e92563c3251aa92416373877b1b461e9a463c3250efd21ce37e8bf50dd917fe6aa87cc84bb17c412e427d8642355212ec5ff04ba09f440c872f102a1e945fa8dbb0fb509762ff832904fa30c415e815b04ba3b743ee8321158d09761a6827d0bfe30c415e8873089a3a5c342861905ba30fc7bf80b1118e0972439c81910b73cec390425d987e10a419482bd04fa384c14d825d089a16ec24982dd186a216c3738deb10e6229c6488904986b124c5fa86ed10e632443eb8d510fa5)) (q (ReplayFast.packedGroup 6 0x1b563218c9f0d37172c2f78b148ce31f0c3e2844b0b76253a321c2990106048c6b246078e46254c60a42998be20a642f788150f4a1f2c15884db1bc20c6c19287e90b961e3a26dc08308a6113c3978d2f0ffd0cd62f7860710290a66041825d0ce236ac34d85ef05322c5436a83350c86136a36ac97f0f31136e4ac84da8d3717bc14c85cb0d36165c192877a8d3717bc2e58b150d661a045fe869b0d431dfc4a3871e8d371acc342867908962082338c5ef053219c446d82de8d270b7c3108a5910462e5c225884317ea1ef2338c5ef0532172c46d8b148c870c6c19a462186360c843e742998c860a64041812304ba0d3c17e85ef0c420a6c338868981761a82338c7910ee61dfa321c083024609741a7832705fa3c1c69785ef1e7a17943668c210c861f343e18e4b0f89190e79e86430f4e25643cc464388960ac44218ce50a222002310c083024609741a782fd1e0e34bc2f78b8d0c421f343e188c30f89188622088430b1220044ae8808853303d42f7829913ae208c3ca86430f2d183e192831b0f05183638f877f126e1efa051c0a309b5172e041825d1af510c60598431191117062e087188b3f112c75b86210d0a30b45ab44db8efe3d143e544358f861b543e243e580b201743c5438d99c6172a148c22f179106962ca850b0349020e2f7808284cf114c118425f80b20c9450d423185663782100ce871c2232f20a4c2a5014a355445c40838be2020c12f881504ce1fac37e81490402097441582d7193202fc1958ecb0d9a08c414884911842133440483a107c9097e04188150dfa0524100825d0fba0e3412f8730871b020c13387eb02920804357882a84cf17c4041838d0e621bf40a4820104ba205412f82670fb9097e2298e430e8e20045a98b5904be20221c6c5f10292020c100881504ce0e320a4c5f10106052426d87310fd61f3421a825d10560cac159831b1635136e0a48435010620543f586fd089620ac5388e2308b2200414d83f70636136a0a4c4350b3e080412e8beb1c6604ac6828327017e0a4467581490c3a146c75e8f708b3f167c21a45fb9cf619b22cfc327040209745f580830b3e1f3221ac0830fba275c7bb438d8106206437f42df9bfe1faa11dc5fb037908165158aa508062aba0acc71f054e1ef2051c7bd06461dfa041c5f10105021e65786c90cf2186431e887a8107080411d814504ba021c05186fb01061fa464c831b0d9219e4102872f08a61a6c3c780bf065608c40ac8ca11d7a142c3a485b1053615f45ba42058146080411d80870df6020c3f48c990d9a18947af88910f1d020e2dd814504ba08bc615865b197615f414d809f092e1114561838d05be1b7433686710a1614dc5fe860d196a328469f801f008a07dc10280828147021c100823b04ba124c13384350d1202fc195823110e6114c74b868d0c1e1a045fe826709263b1c3498ecb1a7e1554763814504ba056410288bb01463d22349c31b0ddd1a260958cd2886b080411d808704ce124c0618f5f086a1a2443e8ccb0d022ff439d8c990f051a260a2825d0bb6321c17e829b05ae236436e426784ba08bc6158cbb0afa027c349865b0535021e100823b028a09740438689105a1fa43ed872f062e2f7405a82a71bae1b242be863d18c2099a416c689010e124c5348e2710e51a26043820104761abc7c08f83010e080411d86af09261a22357c14504ba046464282d718a91a267c08f751b59021e11d86af010e1f6c2dd872f04ba2a2a043c6af0476080412e8087069e0ca434c40878926051412e812b1c6624147a98923003e3b1c66586810d1a2ff43078d3f0aaa0c84344820518ee07dc3eb808706ea0fd42d387d48d5f1abc37d87db0b7620646c5878e8d5f206434cc44b1ef908ee416820104761bec3e586070fb61a643f486af0e5e114c4c5c2b31db11abe08c8a7108b23b8414d809f08111a6630387db0656097405f82910b0a341464e80f1103233ac30e80570e5e146c0a4845305662a3c0f281ab1bc2318c3578045003e07dc34c4607853a37643f488191ef61cba11dc82d0926262c11d8119151908ee4c5825d047620b405f84930402181c546cecb1d4125664ac8ca28c0f35c414d85bb1dc2027c303498b84ba08ec416832b040202fc1488d0501e21acc3408bfd19d6187469f851b1b5d08ee416820104ba262c11d8ab902322a3255cc4931862340c6dd4a8d892602ec5c78a8d0f7a1efc3e1844b062e0fdc7104a8d8b0a3434624829d0d821f4c6108c409317206446dcec711b60c843de48db8d661c3434287210cf22a3a416c82d0f1e1f2c2c288db0fd21a6c595872f0d8e2f9460a898b09320a6c638880691b720b43e58a8d040209745f583270b3e04aa416cab90cd7236c335882c95732a3412e8beb0256080412e8beb064e1de43bf859f828e02f455c859f006a06aa2cfc51b0b3e2fdc67e4ab982ee093c06b8f72951b080412e8a8d14db1f6c3c787cb188e0c8c5f48d3b053a1b24227863d0ffe309428e8db68ee729b43b94a8d951a1de43c04a8d89261c34225852b0efd10d628e8434847708ec37d49058dda1b7c22986b30e8f1a146da8746847708ec37646ad8fb61e3c3f48b5f0f9519ae33583250d5908ee3778a8d0dd5080610087a70be20804482823b0f4a2ae408c871b089a3a5c342867909263b2c54787991eaa) (ReplayFast.packedGroup 6 0x20cc62580bd0536141c220848f16b21a0c5c58263154105d602a80831b7e12b412f846a80ab17bc0648083095a1eec3e681750586097c39882311c6604ac2558dbd05660a6c02a800d082a2a2202ac3fd0586020c10c89e100aa074a118c0c90461097e06486fd01061eec19388190f220854031825e82eb03243e686fd01061eec3d3813d043a05d43988023055e0c4c6bc8007069a265a189c0c902ea08c65f98b1482eb020c06487bb0dfa1e9c10e87cd027a0b140ba80830562324c6bc8d57053505d604187bb0f9a1e9c09e8c43056229520a4c459029103267a780c9057a05d418e8de30462196c18942318106124c118431382ea020c3c980c9063a0af46f18f4b064e08bc6e6831304ca027c3be84bf0e390c760ba80c90926020c18e8dbf1d961eb218ec1750192124c04184ad04620af41938f6f129105d606482bd02ea378c0648175010636fc7af84931d961acc3418be5189215f434286190cbe124c37787231ada14ec3f184a1178a3b22189c5031e56323a0bac0c902ea0ea212ecf2304d905d66e6822f057a20cc2818e948193020c06481750f5a340c3d44175819205d404187790ef905d6041881904b9032624985d1010612b40648175002a0c74161831301ea0cac1a78119088e3a8422684b30d062f945b58d6d0a6e00340e283c717560f12189c31d01920c4c6b985bb19361832189c5d106250c760418175019213f40dd800d03890c4e256866a82eb020c0648435062d03262e88083064e03240ba831d0586136c1898ba9082a15a21e3c5cb0f890c760418bf3064e27bc0a884c102be0d341e34175819203c46ed84ab07fa020c0ba82c30432074c436805580aa12840d242198ace06ac30a80031bed05d60648bf3069a05d20d2cd990aea122a0bac0c91a0a20646ed832701060c740d281d310da18d400583c702e9069624985d10a6e38e46b68bc50d82069469140c9895a032410c80150b1a167c0958e01034a3a5c340868317fa2f9435085cb8b0a31222cfc219002a0c9c06482c30ba202f422c8c0b12b61aaa10cc0c9058608642c683270ba2020c2cf81d314ba21b40dc8c7b0016093c463459f895a04ac2b380310355163606482c317d5086619380c90586174405e8c0b0432032416180bd1ae1136e00a8f43078e00442cf441581060c9c30a831385e238bc18942198586116471280830432074c6388054843311642b38e390356035c004841481930864064443f9d5e1daa10cc34d0ed6124c041821913de10fc0068e970d062f946b6829983a2276210cc76b14ae073c21840c98b96020c14c8aeb0576032427e800d151103262e5829915d60aec06481858ec62bd2064cbeb0432172c14c8aeb057627842268e970d0a186424985d10106159c29484db0aa6139c41380c9152e062c0c28d78819303242c68d090efd172e56a82188b3f104420a847d09c2255a26dc4db009e074a26dc541009e06e46fb44358a6e10c210cc3270106086405e845918e2302c4f7831c886316ec5c4431d810601542e881d31bee159c71c88450c6a211c2c2879484331744256812b0532086457582bb043a299218bc1b510d90c560da8ae6862730cc6d942998e3629bc3ca425d8f5229bc38e42318f5a33843be41a5889a11243934149815239e2041c3150bde17c440a83150be205242dd80830462212c3c781a50fd239f418a85f10292020c118884b0f1e16ec0d287e9063a31d43638b8b024634bc64387ff1e0e0a6c5de8806834b0c542f8808309b608c4425878f1e6e1cbc19280b31226322433684670625052618a82310be217bc12e87db0532172c44e8caf0d9219e431e81490e5e228c0a281a482930c5414c85cb0be2020c2f7825d046222743ed811d195e1b2433c8f1b0d5e32140a487a4853317c418a878f0fb608c4041825d064632bc36486790c7a0c5c3ff80a50f4a05140d282990e5d06960d28868862f08c412e8083062a17c42f786d113a50c5618a85cb010630441184315862e020c2f786070fd61e440778231062a2cac18e86cd0862308439881231a5e321c400829b1e0e21441f88808862b0c5c2f786070f221fac118825d0fba0c5421a859f0e61181e04183170c0e048c34d460784ba0c5c5f5869b086b020c2f7823104ba0c5c69782990f4e1e443ee861310010c5e18b83a98c1e3b1a19ac4410926160c2dd8749195e17546f586c7171610141bf83a8862f124c11885f101061a6479b8f6d05361dd45ac868317160c4a14cc14518fd08c62f883170f960c5c11885f10bde2052118c2990462172c18b85f109b6262c3f44299810608c418b85f105323d74397429984620c5c2f883350fb508c62f883170532136c3c7832504610a6614c83170be21cba14cc4350532020c56f809f062e17c420486ad1ba2389221ac2990106097418b85f10bde3cdc53643178bde181c3e684930c0e020c2dd83170f7a10d43df8bd1023a30346488f51063619c221ac6070b961de43bf43178c0e190c38f844d0532020c676877f023a02443e385cb0f7e0c5c6f583eb07ce10d2303c643010617bc36a86070fd63cf439d8741023a0244606880f1ea2156466e88088e8317bc7a6473b8daa17bc303864305bd181e04186d50532181c3a0811d009a00c404c46ff889625646f082b30e45181e36a86430b0a124c19287170c0d))))) (q (q (q (ReplayFast.packedGroup 6 0x864041802103be37dc2b3800308e90c5e10c816501060cfa10cc1650246020c01082190106008421181830106008418b856702e90c5e5d486d6830705940918c43030506e604183170041060e1a78083004206e419381b503be27842b38ae70306062454941b9805e10b40ef8083037214cc2978123012e15a40da890310323604035442d8ace056c0b444238c2a074a20ac43908520e52209c1e303ca06e21e9c0831cb1092e516824b07950f162508e39082d092e128824b07890f2e51789c680ab205c02a8d32878f020c0da43c58e662bba1d4c54d00410e26249844b11b90dfe6fa8020868f0ab448741df83be21b401043138bde0c4c1a387bd0f823a24225877f017626343e4848f06fe12c43408bfd0f82025c0308f250f8d0dfe04b80610f8e0fac44487c2868f17bc169433f89fa0cee00681c4863b0b3c56f803b00222ee2189c5ed0f9507be17e808300421c8439181ef0e3d089e05a82a70a7907be5ee82270d8e06bc0f743039a7e19bc5de41e186fe26d20e2c1c503c20082179ca631a9a299a0f1c1e30eaa0082161c3a117660ef2063c44d004a0fdc6ca86850cf2197c30c80c70b690ac615985850d3d09d6220848f110a12ca10ec82903e222f207ccc790371008601087af061e03e2010c0f9004208743be811d04ea0c8407c421d864a03e2090c9a30b2a21a404f81530a160c0c06740f981f217c43dc85ef024103e601087af01f21ee4662821d088a125c6aa88dd05720adc3d4871d0f2604942864261857235520ddc29f123903e625687af00423b1c07c877d08f608a42258c5b052a0ab415b87a9068e1e4a07cc943004203e419f871c824f124466541219d8e1eea07cc11704c10336249895e80431ba409387b901f21eac01487af004204bc06687b718ce2d6207cc021024e1ee422586e901f21df40978c1b174a1a0474b884081f3049c3dc8021019a1edc5ac868d0ca21ba44ee81208043049c3dc844b01f20f2437481bb0f6612441fa8e470d021a145fe86790c320ac43d780290f562f742fa87ad0efa206461f871d0162390c2578b5d10d221742698021064213dc46842b1824e1ee437481bb0f660fd42258e470d023a3c3d682b11cf61df2158c1270f721ba45f9861b0f5506ee0dd8127066e03e425285f28377049c3dc80f90f5e00a43d582b10f6223ec66687bb0ac615946e5832103763b446aa871d054a195c3c942b1824e1ee43d786e907ee21043d780290f56112c2498e410d0a19e405286690f2600e41a785bb180d049e43a81270f5a0c146628bd90439049e093877d198a0874222849711ba1ea41878d491c7e3552093cbc10dd104863d78119019a1d1207cc7b50dd201742ac80f90f720fbc1e8885e81f31ba407c871d0ab2017466285bb02420fb43a1811b024e1df43d7831119be0a3e1798d1a824333142dd86e901f21c74090874302361df4147841d19e90486374855900ba0f4a07cc05d0ab20af43dc80f90efa0ac41e9874302421ebc541830f05720f2a15ec3ef089a0f4436242b188ca16ec6628c770f7103e62ac80f901661ee467a85bb19890abe1f78c7708ca118c6a24139804a36541fb8388819b1ee437480cd027204cc62587bb09261acc3418be5055e0ac42be8c151a921eb2158c2c10156116477b42af8f72033437481390266312c3dd86b30d022ff43d7883d0f5504e611f844b023200a409c871d0f561ecc5a98ac10f2600e43a340cd8f72112c37487a9057a1ecc72286850cf21864157811900521c743d580cd0e1a390c6c3809f0f7618443d842af8f721ba415e87b31c8a1a3432887a90f5e0b0c15887af0f66124422582af11ba1eea157c32d01e212ac1fe84a3055d0b0e3d487af055a1eac541833a857b1ba43dc813918e204ca158ce6f0f5904e608c80290e3a1eac72181390f610abe2e48d9a843b1edc10e82af174e047c37442af855e3b5443a42af8efa21d43db821d0dd2049438e87b7198a098e73380ed0d9215f430c84231769087610e877d04c6046c24d80bb1275098e38e8cc50be21ebc12fc2b9125d08c66ba883c843b21d46628e670d9218643668625043a0c4436786511d1a1e4c49880f5046202c40368cc50ba238747b387a884633684662421d862202cc490891883770a6c3d741b1836201c403c89f68363288403f89c0827b11642518d1f19c637f409e413b827626a209ec0a90946215c05e845902920b1c20982c519c6347c63885df0bda074c3d787930f721ecc3d8849107e23b5a024c3250f0900a60648029058617bc3d3876b010608443dd40298bde015406480830fd600a41958de30dfa1eec10a81b5146500a601480c900aa3d343f540298eee015406487eb005220ac0918e1715bd00a602a80c900520a6c2478ecb0fd500a602a80c90fd600a4024813d00aa03243f58de31e9904f602a80c90fd600a402487310f4e1bf404187bb043a3562024c0c908b23d2c538882a80531e9c3f580830f761f3409e82310e620abc54e80150376001c0a884fd163a2b744d0800d099e06c4011802913ea19fc024423181061eec3e687a7027a11644f782b11539086600384fd188a003410c4175869a10fa02ac5ef019201546ed8175162908660e286350b8a171c0e88a7a82eb3cdc02ac083095a01546df817508d60c9c15e822f085a373442c86bd182e) (q (ReplayFast.packedGroup 6 0x1f341668edc865f0c3c19b87eb037a0cbc4178347150a1b1c3e688011716101c5eb40f7889e16ec24c83fb177a19b45fe84730cea03dc657469b8c8a1c6234cc4390291190637986e70dfa113c28885bb19c901be03786408d2726b44cc81cf1309151e1cf85471191073653381cd13b11a260e9856b001e3b7a33bc52909be0dea338c5931de5012e4fd8b2d1546012c597466f86ea145c6af466b92ea25dc0b389728cd3117425e8003001611e473a4657837a31e463d80ad044516f625781b487830cd41e044ed8e460c0618084ed0e5e124c6d644ed89da1c641808e9317b21b7c78a872c89db0c0407784ed06a324c438f8c7d066e2b1439782e50b7a0adc7538dc709621ae4394835109321cb40568bd4804308bc0104645857232a43c846439aba31cc2f6877b0f1a1e4415b830f1aa913862708dec88332e9434086230cce2fec20c8b7e8c57116471a8f028b9f15e42e7456f8df21c441ab8712864f12ac1934135875215ba025c07f075604d4025862a80ef1c943fb8ec30fe901be03b806e8c83271404086b08adf15bc71c407194d6276c0388a1086830c3c1a0463596b21f2230ec029014501be79f89c500de27a2263c4c70742356a30ac0150781184e006881c8c1f183c00a8f2c8c1f152c00680070c1d0c5e18b87f68c1f026408f860e8c232bfc4fd81c315c1183e08e85f289ab13541c189628c1b213404a460789420e7c02786d2898b1a046654143889617f2010c143004106fe0df84c4867f06fc19f41a5837e06921c6c38d0041180e6ee8020862b06fc18a42918522008216bc2d7004117e670180208bd73d640104083810600822edce5f004117660df8d488b9706fc76645c7837e26aa2e0c1bf122914d629a80208b3f34f4010458d9e3a00822c0cd63004115fe5e4802085c30b84010457595f600822a9ccbb004115462fc80208a9f2f8c010454d985600822a4cc3d0041150e2f580208a7b3c1c0104539837e27aa283cb81004113f666b802089f33cc401044f78c3a008226dceb50041133e7148020897f06fc6cc44b1914e0082257c1bf1a8d11ae0df8bb6888f06fc27e443f9bfa008221ac1bf175510b60df8634828f051c010414d829a00820eac1d50041014e029802083af075c01041b3836600820a2c145004105460df8150836b06fc0da44238a86008220ac54f00410dee0df855283cb0794010435f8a9200820a7c14f004107760ee8020809b013401043539586008219ac55100410c9e05f8d1280a301440104323864e305a18ec3a7010d0b7e005800301b90b3e15b891084cf0c1c78f4211925224cc0e0890883df1cf415388528307259447e8c01038628c42018ae28287051415f8264827f23f460081d114922cdc2018b44826f020c07c802082272cf455381cf16050446301814281f329ec52b81cf14cd021e0908111026e17c4064872f022604fc3c780870f4a0aec0598d010ffe24f4382829a810f17c4064872f01060b2449b87e9010e1f6c1938c1719a2196c07c40878646021a09fc1370be2032408e835f0306228a09bc1370be220542f880c90e5e1f2c1908266826f17c4064872f0f96044c2f88585151e1f6c3548be5027e14dc09b878f023a303402789a6826f0c9413341138be22052088c31d095604840648083004200a409b821102220bf4194869303de0b7c37f8039054e35543df829b128219140d784a101d2069456e4111819200a4108811d02260b3c3e682df0e62203c6de8c3f02220a6c214805709420d9c35a8321124a105440042cf819200a410882cf0e1a1c7a167c11d019200a4537874d069d084639087dd14de1ef209bc029063a04742258121026e044c1a7829504221f743eb85590ede318a108c31d023a048409b834f052a00a443c815b089608441908caf0d9219e43b785b4854732bc32085948423020c01087a71dba0c841088abc826f0cd4014844b05fa0ca479e85e50d9218f409b87dd0b2a3b7416482ce826f0bf41948f3d0bca1b1c5f283350052124c09b87cf0ede305209bc2fd0896033424985e50d9218f433c86c717ca02d4153813716ba21a42ca82a30b0215fc27c80830042176429c8423083e0d4c1bd867688470d2449f433581921cc4064802910b50c76064831d0052170218ec31d1d9e3cec0148780863b0324158c02917c1060e16481828243202409085f1100d048618e85bb05621f1401485bb0562114c3ea80b517ea0c846ce879f0d9200e4090431d81921ca218ccd5510010c5e24b8e6283070d3c17e80c90bde17c4397881508a632bc36386c918ca060c3c7832b0fb60b3e05a812083070324397834f05fa020c01080b302421f6c19383190fd1048631e86190cf20a9c090412380521f2a064c123063a0322091c0c9059e048c1a7803b15be020c01083271bcd03260c185f108460a6c19a83170f4a03243828795053a1e5a18bc423066a0a6c24b83170246176c17e8cad17b5108e6388316866b17bc0c187a6862f0c5c2f881830246332414d83350bb62e3219ac3170bde0a6c0918cc90be2060c17e87a7066a1e9218bc5f10bde060c18b82cb052a020c01087a70f4a1e7c3ca84930a76112c66743178be217bc0c1812319921e9c3d2879f0d121e74014877b07e211243cb83230199086672e8568830708641628182843323ac0b2815b062e) (ReplayFast.packedGroup 6 0x126c05c8ba707fa129c07180f105d2122c08a839b07b61dc4271856881f714444c040e3837a2dbc2988d4f07c102e605c85f101c603de1cf849d06ce3b92071c0b9073e127477283550bda012c3fb87850de21fcc72d8e7b092e11143b240b9809602e43f9804b0be217b4071849b0fee1e1437880490b7601645b288bd0162106c3e880e90f82378414a814881d3126c1608148817317c42f6804b0fee038c22e85f10172012c37887850b76160c20089bf088a39ec3138b650cda11bc20e84050fde03dc1aa86b70fd9038e02585f102521bc403180799c1a000c038c07100f226f403f8a0e80f301e475940b98be2018c05c856507c502e62b2837506e210ac21b8439084a17b407480fb0ace0794001800f0016154402584a707c23bb424285330252038c14a80b90a362a7c09a81ff03ae15bc4ca86f883ff20d4563880483af075c0cf87ed06ae1fca0ebc3f30fd9067e5868b4d03e62b3a09ac8af11660bac38a88651496179a05cc0e3052a133428f88ed1cee16842bd82250f0a02e44c788a4817302e43e840fb8cee1a22074c063000e00340258b1f0de1029628e81a10fde1fb4378806f07e626a2025c0a501f603a4025806281d3082424e839f0a9228fc688404b8412029418780fb00ae17b402581250759012e07482090096159c0f285ed082604d428580a5061e03ec02b81d70b4202bc17281ff033e290410584430e91082e3a8831883ff0cdc06c88a9042e10820ebc209009603a42b38177829a0792074c4bf0a7210ac07d8a3f1ac2012c2098209014a0c3c02b84a703a617b448183ad033e049425c8a89034a0ab4074814b08e504d602582090ace04d42068f1303a504d622a849b0719012e20980fb0502012c24d84550bda2e9c2088c730a7e0234056865718f635841c680fb093617b463d8d611b1e0294187833703ae0d7c2a98e3b026a0e6c24383d7115622fc5c88287034e11d43d382930f29012e02588b7147e15a2025c4130412029418780fb00ae0cdc0d6804b03ae15a42aa8b6f0aba17b41d6808d024a07fc3228cdb0c4618c4105820f042e054c06c858d035217ac2d0817705a90eb61d6873f0c85012e1408209014a0c3c07d8057087e012c04c802f0759012e092808d087e0c3c02b804b08420a540d582b701b110867328343179a1912025c43f011a0c3c19b821701b206ac0d388c10095036638d82b901b10eb619b8099075a007c5b686448503104c1048015081a17e414081e508aa0da2206c015052f28fc0e942818826005407d8209014a0c3c19b84a7002610fc0d981e500120da4210849b18e638dc2be855307ae166c2c984f7050222ac117825701820a5c217877b01da1c6a140c33305ce0404140840c8b37121c2428337094e04d471d843d115622fc1438281034e11d44458da90f29154e1af8e51119213dc074859308e61a6c49888010c2e1cc2239c71f0efe185c3e1441381f6082422d8a851ac211cc0468b9308f236042b285630d6e005420944739256398400a856703c90bee2b288fa841303ec0528063011617b4044804d001612fc29c867304110b966e2881284f317fc3e44209866e0b9207dc0fb097e22dc1f040fb8aa617b4052820906e20cdc07d87911012200423986fd1df23a9207dc553014a0c3c104837106d617b419b8caf0d8e1b243668b8b0c4a166c13c81290d3603ec3948727177a1cb42f184d9012503ee059845305f603ea13cc33704f2000432283ac8b3702941878209087210942cd8ba704be00043c6459b818602941878caf0d9e19443638b8b0aa608241b884390972049465982930b363a4c37386f50de62ef437c8d6b0cf9166e3bf84ed0f8a1f0c239c21b08e5154e1cf80530a9111ce02c83f31439101e0a381e4841302942f6891f014a17b45bb83df08f20f8c2aa84070ac6159418784bd1a9606b42f486cb0d9e18c43288cb308e61e443c487190ef623c4092877f0dca167c10d820888e717a4367865119661b2c318894b08e613b454086fd024a1cc2276c71f024a1baa239c4730dbe3a9c38d8413011e16340d58cb502a60a54414872088e7049437382cd028a06ac00181e4880f12ec22e85ed014a0cdc13c82e585ca0eb604e871885cb0cdc04e864484f33874322827905ca1bf213cc21b0ca507fe38c87310e4e1cb43948eef1e8d036675687a2814b17b446580d903fe117408d80bb110212f45d3847908fa346417e80a516de2e6c6c0866904f2097c37c88050ffa0fcc1d640a585fa02ec08d845d19f6101c3ec88051e2223c436487c90cf2029c4768f350f4602943fe44078176097e6aa8cf10db907fe06c88cb066e07fc36f82b908a60c3c7888d551bc21b2436786f90dd619e4328849b08aa16d42be834318fa3bc475f82130dde153437641ff81b207fc49782b909d907fe06c81ff033624ba0ffc25f065e07fc497432f8716166c073425f84be24bc14a82ad05720adc38f871b0bb208bc1878f650aa5097e12f872c81b3232c37e821b061e036439882b908a60d0c73489110c9215f43f5809b17fa03c43ee8f0f065a16e417a822f0f9a38dc2c4881281b3232c37e821b08ba046c4408ba7097a2024409847908fa394468c832f19f6058c3ee82a1045636045e5862f0aca1e9c59480d90b8908ae08d8ba710262024400827904560fcc4718b27159e))) (q (q (ReplayFast.packedGroup 6 0xae422280d90fd63cf44178ce50d921b3c28586790ca239c42be8e150161036615c80d90bb2039a06cc0211a521532067cf21018b01a4187805b0bda204c3968caf0b760ae422986c70d921b3c6728be50cf219442858e051ce215f40588cb301b102c60a282bf1ed232d2034c30f00b617b419b806910261cb43ec819b195e16ec22980b505461b1c3648ce502a62f9433c86190c7a142c7028e7104e615f411285db013e033c00f81790b1a1e8a034c30f0bda01a40cd8e830bda1cc43ee84450336031432282dd01623ccc37e40b18162232c40740c5866e03b44c78919037615f41128213013e176a058c06d1a3a02d422283fb0cf2186431e841f1ce2242c5e1859506da01e62c3896280d30c3c0cd8d5480b717b4012805b100a20244df80690e520ae41878e9a80d3202422288dd0f8a160c22e806902362fc43c440698812027c0008bd70f121f5405d830b04bd016e0348ba70bda0094404805b0e52049408d86f50f120c4473389310d9e1f143288e8d0f3e0b346c6405b804a17b4404806909360ae413187891d3e016a034cba7004a1fe422785ed1012115424d80691ad6046c3c483111cce24c436487c50cf202ac7798cc70afa381c3ea4069804a1ca415c82630f12047c02dc92f0de9009602d8079004a17c4378405b80f217b42f887f700b601a42f8807901621fcc05985bb01ea03ec3f680c51e7103ee0598583092e0fec07a84530092350c3a4891306f21d92058c06900b602cc2f885bb00f2181c79c40698be201e403487f31e2a1e12034c5f100f217b43fb849d0be201e402d80691d3e1e12034c0690fd901e62f6807900b602c4073c64504262462058c05b0bda02c403c80e71196203c15c833c81cf32ac02d40b180b600942f68cab0df901e601285ed0a7a016c061849d0dfa33dc15c8453061e37846aa86eb0df2115463e823101cd016e058853d00f217c402d80250bda395c44086e50dfa0c4449886eb0b7629845ec8bed0dda1be415b80bd1ece1b9a058c5f100b600942f680b11cae22043728f2f0df902c62f8805b0bda01e439880b1023e3c5461c8f0908520bf41828b610e4502c63988f2f0e3101e601286de80b700943928e570de1009602d85f1110201e4392807901f634542f887ed004a29dc4bd83ed01621fc203cc0fb187210a42f6805b110207fc0eb8079061e29d20ebc7311d761faa03cc2fd0bda016c44080fb174e30e421481ff00f2075c68a8ba700da3bac1048d7d06010826058806683ff0b745b0832d1df501e607d807883af1f9c130872281f703ec4e18003166906c6029840681f703ec02980fb0362105430a41b1882a07920d7ca3f1bed03ee02d8103021203ea094c00d000e2aea07ec1c5001a077a07dc0fb00da019a07dc5ed01f636c422a8c831d3238da07dc39f1ca217c424e85ed01f60034005800f1dca33cc45883ff129a15e42b8826b04a61efc0d78aed15c20c3c44a40fb873e127468883bf147e03f202dc05b00da03ea07ec0151bed03ee1cf80b9152212742b18b73002a077a062c45b16fa0dc417d839901121d3a058c39f093a34da034c5bb08a2031202dc5ed00b610cc058806900b617b42f8883a816317b44078071864a156414785e880d317b402d8433101e1e441878559051e3c9202dc06d00b60c3c1f2807108ba30e403484ad195e1b2c36786310ca23aa474680b10f163484149855904361dfc1068a1f028a054c2b28944816332bc36786511d1a3aa436686250d8e2e2c2dd89310d2222f407e80ff08ce02c420d80fb0f8e1e843f287d7045e0b047b38353101503ee07f841d01fa11bc1ea405b80da17c402d807101f61fc402485bb0bca156414740fb88ba19ec61c407180da17c42f68129174e01c407d8f0119ee1fcc024831680e301b4094806900a601c2073c6ef0df21bb41b280e68353183c25841a3849e088c2d041358dd61f0449787cc822b24244a881cf126503ee24e84bf1dca003c25f849d147e0f0a052c5ed014903de40283f31159038645983f3115d029602585f10de201cc44a85a10172038408d80af014a01cc2d0804b0be2225437880e10172046c05787c10142293451d8081000625c2070c04b00e617c444a85a114f902963e080a1149a273403f8a3a80e702e425383fd093611542f680a51a96038403980bf087a155c3b88d610aa22854278853e80e7012c05c85f10936038437880a51a96115468f8ba702360ff4253874b05aa38f40398a99037a041c08480e3087a0bd42ae852c81c70f741f18109115503860528d4b08aa126c05c8d1f174e046c2f885ed07fa012c25380e301c22a640de81a5020e0424056838b11920cbc21e88ab0446164c716825b0d4611841b180090b1a03ec3cd89810a221d9c361889e81c30f8c2ae8b6f193a0382071c455093602b46cf40e181ee2e9c08d849b0be217b41fe804b094e038c45b8b6f01c203c40a2814f05b20e6c1ec80fb0d1601ca07dc7150e1e1c1c5fa86e280e706c44f28a1700e62be2071cba708aa0ff425383e3020e10f42d6838a81c322dc2b181e4814b115424d80b901ee347c5d3811b0be2012c21c843706e20dd407184850a660f5c6f28d39193a0b9c0b180a5015a03846cf84cc814b136416a80a501f61f02052c1a9014a068a07dc7ed10c2092442780fb0f35038e1ba843908aa) (ReplayFast.packedGroup 6 0x1ef400087cb0616039c082871f089a3b443e685c9110a08a42598e070922074a082c0e7009e1ef418580010f9606b419b8117175a3b8c3e380570ab23b6c79287c50d96183c0d4863104260a34106879502a600ec5dc83130be5039e08280e70e3d041602787bd00021cd43e540e7809e1ef43df8bdd0d9a30840d680e7020a12243e386cd18421b2433c80010f96013c3de83370896381c2f98bfb03a715f465887c4835b1bac02787bd0002186c3e5417988962fea082c0bb022e232c61487cb02f21f0a027c04f012300043e5404f81221f1c15786eb009e1efc64e8bf300ae022c25a87c50c1e12c407dc1af00b5013e04887c7055e1bac02783e70f8a183c25882130ab218ea027c5c3060a02443e3804f0e3e113407d404f81221f1c0d684ad01221f1c08280bf066e288c08b87bf061e043c2f985c312aa1f14027854b134d024600087cb01221bac0e987c318ce36520e9c4ad017e0cdc18781d30f922d64340868d17fa194441787bf193a2fcc03081330dd62f2c10d8cd90f29074e54281d6820b02fc19687bf020a1f0c00087cb03a61f1c542882f0d9a30845ac87c903af0ff422b868f020216a41b08c970d6d074e17e832d00021f2c3df85c31caa1b346108635065a1efc2e182fd020a1f0c00087cb1caa1b1c5f2855919ba1f141fe8457178a0c9c2be81bb0f9a124c2eb41bb86ba2f146e4840f0b1e0e8426641ad855e1baa082c001065a1efc2e182fd017e1f2c08281ad0f8e156472a86cb0d9a199c61083cd08c639320d6c7bf1cfe05e66ca87390dd61f140308f05021904163e58449065a1efc2e182fd0956041408481350f8e05e474b8b590e721f343e487c505b60ff4727839f1ab505e61968e7f0f7d04d61f580fb952a3952077cc9d1cd62fca076c4c3098d03a6160829080930c3c02440e7819221c206cc1bd03bd035624b828a819f170404140c5884614d2058cd61010502b62b984cc810b126c3c640698aba19ba02dc1d303c900060348001010a016c05680ab0ce2126c22e85031ad60994663823c815b01a40428c7300023bcc2be8ba70236016c14a82cd066e3afc74289110f0502a66fb81dc80b7016c05484990b7601a40008085174e3bcc2be849b07fa117401284a7061e338c68f8caf0d8e2f942e980ad1c0a14dc06a81e30afe012c1d28d30815b126c22e8ce310ae1264779857d18e60ff42f684a7029223b414a84e10c82329405685630aa102b63638be51a4e174a054c069010a00045d3811b18e617b43c880a90fba02f407440a9924e1bf2042c00100d217b419b80a9010a3be460f8790810b01a400080ad0bda02a401286fd010a1e4408d80bb19f61f7415080a70a1a056c79a822a810b17b405486fd00b60c4432585ed01521bf40568813000201a402d85fb0dfa111424a8e6d124e39ec14a82b70fba182c3d3822f06a62f2c0238085100102b619b85ed0152000403487eb105e1b3431280ad0dfa02c43c880ef1b2102c6034811b0002117425e847d1a3202c456d800519fd02c619b8c2e815b17b422e8ef9024a1e4425e8cbf08fa0b0443840a9800201a422e80a9023602ec1878caf17b21b24365863d0c6202b467d870301e21f6402b80b10a1a1e8a058c15504e2085c1038225035a0be2056c30f195e1b3c3288bd90fce02b462687d8815b016c24c8069000202a41878caf0d8e2f945ec87e7182a15f408d82c10a2502a6187800100d217b419b8caf0d9e19445ec878d1df21be47468cb90f450006034805b015a126405880010152160c22288dd0f7e03145f8877e818b117408d80bb19f20bf412f40a989321f243f3858511e22fc417e8cf90f190006034845d093612f424d800100b602b424c806908ba046c06280a9176a15f406783110baa14dc1c640cf99d21dfa062c5bb068a39cc156877e815302a403440b18002016c056849900d2237c18288f117b61f242be8bb5174e046c0028c050efe156c70c400180b602b4034845d018633a427686eb000231cc3bf84bd0f9202ec23e825f05fa3462056c06900b617b419b87cd055a02b437e8c731df2204c3c8849511c637ec6738800815b17b43e6830f066e0ab4034845d004a129c736821b0f220d1c08d80bb0fd612f467d8ba708ee12344098e2d1bf623dc11540698bda02c403487cd015a016c46b88131236191478a86fd08aa126c15c8453061e086c734857d1c6102c602d8499015a01a42f6833708a60ae446e830f026a09e41318f150c8902b6034805b0bda1cc4674871e80d3016c03480b10b7603140678f150e320c4473386c70d9e2f943288e0506a21c8c659871b01b202b401040d98e42066c10e8266819f0c3c0588069018a1b7c012805b019e32bc36386cf17ca19447468ea70aa214dc71540cf8dbe3bfc10f856b13cd03161878ec5016301a42f68731018a17b405887eb126e191478a821b0df902c62f68455093602c423487dc816303142f680b10f4e0ae4109821b0042153437e809f0afa3c5421d8644818b17b415c84550936246432289110fd603c418783430c9219345fe8ef10bca1f742dc80d281630cdc2f6861f0c8a3c5437e8d07061e0ae42298cd91cd219342be8619104a2ed2034c05b0bda0c3c03480c5092a033c39882b901621e9c30f864516b60b3c3f5822f1dea0cb437e82f111aa012c40740b18e62)) (q (ReplayFast.packedGroup 6 0xcac0ff8158816305d4023806307720ed41dd81230536020c0e0806517760bbc0ee88f50916002c05841c1869205d40238063076a0eec0918083038207745dd82ef1391018e0318123823217c40ba8047069a07ec0ec812304da004c6c9821e8247020c10e80af049e048c0ac41fb869a081208cc175008e04641dd83b71b26087c031411982ea046401c80a8823305d40ec80470772046404184f300ca084416188190d3a17742e74119810611f424381dd00ca02a408c82df058a0b2c11b41dd85da11aa0bac08302ea07ec02d4185830a061c0c041c980ba07720ddc54b008d031e0dd86ef004a128422b84590fc21c8c3f48e43018e1f3c15c80290fbd06ee01287e90bde06ec3f081c9084a116423d87830d76354c3f241c98a9606ec3f08367004a1fa425084db16e60ef467187e5086a0fac0e441bb88ae06ec1ae851506e5092e125879a84d705f43194267855a0acc3924263855a0a743e842618b6631bc3ae424b82aa1f42124c04d080d09060fc8a26847b2bd41228af08473001c62b42318fee396c3f789bf173108ae0f682650069089e09e85a284473ca437e420f854a1f420f6c2411b51036606c852f0a46077a0ebca45148e0eac4e541c7861e3ba20a9c2b908960c1c0a941c3919a273c49941bf84a2272a051c24b145a0f2c05181c315e6090c57e40a38496089c4fc4047838e14dc0eb822303da17bc04181bf008e048404180a9041e0eac00a80a2844b1f741538730808f0d2c02340a39602070c57140478106028c05485f1008e00a4225834d044a304c4464047900e011c37d41ed8ac607b2113c24b138e090c4f941ed83ae088c50289e303da279a112c08305e238bc11c8c3304b22dec14d80150305028e0518808844714a40e381d707a613ac26f84e7043f020c4228a010b5e0d3410ecd6913e9071e0eb8083038e14a42f7837b09d6018a107cae51d722c0a104c2090ff20fdc37a420987ea0fc437941c78106075c0e3800703ae020c04c8efc840f060c14d41d78006003404181d70bde172c0df82090ad6081c6f18064841314a4266800b09ce0792103c0830bde15ac0eb84f30422019408e834f012e002c194810b03ca239c10441d783b2020c006834d15ad022613582530069019604181df0152075c2ef8089040e172c6c783a707760ee4106808700c908360558f0a80cb022410381df0152075c2ef80830b960ed472883b91b1e159c56c85f1025601920c6c18d13050196079800312f20192079c2c91d79019603287a500060e5c4b6870b07d61c22044c1df03ae139c2ef8083042202a427985a10b3a02242b885730d3a002c2b6834905e203ca103c08303be075c2ef8211015213cc1038209041a0c740ef808309e608440eb85df0be2081c273857d0a6e0dec5d9848d041e08742ea8814843b0bf42928830841f077c0eb85df010613cc0548211040e082410684e706f62ecc205848d019215f429b802908960ac42dd85d50ba60bf435f85250cf235dc473420d810608342b5420989ce38e46c4869d037d081e04181df0be202a423e8207001608241dc8f0b02560bca106c593112d0826054856b0105081e04181df15b2159c0eb84e70ac6177c054820706f631ec090820907e20f9c11f848708fa347c0148003019610947a083dd02c211d4433420983be075c2ef808309ce0dec63d823f0152159c2f8800301e63d04191816108ea1e92103c1df03ae177c18e41c18152002c0e041d78106075c102c0a903f707ec0ffc00b04d907ee0e6803483cb09b4127803483c717bc18e41c18152020c14d800f11fa2ccc0e0820483af0d3417941cd8016093a058c8f911ca100c48040a3808e1bf2044c1bf17a500d60e985f1006900e629480b0806b081c01a81e503c6074c04185ef0112005419f81cd05e238bc68b803903ae1f2a01cc1d300720d3c0f28b690145075e78181d6839b074c01a81cd0105022601a81d301060734044803503a6020c0f180a302b608544ef81fb15fd022601a81d303be158c05481e5007223fc0448636839b0d2c1794063839a020a01ac1d30106082405185c703fe07940368063006a082e0068b1e841307fc0f281d30106028c03685ef0f96075c14b8c710ad5081e0f281e30f7e1dfc33187bc83af078c0e9829b113611040eb41ff83ca028c036812b03a6020c051821514cd07960f187cb0f7a074c2f787cd08960794249871f18a220643df41e583c61ef422681d30bde342c3e641e383a617c409181d283bb156415e41ad864a06b2051c0a303a7013c3e040a38dd6074c05141d78efe14ac3de41d3823a17c43e580c90c39028e37585f10bde03240e987cb00521d346bf80a283a70324041871f0f9a1efc3e58453010e14ec60941ad9cf61a04665846708ca343a0a9c0b506862e54324864d0c9e18e433c8619184209cc2db8e9709a6089a07fc30b068619243278bfd184237c45fc40e78afa1602048c0250ad501661ce83e7061a017c20c80ff11261074661404f8122013c3bf815300b21bac02f87c700ae245c073871f062206b434086830d0a3bbc5d88b8b0cbe15541a189bb07220f8c1f082950f8a1f0c1b5847907e20e1c34c87c8835b2d643e48607024e1f120a9c04f0efe0c446fc86811996119c2328b66820b3a5c657841b1a49039e027877f00021d5c3e5404f809e) (ReplayFast.packedGroup 6 0x147a067c5f101da059c06740ed801a00a2067c00d002200e413440c9801a17c403240a383722cf2032c14b005100e62f7802904aa04a403281c505de0bb40418a8903860734058822f00722a1c05180cf0192047425f848b094203b44fd808306421bb43ea821513d903b677f82a70eb5032601c80a3019e00a4543812900ca071417782ed016204ac04181c3038a12fc24584a1024214ec06440cf8052096c06740a3807200a412d80a3019f00545e340a380520954094806501062a241178224807300a40328259002a04fa014c5ef0052028c14d8083002a169400880390305028e04185ef006a00a414d80150146020c06481670b4206da051c011088e1d642d080830246028a014c0cf0bde07640df8029102a020c2f780351866161407641bf819e03240ec808302ce2a2468b8011006a03b412881bf03a228e20ecc0cf0106059c54480c903b200d41218011147207444e540cf8bde005409480470022128420b8c33039a033c178413f81060a6c5d1813e837f06fc07641b9967627fa094c3c7037204a419d41d993e2074457841bb8106032417f81d113f506e609481b8836f2a24076823d048a07444f84193831a07b2094c1bb008e020c0b381cd00ca07542a08567001a078c09481b70512188430841298a6e04a40c98abb0df610c437e4129800e005411c81291452093438441d580ca059c041818d045507361a580b082db152c436816c8363091c5214191856e0aec392418989821324113416d866a077a06dc5f100021bc203ac02b04aa2a240a78602805702dc08a401780ea005c06486f10002032453d8b07005601d400b802d84261bc2015c02d00562d0c2b28b071682062c0bf89ad000e2aaa016c02d00ea005c06d86f50dce1bec59e820907ce117c0208b830ded036e00b8132805b06440b68017026600b45838017031606244d680db164100b603a80170df6030c1bb83a70dce01044d68659005a2cdc300835d0c521be45a88b5915561a0c0a28b8b0dd616245694191805606445a1416d80ea00ac5a1801702da064428886f28333088c37d41918aca2d020b6c075002e06c43734159801a014c088c8b703bd01d65838b3d00fe280c0408003135900ae08889ad160e00ac03a8a2714f6005c32e81cc8057032401580170de100ae583802b16420ce45988a7b002e1974120402b960e00ac0ac819103b105660ac80170dcd05660b28111135a07845834111800e00ae0158b068217042c174823a81fb12fc6c0402b80b600ac0fb8b31160a29ea015ca2703f22c1a00cc583092e234a00bc019002e07f410c4019959a00644d681e7160d006600c8171160d006600c802b166e0054007805a80570e0459e4019803201b401586050c8e03f45a084d502da2cdc00a8aaa81fb07fc583401780da059458381d51556016c07e8b410a36003c59e8b3709ba05644d6838114f6022c5138017116a0444300865506b610040ee81990409077611f8b210c5a36e458b415983aa07ba07ec1d500b62a6c28581d503be26b40ac80fd144e005c0ea8aab02ca01b45128b3c83ab07745a0824903aa0714285815883cf07c4513808d14f5075658381eb028a07540fd803515d2079c1568b2083cf06440f341eb83ba2c1c2b488b715d207ac07e8a2683bb07745834205959a07fe2b281f31685079e0f38acc83f70034583816500da2aac0fd8b4109ae18cc0fd8b4103be016c583800301fa26b40078a27116e2cdc2e68b4283f72c1c07e81fb144d03f612480fd116e2d0c58381f3159a29ec2b4808b032a016a0fdc56503f22d0a0f7ca9b00b507860b8818b159a07f45a041dd8aca06545a181d983e62b320e6c1f7166103260b38b210bde17c40e680c900c6016c005822a839b17c42f78b07039a020c21882150df5073604182150df9032606481cd102a00a411241cd8b762e2439782b3057600d40a587a481db03b45a241c196c6074a067c0cf077d0636008800b035d061608e80b082eb08d451b4167869a02c20acc8b70ad104de3f788cf0fe504c600087f68247020c01cc039027d046600a8394822b083c3cd40fb82fa059c4c940f381e626cc5a38383169503ce07989b1070a2d22079c38103c103b658581d1140d02c6076800d016103b605880ed0232020a076c0b101062adc0068a568163020c5288083007202b653d829914cd0196031800d008e018c0418065045a004400a8039040d0196008857304b6177c6c280150789018e04180fb00c615cc05680b101da0d3c0ec8b1300c903b62ef82571c7502c609b80ad80c60d2c1a680ad008e020c2b5808f0bde02c4349811d0be2297404181b9030a0152058c1ab0a362e745d781b90cb62ee2056c0630ae6020c05681df10d6045407682ef05da35841d080b081db02b40dc40b18986122c07684a10b3902b603180830bbe0eec1dc80ad177613cc10880b10d3a0b0c64540b197760194041834d13c2040c0018567023a020c18a8f5b031a2cd437340ad810602b40ee80f100c902b61dc83bb00c6139c2ef834d0696020c29280ad0ace17c42a38d351b1e18241068131045e02c403289e115b22b9c08e800301e6063437381ef07de1e8208cc1d901f102c65dd82ef0d39018e0ba804700c61284058803902e902c6054800b07f1018e08c81750106048c03180b1069e07340ec806513c2)))) (q (q (q (ReplayFast.packedGroup 6 0x52400c892b008604fc2f684a7015235845cd835f016600e405280990126049425d806f1c72363c5d7813b115501be0128e3706d204d201cc0190166052423c8483008602a45cd8025125604fc6b0804b0bda158c014853700721414037815b03560a54039845506d21fcc079835701a901ce03984bc80df0dd41f184850906034c11780b91156026425d806e816711d40d3805880e70dd41f184a70a1210f40ad81070182150c05c406f80220dd408483330b56040414385088073052423c84a7008602a45cd8025003224ac09f8d610bda158c27b8233115602cc25e813b0126036c039806f06d200e4079413b802204ea059c4bb0166069c65a81628073004423c84a7097a00e409dc10902a616a41994039802202a4025892b0052009404980db0172046c64e87f30072058c1ab813b034e218a0a9c01109060f5c0ab8109087a01641998287034d052600c892b00520094728814909ee054c2b88e3706d209320a9c019125600a404180110ac605241ee842b087210947288043003224ac01484a701522e6c0ab8059034e06ac716827b04fe0afc17a803501e205840798013009206c2079c0a9009624ac01480f302a505861aa824c82af05940af847482a726e44b4899d136e2624288850f181d03ce054804b125600a40a980f30a22143c1c28b0d14122ac403d863281e7004449580290152012c0a98a0b15662c3c5a7807b02fa07cc06d805915a2232c0d588c103ee03ca0a9c38107062c445068ab500f613741354149804a00644958043027e17b41bd84e9024504fe0148529010602a209ac5ed006a02bc0d1825304f61d4a059c97900b1010e00c892b0052003c12640198006001c05983a90032036c01280a90096010c5d38cef014a00a40048537000a1fcc62c829514fe0352021c0a90096158c05983a90032036c00f8537004a12ec25c800500121ad435b80a5017200a462c811b052a010c0cb82bf0fe600e406a8357033d035600880d5116500e6008802907e600e43b488c5114104ce00381ae816702cc27581ae816717b4012837b0a52001c0544019800e00442f68563119614dc01280a9009602cc0468ba7013a386c677878d03d200a4221801881670044054804b0bda232c04a839105b60f8c25d8125097200a41b5844f00621ad402c815f0fe605a428883fb052a03540598e0e825700443fb40b38f2202cc3b641298022075c3b4412780220664378403d807a00a2091c24d02430e5c0144041808200a208ec44907d604d46ef84b681a703c406940f780220272076c1450355039e008819b01cd035e0d580d703c9039e3e882a70e49033e00887f08197004402c824b031d020e00a824c8053020c00080830022032c01487e110020c1441786cf0ca207043f0882f0d9a30843ff8ebb0e4e312c5ac87fc819700a43ff849318321f82038c30f019101a6187821b1dcd00a601480f500d100a63c387ff00521bcc187861b0436250c76383430fa620041568141009d01a601487ff0f0e06b437940298ffe01c4014806881930ae41148943068639c410980e680d300443ff878706223b1c4008e890fa6027448b847b1966016416380690192015c045890d0bee1a0409387f88193004401d860d07be002c6b7406980220c4448b8cb300b201a4763880108f20e7c1d187f90b1612440e98ccb055a1a045d8805480532eb40308c9d08961c9c3e98153061e342c1148213100239c413a857d00521ff2038c7ff0ff601c407a80c91002032c76d87f881971724658860f035215f40b680cb0fa632745f9808b097e17da065c75f0ffd01c63fd878700bf017c03840c980021fec3c380c90ffe1c9c7938cd481931ffc24980bb01921f4c60c8ec70fc20bf469c8a2300cd03263ff844b1e1902de008813280b303243d280b70ef601640d686e680b3004406480b70ef6032c3d1805908f5032e06580b70ef6032442487a480b3032c05b877b01921e94067879f092201643d084c51bf23bbc5d88c5f00ae155402a879707c20a5405e84790291033e06580b70ef6033c3408df900be181c3d040cf81921e940658eab0f3a11242908e9707d61e9c3d083410a0d02de065830f01921e940678797016e3b1c30d81c716e21e9c37382130a160ea40d4879f0922332c34080e192d615a2067c01101921e9406580cf0e360c3c15c89430686084c75f81a90f3e12444748dad0f42055c3cc40cf8022032c18780c90f4a03844a180cf0f32288c0a08ebf170e1e52067c0cb01921e947658e6f091e033a070c0cb061e03242cb40cf8f46312c02740cb80221e6a064c01100021e6a058cb0313320e0458040878006001c02d408380221fb2032c0110b9217ca031c0110be5015618889170685011e00887ee80730044070858301ed00a62518580802307340088047010e02c40dd81670be204a406780630052019401c82f1190217bc0418055000e32dc6b0842d18f205bc065890280cb17c40318065010f003403140118bde0e9c043801080c7075402d80c902ce018c0058264819f061400840c9806a020c0b38063032603240f64011810600440b3806304560634064c00b00b500462f88129010617bc0e680cf1866004407884ae8023032406784ef0be204a40e685ef18663204003801101da059c0588015025608342138d6f1a6a207c0b0816f08fe) (ReplayFast.packedGroup 6 0x1fcc024858916b208a42d886810a160382069c13d00c5017e02f80ce8127024c01340c980b602e605683a88163021c00b40ad802e021c04280ac80fb25dc5d0807d13a902b62a581af0ad602b40588085035e02e4042805a817302b4058c08f002d02b605680a3001a03e2056ca3f05e5028e0568a3f14a1024602383f5015d0216003801681030fdc1f9880680eb04ac038c00100c501be092802680371134183829f0bfa250c5b8801b09a61b2436686190c7a308442e8595096e0e144b1406b88be00a2033c44b088a2042027ca6712f6062c53c401780d6003c00b85670245005e00b802700d62cd4027856b02b223ec033404f80d600a4027801700de009c0358081001a1a4a037c06b001e02c2027c00d0225005e035801700de15a428e804e80df0444006806a802f01ac007802900d6013c00b8123016215940e7806f002e073c014807107022cfc089819503e62b2a038cb39154a06540f98ac880df26140ca806f011625ea035c06b005202e4048801700e2028c058838103a227f2035c09100b602e409184e5010a071404980c90a3a1d8404c8151038a016c6b081b500d6132c08181090bb201d42de40c9916e03f205cc0910167005402d40a58a2a00a2048c567147e02a400a8122810b2aec0134071933207444b3406f932226bc101896e809f003402c804f011e021440d808b00e228f4554806f0aca1404141886f002e076c142809112de07d44d2409182fa2a9c5098909155a0e3c1ac8aa4810b013c0458059011e01c451e8aa900de15942808283002e24d44998b0313322864584835916023a441c74071801a159c554406f80de01c40c0899880e3061c0bd898480df268454e817d15e9013e02c8a67009e00342b3804a809f299c02c804f0ad229e40b98e5d14bd013e02c800d03fa2c62025ca5702fe29e201cc6a5005100b61b88028804f036c093813b0df6112c0138039061e00b436f80b70eae0324372848d17e612cc44286ec805b04ec18786fb0896009c62586f9091e013c3768e8905421b9402580f10dee2e7c03781c704522dc4098802d1c0e142c16681450afa035a037c0bb014e143479a80590052082476b404f82761bec62586f9091e0c3c01385c901a61b940808b591286220c65386810d061a142ac805917fa2ec45c5865f0dee374c2f28055094a00a4104847118761bd201cc02702761bec02780390dbe36f437c84a300e100e609d804f055a1bec01c8c93027a1be201cc13b009e0ab402586f7004e1bec3768e890dca03c45cf80390dea00a410488e309021be42be84a30c55012e09d86fb0896009c2e48edb1e4a1bd43648cc1196100e609d86fb0dda013c156844b179604c407f40278276009c0278e6f0ddd009e377813b0df6009c78c86f8804f04ec6258ebb0dbd00760558cc68033009c00e80190006016a013c019003a016c01c8027116e013400e80390aba009c05285650166058c65a8e5c807301bc013801d010a029405c80f7007217b40258029150a0dc422d8e6117ce2e4c28c8c97037a004c2a2817501c5012e01385ed00de012c3f98019004a04ac4df85831a82024207bc027010a02e4037804b003211e423e849f07ba360421c80290972043c17e812b089e1fcc6a087488123365c1ab8046810b024425c809108f2360424f848d119601bc013804b0032009407b8085025a04a46a08d9681230064013801d012212fc026805a81230f741f08425097a022c02d406f803a00642f1805a804f007400c81de803b001c006801d0972026400e84b9000e01bc014800d08f2394400c80db038a02940568145029e016428f8511004d01be00e801508f20dc422d8d810aca0e4a00ec00d003900e608d8e9c803b00640e2801d01220534052401d812200e400e8019004a15a42f68555026e022c09281c5009605340a3806e826f232c5d38b9301ee00a43c4879106061e32048c01d0032003409b85688073184c01c801d003215a40488137916e0712048c09100710046008813682a70044118402d802200b20a5c011032101d600880748057004401541498022099a09fc01104c5045600881148277004437840ef802203ba09ac011106d01de008807680930044024413180223afa097c0110e0104b600881e88253004441c411980222efa083c01105a50406008812e81e7004409640d580220b42060c0110fbd02be00887f4814300443e8409d80221c92041c011066101ce00887848087004416c4039828e007401c837108b600541c940398c2600a400e80070072144402c403981b600a402c8027804e267a00ec039003a010c06d80730342082a039c4e50a3e13ec27f83e28087007401c84e505b6147c0d08898803b1594008801d01b600340218073097a3a742128d4b1ac206f405c80a517e60514003868b05b2241a039c043003a00e425380b9014a040c03984bf029901ce2728e5107ba147c21581a50289010e00680190389007600888cb0bda00740458e9d013a1a6c3c2401d803217b401c8015038a012c0218007013212ec0928ce3002200d401281310fe60284057801d025101be008803510c222a409887f301422f7a021c14b120635840a6403986e2116c5c9856507c600e40468118807315941b883dd00322a1464b8b93001a07146f280b9014a08cc07140198ace006449580290106)) (q (ReplayFast.packedGroup 6 0x1c60a6807300be02ba003c007002e023c038805b024a02a2038c085000f001c2858071023e04bc093808301ea00947378c1916e200d475184910572312c39440f5825e049c0a385c31e1e00d436781450ca232cc02c4083825e01c409380070a16020c0918e810e5d020e003856700b6023c097807101ea045c04180fb00b213e409d803482470094097850b024621dc39441238922306208fc06300e3047c00c807081f7266c07d898680e317b403840f5800e0134280815f032a03d206cc04707ce033a003c00701b2023c02d81370151001e00a80070245049e012813881b3048c00a80d90846049c0a740d981b215a20a7c123002a003c054414d823e02ba0a3ce6f015d050669686a682770094737831b0273011c17180ae81eb0b742fc401d81ea0072029c053003904de16e8b9a81b30b7406c40ef81de0072010c0210039046e08d801c818b031400e412f85ba04ba098cd05003904a6094801c825b04b400e412785ba06f2092c2dd08d504660a0801c822733e400e4111993a0072087c5c9003903c6078801c82170bd400e4103846a007207cc22f0039020e16e808281870cb400e4031805e00c4061805880d3030c079806900b103b60d9801c81cb012c00b40dd8f1e1f6c069cbf3003903462c281491645031e057870d0141017e00c805e818703cc006407180e2017c03940c1806a0ab405780d300e50246023809107d2006406740b39d463062053c0b900c501961d285270389014e03282f4804b0094029806280db01b453b4053815a014c08880b3024901fe04c8a7680830b34020407d81fe010602080ec80f700fc07f80ec80df01340bb404b807e012a034c03f004d01760aa87da80ab018404b404f81fe15a2025c059001b012c0278055001a01744b08977004e01fc4be405d809e012c02a800d00ba296c4e8807b004d01760b8804f00960154006807d004d0156335805502d605c452940558096293c52d404f800e2c64025c16503fa299c0258007009d014608780090051007602a87e900a21efc00e8dbd0fce04c425180b9015a0304155806900ba0c3c6a982d702861f942be81cb0bc1014600e80550fd2113402880751d2e1a045fe8f110181014600e80c10572015406887cf00d20afc3f4844d015a0514064805109661a1433c800b18ba049a028c069015a0514064805d00aa1fa400e8491091e1f8c3f380c700a216644478355027101a602a87e901ca016202ec0c100aa1fa400e805d0fca0c3c0e48edb0ab21f8c2f486cd18422d6466a87e700ea040c034405d805a017406080550fd20074187806f0fc6169c2aa85e90d9a30845ac8cd50fce01d40818dce80df015c060801d00aa1fa422680c3092212cc3408df90f06018404c821b07ea29aa02ec0c1003a01543f4844d00ba1f9401683e307be15541cf830f0fc61244627405d80aa030400e87e90186017401980170126014476d87e280bb026402e83ef142101a605680510249015600080c0803b1c8c00e87e900aa04bc01280190fc623bc3f2401d8e4601bc00b84ad00aa030406887cf014e04bc07280691d8e016414a82ad00ea1efc00e81450fce2d64340868317fa198406484a51e1e06ac02287e308da2d5407f40a780aa0abc3f2406f80de1f9c02a80c1025e01a476382ad00ea312c3df406f80aa03040378b590d021a0c3428bfd171619e443f8e130f7e01d416080ad01ca0abc78780590fca16e4020814501f208043f1406f895a01bc3e7409f805a0f8a037c0d10181015602a80a7005e01bc06080d10f9e015400e87e70582005c3f48cc701ba01ac08b8b590f061a0c3468b8b0ca2329c02c8145026e080402887e280ab01bc06087bf00aa1f9c5bc87e880ab030403780d10f9e027c1638059042e0a543df87e907fa116402a878309560464097838900ea128c63584ab018201bc06887cf058e016410b87e908960a5401780b90dc2044c4cd80d91be6379408583e10fc903960608217025e250c66c409f8f7e01bc06080d10f9e1fa4017813b00b20aa410b809f0fce11646c1811700aa1e0a04fc0c1042e0aa403780d10f9e02f43f4802f028e0374072809f00d614441304147818201bc3f4811716b21e0c496868c827704ec0178017028d04ee0178017009a04de01780170bf1007622c801c80df01bc74e849f026301c4060410187e229da06fc06b007a037a068c26f0fd20a843108c5a80470ad41838c1d02aa1a1c14f80b50046088406840b7805a0f7a036c06d0201026603680b6804f02640134095812a009a04bc097004d00ce0198026807f00fc013403d807a009a028c051004d022e0458026806300c4013411f823e009a030c061004d01360268026811f023c0134117822e009a017c02f004d02360468026823b156408e412d815a15d2095c1891b1d04a605682e0824f02b427e4125815a0f0208dc0ad0b01044e056837e822302b419a4029873200a2087c393005104261ca802882070d740144033806600a207fc51d005100fe01f802881fb14640144037806e00a207cc0ad0a9d03de056806281eb121424383a505ed03a622e85ed04be01d201dc03b004d03862dd80e081c70fa460440e18bda01d206dc5d100c5035e0698063189602b43f985f5091e028467080e90181034e06985f50141034e031803501a602b41d4844b01ea) (ReplayFast.packedGroup 6 0x940058001000a201c001800707d22034016802300b203fc028400b800a0004001821b00d6026439789191ca6026c06e400780020014003880d005a352c001806d0956086c49c807f00d602ec028843d01fe03f4052869500b2057402e8abe800f00940028001061e201c4778002800b00940028737056e01641568035052a0c3c7638075015a02e40a2805b001623840598020800b009439b82b700b20ab401a82a1052a000c07387d507ea3914341866117162f940038145000a08043ec8c4b0156097403a4007800602b41d98074800b03fc02040038006003c0188007004e005c0264003804a003400788070006015c002800700c2203418785590bd21b2c333869700760394026400f80020012006c025003600744018005061e001c006811d00b200fc07f8027001e048200ec02500360014001805700c21e241878df90d022d64082880500ea128c056869100ce1c5c096811b018a1f54394812b1929000e00380950006025a00dc007003e001400d801d061e015c2488007001a29dc02c83f1005a00fc07f8029199600f403586811bf21c6200ec01b003a1244002878b005e015c6fc84c4805f001c00fc1010071006e003801b020200cc017401b803e00742488005000e0c3c00d803d0e5602ec00580de807b12b4003844d001a12cc02c868117fa17a42aa80a7009d00e6003804b012d006e1f8801a803f1244003801f01a6221c003803a803f009400e801f00c200141878065000e1f5c01c803b8096009a01cc6d90db612ac24883f108921ce47698e211bde0334341868508da16e42df80f100ea198433c8a35015a202c1ab859109a20eba00fc0070129007676d8005800a00f200dc00714ed00160128005003a02bc0238007001a29dc02c83f1007603fc0168038800b0094023801d015e124402980a1000e0274002807317de1a043428ba50c32217400f809700ae006a01ec01d015e001c02a4005803a02bc0038055000a000c017401d80a6028400385ed174e01d43f9801d01ce09f200ec02500a6001c2f68075174e1fcc4df8019019e001402280470762007401a803d180601246aa8153052a01f408a401d804a1114023813f11ae37546f0809d05fa00260898048800b00940238053000e001401a80090bda00645d38027012a01d406787f30b42007c02b83cf007e00f406a80d080130094002803500a6011c00380270012031c03a4009806a02e40648009027e19fc0ce8106800b001c0518005028a0164003800c800b014c0038027012a001400c8061015e007401e8068800b00940038005012a015c013801f00b603240238053019e017c5d387f30ada0f3c01f803d0085017e057805580c629da002c007000a009a029c025000e011c02980d3017e04bc02a80af0bda00645d38075019e26fc3f980e919321b1c3648be50cf22dac64684f501d600d414a814b00f6016202ac025008e12445c2806307e201840868487016d014e0128073008e014c057849119961a045fe894701ae0272029c05f00e500be02a800780a60134003401d804a015c02380a10e721a045d286650d2e033c030807300370c7c7584007804a001c017801b003a024c02380a10922332c2fa868100e62ff4030883f019d001e0378007005e006c00e84ad012601c408c80f301ae01ca038c02500ae011c03a84b51d8e033c030804880df001c00d803500de15f42c2858900ea1fcc251811a80df009400d801d008e1244256844b09661a1433c80350b6a052408b80c0805f021c05c808d000e006c00e84ad005e03cc088807680c7009406c40538162005c04781328037007400d811700923b1c03a80ad017201bc029801d0036045c0248ec700ea08a4003803514e621fc0a1857d0236128c3ec8e890f19014e012801d0036045c0248ec700ea08a4031803510fe014c09e880480c7006c00e811700923b1c03a80b9015a01ba029c01b022e012400e844b092212cc3408bfd0bd21554763807501720ab46a08b708037007403180e700a6006c248873907e21a0461b8bfd0a160c3c00e8ec70bd201e403a4063804a014c003801d095a03cc078811101de030c02b806101ee018c401830f0239018e248873907e23b5c340868500b219945fe86790d2e1cac787830f0572242c2dc8b250a16133c085405380e200740298edb00370094394801b0fa9014e03883c9000e007425680f301e2044407780c3011603dc031808300b6014c00a855f014a0482041c0b91d15014e2b4805b09ca02940298103099901c6012801d095a03cc225800700e2044403088030e56124425986810d0a2ff433c830f195e242c2f480750a1601e62aa80b90ad101c600e80710fae006c3954071803a12b407980e7000e0184016809f07be155423c807100ea046c2be830f028501c65ff86b2803b01c4000801c80c703b421181c4803b01c400e878f00c61f6c033c3090542158441481f103e63694758406380c60074079800700ce0b0407c80ad0afd019e00e80f30f1e01c401a82ad061a2a0403a813d1022019c47985890d4e05046b38e68803b01c408b872f0572114c0038063061e00743ed80b5010600d4096881107f60dbc33c86190c7a107c5ae859110ba09dc1be807881070c3c31f401d804a001c08781170e5e03c42558807022204640618061006a007446b8a351021))) (q (q (ReplayFast.packedGroup 3 0xc03680510a1603fc07e80a5186e133414a8131005500160128001008e000c03f85ed00ea006442a80ce800300940008003000a020410d8b02800b00940028001100e000c00383e9101a00b40058051001a00dc01280050002201c001800707d220340168d4b01fa0294266800b07fe12a4006800f0fb6249c3c780bb087a15dc2d68109002a004c044400f804a00340058001000a201c001800707d220340168d4b095202f400780fd014a1a5476084cc801f00940008005100e000c00383e9101a002c0168050801b0004002800304361cbc00689190f1d003600080050e5e00343ed80030132086c72980d2801b) (ReplayFast.packedGroup 2 0x940008019015e001c22480470922000c0368005170a036c03a80ad0172031400580a10642032c6f785550ad2142c28d8517186e133414a829d025200d2005c0250002006405780470e721a0c5c5813d0232004401a4007804a00640008047015e12445c28019005a352c012800500d6000402380af0922)) (q (ReplayFast.packedGroup 1 0x40488002800b009400080470006001400380cf026a15641e88681001205e40574009804a0004023800301c6199c36580e11caa0bf418d8008800f) (ReplayFast.packedGroup 0 0x5004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25975 : (runProg 6 (evenMask 217) (s25975,get4 s25975 0) p25975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h66 h78 h87 h88 h94 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s25975 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5163 u14 14) u78 78),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u23 Z1166 23),(R (R Z7004 u30 30) u94 94),(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2155,Z3352⟩,⟨⟨Z372,Z5475,Z372,Z372⟩,⟨Z1392,(R (R Z7386 u16 16) u104 104),Z1392,Z1392⟩,(R u109 Z2321 109),Z3758⟩,⟨⟨(R Z750 u47 47),(R Z6286 u16 16),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1574 23),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2605 113),Z4774⟩,⟨⟨Z1003,Z6779,Z1003,Z1003⟩,Z1850,(R u60 Z2957 60),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨Z146,Z5203,Z146,Z146⟩,⟨Z1218,(R Z7131 u104 104),Z1218,Z1218⟩,(R u107 Z2226 107),Z3463⟩,⟨⟨Z475,Z5664,Z475,Z475⟩,⟨(R u60 Z1420 60),Z7451,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2360 109),Z3830⟩,⟨⟨Z813,Z6372,Z813,Z813⟩,⟨(R u63 (R u23 Z1590 23) 63),(R (R Z7737 u30 30) u94 94),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u49 Z2682 49),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z1031,(R (R Z6839 u30 30) u94 94),Z1031,Z1031⟩,(R u109 Z1924 109),(R Z2995 u124 124),(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨Z187,Z5342,Z187,Z187⟩,⟨Z1309,Z7255,Z1309,Z1309⟩,(R u43 Z2243 43),Z3579⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z5984 u88 88),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1442,(R Z7507 u88 88),Z1442,Z1442⟩,(R u113 Z2506 113),Z3878⟩,⟨⟨(R Z906 u2 2),(R (R Z6534 u30 30) u94 94),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7787 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u120 Z2763 120),Z4953⟩,⟨⟨Z1096,Z6891,Z1096,Z1096⟩,(R Z1992 u104 104),(R u63 (R u45 Z3119 45) 63),(R (R Z5117 u14 14) u78 78)⟩⟩,⟨⟨⟨Z335,Z5371,Z335,Z335⟩,⟨Z1349,(R (R Z7320 u16 16) u88 88),Z1349,Z1349⟩,(R u45 Z2298 45),Z3672⟩,⟨⟨Z614,Z6152,Z614,Z614⟩,⟨(R Z1488 u30 30),(R (R Z7597 u30 30) u94 94),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2550 113),Z4738⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6715 u16 16),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1771,(R u120 Z2867 120),Z5000⟩,⟨⟨(R (R Z1145 u88 88) u94 94),Z6954,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R Z2046 u104 104),(R Z3209 u94 94),(R (R Z5139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5170 u14 14) u78 78),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u23 Z1170 23),(R Z7016 u104 104),(R u23 Z1170 23),(R u23 Z1170 23)⟩,Z2178,Z3378⟩,⟨⟨Z380,Z5592,Z380,Z380⟩,⟨Z1407,Z7403,Z1407,Z1407⟩,(R u109 Z2327 109),Z3762⟩,⟨⟨Z758,(R (R Z6314 u30 30) u94 94),Z758,Z758⟩,⟨Z1578,(R (R (R Z7657 u30 30) u88 88) u94 94),Z1578,Z1578⟩,Z2626,Z4790⟩,⟨⟨Z1007,Z6786,Z1007,Z1007⟩,Z1859,(R u60 Z2962 60),(R (R Z5065 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z5213,Z161,Z161⟩,⟨Z1275,(R (R Z7142 u30 30) u94 94),Z1275,Z1275⟩,(R u107 Z2230 107),Z3489⟩,⟨⟨(R u66 Z500 66),Z5691,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1424,(R (R Z7456 u30 30) u94 94),Z1424,Z1424⟩,(R u109 (R u107 Z2419 107) 109),Z3859⟩,⟨⟨(R Z824 u78 78),(R (R Z6414 u30 30) u94 94),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1601,(R Z7756 u104 104),Z1601,Z1601⟩,(R u113 Z2714 113),(R (R Z4913 u14 14) u78 78)⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z6850 u30 30) u94 94) u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1955,(R u107 Z3041 107),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u14 14),Z5350,(R (R Z269 u2 2) u14 14),(R (R Z269 u2 2) u14 14)⟩,⟨Z1316,(R (R Z7261 u30 30) u94 94),Z1316,Z1316⟩,(R u43 Z2247 43),Z3614⟩,⟨⟨(R Z586 u16 16),Z6012,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1450,(R (R Z7532 u30 30) u94 94),Z1450,Z1450⟩,(R u113 Z2512 113),Z3883⟩,⟨⟨Z922,(R (R Z6572 u30 30) u94 94),Z922,Z922⟩,⟨(R u128 Z1658 128),Z7798,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u120 Z2773 120),Z4964⟩,⟨⟨Z1102,Z6907,Z1102,Z1102⟩,Z1996,(R u109 Z3141 109),(R (R Z5121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u87 87),Z5384,(R (R Z350 u69 69) u87 87),(R (R Z350 u69 69) u87 87)⟩,⟨(R Z1356 u94 94),(R (R Z7335 u16 16) u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2307 45),Z3688⟩,⟨⟨Z618,(R (R Z6200 u30 30) u94 94),Z618,Z618⟩,⟨Z1506,(R (R Z7601 u30 30) u94 94),Z1506,Z1506⟩,(R u113 Z2554 113),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨Z991,Z6724,Z991,Z991⟩,(R Z1778 u97 97),(R u120 (R (R Z2889 u88 88) u104 104) 120),Z5013⟩,⟨⟨(R u23 Z1150 23),(R (R Z6976 u88 88) u104 104),(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z2053,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R Z5143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z5178 u14 14) u78 78),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u23 Z1202 23),(R (R Z7062 u16 16) u104 104),(R u23 Z1202 23),(R u23 Z1202 23)⟩,Z2203,Z3412⟩,⟨⟨(R Z401 u104 104),Z5609,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1411,(R Z7424 u88 88),Z1411,Z1411⟩,(R u45 Z2331 45),Z3767⟩,⟨⟨Z774,(R Z6328 u104 104),Z774,Z774⟩,⟨(R u63 Z1582 63),(R (R Z7673 u88 88) u104 104),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u60 Z2648 60),Z4859⟩,⟨⟨Z1017,(R (R Z6797 u30 30) u94 94),Z1017,Z1017⟩,Z1877,Z2979,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5263,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1284,(R (R Z7218 u30 30) u94 94),Z1284,Z1284⟩,(R u107 Z2235 107),Z3540⟩,⟨⟨Z512,Z5762,Z512,Z512⟩,⟨(R u60 Z1428 60),(R Z7468 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2457 u16 16) u47 47),Z3863⟩,⟨⟨Z828,(R Z6456 u88 88),Z828,Z828⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z7772 u30 30) u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2725 113),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨Z1050,Z6856,Z1050,Z1050⟩,Z1965,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,Z5357,Z289,Z289⟩,⟨Z1323,(R Z7294 u16 16),Z1323,Z1323⟩,(R u43 Z2251 43),Z3619⟩,⟨⟨(R Z590 u16 16),(R Z6108 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1460,Z7547,Z1460,Z1460⟩,(R u49 Z2523 49),Z4113⟩,⟨⟨(R Z931 u81 81),(R (R Z6586 u30 30) u94 94),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u49 (R u1 Z1688 1) 49),Z2780,Z4982⟩,⟨⟨Z1111,(R Z6918 u16 16),Z1111,Z1111⟩,(R Z2020 u47 47),Z3158,(R (R Z5128 u14 14) u78 78)⟩⟩,⟨⟨⟨Z356,Z5434,Z356,Z356⟩,⟨(R Z1382 u59 59),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u45 Z2311 45),Z3712⟩,⟨⟨(R u109 Z660 109),(R (R Z6248 u16 16) u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),(R (R (R Z7634 u30 30) u88 88) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2558 113),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z995,Z6762,Z995,Z995⟩,(R u107 Z1815 107),(R u113 Z2924 113),Z5027⟩,⟨⟨(R u23 Z1154 23),(R (R Z6983 u30 30) u94 94),(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2060,(R u128 (R u120 Z3310 120) 128),(R (R Z5150 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5197,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1207 23),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u43 Z2212 43),Z3434⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5626,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1415,Z7434,Z1415,Z1415⟩,(R u45 Z2337 45),Z3799⟩,⟨⟨Z809,Z6352,Z809,Z809⟩,⟨(R u23 Z1586 23),(R (R Z7703 u30 30) u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u120 Z2666 120),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z1024,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1024,Z1024⟩,(R Z1888 u104 104),Z2991,(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5271,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u107 Z2239 107),Z3572⟩,⟨⟨(R u43 Z531 43),Z5802,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1432 60),(R Z7502 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u128 Z2477 128),Z3873⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6470 u88 88) u104 104),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,(R (R Z7779 u30 30) u94 94),Z1630,Z1630⟩,Z2743,Z4942⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u87 87),Z6864,(R (R (R Z1091 u69 69) u81 81) u87 87),(R (R (R Z1091 u69 69) u81 81) u87 87)⟩,Z1988,Z3105,(R (R Z5097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u23 Z308 23),Z5365,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1341,(R Z7302 u16 16),Z1341,Z1341⟩,(R u107 Z2272 107),Z3641⟩,⟨⟨Z605,Z6132,Z605,Z605⟩,⟨(R Z1464 u124 124),Z7578,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2528 49),(R (R Z4161 u14 14) u78 78)⟩,⟨⟨Z971,Z6612,Z971,Z971⟩,(R Z1754 u2 2),(R u63 (R u23 Z2807 23) 63),Z4986⟩,⟨⟨Z1131,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1131,Z1131⟩,Z2038,(R (R Z3182 u30 30) u64 64),(R (R Z5132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z363,Z5456,Z363,Z363⟩,⟨Z1387,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1387,Z1387⟩,(R u109 Z2315 109),Z3719⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z6266 u16 16),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1517 u94 94),(R (R Z7646 u88 88) u104 104),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2579 49),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z999,(R Z6769 u16 16),Z999,Z999⟩,Z1840,(R u113 Z2937 113),Z5049⟩,⟨⟨(R u23 Z1158 23),Z6999,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R Z2072 u56 56),Z3324,(R (R Z5157 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z5165 u14 14) u78 78),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u23 Z1167 23),(R (R Z7005 u30 30) u94 94),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2175,Z3357⟩,⟨⟨(R Z374 u16 16),Z5479,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1394,(R Z7399 u88 88),Z1394,Z1394⟩,(R u109 Z2322 109),Z3759⟩,⟨⟨Z752,Z6296,Z752,Z752⟩,⟨Z1575,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z1575,Z1575⟩,(R u113 Z2614 113),Z4787⟩,⟨⟨Z1004,(R Z6781 u88 88),Z1004,Z1004⟩,Z1853,(R u60 Z2958 60),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z5206,Z158,Z158⟩,⟨(R Z1227 u56 56),(R (R Z7137 u30 30) u94 94),(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u107 Z2227 107),Z3464⟩,⟨⟨(R (R Z480 u2 2) u14 14),Z5666,(R (R Z480 u2 2) u14 14),(R (R Z480 u2 2) u14 14)⟩,⟨Z1421,(R (R Z7453 u30 30) u94 94),Z1421,Z1421⟩,(R u109 Z2361 109),Z3848⟩,⟨⟨Z820,Z6384,Z820,Z820⟩,⟨(R u63 Z1591 63),(R (R Z7739 u30 30) u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2708 113),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),Z6843,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z1930 109),(R Z2996 u124 124),(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5343,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1310,(R (R Z7257 u30 30) u94 94),Z1310,Z1310⟩,(R u43 Z2244 43),Z3589⟩,⟨⟨Z565,Z5992,Z565,Z565⟩,⟨Z1444,(R Z7525 u104 104),Z1444,Z1444⟩,(R u113 Z2507 113),Z3880⟩,⟨⟨(R Z907 u2 2),(R (R Z6536 u30 30) u94 94),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7791 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u120 Z2764 120),Z4957⟩,⟨⟨Z1098,(R (R Z6892 u30 30) u94 94),Z1098,Z1098⟩,(R Z1993 u104 104),(R u63 (R u45 Z3121 45) 63),(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u87 87),Z5374,(R (R (R Z347 u67 67) u69 69) u87 87),(R (R (R Z347 u67 67) u69 69) u87 87)⟩,⟨Z1353,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1353,Z1353⟩,(R u45 Z2299 45),Z3675⟩,⟨⟨Z615,Z6160,Z615,Z615⟩,⟨(R Z1489 u30 30),(R (R Z7598 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2551 113),Z4741⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u87 87),Z6717,(R (R (R Z988 u67 67) u81 81) u87 87),(R (R (R Z988 u67 67) u81 81) u87 87)⟩,(R u66 Z1772 66),(R u128 (R u120 Z2868 120) 128),Z5006⟩,⟨⟨(R Z1146 u94 94),(R (R Z6962 u30 30) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2047 u104 104),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R Z5140 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z5172 u14 14) u78 78),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u23 Z1172 23),Z7017,(R u23 Z1172 23),(R u23 Z1172 23)⟩,Z2200,Z3392⟩,⟨⟨Z381,Z5593,Z381,Z381⟩,⟨Z1408,(R Z7405 u104 104),Z1408,Z1408⟩,(R u109 Z2328 109),Z3763⟩,⟨⟨Z764,(R (R Z6316 u30 30) u94 94),Z764,Z764⟩,⟨(R u63 Z1579 63),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u63 Z1579 63),(R u63 Z1579 63)⟩,Z2628,Z4792⟩,⟨⟨Z1008,Z6788,Z1008,Z1008⟩,Z1862,Z2965,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5253,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1276,(R (R Z7193 u30 30) u94 94),Z1276,Z1276⟩,(R u107 Z2232 107),Z3495⟩,⟨⟨Z501,Z5741,Z501,Z501⟩,⟨Z1425,(R (R Z7457 u30 30) u94 94),Z1425,Z1425⟩,(R u109 (R u107 Z2421 107) 109),Z3860⟩,⟨⟨(R Z825 u78 78),(R (R Z6416 u30 30) u94 94),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1604,Z7761,Z1604,Z1604⟩,(R u113 Z2718 113),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6851 u30 30) u94 94),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1956,(R u107 Z3045 107),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u14 14),Z5353,(R (R Z273 u2 2) u14 14),(R (R Z273 u2 2) u14 14)⟩,⟨Z1317,(R (R Z7263 u30 30) u94 94),Z1317,Z1317⟩,(R u60 (R u43 Z2248 43) 60),Z3615⟩,⟨⟨(R Z587 u16 16),(R Z6040 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1451,(R (R (R Z7533 u30 30) u94 94) u104 104),Z1451,Z1451⟩,(R u113 Z2515 113),Z3884⟩,⟨⟨(R u66 Z923 66),(R (R Z6576 u30 30) u94 94),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u128 Z1661 128),(R Z7803 u104 104),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u120 Z2774 120),Z4979⟩,⟨⟨Z1105,(R (R Z6908 u30 30) u94 94),Z1105,Z1105⟩,Z2006,(R u109 Z3150 109),(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z5401,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨(R Z1358 u94 94),(R (R (R Z7337 u16 16) u88 88) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2308 45),Z3691⟩,⟨⟨(R u45 Z631 45),(R Z6236 u16 16),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,(R (R Z7602 u30 30) u94 94),Z1507,Z1507⟩,(R u113 Z2555 113),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨Z992,Z6726,Z992,Z992⟩,Z1784,(R u49 Z2902 49),Z5015⟩,⟨⟨(R u23 Z1151 23),(R Z6977 u88 88),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2054,(R u63 (R (R Z3237 u47 47) u59 59) 63),(R (R Z5146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z5181 u14 14) u78 78),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u23 Z1203 23),(R (R Z7073 u30 30) u94 94),(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2204,Z3417⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5611,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1412,(R (R (R Z7425 u30 30) u88 88) u94 94),Z1412,Z1412⟩,(R u45 Z2332 45),Z3771⟩,⟨⟨Z775,Z6332,Z775,Z775⟩,⟨(R u23 Z1583 23),(R (R Z7688 u30 30) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R Z2651 u56 56),Z4860⟩,⟨⟨Z1018,Z6798,Z1018,Z1018⟩,(R Z1884 u104 104),Z2982,(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5268,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1287,Z7225,Z1287,Z1287⟩,(R u107 Z2236 107),Z3546⟩,⟨⟨(R u43 Z519 43),Z5766,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1429 60),Z7469,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨⟨(R Z829 u78 78),(R (R (R Z6458 u30 30) u88 88) u94 94),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z7776 u30 30) u94 94) u104 104),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2726 113),Z4924⟩,⟨⟨Z1077,(R Z6857 u104 104),Z1077,Z1077⟩,Z1967,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z5094 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5358,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1327,(R (R Z7295 u16 16) u88 88),Z1327,Z1327⟩,(R u60 (R u43 Z2252 43) 60),Z3620⟩,⟨⟨(R Z591 u16 16),Z6116,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1461 u124 124),(R Z7552 u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2524 49),Z4115⟩,⟨⟨Z936,(R (R Z6588 u30 30) u94 94),Z936,Z936⟩,(R u49 (R u1 Z1694 1) 49),Z2785,Z4983⟩,⟨⟨Z1114,(R Z6919 u16 16),Z1114,Z1114⟩,(R Z2021 u47 47),(R Z3179 u64 64),(R (R Z5129 u14 14) u78 78)⟩⟩,⟨⟨⟨Z357,Z5438,Z357,Z357⟩,⟨(R Z1383 u59 59),(R Z7354 u16 16),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R (R u45 Z2312 45) u47 47),Z3713⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z6256 u16 16),(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨(R Z1514 u94 94),(R Z7641 u88 88),(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2575,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z996,(R Z6764 u16 16),Z996,Z996⟩,(R u107 Z1818 107),(R u113 Z2928 113),Z5040⟩,⟨⟨(R u23 Z1155 23),Z6990,(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2062,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z5151 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5198,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1209 23),(R Z7110 u88 88),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u43 Z2214 43),Z3437⟩,⟨⟨(R u1 Z414 1),Z5641,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R (R Z7435 u30 30) u94 94),Z1416,Z1416⟩,(R u109 Z2356 109),Z3800⟩,⟨⟨Z810,(R Z6356 u88 88),Z810,Z810⟩,⟨(R u63 (R u23 Z1587 23) 63),(R (R Z7733 u30 30) u94 94),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u120 Z2667 120),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨Z1025,(R Z6821 u88 88),Z1025,Z1025⟩,(R Z1889 u104 104),Z2992,(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨Z184,Z5275,Z184,Z184⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z7236 u88 88),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u107 Z2240 107),Z3574⟩,⟨⟨(R u107 Z545 107),Z5855,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1433 60),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u128 Z2480 128),Z3874⟩,⟨⟨Z883,(R Z6476 u88 88),Z883,Z883⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7782 u30 30) u94 94) u104 104),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2754,Z4945⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6869 u104 104),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z1989,(R u63 (R u45 Z3108 45) 63),(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨Z309,Z5366,Z309,Z309⟩,⟨Z1342,(R (R Z7308 u16 16) u88 88),Z1342,Z1342⟩,(R u107 Z2273 107),Z3649⟩,⟨⟨Z608,(R (R Z6136 u30 30) u94 94),Z608,Z608⟩,⟨(R Z1465 u124 124),Z7586,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2531 49),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u87 87),Z6620,(R (R (R Z983 u67 67) u81 81) u87 87),(R (R (R Z983 u67 67) u81 81) u87 87)⟩,(R Z1755 u2 2),(R u120 Z2816 120),Z4989⟩,⟨⟨Z1140,(R (R Z6926 u16 16) u104 104),Z1140,Z1140⟩,Z2041,(R (R Z3184 u30 30) u64 64),(R (R Z5133 u14 14) u78 78)⟩⟩,⟨⟨⟨Z365,Z5458,Z365,Z365⟩,⟨Z1388,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1388,Z1388⟩,(R u109 Z2316 109),Z3722⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z6269 u16 16) u104 104),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1518,(R Z7647 u88 88),Z1518,Z1518⟩,(R u113 Z2602 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z1000,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1000,Z1000⟩,Z1843,Z2942,(R (R Z5057 u14 14) u78 78)⟩,⟨⟨(R u23 Z1159 23),(R (R Z7001 u30 30) u94 94),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3326,(R (R Z5158 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z5166 u14 14) u78 78),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u23 Z1168 23),(R (R Z7006 u30 30) u94 94),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2176,Z3359⟩,⟨⟨(R Z377 u16 16),Z5494,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1395,Z7401,Z1395,Z1395⟩,(R u109 Z2325 109),Z3760⟩,⟨⟨Z753,(R Z6304 u88 88),Z753,Z753⟩,⟨(R u63 Z1576 63),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2616 113),Z4788⟩,⟨⟨Z1005,(R (R Z6784 u30 30) u94 94),Z1005,Z1005⟩,Z1856,(R u60 Z2959 60),(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z5210,Z159,Z159⟩,⟨Z1254,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1254,Z1254⟩,(R u107 Z2228 107),Z3465⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z5670,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,⟨(R u60 Z1422 60),(R (R Z7454 u30 30) u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2363 109),Z3854⟩,⟨⟨Z821,Z6392,Z821,Z821⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z7742 u104 104),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2712 113),(R (R Z4911 u14 14) u78 78)⟩,⟨⟨(R Z1037 u88 88),(R (R Z6848 u30 30) u94 94),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z1939 u69 69) u97 97),Z2997,(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z5344,Z247,Z247⟩,⟨Z1311,(R (R Z7258 u30 30) u94 94),Z1311,Z1311⟩,(R u60 (R u43 Z2245 43) 60),Z3591⟩,⟨⟨Z568,(R (R Z5996 u30 30) u94 94),Z568,Z568⟩,⟨Z1445,Z7526,Z1445,Z1445⟩,(R u113 Z2508 113),Z3881⟩,⟨⟨Z920,Z6552,Z920,Z920⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7792 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u120 Z2771 120),Z4960⟩,⟨⟨Z1099,(R Z6895 u104 104),Z1099,Z1099⟩,Z1994,(R u109 Z3137 109),(R (R Z5119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5380,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1354 u94 94),(R (R Z7333 u16 16) u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2300 45),Z3680⟩,⟨⟨Z616,(R Z6170 u16 16),Z616,Z616⟩,⟨(R Z1490 u30 30),(R (R (R Z7599 u30 30) u94 94) u104 104),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2552 113),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z989,(R Z6719 u88 88),Z989,Z989⟩,Z1774,(R u128 (R u120 Z2871 120) 128),Z5010⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z6972 u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2050,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R Z5141 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z5173 u14 14) u78 78),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u23 Z1173 23),(R Z7022 u104 104),(R u23 Z1173 23),(R u23 Z1173 23)⟩,Z2201,Z3395⟩,⟨⟨Z384,Z5596,Z384,Z384⟩,⟨Z1409,Z7406,Z1409,Z1409⟩,Z2329,Z3764⟩,⟨⟨Z772,Z6320,Z772,Z772⟩,⟨(R u23 Z1580 23),(R (R Z7667 u88 88) u104 104),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u60 Z2636 60),Z4797⟩,⟨⟨Z1009,(R Z6794 u88 88),Z1009,Z1009⟩,Z1863,Z2971,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u2 2),Z5256,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨Z1279,Z7216,Z1279,Z1279⟩,(R u107 Z2233 107),Z3496⟩,⟨⟨(R u66 Z505 66),Z5755,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u60 Z1426 60),(R (R Z7458 u30 30) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2435,Z3861⟩,⟨⟨(R Z826 u78 78),Z6420,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,(R (R Z7769 u30 30) u94 94),Z1610,Z1610⟩,(R u113 Z2719 113),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z6852 u30 30) u94 94),Z1042,Z1042⟩,Z1962,(R (R Z3047 u124 124) u127 127),(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5355,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1321,(R Z7281 u104 104),Z1321,Z1321⟩,(R u43 Z2249 43),Z3616⟩,⟨⟨(R Z588 u16 16),(R (R Z6066 u30 30) u94 94),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1453,(R (R Z7535 u30 30) u94 94),Z1453,Z1453⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3885⟩,⟨⟨(R u66 Z926 66),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u128 Z1670 128),(R Z7820 u104 104),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u120 Z2775 120),Z4980⟩,⟨⟨Z1107,Z6915,Z1107,Z1107⟩,(R Z2017 u47 47),(R u109 Z3151 109),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨Z353,Z5406,Z353,Z353⟩,⟨(R Z1359 u94 94),(R (R Z7338 u16 16) u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2309 45),Z3707⟩,⟨⟨(R u45 Z633 45),(R Z6240 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1509,(R (R Z7603 u30 30) u94 94),Z1509,Z1509⟩,(R u113 Z2556 113),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z993,(R Z6732 u16 16),Z993,Z993⟩,(R u43 Z1789 43),(R u49 Z2911 49),Z5019⟩,⟨⟨(R u23 Z1152 23),(R Z6978 u88 88),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2056,(R u128 (R u120 Z3304 120) 128),(R (R Z5148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z5185 u14 14) u78 78),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u23 Z1204 23),(R (R Z7098 u30 30) u94 94),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2205,Z3418⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5615,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1413,(R Z7426 u88 88),Z1413,Z1413⟩,(R u45 Z2334 45),Z3774⟩,⟨⟨Z776,Z6340,Z776,Z776⟩,⟨Z1584,(R (R Z7697 u30 30) u94 94),Z1584,Z1584⟩,(R u120 Z2660 120),Z4866⟩,⟨⟨Z1019,Z6801,Z1019,Z1019⟩,(R Z1885 u104 104),Z2989,(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5269,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1293,(R Z7227 u88 88),Z1293,Z1293⟩,(R u107 Z2237 107),Z3559⟩,⟨⟨(R u43 Z522 43),Z5774,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1430,(R Z7474 u104 104),Z1430,Z1430⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7777 u30 30) u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,Z2731,Z4939⟩,⟨⟨(R (R (R Z1089 u69 69) u81 81) u87 87),Z6858,(R (R (R Z1089 u69 69) u81 81) u87 87),(R (R (R Z1089 u69 69) u81 81) u87 87)⟩,Z1979,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z5361,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1335,(R Z7297 u16 16),Z1335,Z1335⟩,(R u107 Z2269 107),Z3633⟩,⟨⟨Z597,Z6120,Z597,Z597⟩,⟨(R Z1462 u124 124),(R (R (R Z7569 u30 30) u88 88) u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2525 49),(R (R Z4125 u14 14) u78 78)⟩,⟨⟨(R u23 Z941 23),(R (R Z6592 u30 30) u94 94),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1731,Z2787,Z4984⟩,⟨⟨Z1127,(R (R Z6920 u16 16) u88 88),Z1127,Z1127⟩,(R Z2022 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z5130 u14 14) u78 78)⟩⟩,⟨⟨⟨Z359,Z5445,Z359,Z359⟩,⟨(R Z1384 u59 59),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R u109 Z2313 109),Z3716⟩,⟨⟨Z724,(R (R (R Z6260 u16 16) u30 30) u94 94),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (R (R Z7643 u30 30) u88 88) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2576 49),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨Z997,(R Z6765 u16 16),Z997,Z997⟩,(R u107 Z1827 107),(R u113 Z2930 113),Z5042⟩,⟨⟨(R u23 Z1156 23),(R (R Z6992 u30 30) u94 94),(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2064,Z3317,(R (R Z5152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5200,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1213,(R (R Z7112 u88 88) u104 104),Z1213,Z1213⟩,(R u43 Z2223 43),Z3439⟩,⟨⟨(R u1 Z420 1),Z5658,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1417 60),(R (R Z7444 u30 30) u94 94),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2357 109),Z3810⟩,⟨⟨Z811,Z6364,Z811,Z811⟩,⟨(R u63 Z1588 63),(R (R Z7734 u30 30) u94 94),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u120 Z2673 120),(R (R Z4906 u14 14) u78 78)⟩,⟨⟨Z1029,(R Z6822 u88 88),Z1029,Z1029⟩,(R u45 Z1892 45),(R Z2993 u124 124),(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,Z5296,Z185,Z185⟩,⟨(R (R Z1306 u73 73) u81 81),(R (R Z7239 u30 30) u94 94),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u107 Z2241 107),Z3575⟩,⟨⟨(R u107 Z548 107),Z5972,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1440,(R Z7504 u88 88),Z1440,Z1440⟩,(R Z2483 u104 104),Z3875⟩,⟨⟨Z894,(R Z6484 u88 88),Z894,Z894⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z7783 u30 30) u94 94) u104 104),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R Z2756 u56 56),Z4947⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u87 87),(R Z6885 u16 16),(R (R (R Z1094 u69 69) u81 81) u87 87),(R (R (R Z1094 u69 69) u81 81) u87 87)⟩,(R Z1990 u104 104),(R u45 Z3115 45),(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u23 Z310 23),Z5367,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1347,(R Z7310 u16 16),Z1347,Z1347⟩,(R u107 Z2275 107),Z3652⟩,⟨⟨Z612,Z6140,Z612,Z612⟩,⟨Z1466,(R (R Z7588 u30 30) u94 94),Z1466,Z1466⟩,(R u49 Z2532 49),Z4445⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z6648,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z1768,(R u120 Z2819 120),Z4992⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R Z6937 u30 30) u94 94),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R Z2043 u104 104),(R u128 Z3186 128),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z366,Z5459,Z366,Z366⟩,⟨Z1389,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1389,Z1389⟩,(R u109 Z2317 109),Z3733⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z6276 u16 16),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1572,(R Z7650 u88 88),Z1572,Z1572⟩,(R u113 Z2603 113),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1001,(R (R Z6773 u16 16) u104 104),Z1001,Z1001⟩,Z1847,Z2946,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R u23 Z1163 23),(R (R Z7002 u30 30) u94 94),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3328,(R (R Z5159 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z5167 u14 14) u78 78),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u23 Z1169 23),(R (R Z7007 u30 30) u94 94),(R u23 Z1169 23),(R u23 Z1169 23)⟩,Z2177,Z3375⟩,⟨⟨(R Z378 u16 16),Z5588,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,(R (R Z7402 u30 30) u94 94),Z1403,Z1403⟩,(R u109 Z2326 109),Z3761⟩,⟨⟨Z755,Z6312,Z755,Z755⟩,⟨(R u23 Z1577 23),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2617 113),Z4789⟩,⟨⟨Z1006,Z6785,Z1006,Z1006⟩,Z1858,(R u60 Z2960 60),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z5211,Z160,Z160⟩,⟨Z1255,(R (R Z7141 u30 30) u94 94),Z1255,Z1255⟩,(R u107 Z2229 107),Z3467⟩,⟨⟨(R u66 Z499 66),Z5678,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u60 Z1423 60),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u107 Z2409 107) 109),Z3858⟩,⟨⟨Z822,(R Z6404 u88 88),Z822,Z822⟩,⟨Z1599,(R Z7748 u104 104),Z1599,Z1599⟩,(R u113 Z2713 113),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),(R (R Z6849 u30 30) u94 94),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1943,(R Z2998 u124 124),(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨Z263,Z5347,Z263,Z263⟩,⟨Z1315,(R (R (R Z7259 u30 30) u94 94) u104 104),Z1315,Z1315⟩,(R u43 Z2246 43),Z3613⟩,⟨⟨Z573,Z6004,Z573,Z573⟩,⟨Z1447,(R (R Z7531 u30 30) u94 94),Z1447,Z1447⟩,(R u113 Z2511 113),Z3882⟩,⟨⟨(R u66 Z921 66),Z6560,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1657,(R Z7797 u104 104),Z1657,Z1657⟩,(R u120 Z2772 120),Z4961⟩,⟨⟨Z1101,Z6906,Z1101,Z1101⟩,(R Z1995 u104 104),(R u109 Z3139 109),(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z5383,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R Z1355 u94 94),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2301 45),Z3684⟩,⟨⟨Z617,Z6176,Z617,Z617⟩,⟨Z1503,(R (R Z7600 u30 30) u94 94),Z1503,Z1503⟩,(R u113 Z2553 113),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z990,(R (R Z6722 u30 30) u94 94),Z990,Z990⟩,(R u66 Z1775 66),(R u128 (R u120 Z2877 120) 128),Z5012⟩,⟨⟨(R u23 Z1149 23),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2051,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z5142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z5176 u14 14) u78 78),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u23 Z1174 23),(R (R Z7056 u16 16) u88 88),(R u23 Z1174 23),(R u23 Z1174 23)⟩,Z2202,Z3399⟩,⟨⟨Z390,Z5608,Z390,Z390⟩,⟨Z1410,(R (R Z7414 u30 30) u94 94),Z1410,Z1410⟩,(R u45 Z2330 45),Z3765⟩,⟨⟨Z773,Z6324,Z773,Z773⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z7668 u88 88),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R u60 Z2642 60),Z4839⟩,⟨⟨Z1014,Z6796,Z1014,Z1014⟩,Z1866,Z2978,(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z178 66),Z5258,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1281,Z7217,Z1281,Z1281⟩,(R u107 Z2234 107),Z3512⟩,⟨⟨(R (R Z508 u73 73) u78 78),Z5759,(R (R Z508 u73 73) u78 78),(R (R Z508 u73 73) u78 78)⟩,⟨Z1427,(R (R Z7459 u30 30) u94 94),Z1427,Z1427⟩,(R (R Z2456 u47 47) u64 64),Z3862⟩,⟨⟨(R Z827 u78 78),Z6440,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z7770 u30 30) u94 94) u104 104),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2720 113),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R u23 Z1044 23),(R (R Z6853 u30 30) u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1964,(R u60 Z3067 60),(R (R Z5092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5356,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1322,(R Z7293 u16 16),Z1322,Z1322⟩,(R u60 (R u43 Z2250 43) 60),Z3618⟩,⟨⟨Z589,(R (R Z6068 u30 30) u94 94),Z589,Z589⟩,⟨Z1456,(R Z7546 u104 104),Z1456,Z1456⟩,Z2522,Z3886⟩,⟨⟨Z927,(R (R Z6584 u30 30) u94 94),Z927,Z927⟩,⟨(R (R Z1672 u88 88) u94 94),Z7824,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u120 Z2776 120),Z4981⟩,⟨⟨Z1108,(R Z6917 u16 16),Z1108,Z1108⟩,(R Z2018 u47 47),(R Z3153 u127 127),(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨Z354,Z5410,Z354,Z354⟩,⟨Z1360,(R (R Z7347 u16 16) u104 104),Z1360,Z1360⟩,(R u45 Z2310 45),Z3708⟩,⟨⟨(R u45 Z634 45),(R Z6244 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z7633 u88 88),Z1510,Z1510⟩,(R u113 Z2557 113),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z994,(R (R Z6739 u30 30) u94 94),Z994,Z994⟩,Z1807,(R u113 Z2921 113),Z5024⟩,⟨⟨(R u23 Z1153 23),Z6982,(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2058,(R u128 (R u120 Z3305 120) 128),(R (R Z5149 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1206 23),(R Z7108 u88 88),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2206,Z3432⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5619,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1414,(R Z7429 u88 88),Z1414,Z1414⟩,(R u45 Z2335 45),Z3794⟩,⟨⟨Z808,Z6344,Z808,Z808⟩,⟨(R u63 Z1585 63),(R (R Z7701 u30 30) u94 94),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u120 Z2661 120),Z4881⟩,⟨⟨Z1023,(R Z6819 u88 88),Z1023,Z1023⟩,(R Z1886 u104 104),Z2990,(R (R Z5076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5270,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z7228 u88 88),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u107 Z2238 107),Z3561⟩,⟨⟨(R u43 Z525 43),Z5777,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1431 60),(R (R Z7492 u30 30) u94 94),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6464 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R (R Z7778 u30 30) u94 94),Z1625,Z1625⟩,Z2734,Z4940⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R Z6863 u104 104),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z1986,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨Z300,Z5363,Z300,Z300⟩,⟨Z1337,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1337,Z1337⟩,(R u107 Z2270 107),Z3635⟩,⟨⟨Z602,(R Z6124 u88 88),Z602,Z602⟩,⟨(R Z1463 u124 124),(R Z7570 u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2526 49),(R (R Z4127 u14 14) u78 78)⟩,⟨⟨(R u23 Z954 23),(R (R Z6596 u30 30) u94 94),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1742,(R u63 (R u23 Z2805 23) 63),Z4985⟩,⟨⟨Z1128,(R Z6922 u16 16),Z1128,Z1128⟩,Z2035,(R (R Z3181 u30 30) u64 64),(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨Z360,Z5455,Z360,Z360⟩,⟨(R Z1385 u59 59),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u109 Z2314 109),Z3718⟩,⟨⟨Z736,(R Z6264 u16 16),Z736,Z736⟩,⟨(R Z1516 u94 94),(R Z7644 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2578 49),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z998,(R (R Z6767 u16 16) u88 88),Z998,Z998⟩,Z1837,(R u113 Z2934 113),Z5045⟩,⟨⟨(R u23 Z1157 23),(R Z6995 u104 104),(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2067,Z3323,(R (R Z5155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5201,Z141,Z141⟩,⟨Z1215,(R Z7115 u88 88),Z1215,Z1215⟩,(R (R (R u43 Z2225 43) u47 47) u59 59),Z3460⟩,⟨⟨Z459,Z5663,Z459,Z459⟩,⟨Z1419,Z7448,Z1419,Z1419⟩,(R u109 Z2358 109),Z3823⟩,⟨⟨Z812,(R (R Z6368 u30 30) u94 94),Z812,Z812⟩,⟨(R u23 Z1589 23),(R (R Z7736 u30 30) u94 94),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R Z2678 u124 124),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z1030,(R Z6824 u88 88),Z1030,Z1030⟩,(R u109 Z1918 109),(R Z2994 u124 124),(R (R Z5080 u14 14) u78 78)⟩⟩,⟨⟨⟨Z186,Z5340,Z186,Z186⟩,⟨Z1307,(R (R Z7248 u30 30) u94 94),Z1307,Z1307⟩,Z2242,Z3578⟩,⟨⟨(R u107 Z557 107),Z5976,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1441,(R (R Z7506 u88 88) u104 104),Z1441,Z1441⟩,(R u49 Z2505 49),Z3876⟩,⟨⟨(R Z904 u2 2),(R (R Z6533 u30 30) u94 94),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z7784 u30 30) u94 94) u104 104),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u120 Z2762 120),Z4950⟩,⟨⟨Z1095,(R Z6889 u88 88),Z1095,Z1095⟩,(R Z1991 u104 104),(R u63 (R u45 Z3117 45) 63),(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u23 Z320 23),Z5368,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1348,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1348,Z1348⟩,(R u107 Z2277 107),Z3654⟩,⟨⟨Z613,(R Z6148 u104 104),Z613,Z613⟩,⟨(R Z1487 u30 30),Z7595,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2549 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u87 87),Z6680,(R (R (R Z985 u67 67) u81 81) u87 87),(R (R (R Z985 u67 67) u81 81) u87 87)⟩,(R u66 Z1770 66),(R (R Z2839 u87 87) u127 127),Z4996⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z6947 u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R Z2044 u104 104),(R u128 Z3195 128),(R (R Z5138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z369,Z5473,Z369,Z369⟩,⟨Z1391,(R (R Z7377 u16 16) u104 104),Z1391,Z1391⟩,(R u109 Z2320 109),Z3756⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z6284 u16 16),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1573,(R (R (R Z7652 u30 30) u88 88) u94 94),Z1573,Z1573⟩,(R u113 Z2604 113),Z4768⟩,⟨⟨Z1002,(R Z6774 u16 16),Z1002,Z1002⟩,Z1849,(R u60 Z2947 60),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R u23 Z1164 23),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3339,(R (R Z5160 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25975 ok25975)
