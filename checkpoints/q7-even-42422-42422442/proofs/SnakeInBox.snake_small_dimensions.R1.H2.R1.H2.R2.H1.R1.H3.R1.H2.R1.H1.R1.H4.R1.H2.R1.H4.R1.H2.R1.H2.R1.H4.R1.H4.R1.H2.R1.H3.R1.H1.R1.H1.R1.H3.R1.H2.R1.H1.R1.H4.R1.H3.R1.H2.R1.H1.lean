import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s28174 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352267) (lf 819747495453573160) (lf 352267) (lf 352267)) (node (lf 8560262142083443769540) (lf 8560027915313891016712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835899593)) (node (node (lf 109962438189190) (lf 3228021) (lf 109962438189190) (lf 109962438189190)) (node (lf 401453) (lf 9372062976718496792620) (lf 401453) (lf 401453)) (node (lf 5436465229) (lf 107761535320076) (lf 5436465229) (lf 5436465229)) (lf 69826438324303)) (node (node (lf 12013756563) (lf 1116999922052169780) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9298276005921082507318) (lf 1499191) (lf 1499191)) (node (lf 794713) (lf 103365905481776) (lf 794713) (lf 794713)) (lf 16712114357)) (node (node (lf 1351717) (lf 1144037459110920259) (lf 1351717) (lf 1351717)) (node (lf 12819284126) (lf 9298240000213807661152) (lf 12819284126) (lf 12819284126)) (node (lf 1925349) (lf 12617859114) (lf 1925349) (lf 1925349)) (lf 1139544861982818492))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 8855446054063609479208) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 12349145096) (lf 59928551710789) (lf 59928551710789)) (lf 16040960235)) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1135006070465888308) (lf 132503030833321) (lf 132503030833321)) (node (lf 7584096337) (lf 846773496498749454) (lf 7584096337) (lf 7584096337)) (lf 1144045712696983758)) (node (node (lf 12282159251) (lf 112155286831139) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1008919572671742016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 12751994942) (lf 1007691) (lf 1007691)) (lf 16712130791)) (node (node (lf 3691323431) (lf 8264952079822667284510) (lf 3691323431) (lf 3691323431)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8560226095687728234544) (lf 7047258181) (lf 7047258181)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 9297978762848117375020) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 738678309214519308) (lf 114912724033677) (lf 114912724033677)) (lf 68726792233005)) (node (node (lf 5301723147) (lf 1008895937332641822) (lf 5301723147) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 9371954894725486215220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942163) (lf 103364831641620) (lf 942163) (lf 942163)) (lf 132507057856721)) (node (node (lf 19059671060) (lf 136347495456832) (lf 19059671060) (lf 19059671060)) (node (lf 172631513350194) (lf 9298077857433082495048) (lf 172631513350194) (lf 172631513350194)) (node (lf 8389369933) (lf 97867541135396) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933528)) (node (node (lf 57727112241161) (lf 1144001175226941470) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 1004399484933111844) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1540280) (lf 15369543845) (lf 15369543845)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 7449485351) (lf 8855355984270085161004) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929432590) (lf 846773496364531724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057627309)) (node (node (lf 5435940873) (lf 1008900880973791267) (lf 5435940873) (lf 5435940873)) (node (lf 134702322573461) (lf 8855337975369133785142) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 11007164452) (lf 974919) (lf 974919)) (lf 68727597867109)) (node (node (lf 8191210140627843104910) (lf 1117004865827602467) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211743) (lf 9371873843126332932172) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 846774597621006374) (lf 1826975) (lf 1826975)) (lf 17114816755)) (node (node (lf 101716705222821) (lf 9298275992726942973982) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 6272532570977943535624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 15839232108) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 918826688061112360) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 7010528434717234380808) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789159081)) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 7527091336166825705524) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 134149814779916) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735787)) (node (node (lf 172037) (lf 927848737836482614) (lf 172037) (lf 172037)) (node (lf 11437512780695877238806) (lf 927851479636181056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843417) (lf 11946688562) (lf 1843417) (lf 1843417)) (lf 16443547829)) (node (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796011678) (lf 9372081019704308629600) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 810742495222071340) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1071960074534895624) (lf 59928820162573) (lf 59928820162573)) (lf 16846282987)) (node (node (lf 368653) (lf 3408255) (lf 368653) (lf 368653)) (node (lf 16107577512) (lf 8855337974269622157364) (lf 16107577512) (lf 16107577512)) (node (lf 123709085573321) (lf 103366442205198) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695761)) (node (node (lf 819742003734659206) (lf 113260637044800) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1144027563506122816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 13959954512) (lf 1810587) (lf 1810587)) (lf 17114783975)) (node (node (lf 127005875314855) (lf 819741997895434270) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336097181701) (lf 1071933684510777356) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 134152230699056) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 927836086473326636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 103364831576076) (lf 121509793800333) (lf 121509793800333)) (lf 110016824868412175078228012)) (node (node (lf 647183) (lf 774711505823563816) (lf 647183) (lf 647183)) (node (lf 64324987412517) (lf 9298276004821570879540) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184308420) (lf 96766955749396) (lf 134155184308420) (lf 134155184308420)) (lf 1085498367919587504)) (node (node (lf 1288081172555022350) (lf 139651063988288) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139100905971885) (lf 9371873840927309676616) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305037) (lf 1044938478649671716) (lf 15101305037) (lf 15101305037)) (lf 1121531562716496056)) (node (node (lf 57727649128457) (lf 9371846796239801221150) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 1540179) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 15570763880) (lf 7047274567) (lf 7047274567)) (lf 3490077))) (node (node (node (lf 4899020807) (lf 3211625) (lf 4899020807) (lf 4899020807)) (node (lf 4228210727) (lf 8265069181109560524844) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967695) (lf 828760197366693900) (lf 131405666967695) (lf 131405666967695)) (lf 139104127393965)) (node (node (lf 5436219405) (lf 1135001672419213347) (lf 5436219405) (lf 5436219405)) (node (lf 101716973625493) (lf 8855355989767643299894) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 11141382182) (lf 1827033) (lf 1827033)) (lf 13724936101522781798452)) (node (node (lf 15033704606) (lf 1144026466477916236) (lf 15033704606) (lf 15033704606)) (node (lf 69823350956063) (lf 9371954907919625748556) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 104464745218086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065756268)) (node (node (lf 128105521160357) (lf 774711499179786280) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 738678308946083848) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 114362363281476) (lf 66528037642313) (lf 66528037642313)) (lf 3506477)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 1116985074618204200) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 7010555456314998652936) (lf 5167996939) (lf 5167996939)) (lf 8855486620552901755048)) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 9297978767246163886132) (lf 3288703017) (lf 3288703017)) (node (lf 62127843418185) (lf 936836692953399310) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735759)) (node (node (lf 98966046916740) (lf 1008913531129298998) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957911) (lf 1135017065582231616) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 1507488) (lf 16711950553) (lf 16711950553)) (lf 8121147495)) (node (node (lf 95119098552453) (lf 8264898036627138740254) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028272) (lf 9372081032898448162936) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 936849889374634032) (lf 1990891) (lf 1990891)) (lf 140204578824383))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 9371756731943835041836) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 104462731952136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15772246187)) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 9150503893848021368884) (lf 7717953587) (lf 7717953587)) (node (lf 132505178579145) (lf 936852086116188174) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488510795824)) (node (node (lf 1261056275651919880) (lf 123151745310784) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136901614280873) (lf 1144037459110920256) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 16375873652) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312)) (node (node (lf 8486322021408760414342) (lf 9371765731446508404766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 104464342736958) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 1071960077353467954) (lf 16443580645) (lf 16443580645)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1135001672419377196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 828752500785184780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127639757)) (node (node (lf 86871016292486) (lf 1008898681950724136) (lf 86871016292486) (lf 86871016292486)) (node (lf 1387172460461703188) (lf 918834384642506806) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134155184144532) (lf 855787293226024980) (lf 134155184144532) (lf 134155184144532)) (lf 16443662515)) (node (node (lf 88521357615247) (lf 1080973874818842696) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551150149804) (lf 9372026963314640552008) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 114360215797796) (lf 16980353229) (lf 16980353229)) (lf 8389615723)) (node (node (lf 92919941079177) (lf 9371864810638310735902) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 5239505895649074839560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 12752224318) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 4899282953) (lf 3244397) (lf 4899282953) (lf 4899282953)) (node (lf 7449600043) (lf 8855446056262632734764) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297862) (lf 12349177868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007368015970476)) (node (node (lf 1225023082331226124) (lf 107214463828020) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702859460773) (lf 8855364996966898057270) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 103365502828586) (lf 1827015) (lf 1827015)) (lf 16980549875)) (node (node (lf 303139) (lf 1144027568137027662) (lf 303139) (lf 303139)) (node (lf 516127) (lf 9298276018015710412876) (lf 516127) (lf 516127)) (node (lf 1013431976714764496) (lf 96768432144426) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139105067245757)) (node (node (lf 128104984289417) (lf 8855211866882985787432) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 103364831543304) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 129756331606096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326259)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 9371846801737359360040) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 96766150443016) (lf 15772278987) (lf 15772278987)) (lf 1925227)) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 4362477609) (lf 927840484519837748) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 91268994875406) (lf 7583965261) (lf 7583965261)) (lf 1144046262788374758)) (node (node (lf 188423) (lf 1135014320695902262) (lf 188423) (lf 188423)) (node (lf 135802505339063) (lf 1080976068271767616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 130854501482606) (lf 1007709) (lf 1007709)) (lf 8523800631)) (node (node (lf 8412490009117514285188) (lf 9150359766565317345310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 101164197240840) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 936852088397889584) (lf 1990819) (lf 1990819)) (lf 1148553160883421374))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 7600878308063751618604) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 828740406157099020) (lf 114912724082829) (lf 114912724082829)) (lf 68727060930661)) (node (node (lf 112161729912970) (lf 107212987432990) (lf 112161729912970) (lf 112161729912970)) (node (lf 133602945179827) (lf 9298086853637220974644) (lf 133602945179827) (lf 133602945179827)) (node (lf 1080978823360118984) (lf 8781587005880947834894) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107185)) (node (node (lf 10671579275) (lf 131948912074816) (lf 10671579275) (lf 10671579275)) (node (lf 136351858475176) (lf 1135043453861691456) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 93469494558756) (lf 1810525) (lf 1810525)) (lf 1693419988130267224)) (node (node (lf 22542605918217) (lf 1008893184392560670) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 134155385176180) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 104466222612542) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 3288686607) (lf 9150485875051465343020) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 828755799320117260) (lf 1695823) (lf 1695823)) (lf 132507057823949)) (node (node (lf 1006739465) (lf 94568939257900) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025331) (lf 1116992771199598646) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 765702107344224292) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 105014166282383) (lf 1008918473160097827) (lf 105014166282383) (lf 105014166282383)) (node (lf 532543) (lf 8265069198701746569292) (lf 532543) (lf 532543)) (node (lf 778271) (lf 93469628776486) (lf 778271) (lf 778271)) (lf 1007723)) (node (node (lf 128104984289447) (lf 9298167906335885885470) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 846753704886501384) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1044949475376562256) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 92368171745412) (lf 3457393) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449600015) (lf 9150666019036560490540) (lf 7449600015) (lf 7449600015)) (node (lf 1712209) (lf 1062952875548573708) (lf 1712209) (lf 1712209)) (lf 69826572574823)) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9298167919530025418806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023575) (lf 1062942981286101034) (lf 2023575) (lf 2023575)) (lf 16980582645)) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 9298167932724164952142) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 12349423658) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139548161054703804)) (node (node (lf 8560118005452542083208) (lf 810740296198815784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 6125057697579801018376) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 130857722298476) (lf 136904835915977) (lf 136904835915977)) (lf 3522869))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 876587) (lf 8264961092519480180776) (lf 876587) (lf 876587)) (node (lf 7969930299079227113608) (lf 6494001586253917896712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835899561)) (node (node (lf 109962438189188) (lf 3252619) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 114358605185036) (lf 53331750412361) (lf 53331750412361)) (lf 8523735147)) (node (node (lf 801725406134829203) (lf 1144021519816441908) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11437260579116744491030) (lf 9372062982216054931510) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 1062946279820984368) (lf 8120901705) (lf 8120901705)) (lf 16980549861)) (node (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 17047216310) (lf 9372026976508780085344) (lf 17047216310) (lf 17047216310)) (node (lf 1990885) (lf 104465013653546) (lf 1990885) (lf 1990885)) (lf 2089087))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 9298167911833444024360) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 882808890184990728) (lf 59928551710733) (lf 59928551710733)) (lf 16846266603)) (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 11879678120) (lf 1144013269854847028) (lf 11879678120) (lf 11879678120)) (node (lf 114912858317001) (lf 8781442890692871716878) (lf 114912858317001) (lf 114912858317001)) (lf 1974385)) (node (node (lf 10671546503) (lf 112161125400640) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 1080977167783411776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844770111562) (lf 1098986071956291652) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 16712130743)) (node (node (lf 6912663591) (lf 8855247890182446678046) (lf 6912663591) (lf 6912663591)) (node (lf 1663171) (lf 87970326142988) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 8781587024572645507120) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 9371765739143089799212) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 765699906978791436) (lf 130306960662733) (lf 130306960662733)) (lf 110016824881924623630630988)) (node (node (lf 5301723143) (lf 1008893184392585246) (lf 5301723143) (lf 5301723143)) (node (lf 1089970077883973778) (lf 9150666023434607001652) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 679955) (lf 10738630676) (lf 679955) (lf 679955)) (lf 132507057856689)) (node (node (lf 19059671052) (lf 136352529055808) (lf 19059671052) (lf 19059671052)) (node (lf 172631513350186) (lf 9371864833728054919240) (lf 172631513350186) (lf 172631513350186)) (node (lf 761933) (lf 103366442385444) (lf 761933) (lf 761933)) (lf 1121531563521933496)) (node (node (lf 26940786647049) (lf 7527172388865490616350) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 1044957720103157796) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 12752191550) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 4228259855) (lf 9150503889449974857772) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 8707655913298387664908) (lf 131405666967755) (lf 131405666967755)) (lf 139104127590605)) (node (node (lf 5436219407) (lf 1008900880973979692) (lf 5436219407) (lf 5436219407)) (node (lf 103916265447589) (lf 9298059833138968330294) (lf 103916265447589) (lf 103916265447589)) (node (lf 581655) (lf 765703206855852070) (lf 581655) (lf 581655)) (lf 68727597867061)) (node (node (lf 8191210140627843072142) (lf 1117004865827602499) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956087) (lf 8855446073854818779212) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 103366442401830) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 97318121808009) (lf 9372062969021915398174) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527523827993837576) (lf 6493893499862860808200) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755017) (lf 15973449838) (lf 66527500755017) (lf 66527500755017)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 927833887450071080) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 8781415865796572561416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835670185)) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 532529) (lf 8264961099116549947444) (lf 532529) (lf 532529)) (node (lf 6510223439) (lf 738678309348737038) (lf 6510223439) (lf 6510223439)) (lf 132507192090831)) (node (node (lf 434197) (lf 1008906378532012067) (lf 434197) (lf 434197)) (node (lf 11437512784544503480342) (lf 1008916274136809536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777865) (lf 12617973920) (lf 1777865) (lf 1777865)) (lf 9298276040563618513076)) (node (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 9298276037806919712880) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 130853293113386) (lf 1990887) (lf 1990887)) (lf 14093884494345342271550))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 8264952087519248678956) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 12617580552) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819)) (node (node (lf 630797) (lf 3441023) (lf 630797) (lf 630797)) (node (lf 131953275011240) (lf 9298059832039456702516) (lf 131953275011240) (lf 131953275011240)) (node (lf 132505178595529) (lf 936849887092932622) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695729)) (node (node (lf 153933104447496) (lf 113262784528448) (lf 153933104447496) (lf 153933104447496)) (node (lf 101717107974313) (lf 1080987063388209216) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 15570567272) (lf 1827019) (lf 1827019)) (lf 17114783927)) (node (node (lf 819747502366670982) (lf 8264961087021922041886) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11953940561512800755778) (lf 9395920908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564517) (lf 103366442500146) (lf 7852564517) (lf 7852564517)) (lf 3408145))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1008900880973955116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 936836692819181580) (lf 130305886822541) (lf 130305886822541)) (lf 110016824881924623227781164)) (node (node (lf 5301854223) (lf 878296496611885096) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412501) (lf 9372062981116543303732) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776175764) (lf 97866467393556) (lf 120960776175764) (lf 120960776175764)) (lf 1085497268139327664)) (node (node (lf 1288081174635470870) (lf 918844288233209928) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12685050028) (lf 9150593976835685220424) (lf 12685050028) (lf 12685050028)) (node (lf 16980386013) (lf 1062952877159186468) (lf 16980386013) (lf 16980386013)) (lf 1121530463204868280)) (node (node (lf 10920940892388331929608) (lf 8265060166213724373022) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13490512007) (lf 1827004) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 15839199340) (lf 7047274535) (lf 7047274535)) (lf 3522845))) (node (node (node (lf 73733) (lf 3309929) (lf 73733) (lf 73733)) (node (lf 2886000655) (lf 8855364991469339918380) (lf 2886000655) (lf 2886000655)) (node (lf 131405532717255) (lf 97865930522636) (lf 131405532717255) (lf 131405532717255)) (lf 9298240007368016167116)) (node (node (lf 5436219401) (lf 1135001672419401772) (lf 5436219401) (lf 5436219401)) (node (lf 134702591025317) (lf 9150503894947532996662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 792727003643379754) (lf 1777863) (lf 1777863)) (lf 139104933028083)) (node (node (lf 15033704606) (lf 1008919579315667022) (lf 15033704606) (lf 15033704606)) (node (lf 516151) (lf 9150666036628746534988) (lf 516151) (lf 516151)) (node (lf 1585320401457315920) (lf 107763280150566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436586065756252)) (node (node (lf 128104447385737) (lf 7379472340983537303592) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 765699906710355976) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 129755526299716) (lf 66528037642281) (lf 66528037642281)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 1134999473396121640) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 7674638242969750470664) (lf 13893214411) (lf 13893214411)) (lf 9150634525732254580904)) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 9371765743541136310324) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 1098966279539032078) (lf 5436448841) (lf 5436448841)) (lf 140203773485263)) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 1144024264971190336) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 104466222415934) (lf 16711885001) (lf 16711885001)) (lf 8121147447)) (node (node (lf 125905692598437) (lf 6715389548831227346974) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 630578720192692232) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 1044936280431722544) (lf 1925315) (lf 1925315)) (lf 1148555360443678942))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884139) (lf 819749694476828716) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 8560226073697495678984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224444023324234301610)) (node (node (lf 94567463469188) (lf 13086752803) (lf 94567463469188) (lf 94567463469188)) (node (lf 3691405331) (lf 9298077846437966217268) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 1071960074937548814) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488242360368)) (node (node (lf 153937533648904) (lf 123158389325888) (lf 153937533648904) (lf 153937533648904)) (node (lf 101717040857256) (lf 1117024657037197376) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 6494001601647080685604) (lf 1663131) (lf 1663131)) (lf 1693419988264583272)) (node (node (lf 1035927981061849222) (lf 900806791725056030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758963909) (lf 122608298491966) (lf 13758963909) (lf 13758963909)) (node (lf 15638241477) (lf 12617924658) (lf 15638241477) (lf 15638241477)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 1144008871808335916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 846766899294666764) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127639725)) (node (node (lf 113259295359110) (lf 1008913530189774888) (lf 113259295359110) (lf 113259295359110)) (node (lf 1387172460461588500) (lf 927841584031465526) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729171) (lf 12617678868) (lf 729171) (lf 729171)) (lf 16577880243)) (node (node (lf 105014166282395) (lf 1117002671837872200) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150149804) (lf 9298276015816687157320) (lf 138551150149804) (lf 138551150149804)) (node (lf 794719) (lf 129753378816036) (lf 794719) (lf 794719)) (lf 1024123)) (node (node (lf 128104447402149) (lf 9150512888952648220702) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 720652915320127496) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 936856487249707076) (lf 15638257831) (lf 15638257831)) (lf 3473695))) (node (node (node (lf 4899282953) (lf 3342701) (lf 4899282953) (lf 4899282953)) (node (lf 7449436175) (lf 9150593961442522431532) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 855787292689154060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298226494919463764140)) (node (node (lf 1225023082331226120) (lf 900827139937992756) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702859460757) (lf 9298086854736732602422) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023647) (lf 855777398426681386) (lf 2023647) (lf 2023647)) (lf 139104664576181)) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 1040447) (lf 9372062994310682837068) (lf 1040447) (lf 1040447)) (node (lf 8302034753247350751392) (lf 846774597889441834) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139104664527037)) (node (node (lf 128105521160329) (lf 9150359772062875484200) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 936836692550746120) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 130855843250256) (lf 136905372803303) (lf 136905372803303)) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 8265060171711282511912) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 882806691161735176) (lf 13893197963) (lf 13893197963)) (lf 7449976939)) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 1008905279020466228) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 6494019603950962294798) (lf 62128917192777) (lf 62128917192777)) (lf 1080995317913796814)) (node (node (lf 450583) (lf 1144021519950659638) (lf 450583) (lf 450583)) (node (lf 101717107859607) (lf 1117004865827602496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 134153036365940) (lf 1007711) (lf 1007711)) (lf 7986798647)) (node (node (lf 8412526037914533249156) (lf 9297933719155262193694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 101164197339144) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1062952877964492848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3539277) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 846754804666581004) (lf 130305886871749) (lf 130305886871749)) (lf 68727060930637)) (node (node (lf 918828891447050372) (lf 927831144039825438) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602945163411) (lf 8855446060660679245876) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898670284) (lf 129751902421006) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192074449)) (node (node (lf 86871821664394) (lf 131954482479168) (lf 86871821664394) (lf 86871821664394)) (node (lf 136351858458792) (lf 1144050653250650176) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510321741) (lf 846773497975144484) (lf 6510321741) (lf 6510321741)) (lf 136905775456441)) (node (node (lf 57727112241189) (lf 1080950779504230430) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 1310803) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 114361827262544) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 7449485355) (lf 9298059827641410191404) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465414) (lf 846770197829599244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823917)) (node (node (lf 3288457229) (lf 107213926957100) (lf 3288457229) (lf 3288457229)) (node (lf 103915996995749) (lf 1135007169977516086) (lf 103915996995749) (lf 103915996995749)) (node (lf 680007) (lf 855774099891798052) (lf 680007) (lf 680007)) (lf 68727597867123)) (node (node (lf 105014031999119) (lf 1008918473160097859) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 8855365009061525962828) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 8560081975002093977638) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 101716168335497) (lf 9371954882630858309662) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 8559919828922833928200) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 13960183888) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567661928462) (lf 9298239971626505338924) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535523156041) (lf 12617613324) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799)) (node (node (lf 10403094675) (lf 1008905279020490804) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9371954895824997842998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568620961942) (lf 1071950180540858410) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 139104933028021)) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 9372026966613175435342) (lf 69823216672799) (lf 69823216672799)) (node (lf 942147) (lf 855787294702420010) (lf 942147) (lf 942147)) (lf 1139548161054572732)) (node (node (lf 8560118009301034107016) (lf 7379508369780556333096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 6493992579054663139336) (lf 119310502109321) (lf 119310502109321)) (lf 136904835915945) (lf 3359031))))) (node (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 8855256902879259574312) (lf 94569476931722) (lf 94569476931722)) (node (lf 8560226109437932765320) (lf 8560036922513145774088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803273)) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 819754092523339828) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 127552744914956) (lf 62127843434569) (lf 62127843434569)) (lf 69826438291535)) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9372080996614564446262) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729161) (lf 11812470832) (lf 729161) (lf 729161)) (lf 139104664461493)) (node (node (lf 88253503491431971867082756) (lf 1117024662070427760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796011678) (lf 9298276029010826690656) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876163) (lf 107763548586026) (lf 1876163) (lf 1876163)) (lf 14093884496544902529118))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 9372080988917983051816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162629) (lf 936852085713534984) (lf 59928820162629) (lf 59928820162629)) (lf 15906726091)) (node (node (lf 3020005387) (lf 3359103) (lf 3020005387) (lf 3020005387)) (node (lf 131953275011240) (lf 7527172400960118521908) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709085573325) (lf 96766553096206) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946281)) (node (node (lf 12282224791) (lf 112155286855744) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 1117005965339246656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 13154648132) (lf 1810635) (lf 1810635)) (lf 17114783987)) (node (node (lf 88859811120682653817520134) (lf 9297969747952281223198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 122606285062156) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 114361021104176) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3490127) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 900814488306450476) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 792721504743063564) (lf 130306155323533) (lf 130306155323533)) (lf 110016824881924623630630956)) (node (node (lf 253967) (lf 1008913529518686238) (lf 253967) (lf 253967)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 90169885884436) (lf 14832672917) (lf 14832672917)) (lf 132507057660081)) (node (node (lf 156136825323532) (lf 138549404860480) (lf 156136825323532) (lf 156136825323532)) (node (lf 172631513251882) (lf 9150512912042392404040) (lf 172631513251882) (lf 172631513251882)) (node (lf 1024093) (lf 12349374500) (lf 1024093) (lf 1024093)) (lf 1121531563521802424)) (node (node (lf 57727649128485) (lf 8265042151815214858270) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 1044957720908464176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 13154844740) (lf 1892455) (lf 1892455)) (lf 3440925))) (node (node (node (lf 73735) (lf 3309923) (lf 73735) (lf 73735)) (node (lf 7449600049) (lf 9298077842039919706156) (lf 7449600049) (lf 7449600049)) (node (lf 131405666967751) (lf 8781442889593360089100) (lf 131405666967751) (lf 131405666967751)) (lf 139104127590573)) (node (node (lf 3288440841) (lf 1008913530458210348) (lf 3288440841) (lf 3288440841)) (node (lf 103916265447573) (lf 9371846809433940754486) (lf 103916265447573) (lf 103916265447573)) (node (lf 974871) (lf 792724804620124198) (lf 974871) (lf 974871)) (lf 66528306044981)) (node (node (lf 8191210140077751713934) (lf 1117004870861127756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9150593979034708475980) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 12349390886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1144052860663513322)) (node (node (lf 128104984289445) (lf 6641602578033813061672) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 7010402333927667777544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 16376103028) (lf 66528037642341) (lf 66528037642341)) (lf 3506473)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 1008898681950699560) (lf 128654337392778) (lf 128654337392778)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (lf 9150666052579048063176)) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 8855256909476329340980) (lf 7583834161) (lf 7583834161)) (node (lf 7583965263) (lf 765699907113009166) (lf 7583965263) (lf 7583965263)) (lf 140203907735783)) (node (node (lf 12147925139) (lf 1008906383028650038) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 1080973869248479296) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040025) (lf 114361558630480) (lf 2040025) (lf 2040025)) (lf 2023543)) (node (node (lf 88255274414894044026257412) (lf 6346436652957855711262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028272) (lf 9372063014101892137072) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 134151828045866) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 9150395803058917769260) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344237589254090412032012) (lf 7674701293364533772296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787)) (node (node (lf 5167751181) (lf 3473791) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 9371846808334429126708) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 12349194254) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510992432)) (node (node (lf 1261056275651919880) (lf 123151745286179) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136901614297269) (lf 1117015860944044096) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 15839002732) (lf 2056415) (lf 2056415)) (lf 16577781943)) (node (node (lf 1035927981128999074) (lf 9150404802561591132190) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 122606553661476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 12349489202) (lf 6778560549) (lf 6778560549)) (lf 3440913))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 1080958476085624876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1062937482385784844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091627)) (node (node (lf 113810124955787) (lf 92369916002344) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 9372080995515052818484) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184308372) (lf 103366442254356) (lf 134155184308372) (lf 134155184308372)) (lf 7852679219)) (node (node (lf 1288081174635470862) (lf 1008916278633300040) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16912982196) (lf 9298167929425630068808) (lf 16912982196) (lf 16912982196)) (node (lf 1810637) (lf 12617809956) (lf 1810637) (lf 1810637)) (lf 2056315)) (node (node (lf 97318121824421) (lf 8855355976573503766558) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 14966833214) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 15973417070) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 335881) (lf 3342697) (lf 335881) (lf 335881)) (node (lf 7449436199) (lf 9150512896649229615148) (lf 7449436199) (lf 7449436199)) (node (lf 113813078204559) (lf 936849886958714892) (lf 113813078204559) (lf 113813078204559)) (lf 9298240007368016167084)) (node (node (lf 1225023080049508360) (lf 1144008874291871788) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702591025301) (lf 9298077847537477845046) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 801734202898137130) (lf 2023641) (lf 2023641)) (lf 16712114419)) (node (node (lf 15033704606) (lf 1117005970372755534) (lf 15033704606) (lf 15033704606)) (node (lf 4228309023) (lf 9298239989218691383372) (lf 4228309023) (lf 4228309023)) (node (lf 123709890896033) (lf 129753513033766) (lf 123709890896033) (lf 123709890896033)) (lf 1711436586065690716)) (node (node (lf 101716705222793) (lf 7600833269868454576168) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 792721504474628104) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 130855037943876) (lf 62129453998121) (lf 62129453998121)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 1144006672785080360) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 8560081958509419560968) (lf 15772262603) (lf 15772262603)) (lf 9150666052579047833768)) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446957) (lf 900818886352961588) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 10738581518) (lf 62128917192781) (lf 62128917192781)) (lf 140203773452495)) (node (node (lf 188435) (lf 1080971125167358006) (lf 188435) (lf 188435)) (node (lf 105015777091751) (lf 927853678659469376) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 114361827065936) (lf 761939) (lf 761939)) (lf 8523800691)) (node (node (lf 6641602578041397330052) (lf 774706001621647390) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 21475369008) (lf 1004392885984198664) (lf 21475369008) (lf 21475369008)) (node (lf 1925283) (lf 12349472816) (lf 1925283) (lf 1925283)) (lf 1148555360443547838))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 7379517379178834346028) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 114358336749576) (lf 114912724082885) (lf 114912724082885)) (lf 1941613)) (node (node (lf 112159649513604) (lf 756694358199435294) (lf 112159649513604) (lf 112159649513604)) (node (lf 7717969971) (lf 9371864822732938641460) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353737) (lf 12617629710) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 153937533632520) (lf 131948912050211) (lf 153937533632520) (lf 153937533632520)) (node (lf 1116994424628740264) (lf 1135039055815114816) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056347) (lf 8560036937906308562980) (lf 2056347) (lf 2056347)) (lf 1693419988264583256)) (node (node (lf 1384489) (lf 918821190502973470) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 122609506451536) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 127555295051826) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 3288686631) (lf 7527172396562072010796) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 90169349013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307900154029)) (node (node (lf 113260302033034) (lf 819749701120606252) (lf 113260302033034) (lf 113260302033034)) (node (lf 103916265447603) (lf 1008906378532094006) (lf 103916265447603) (lf 103916265447603)) (node (lf 729159) (lf 104463537258516) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 134151425392676) (lf 778319) (lf 778319)) (lf 1040507)) (node (node (lf 101716705222823) (lf 8855446048566051340318) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259986953) (lf 6493884492663606050824) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1044942878306795588) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449600039) (lf 9298167914032467279916) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 936852085981970444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298240007367613317292)) (node (node (lf 1225023082331209736) (lf 927848737702264884) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322458773) (lf 8855446061760190873654) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 882798996190953514) (lf 2023623) (lf 2023623)) (lf 16443662517)) (node (node (lf 352291) (lf 1117015860944044067) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 9372081008709192351820) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 97867943788586) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664395965)) (node (node (lf 8560118009301034123428) (lf 9297933724652820332584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 1098966279136378888) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 129757942218856) (lf 132506789404873) (lf 132506789404873)) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9298077839840896450600) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 1044936277747367944) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742795)) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 1080962874132135988) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 93468018163726) (lf 6510223433) (lf 6510223433)) (lf 1144046262788374734)) (node (node (lf 3691241495) (lf 109962102112320) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1135019264605519936) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 1540256) (lf 680011) (lf 680011)) (lf 16712130803)) (node (node (lf 8412526040113556504708) (lf 9371720695450234617886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 103363220496392) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 12617908272) (lf 7315726437) (lf 7315726437)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 8855256905078282829868) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 78074720927756) (lf 121510062301381) (lf 121510062301381)) (lf 68727060930605)) (node (node (lf 112161729912964) (lf 927848736225869854) (lf 112161729912964) (lf 112161729912964)) (node (lf 819754100241744018) (lf 9150593965840568942644) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1080987069898670280) (lf 130851414065166) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 19059081228) (lf 136347495432227) (lf 19059081228) (lf 19059081228)) (node (lf 4228276267) (lf 1144052852273938496) (lf 4228276267) (lf 4228276267)) (node (lf 8389402717) (lf 8560081973902582349860) (lf 8389402717) (lf 8389402717)) (lf 136905641238713)) (node (node (lf 26940786663433) (lf 1116979577060065310) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931077) (lf 1310815) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 127555966795880) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 4228259879) (lf 9371846803936382615596) (lf 4228259879) (lf 4228259879)) (node (lf 100948774286038799349235726) (lf 93467883945996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091597)) (node (node (lf 5435940877) (lf 900827139401121836) (lf 5435940877) (lf 5435940877)) (node (lf 103915996995733) (lf 1144014369366474806) (lf 103915996995733) (lf 103915996995733)) (node (lf 974931) (lf 882795697656070180) (lf 974931) (lf 974931)) (lf 66528306159669)) (node (node (lf 8191075032088930599054) (lf 1008918479804039244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 9150512914241415659596) (lf 8523358271) (lf 8523358271)) (node (lf 1827023) (lf 8781442903887011250214) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 128105521160359) (lf 9150666011339979096094) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 8707493781512778776584) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1062977068025610344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861))) (node (node (node (lf 900812293645844612) (lf 3506545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 7674701295563557027852) (lf 53331750412365) (lf 53331750412365)) (lf 8523751535)) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9150666024534118629430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 1098971778305130538) (lf 6510288969) (lf 6510288969)) (lf 16712114405)) (node (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 9298276019115222040654) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 936852087995236394) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548160517701820)) (node (node (lf 1400875) (lf 7527082322370501181480) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 828752500516749320) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803301) (lf 3408183))))) (node (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 900812289283194920) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560262138234951729288) (lf 6494019600652427411464) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803241)) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 401449) (lf 7379517383576880857140) (lf 401449) (lf 401449)) (node (lf 5436465225) (lf 129751768203276) (lf 5436465225) (lf 5436465225)) (lf 8523735119)) (node (node (lf 172051) (lf 107214598045750) (lf 172051) (lf 172051)) (node (lf 11437512784544503578646) (lf 918844280247222336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991321) (lf 103366039699506) (lf 991321) (lf 991321)) (lf 16980549813)) (node (node (lf 88255274414894044227608610) (lf 1135039060579942512) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17047216286) (lf 9372063005305799114848) (lf 17047216286) (lf 17047216286)) (node (lf 1876131) (lf 114360618450986) (lf 1876131) (lf 1876131)) (lf 14093884496544902398014))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 6715425585324827770924) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1044938476770623496) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059)) (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 16107577516) (lf 8265042163909842763828) (lf 16107577516) (lf 16107577516)) (node (lf 132505178595533) (lf 846774596010393614) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946257)) (node (node (lf 12282159239) (lf 112163272884288) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1135020364117164096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1098992669026058320) (lf 2056413) (lf 2056413)) (lf 16577880247)) (node (node (lf 100616656707719) (lf 9371756724247253647390) (lf 100616656707719) (lf 100616656707719)) (node (lf 55530505183301) (lf 882782498349154316) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 129754184122416) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 918828887084367916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 101165808320524) (lf 130306960629957) (lf 130306960629957)) (lf 110016382146554406048989228)) (node (node (lf 5301854223) (lf 1135014319085289502) (lf 5301854223) (lf 5301854223)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 93468420816916) (lf 16443285653) (lf 16443285653)) (lf 132506789224625)) (node (node (lf 1302559) (lf 138551552344128) (lf 1302559) (lf 1302559)) (node (lf 1414197357364789290) (lf 9298086864632337252424) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1843421) (lf 936852087592583204) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560)) (node (node (lf 57727112224777) (lf 8855337962174994251806) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 1507411) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 13960151120) (lf 7449944167) (lf 7449944167)) (lf 3473693))) (node (node (node (lf 2751537159) (lf 3342691) (lf 2751537159) (lf 2751537159)) (node (lf 7449485327) (lf 9371864818334892130348) (lf 7449485327) (lf 7449485327)) (node (lf 114912858267791) (lf 96766418878476) (lf 114912858267791) (lf 114912858267791)) (lf 130307497500845)) (node (node (lf 5435924489) (lf 1080958479508570156) (lf 5435924489) (lf 5435924489)) (node (lf 134702859493557) (lf 8265060179407863906358) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038938879508502) (lf 103365234393126) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724918087124272316468)) (node (node (lf 1319070) (lf 1135019269370642508) (lf 1319070) (lf 1319070)) (node (lf 8523358271) (lf 9298167931624653324364) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 12617826342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 101716168319113) (lf 6715389554328785485864) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 8781289765007005958152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 134153170223166) (lf 66527500738633) (lf 66527500738633)) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1080956277062369320) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 846773496096096264) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063144)) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 925745) (lf 9150404814656219037748) (lf 925745) (lf 925745)) (node (lf 53331750395977) (lf 103364831592462) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058063)) (node (node (lf 12147925125) (lf 1008906378532118582) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 1117002666804314176) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 129754721419372) (lf 15101272265) (lf 15101272265)) (lf 8523817079)) (node (node (lf 99517413531813) (lf 756691603112132638) (lf 99517413531813) (lf 99517413531813)) (node (lf 21475369022) (lf 9372081028500401651824) (lf 21475369022) (lf 21475369022)) (node (lf 1892515) (lf 103366442483760) (lf 1892515) (lf 1892515)) (lf 140204578889967))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 9297969755648862617644) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 8781505937789120135176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846250155)) (node (node (lf 5167751181) (lf 3506559) (lf 5167751181) (lf 5167751181)) (node (lf 3691421747) (lf 8855355988668131672116) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 855787292823371790) (lf 123709085556937) (lf 123709085556937)) (lf 111225344864161882050265136)) (node (node (lf 153937533648916) (lf 123156241842240) (lf 153937533648916) (lf 153937533648916)) (node (lf 136901614297257) (lf 1135030259721961536) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826971) (lf 15973220462) (lf 1826971) (lf 1826971)) (lf 2039929)) (node (node (lf 1035920284480454790) (lf 9297978755151535980574) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953940559313576148996) (lf 12617777235) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 855787295239290930) (lf 15906709733) (lf 15906709733)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 1116987273641459756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 10738565132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057873101)) (node (node (lf 113810124955783) (lf 107213658521640) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387137825643986964) (lf 900819985864589366) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154915709076) (lf 12349243412) (lf 134154915709076) (lf 134154915709076)) (lf 16846332147)) (node (node (lf 10551960982613777367054) (lf 1008916280780783688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16912982188) (lf 9371954905720602493000) (lf 16912982188) (lf 16912982188)) (node (lf 2072797) (lf 104464611000356) (lf 2072797) (lf 2072797)) (lf 8523849851)) (node (node (lf 101716168335525) (lf 9150503881753393463326) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 13959323728) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 16376070260) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 598025) (lf 3178861) (lf 598025) (lf 598025)) (node (lf 4228210703) (lf 9371873825534146887724) (lf 4228210703) (lf 4228210703)) (node (lf 131405532684431) (lf 1062950676525318156) (lf 131405532684431) (lf 131405532684431)) (lf 8855504637150434525356)) (node (node (lf 10035389090457404407816) (lf 98966985769012) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 103915996881045) (lf 9371864823832450269238) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777815) (lf 101166479573034) (lf 1777815) (lf 1777815)) (lf 136905641320629)) (node (node (lf 1835169) (lf 1135020368882270286) (lf 1835169) (lf 1835169)) (node (lf 8523341879) (lf 9372026965513663807564) (lf 8523341879) (lf 8523341879)) (node (lf 123709622460577) (lf 846773498377797674) (lf 123709622460577) (lf 123709622460577)) (lf 1711436585663037532)) (node (node (lf 128105521225897) (lf 8264916056523206393896) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035271) (lf 101165808287752) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 127557308317776) (lf 66527500509225) (lf 66527500509225)) (lf 3309875)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9298059825442386935848) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 8781442887394336833544) (lf 13758980235) (lf 13758980235)) (lf 9150666052578913616040)) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 918833285130879028) (lf 7583703085) (lf 7583703085)) (node (lf 6510223437) (lf 6494001589552452780046) (lf 6510223437) (lf 6510223437)) (lf 9372026984762366017742)) (node (node (lf 253975) (lf 1135007172595253302) (lf 253975) (lf 253975)) (node (lf 105015777091735) (lf 1008918473160097856) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 129754989854828) (lf 761931) (lf 761931)) (lf 8523800679)) (node (node (lf 8412526040113757855906) (lf 8264916051025648255006) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 1004399483054063624) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 855787295105073200) (lf 1990851) (lf 1990851)) (lf 1148555359906676926))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 7527091331768779194412) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323595) (lf 129751499767816) (lf 130306155323595) (lf 130306155323595)) (lf 68727060930667)) (node (node (lf 918828891447050372) (lf 89620801388574) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 9150512901047276126260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855446076609906966728) (lf 104463134605326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107217)) (node (node (lf 10671579283) (lf 131952334995520) (lf 10671579283) (lf 10671579283)) (node (lf 136351858475188) (lf 1144046255204073536) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126021967398912154) (lf 846770199440212004) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 1693419988264484952)) (node (node (lf 26940786663461) (lf 927828389891932190) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369576645) (lf 129757338665068) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 134152364916786) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 4228259883) (lf 8265042159511796252716) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898083468) (lf 91268860657676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091621)) (node (node (lf 113260302033030) (lf 878301994438541356) (lf 113260302033030) (lf 113260302033030)) (node (lf 101716973740181) (lf 1080963973643763766) (lf 101716973740181) (lf 101716973740181)) (node (lf 974937) (lf 134150351650836) (lf 974937) (lf 974937)) (lf 1126035163149394098)) (node (node (lf 105014166282391) (lf 1144024269602144328) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592311) (lf 9372081006510169096264) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 6494019617145101828134) (lf 1040479) (lf 1040479)) (lf 1007731)) (node (node (lf 97318121824393) (lf 9150593953745941037086) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 828739306377019400) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 13154877508) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449403407) (lf 9371954890327439704108) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092016033906830) (lf 1044938477039058956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1957999)) (node (node (lf 3422724115) (lf 1008905279020367907) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 9150593966940080570422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1630359) (lf 1044928582776586282) (lf 1630359) (lf 1630359)) (lf 139104933028069)) (node (node (lf 417827) (lf 1117015860944044099) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 8855446074954330406990) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714698912) (lf 103366442434602) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548161054703836)) (node (node (lf 8560081976655523119240) (lf 9371720700947792756776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 10738532360) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 134155988795496) (lf 132506789404841) (lf 132506789404841)) (lf 3506485)))) (node (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 9298086847040151207976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1062950676256882696) (lf 1679437) (lf 1679437)) (lf 7315742763)) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 1116991671687970868) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 828759097989267470) (lf 7583965257) (lf 7583965257)) (lf 1144046262788341966)) (node (node (lf 10671546515) (lf 109964249595968) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1144026463994478656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007699) (lf 936853186835775550) (lf 1007699) (lf 1007699)) (lf 17114800375)) (node (node (lf 1368103) (lf 810734798640676894) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 103363220594696) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 104465416306736) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 130304812916909) (lf 9150404810258172526636) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 81373255860236) (lf 130306155323589) (lf 130306155323589)) (lf 62129722466349)) (node (node (lf 1171471) (lf 1008893184392323102) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849698) (lf 9298167918430513791028) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 680003) (lf 765699907515662356) (lf 680003) (lf 680003)) (lf 132507191877809)) (node (node (lf 156136825323532) (lf 136350381572160) (lf 156136825323532) (lf 156136825323532)) (node (lf 172627486720042) (lf 9150503904843137646664) (lf 172627486720042) (lf 172627486720042)) (node (lf 794717) (lf 96768029491236) (lf 794717) (lf 794717)) (lf 136904835801273)) (node (node (lf 57727649128487) (lf 1134993975837982750) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 1826976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 130854501679214) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 3288653839) (lf 7600977387255553949740) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929465358) (lf 828759097855049740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104396091565)) (node (node (lf 3288457225) (lf 927836092177694764) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460787) (lf 7527172402059630149686) (lf 134702859460787) (lf 134702859460787)) (node (lf 679959) (lf 1098968479770247204) (lf 679959) (lf 679959)) (lf 68727329415221)) (node (node (lf 8191210140627843104918) (lf 1080976073842098252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 9298086866831360507980) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 96768163708966) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 128104447402121) (lf 9372026940224896368670) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 76974940848136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 15570796648) (lf 1908841) (lf 1908841)) (lf 3326245))) (node (node (node (lf 900812293645844612) (lf 3178869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477613) (lf 9298276000423524368428) (lf 4362477613) (lf 4362477613)) (node (lf 62127843434573) (lf 104463000387596) (lf 62127843434573) (lf 62127843434573)) (lf 7584211023)) (node (node (lf 12013723795) (lf 1080971125033140276) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9298239977124063477814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967257) (lf 11409817642) (lf 8120967257) (lf 8120967257)) (lf 136905641205941)) (node (node (lf 1466531) (lf 1144037459110920227) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 9372081009808703979598) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 1062952877561839658) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 368683) (lf 8855247895680004816936) (lf 368683) (lf 368683)) (node (lf 128107668971721) (lf 846766899026231304) (lf 128107668971721) (lf 128107668971721)) (lf 132506789388489) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p28174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c6ce4f2d8b9a1c7c34485fd0b360e0418686d6846b188435a82349e4f03f415e467386a21c7c28687450e8223244658f2506aa0dfc1998f270ce614e42a389ef1e57154c794c5011dfe15a2339c8cb11920d4438f850d0e821d1426684c905ca0b5c2d986d70ce53c9e46588c906a21c7c28687411d83149c3ad876109920d3c2d986739d8219ca792c55f0f2a1e6429387630ec2173426485b30b353c8e08d812f1e43050478fceb50f6d3a9608b8ea502953c7670e812e9b4b045c76a49ed87de0f1c6d2848d13d93c6e09183cb09f5020e4f5806f18320206040800301053c662a5877a9e2f0a2c1c84f158bfa3b02789c8a71e2320341c84e678b9a16bc733414f8ab203140a74f01903221824fac2af1b6519ce4f88f1113d10d464f489f513ee157c1a888c911963c044f785110df21bb437e85470ae219cc4f88f11854a0a346ce46738e3e157c7818ec109661e4c3b1867305461b22787c06f07c13c06787853d1e013c3e28085530ad2215c44d88991e021b647844f058dde1bfc2cd46f78e3e157c37586f70eb63c12786c55906e2052a3eac7d50682217c4034f0b90ae226c44c8f098ea61daa783c2af1b5d3c163c98f038d121a342cd4ec98aae3b22776c8a710a93b262b48855114e1f344528ec89dbf155c76f49f58db21be44fa87011dda2792780c6f913e9200640c88009dff0e3c77ec85d10be205277dc7cd02953be628986050e913bde42a8ef5914e2292779c5510cba1df2778c5570e320d8c3c34eef8aae1c641bd87869ddb15143a7810b1da7050476987c886a31be438083509dd714042b44ee98a8e15d2773c7871dcb22944538ee3901a0e3a770c67d0f113b7e29e8ea71d9a226426b889b10ae15a276ec7530ab20474157836d0682201444d87cf02953b1e2ad8ec69db70a341c84ed9878e102276bc89b11313b562ac835b02953b4e42f88a10ed53b46055806f17a53b3e44d88289d9b155c3a78ea70f0e2264765c89b11513b260a584e50f0d3b1e2888eb29d8b17343c94ec38ed615a4717ce2f11313b0638f855f0be6166c3b186890f253afe37e86290b353af636c876a9d771bac37b859a9d73217c3ea4eb79c62050275ac89b0f853ace2a585749d63217442f888e9d5f0d847048ead871e1f34755c8a710193aa62af871f0f293a9e3a7876a9d4b0504751c7cd114e1f0233ac55b0ce93a862a78e9f8a1a133274ec71f1d371c0474cc50d0e893a5e1e183e0831300cc0c44e958a9a0ecc2654e938a0e04ca2edc41b1c4d17662ed85d909f539e639587949ccb05ec2ed8e648e9705ec3a5831d09f6176c73c474b82f606b419a87210e953a464478e8f90be1ef2746c09101653a2e2d983f90c2508d62d7866e8417189c0488235041502f604d8536817302e400280bc9d13189c1034e878d8616bc2e981d90c1d3a162de870a9d07174c0ec887280b3034402c84fa9d0313ac2768e409cff151c2664e7d8e4639ee289860b0e8d39e603081ae9cef0e6421583b09043214c4104e758fc21f62739c3c9081139c607e8e6f807a0442736c61f0c911e063528780875f0e641d74e6b8a1613ea734c5b10c21399e35a86109ccb01840d8474b8bb613ea3a1c74309da1d2a731c5910d311e763ce80009cc318bc29b4e5f910621c272ec17900860bbc0ce44478a16133221dc447087614da3f6c8930fd91e9e3d387be9cb714c422947818c36171c322857d10de224c43147798ef2149c3c04e5980c213ea72bc5cd0c2139560bc803f04860652439c05b035d1e8e3d188728fc3224c3f04e5382f2011c2e0819a9ca321bc32348678afa1e8c433446f8742017423785d507a1189631186250a6d393e09383269c9b1fb4449887e9c97189c1044e49873e011c2e083be9c8f143426744578c4e19ba228c4570a4a1142617c41708a53046441881e981705e402385c10331302643887db91061f6a0c6c5a9005e0632603c631013a082a5f3c6d105852f9631682088ceb151c28485728ce319c42c0867497c71ea45f0c8a70f99035e2dc877681ab035400680d684c72f8c1318c0904b22f92131c26304ae2f825f1cc1117c609bc6034271985e09c45f3826f181509c613c827117c130be6048be504e630ba722c3931c87222444588109c83156c2b787930a6211c230bc87b1059185630b857f0c2938fe1478281149930062ad850909f506de0df81b7180138f62ad85110ae938ee2ad84a5082611ca71cc091045202ca1fcc3f907d613ea71bc62d0d3538d631486968c5738540b2840b8272007a202c40b09d61012314c62b0c5214da04fc139013d38ce44587c49c631f0c717c89b10ad38b6207842c908b1c8438e875f0b3507e60bc817b03f11e963d288449c57143c2ad84a91c4e14942b84e298aba0f1c20984a308e5389e1e3855b095211ca712c55b095e15242b84e2388261132710c6d505851a7e316820c8d3b1a7c2c4869c9c3f04cc70ec7cd114e1ed270dc72b070d38663c38e178faa217c4574e15823e04dc0b246638b621832328c6510cc6166a709c29f093202ac0784e098ab23822708c6530cca166a707c3571c1b0abc1834e0b8a0e1cd2704c3611c09381e0af81370221381608e814a9c07154c25085010ad5380629d8553092e159628085648127023c04985369bff03f41604dfd82e206226fdc03d0169) (ReplayFast.packedGroup 6 0x3bf44ca503b8aa6141c2f58f4510ba216442f888b111e1ee439b84e51d4140e63ad853f0aa639e4519811b1d421edc3dc889b11161f0c42c8f510ace28a481c8497148d40e62a8865d0e0e1dda81bc0cb029940d62af869120671e4c3cb872b070140c627f875506ea3b22817c7130e6d40b60d08ce4a057215c44d87c3028539e62b0837f1cf13ed63aa85571f6940a60558a46a04f132479683b70cdd409608590239fae0e52810c543203f406c1c5501d89ca1cda80dc14113df3ad440747ff8fa2222c3ff89eea033051c2a58509202f156c0b38574a02b0f0c1f25013907a1ea2808c0831ef638945268ffb8556291c05c829d1ff5364e0418a4d053a0aac6c986151c4a291c05c80ab18bd3ebe2a18faea01f3dec2568a451fa22922806c105201714344fb50098e3e1d12429c7ef0f3f0004429879e8faf14fc2ac87d697cb05f45f25007822e04ba802c06d0265299e0558a66a00702ac51b50018a9e38167c684cc86f715641bd8e049897291c05c80ab092e312a7b2c4790916125c5248f65148d3da67b48a469dfb13fc2ac81171df93d9e2ac8f669e6f0f1c79b4fff8a8602ac07a81450f573ad43d54ffd8c2e1eea7fdc0ab18cd1ece40c87b29ff3020c040806d18313fde4f887ac907b229c41e4ff5806e01e27f9c5cd0d2d3fc604182991b293036041808100da30327f5c0350165392e2ab870f1fd504d60be8e4a825704d426c812a9fdf152c2f585ef149a3dec5224fed86f227ba7f5c67d0d661e2c7f4cef510e93f9e0828fd89fcb1c7c37b8fe38e823ccc78a4fe18e323f7e08d8fdd83423f341858fdb9f0620327ecc51902813f5e0978fd593e2204242dc48b0a7e154c2078fd30f521ebc453887b107a216c22e84d50acd3f4e055848101e13f462f7850300e20f0c24383e49f9f21847bc83949f9b0a141af838a93e7154c7af885d10be20544f94f7390f621e26aec5510cba1dda2f9c7210be61d026abc11b1e79325e6ab8c9704e635727a3c5510eed27a62a989e89e870edc2644efd9d421ee444588591e893a860978133020a042c0398a29148a111e2a78707088d27de37c8f468ff71c641bc81a10236140418587fb114e1ed40978105021628a437d8ea093e70a141ca49ef83420c2a4f4cefd1ebd263614283928fd722b443d87ea810727a44c689e913e627bc2ad8f43069e020c4fb872b06fe3dca7e5c70f0e9e0d9c7734fc98e6a0c86190889893e727a44f9898d9f8e26324f9c9e906b227cc4fb8f4306fe37427e3c35b13cb15644f24ec19d820e427e2c38f1f463f0e76b880e9f8315140858f511e3e04ba7dfc75506ea38662ab8e189f53141c7d44e338a8602ac3dc8e33027d27ce4f48083810627cc7cdc5570eaa3e6a773c5571dcd3ef636c877a9f77229c4528fb49f73043c086801e9f6f13fc2a9853f0ad2215445388a50e1e1d547dac3730f0d3ece2f483e49f63153c3bf4faf815604fa7d6c4130a6d3eae378859a9def154c29e874f1ded3ea60978e910e693ba62ad85091dd13e9e3e081428643226c443431f863e13e41904fa58f92217c4504fa38ea61b8c3b54f559eaa1cc270cce1902953e863958f9f8abe3dca7cec70709993e6e387835d1dcd3e663e1889b1f2f203c7c74f9591060e424f7c9e9010627cc4f78f938aa63d7c7c8c85d10be20547c7c359071d3e3608281409f17226c3e181409d9b1c3c7664ec38aa613fc29e8ec29f130c1c7c3c3410ffa3e1644d88049f07229c3fd4f819dea22127bfc8a71092139a7bec7250e52166a77ecefd07253dee2ad84b50a1e15c27bcc819102d3dde456884390f6210a7bac0ab02853dce3ad87949ee301bc0994f6f8e0e153c3bd4f6d80de30827a1c08306723d0c4f44f6b815601bc5eb4f69817202ac62749eb8ab20dec4f54f6786ee38127b2c691078e104c2384f638e0e3d1a7b0c7131c193d7e27f853f0ad13bde3c38ef70ad13d761b58d209eb70d5c1c74f59855e0d027abc5030bd21cda7aac4e107c93d4e2a484b30ae13d4608581409e9f01bc0964f418aae1c647a04f4d8c9a1d7c3bb4f4b8b6a065a4f5c74f13d638127a4c4fd093a159a7a3c54f09993d1629f8eea93cf19f4359435186ba155c1a847d79dd6045c430814b0ce720643eb435190aa2174453885f1006229440a83430f12096c1c8408393d219cc4fb89e706a2020c3918e989e870a8c1458d949e830de43c34f3f91161ffa79ec53f0a023bac79cc12f1d5b21644f8c88b0f7127b6390871d0b3527ae70b8eee810727a433989f70aae020c4c6836913cb045c756814a8107158479c89ef1e7a1c8c092832d13ca042c28883510e82177c041860513d60204282806f026a30ac27d87bb06a60f0443d854b105a15c423c83e4810727a44f882ab053e020c4f684fa9e7b27a433989f713cf279c79dc7551d553ce64f4867313ee3b961b38f289d570d8c7728ef091073aac452488191062202794c5570a7e3ca279bc69108e13bee2a9856710aa229c08b83711df53bb677687cc9e6b1d8c3b0859a9e671d8436b46738ce627a2798c54d09993cb61d984c89d83205475c814c91970a341ca48c990be2172339c3510e3e14343a088c911963b0446588c906a21c7c28687410e8a19cc792855f0f263cb44f888cb11920d4438f850d0e821d143398f2507020a94146832d1e5f)) (q (ReplayFast.packedGroup 6 0x20c2748351050a27cc14d83951f8e204c43d88791022222c444880d114e1f34356881713311ab6041829b0eb6157c2f585070e6e1ce438684e50db21e4c76a8677054a1ab46ca863506721ddc73c8547132d205e27482ab102d052e2ac81170295205e3fd83510eb6205a4f9c7fb09d20d44142875b0abe29c475982ab02ce205e7f88e7906710a161a884e90ff6020c3ad89f31d520d542a98285102e0e2a4f9c9f713e629e24fbc5531459205e40b8f011e8926760bc8f4a86a313a43fd808306a214343fd808309d20d445348ea114fa29dc14d855b0a9615c44fb838b06b60d5c4ce8a43024a1c8c77e82ab069601b460784fb07e20202750c35d181b0a641c589f780da204444587b913ee2f56082812a94d3154c7728a7d145b0a6c7e78f4486a30d447b18fdf0a9628b45408a7d053617ac28383951022222c44487b90e6e1ce42728a578db204bc52ac105099928b62a5875506ba3e6c53c829b07163b9c40884e509ae222c81287b9145a04bc0828f9c8d6b1d7c3ae859a89d31ad428684e89057222c41546b589d2295438f86b50c0a2f5235ac0830ff613a452a875b1d520d5438f855f0f26295c35a8e79181a29a44cb4a578ac62954274875b0e3e157c3c986910d1a3aa435a8e791dfa05ac1a58d0b062e0c3427d83a107a200447f246b589d2295438f86b50e821d2437d83328d6b13a452a875b0e3e157c3c986b514ae1bec2a7877694af0d2c1998dc094ab13a43fd808314aa18147608a5714ee3f347508a3a9f9b0d747f04f138b363aec38e874094af18147728ea114860d5c52b4ea18e462f5637c874094af181408d86f90e821c347ee4a5589d21fec0418bd514aa297453b80730ab6152c2b889f70966020405c8a6717ae3fec5ec4a558ff613a4041835d14ae30342a587fb010613a42b0857108f212cc0408a551dfa0d2c142806d0546303a52ac29900da0e2c4088813111621ec3dc87af01ea02ac8018a55023614140994a5786ba295c03989f7020a04ac5edc7b9111620441c74bd58a7e3b9452e807313ee041460b4849820a0bf2274cbd50a16020c3fd8bd506a21d6c27684e90f261e541aa88490a122f6a3dfc7bf07c220644184bdb94e62f6c5348e79132d0d4628583508f9720643e5435186a214247504c179e4204aa5eac7fb01062f54760901d0eb6305c5398fcd1cf22f6a60bd01d0eb6154c29f89f3182e40d44cc835b1e25305e3ad8e79182e203c44d87c31ea228b43839000a03b3b047b18fdf94ee3e6c5394f63a03a14fc2a98f5f1f36215c44d87c302823d440828f6314612f5604187fb17aa3f7c4248c0d14ae265c2828073022e04cc70e8ed490931d6c4f9884914b13f7e1a88ea1181b152c80b4bd58ff62f543ad8e790672020c14282a318192f6e51d83590e263f7a5eac0830ff60d442b08ea10a9615c4259808101722f6c531829900da02ac1518bd497b702e47cd8a5d14ce01cc2f7829917b61b1c5ea4ea19d42295a1a8c351203b3b9454043518aa613fc7af835110ba216452e885f111601cc2f7888f0f72406680e81329f9b3b044cb835b0eb6157c53490329e273f343e682851e253b062a58f7a94d315643488a69050a032c7604ffb85ca0d2a7f9c6f30e0a3c0a750ca7314ee17bc281870f0eaa0d7439b8885114b229c2ab88a50f0d26362ad8eb29093154c27e8ea10e1a26347af85ef10912636750872b147e0d5c29f8553131a205442f885d1e913a862af87950f260d543488ea110ba217c40a898c9f9b266481b8a6c9d4313f429f85531ebe159c2418a6c982f3f3451f43518a7e154c3aa83510ad1212675887368ff7020c42487fb1496144480c8a4d182e38947fd4c17a0321fec525855b109214442a58c170eb61c7c3c986f90eee1d042d78e56982f020c80c8a4d148a17b403988490ff6292c288854b0ab615c45298ea10a86291c37c84a509920aac0408a49087e0a7433d8777182e1d7c7f98c149d4301cc2888ea114663bf451490419ea2042c81fc7c513e204aa750c50502363a843da9039914e22945cc501990921fec52585110a96156c2b880831ef612cc5228081148e02e403980ab17bd1fee424850d010621243fd8a4d201e294c3ad8563203228cc73c8efd02d60a941a582891a014066280853f0aa6046c75087b9111621642508564a01f154c7a28fef90aa3eee45388a51d971d5476547fb8ff6294c286875b1d5214047dd903907011fee3fd8a330a1a3eee391853f1dfa28a47a8810b0f86226c3db812b0df201cc3a0860514893bf639186fb065a1d12770c8a7114a3b2e1b985571dc12e663aa8f40900b1c645cc8fb51d962012764c53f1c831d546c9c3751d9213645f7c4d71c312e6e1a5877897331d541b78f58881704dc20548498106293c2838efd14963fbc4248a4d1732294c3ad9019132a39e419c82ab1b260a742878c0c9733293c2ab87550e1e1cdc7dd88849093020c5278efd1496152c2ad85071ef62914039903f14a61d6c80c89951cf228cc19c80810e26046c5cd8b991d422fbc3da87bb114e21ec424882d09ce403c7e883c10ae2292427686911c8140fe0418a4f1dfa292c2a585570eaa40f60418f7b148a01cc040903b201e12b425988271492291c05c88a70a86103c055884d1726148a81dc55b0a1215c277ec5071f6e294c81d8a4d2072) (ReplayFast.packedGroup 6 0x381e29f904298c720f422d4c4b8a1a1d0c26484cd0c062f4a607c4c9099a043c1df4bf385560cbc7674bd3808a0efa5d2c67d06f21e2a4f9c50d020a042c77d84cc905b045c78647fb886e14da155c82d0a1a318c15584790cea292c24e8c4b0942122c52283b3149a292430283f1878e1002155cc63010601b43fd8a510a8a20b42868bf305560fc4522808113e6291c05c80ab17a527ce282854d0966129c5258a4920860f0c42c882b13e20f841d28f1a87e301b425a84b11496291c05c8fe5015628cc5e98ba50e460fc473b84fa8557318c041806d0ff629442a2882d149a0aac4f9829d17da02046078f371c7d2fce631808300da1fec5288545105a19d45f98a4b0102410c6258ead1c7d318e416850d02de318c23c8e0698c705bc2a3808300da1fec5288545105a14347a48f4b148a141463184b3095a291c52480ab10ba0e9478d8f3d0995318e7a58c629e9320b42868e069e7b1edc08281459d6a051279bca4b13e221648214f1b8a1a2f542654efb8e0228a275fc0370076132a752c54d0ae13a261dd84c89cef044c2b24e3f8a1a2f5474a4e078a8e15c2090c121003d229e3768ebe829315540a4489b8aa63cf22acc5591d4918ae2b0862a912b158470348938e323fb2445c5011df522262a28f5090f712ac79b486d8aa63d220c4c5ad031121962a28ea690c7154c7af485f8ac23c6a428c17d1d1106f62d38e76836f06f40db484f851638fa0c6c171031905362ac814c8ad7154c2b542b782ee0ada1d6c39907590eae1cc83aa87630e641d8418782e2061a22ec55508b91e1e2ab8786903315640a447898aae1e223c2c5570f091e362ab878c88c31554230445b8aaa116a22fc55508bd062e0b8818a830b05c40c24809903220223fcc8190ff11ec642f87b08f93217c3e4482f90be20ba40ec895103920de43d88368f5f21ec3d74835911622223fac88b0fe91e8644d87a0904b226c41a47f391361fca405c8a71049200e4538802878b202c1e2484d901621b2411c80b104515f6449857c8f3b224c3ce457d90c615f2425c8650af9148e4288522904b213429147a1909e148a273c84b09cd0f1641283c480031e840004fbf8e1e3efa822c5cb034b05cc0d250438a02159e2a98566a07b0054161503785b21b4407f831105813cb6285854d1e591e2e2ab878aa06b1c4c7054fa78a9e3e9a762c55f1d893c9e0bf8f269d67157c7594e7d865e39f2439c17b10e52f9e0bf8be6a067175c71b4e2182fe388234fc17d0d3d06760bc819c833705e40cd419782f2065a0ccc179033106560bc8194836305ec0d841b382f606ca102c17d040915de2ad85768aeb156c2ba45738ab615ca2b8c55b0ae106be0bd81ae835b05ec0d641ab82f606aa20ec3a308390efe1cf83be88e7157423945798ab615e21e8c3a107a108360be820c840f05f4103420982fa082223ac55d08e911c62ae847088ef157423b479b8abe1e6a3c9c55f0f251e5e2af8796858705fc16142c182fe0b0215ec17f05790afe0bf82be9bff05fc6ff41638ac2058a0aec56102b9057e2b0815e82c315840b047958abe1e523ccc55f0f313b562878ed4a03b1d6c7544f338e4a3cca105c17d04153a0e0bd8e82980f05f46034e258a1e389270ac5611c29406601d8078a023177c3a150018a020dfc77d899482cb15840b24ecf9d9e04ba7b2c55f1ec93fe61e484fa9fe328cc7f2c11b0acb14042a981331d5a15927f0c41308a53f7e2898fdd8c0a1d027e6c11b06153e9e3818f429d8b1ca47624f9d8e061bc47814f638eb639e23dec5ef0f793d4e3268f7c9e97151c416850d20213d162ae83c709f53c062ef83e69def0de477b4eeb881a028422947cd8f9a229c7d349f3949a0a144f980829dab156c2a484af0ae5355e2a98d569d9f046c5194e5f8a8a3c222b4c5450aa61f0c2b4481f9cbe207a3e1c85711361f0c750c5450281318e526808305560a747fc4a7390521edc09684e3093e0f9241cc85f107129a62ad8f5290bb0f0c71683e11d9e20d2416c28514a215140418a4f105a14242858a4b148a1ee62a98eeb10ba216442f888b111e1ee453848998aa63d12416ca4f0a0e020c142889914e629342f5882d0a8e0aac14e806d14d23a5479681050db204ac7488738981f293414280830cea12bc4f9c2ab053a29a2416ca4f010629cc52685eb113229142a387bd80e6141c4f984e509c204cc3dd87bd10f6217c416888f07c61ce4606c3a50db213225d7c87b09c220b41f24a73913229cc5cfc5471ef529ce1428a5111321d4c1a78083149e2914039854701022e7c81e4899949605bc1428a51149e154c7a288571136020c42e885f111e216444587b914e2291444c87c310aa229c4268545069e1d4c0a08143175e1db4291810508463a545234a718a0e01cc2f7901894d329345288a470ce202e431d80ab18c528b62a9856893ef1d4c76149f38a0e17bc4f9873709c62234447887b10be20b43de83e302560e9408284ca93e7141c03985ef133304cc748873690f30dcc77b48178a92129422646ad8e1e1d3c2a286e30e6a221c1a8c89b11321daa142c2850a1a020c3fd828506a21d6c7548355181913a61728332850b0a141a884e90ff6020c40b8999053627cc1ca880d1022204c453888b10f61f3444488790d5927ce2848a729333142453848178ff6))) (q (q (ReplayFast.packedGroup 6 0xaae310866e827f0aac09f8ee88e6301540fa45798a1e12d42bc42ab94961cc4155849d1492142c52242ab9496381c42c89f105561f0c522884f80de04aa3e1c2ab1496381c42b87c30e62213c0a28a46909f142c2a7865d09623a541d990a88557292c703885913e220ac42a8ef50f86153c29f8501027e0aac082810b209228a4276850b0e0e2914268806f074a41d484083e114662fd42709001065600ec529807b0eaa213c72747c38e62292c2808a511eca381c3e18a5113e6293c52585010e623d94703885913e22934522806f1056215c75a853f020a27dc84081430a9a40a2526ca4b14a21cc42808f65027e433c7b449f394961cc42808f651c0e215c75a8ea1027e419c7b447319496140452684a11c0e216441a882b13e21cc42a789f3149e3d7c09f8f69149629344f98a4f0942381c42c89f1106a14046fa49f38e62153c5258a4d0942381c42c88570a021be44f98145148e3cb4522806f2109051605581448e63292c52684a11c0e21644f8882b106a140452890bb0a9a433c522806f1e02293c2f483e509c21cc43e14f01949629342508a512176433c522806f0a9a381c42b853f0a0214348658f01074a1322867ca4b1c0e215c76b8f2d219b1b6472f50cb8db23b5c75a8a4b0a7e419c82c50018eb61cac8008794a1930dfc0af50c78c0e1d0a524c2ab08f2127424b848b148a291c524860907660fc2862c5310efd42f62e6869a9ebf29140378f5e8e631cc408290809beb142c74a8f2d020a37d2842c82b13e2421285cc375029542b602083bea13b42744564f6588f214f424e8497091629145238a491eca0f1c2098a5308e21d3c33b8a2d10aa3bd41b987889fe3116c7bb87849e03292c2b38ff110b21d0c4158f00816f023405b508790560f9a73bc60706621d0a427c3550f0d04fe84b8479027e39dc522806f210e05bc2b6856f096612b45238a490156412409587bb0f5e213a855c1250e560dfc1915087a12e29440b7856d0a8a39dc522806f08f2141409f84ad149212cc52380ab10ba0e942b784c90172132c84382f318f5421e522806f06a643145ec50818a0a1b6426883a51e87421c1f04e77827e425c25a816e97e700ec03d4a738a161bf47a148d98e560dfc3cd484f819203b209fd09708f229340b7856d0ade213c46c8a4717e6293c28385430156412409f87c50f8e3ad441a89f1106e39dc52484a9148a01bc2f48a729cef141c71683a5099237d636c90b09b4f10c465dc8370f8d2fce46c8a47109e425c0b7856f0ada293423c82ab0156412480586f9099201140a287b7107e236c3a18bf309aa141452284a91ced236e3058603077d2366427909702de15bc2b68a4d08f212bc2528a45149201bc28283c311b2293c2f483e510621e9c824812a91b3213c84b816f0ade15b415588d911b61be4264843f07761de43bb86b506961c8485f484fa12e05bc2b7856d149a0aac52890bd148a01bc8558a4f0bd2213c52484a5148e19c431d8df5186e07c48408da7190e036c75f8cbb132b014403d484fa17a291403785052156293c5268a510bd24254519909702de15bc23c83c307ca209c5f08ef50292265409290ad14a61cac4278c00a15b1d3c792c70f2159213e5268a45149e17a446c88db109e1e641a785d51bbe198c7924149822e031c0a450ab94a2293485590b9148d42ae85e8a4502de425c2528a490786419c282806f14a215bc2b68a4d08f20aac8638701217e1324386871f074a294c1f0874f0cf642aa863ca4500de0d4c6158cd3218b3afc861c07b2183003c08850bf8e020cc43a2484f82b20a9c42780c9194942f684b816f095e42ee5238a51149a42e631d8671017202ac64350b790861f4a85ac6b50a6d42ce3a78784a16304bc857c4e50e6942b633d8784a1571e1477a8826828b150c0a250a9889a114420b90a7807a02ca852c4150b35428e20a844c85731c9c15c86d6a14314843c244e789ce185c1f2509f8b36106434584708d5b141c356509d9086117a84dc74f21331c3c3c250979e7a05ba84ad0751d2240ba849c03700f5424600a8110a11f00d4227508d907a1182845d0751d2240d2844c79d0fb1421e27181329ebf17a47af50858a1a402c37c8105099204b41d2908389c60f82840c035016e003403d4f5f87ce0f941d284e309c204b439881051ebd41fe3aa907d8e1e1e1a83dc6870f15295636c8a54a0f317cc35a877aa0ef0f042305075823604ca7f8c2ab065e3fc2839c3c308b941c675f807a9eab17a47aa4127851e03ca090c127024141be2888570a0db045c40c506b97c2215451650698a7e28b442a8be11031419e2a689f2a0cb11847bb8788a0c7215c2b347a58f4a21f2830c53f02813ece1e18fb2a0bf047c00f505d8e1e416e3a78786a0b33f643b550578c761ac27c5c8570a7e3e2a82ac70709a1414e2de83bea0a3104c238504f8cfe118270cc75506da3862826c40f08b9040e08f8102a0971d6c3cb5049820a042c26687071451212e3cf884aa08f19f43c543d587aa3dfa81dc5b3077d3fb630484049c9f069c7274f499e921cc279ec54720753cde41a8f371e7a0e947afc6d909a13d2e02385c103393d2627083de9e7b17a439c4f37905620d42f483df09c21cda78dc5070ad53c363488efb8eb61e4a767cf9d0f2539de524840f0cfe116a71fc40f08b5) (ReplayFast.packedGroup 6 0x479a02dc05b035547c630d8646a3df01540d751ed80aa06aa8f5c0550ba606ba5e6c359179947a61ad87d69b2715143a98d92a3cf0d648f2c37106e627028f1c04f0349171e2e385f08cab19542cd487390aa2f8483643058bae21ca181c30509ca0c0a8f0c0251bf9477e2d4802b23bb3024323402b805637f28edc3f71c9147663438788a33300d48cc51d78c4219aa8eac50d0a9e1be4264468f8d1e0f3423850b58aa242d28e9c5af0b6e1d027fec4fd1ff9474627e856a8f0316743c04f498a0617a47a451cf8a7e3bfc516516798c234ec1118d9a9f03459c1034c03807616cc1fe83be97f71c3c7c04bf98a9e14da4ffc009002e02ca2dec5b90b7a1de24fdc9ff0bd227ea0dfcbfb038a06fc0e48bf897f72fec0e381bb180534ce8e78d9c97f734cc5fd51cf9a9a087463d51c1a38235326a3cd47042e31d28ded1cf237a316c10c8c52a37b086c8de51cf98f2352c10b8d7e830f06ec0c351cd82a2025406851cb92f217a44a7495f8b760662247d1c9091e254424a894a891f126c247895ea39325cc4a7848512d5471e3d98860a38b02ac07a51c3894a15c28e0cc7b042e36028dfc5bf032d46f61118d36a3770abc6d640d78a9e1c0c06b84c8a3733ad409e50639d6a418a8d9cf9f0e4a1d6c8d9879699af0b2466b51b79a7e31541108d52a293452439b51b58c5a081a699c1c11a6546ce8d28f02a36314fc7188f50a35f078c0ca51ad812600f405951ab8b76065a7afc5d71ebd46a627f8a2ca34f07fc6c051a58a9e195c3818776a347117c28b8566a3430a04675519f820a45fa89dc6092275467629d8566a33701048ccc08d01694656055889910ae3ad48ca5197812202d28cac53f0285464e280849d00de15ac7569074a323010c268518f8086011c265518d8b1a164c34d51438b0e00242cc81110e16133281cc8992072215274ac77d1d9e1dea52bc83513e2295a184c50b1e5a3a5436c8105228505ce0b981770611462e28e845a9ffb14f42b343e78a0e17a403781331ffa0f9a8c4c51d08b9461e283812ea12b141c84a4a578a0e295c81a51858a42116a6ffc5090a8e460c3688dff2309450e3899142a30313248c084cca30b1c2c2de84caa307133426480fd230301140884f818e6a3e043c244f7800602d220dc0ab092603b2091ce15024605943158533079e11ca091c4f7024611cc20d801ea2ff142c74a4f538a16102201ec03d0082132a767c75b1ea63b3a8bec209180e39828bdcf7d0f31453e01f914ea2f3023406951778a0228b28bac5f1109b21343ef4eb1812e1a7a2e4d0351d6222621e2c5c907893ef629c8fbc820704dc08146d5857e1b54368877aa2e71544334877ca2e3215c44c516f8236445a8b6c469097545ae207845ea2d3092c8b3c25301220832858c50721613ea636c8fa8a2cb197c3be4f758a863dd282fc12320bd1fe63fc82d0a2c7042c661516189da1e52273c5550786139a8afc63b0ea61db28aec50700de41d22c8c5910cdd456e20e8536a2b319043b65153a2a6456c8ac8d6ea2b7084410e8c5aa2b3085c63051539a76454c69b51578422087c6bf51558432366a8a9c21318a545462df819c9e3b045c78e814a87ff22ac5cc43ef87fe0fbc27d45d18ba2173c27d51118b6244426f2cde51b660b246a648a5914a159a8a7c5bb048e06721c4c5610abe0e2279ccf391c01453608d812ea2971cd48a4ceb10acd451e283883513e21cdc272812ea28b12b42bb4801900222c28a1c11b1f511fe63fc8890a283143c2ba513fa072225a89ec545028544ee1e384ab081144e62509042a26f449442b51358e0a1de2899c7f10f46191a898c10b025d44be32e8e22a25b3c8409648a5914a2152895c7c9100d44a6036812aa24f154432e844ca24b3ad47a8512380da305a890c8550cb33bd47da43b5876a1964226511f91421f24444511d800a01ea88dc3731b85446640587c0a22f042c44d4ee18eaa3b843e05115807e02ca7dfc1171f7d279e14789e6a227025c00f51118b5e1de2887c86700ca0002886c57d1035442e1b887d69d6f3adc44c51099d4238c67188898a20f3d9c5f08855113144162928570a2071b64880c835206943fe0488208a1fb3e0c3da50fb8d861d0a87cc3a30a6d43de1be814ea1eb032423050f38d2211c2878cbe12171386608b87191c313bde38c8ef6a1df173479a4f418e9e3d0284ac06f0bd24252876c7950f3240243a487630ec217342d8859aa1d73cd43c950e9807e0672873c70f0e6943963878fb4878b0f1400050e38c161d22870c85521bf2f8441650dd8332000c0d750db90461f7a349c6950d26166a86cc5b9077d435e41788a0a1ab0f4427d50d38ea6202a514ca291031434640c87d30cfe210c23048099012228a867c8c914591b3e367870aa1972efc27d50bb8cba195c1df50a9811a02ca842c3c708e1419e35a8776a0b33ad476b9058a09f14842184f49906a20ac7a450499192410a7a9c6571ea540a6207880aa00314cc2294f69818e05327b2c3c31c7d3d7e02d81b29e03032422e4e51815631c2711c4a71c4537d62be8e508c3b18744054a538e3e1d22528c75b149f1c7c3c94a4d820a3a82524c56109ea2922525c46101be1aca524c79b02a614da523c71920b52916301859a94670f0c8274a2989c611724f9c3a5080d1f0e23084e31031)) (q (ReplayFast.packedGroup 6 0x1c1c73f52e78db239fa972c10b1e393ec63838fb0a5c709f41ca52e186ca3c7296fc3551f414b763ad8d5ca5b716e42db84c88fff04741bb87ff1ecd4b661b88f1ca1a312141e180cb21a14b5e7508f1f200d0ea61d4884aa5ab45fc1768f2c9f4b3e943b652d38a0e438495552d18bd217bc5074e319c6244f2967c5890cd9387e08b8e1f10311bd637a82b8a59b14f48709176a08b0e444f78142830f061c73a9044a59715f443f52c98a8602bc0a14baf975e0532963c585003d4b1624e80f4a5870eec26852c1820a451a3d2c67f0f494afe0548142a57b00f405a404987723afc01e918f00914aee7408691095a1494293847109ea1e4a915c63b0a8a02ac24c81430f8e1f2c41b88a324553d9623d8f64a573103c65dccbb08594ade27f92aaa56b037c1ca52b38ea63f0c3b552b1894a15ca957c1e71ca94ab61dd8c148d9f14c42938f2d07661b3c2db844ca55714f4516514b89fe452a3d2c6b30f4a1182857c4d9215d4aa61ef9285853e4a12953c46509f53a162658e8509994a967d28142a5470e9493f41c39a0a2fdc0e18ce093e70f044f952a18a8602ac14f814313de0e521efc5e90a0620d41ef84e11ead4a7e1a68d1c85370a6c1ca529d8156369c7ba504d88fa413294dc5eb0bd2281a94cc40f250d3fe63968ff894430a6451052978d721e4a94ac75b25270e043ca5291870a34828acc54122b14a3e2568f3ca51b3b14306528b8a1e12a42b84e459c8a1cd220ec63108394a262408e2ca50f120422e528590220e5273fc5091cfd4a0e24980f4a50309fc1c9523789320a3c91b442f8c6a10ba93fc1051dd949c6284803d24c1499635a9270a28b04849328f44981b17a454a4739895a2ca21efc83510561ce460683de97c720441c943478a0e1c3c1b48346975f2f8c078499993322ebc3dd4e818d2212b48a28e810ae149f67818792a4f701bc5ef52798db23052748c50700de17a40998e910e6549de3898734a4eb16bc306485390a60ada1b0c36906c22bea404c7530a822022939c75b22c949c63be877b0de2384226dc40f107a202c26d8e3e86eb0d6c1ba8b30a4df01cc0994ccd9a8636ac1638ccca4db16142cb870aa4d716142c6860ca4d317443065267811a014406846b78d6e1e4a7fbcff701e54806021819a868f1cd4900888482eb05d40bb8346858703f416152658e5a1c9c70852638b0e16543374e4b8bd2392a0d5c1ab035a017c2ec52618a1239fc8298eeca4bf0fdc75f83bea4bb3bd45d2525b813a0832735c3cb1cd516462c18590886705e40be8248885f10bc28b84329c970a3c72552598d4617ac4fd503b87ea40ea92bc0fd05ae0b0292ac6270cd548f6028807883eb07d491e81faa4a71cac3cc516b8d0e03248b5525187961022927c50b2275493623e919c8b7716ec0ce524b8b7e066a880d10111390bee38988351e7e40d418386d9055a0bea924c75b0ef9491e125875f1f0149162ae83c71cd51cc639881faa48701bc571524187921772404d24103fe2022452c373114949063a991588e631cc403d480990120d0a79cc11b1e7148fe0379080a47b01540d9523b892e467291cc1ff0685409e285902686430c84399438d851a0d6433f838d0d663dcc40952378cfe48cc3d286b0a3e70a34387867d06ce47ca91ac4990cfe48cc3d29056a46719fc8b54fc39f860e42918c50f09523b62917c2990526020a7edcfdb060d3b8e1b48ee317c2489a916c2ad05fd48ae3b6904f8a32413a914c72d079a30023b4c6e30c761da2913c369029548961ae92239f2a47f239bc5070e6d26662838998a4431c4c3878adca43f0e8427d521d8abe153c3ad8092a43732241648c6aa43316042c48612a42f05fc0bd8324a4170d6c9055215a2d61e9435947338e66135c39c52138f1648467bb916aa41f1c3c3aa867b1fe1483628784a90ae5482e1ab835d1361477e11191dea2bf15048af5131823644c2904c5072009422e283908a974b1c645d241878b46061a8aac21122a9481e283902ea0eb141c83a50bf8a1a42fa902c74f1de1470e2a491c2a35f00e48d75203812e0812864c511201121ee09290c88313157c43d417182e206220dec02d037948065f0814a9ddb142477651ff8a9641ba7d3c50b1f4d47f63aa91fb86ba41f28e5cc011e7a119c23785d5096a1a6a1a2c2ad068a07f412782db049935f633d91850f111c9639487251e6a3c0c3cb446b98021754235869a824f01bc0934d358df61de240bc39f0746205a60ac5090a8e1322602c1e3033106fe8e58972836f06fc60a81b71a6a070c6024d479a8e35f28fcc4e5029d449e25390f3873e0e8c8934d5b87460e848794d3d8cbe0d243bc4c15837e305469e81b91ab547de28684caa26f44dc70351f5824a0c9a876c18f05f1188e8eb866b0c461e4a82bc49920ad0fc625583f09ddb151c2654a458bf629123b7c5110e3e43b23b4c7690a321dba0b4c55b0ac205a25e0d0431dda05320e2cbc1038929b65368687150143762e981cd0b6a43725cbcb3b0d0e2c920e2c1c5172d47ce1c988830f152f362af8561070e2f324afc03f12bd2f160488204978716d401f81989783174c0d64ba18ba60c540d641c98b1219ba0e2c1c51742070c5e141c5838a07225cbcbc1172e071c5e24b958d9a03dc15b4999822e26620e4c1c917292ece5d9855f0ac2) (ReplayFast.packedGroup 6 0x26760f2899c99b7195c89a468b8d164212012c02523c639d46fe4c93846e46ba3a5c74b035500ae2d482230055322e34380c9213a1e12138c54b04e1310641e8ef51c7e13843c24bf58a924ac25f4c49520852ee6717919c90f313fc3878878976f042c8844bad919222625d0c54526cd201e1b89239265a201a3eec75324711f663a983408f3314f479546b7a5961b9a307ce790a6a05bc43d45cf9cbe041415686d905f909c613891fe8af70d2493943ad8e9e3aaa1ccc4a508e90a9638c836325f109e676588b11ef2232a030c061035d09c63ad871f0d6e1bdc3bb426f84e60d0a115cf150ec2293a114c53d0a02433c7ad42098cfa47e20eecde11a9a08646c041ad9efa3bea0bbced7266102ee2a38ebf24c1022e2d78742810b1c7c3cc404d998607742e78d051cca33a42e9822b009a06b45db85d30b62183c35e8e8306020c5404281af009601541388023011602ec6468cf304f233ea05dc2c701ee05dc9cb87d90fda0adc100857b0f39022e6458cdb04de3362042cbb70ba616c43078e830d8e06bc02a8bf70ba606bc006831b0b62184c1e98d290452008c2d38425075a02140708c8a810b20843ee82c707de0632026c22b176e3a0c2e980f702ee0a9405d8cdf19262ee47438e8b005e16a469183990412349c21291eb17ea01341ec83ad103620843ce87dd010a022c0c68cfd07df083c10242098d8e0fbc30a40bb854a08ac5db8e830ba603dc2d281ad035e2e84180831b0006003402a93930fde1fb441087d9219602ec017818d041e082490c83d3075e08a65df8e8b1a4902ee5d68be91d16008c66e83b1037a107c62082290175432e1528cff272e322c1378cda9d0f13bc18d8ce4976f1cfc2e981ad035e0c6c03090ca854b0b1c1658cde84574e645d082a504560cf2152ce871a5908ae5db86c304560a9219ecd13067a33c29ccd3991a592ede5db85d30e7e3394196874b86361d2a9ccc6c3047e0a9286ec7ed272539962da90dd1cca339a86ec23705c6065a732d0dd046e3472672ce650362017c27d45cf83ba173c674831d035907760f781dd19c94e5e10c818ca72b0034002807ca3e3003400280788d4f1a9c8f853938d9a0ada0c5c5ab059a00bc0c5519ba33646642015391824a4d549c7c53502c93dc62828f70a71b01448bc538b826e057295cc5431cfe305408283a5257204f2736c2191cd94e2666182c71a1136ce6a68cd3058e36ca8c6cc2b07b6375a7afc00f002a034a2ebcf5f0bae03548c6869d0d3639e42c08f3481f703ec09d53878cf64dda9c2c83d2465452627f9148838b07140d5538389fe41a29c0ce01238e03c275ecebd1cfd4b1e0bc92c7033549662da819a93f749644fd85ef15514dfe36882bea0c71504055906322794df62a791a51f561dda900c2f524011aa62ce85cb07ba1aa42f8537b812e08328b3c05100f600140694c53a2ce314a9bcc4d909c60f92024c50b00912ed65da8536a6ef20f477a90a0a6eb151475a8ed71d424b9c78453738f82225c7508e5f25cf0414973427b834209ea634c0ab055e31a29b8c69114a14dbe8fb870aa6db0bac9255167a6da459c10e8c78a6db088c10f8c6098a7352c6299166a6d7176486a53698eb63c62317c62f040d4d9e0858558a6cb0d2469a53638aaa14ec8145361881e1204064845f26bf404c7e9535d8a9e1d6c3bb535b81f60442823c367208d049e24f8126a6b30d7c76d535786b2473a9aac72b0f354286230845f09c242829a9c0210b3a10ac9a8c3db075944e611885ba9f9f0a7c7e79138a69f14fc516534d870240729a5c6f725b94d2630085f91e691f0e41e8be10f854c3e3e9930f1086135423053478a7a410a744c6fd0a1a3a22919c47f2465496e318925a9497123452543e7893e0f9a8a1c01b22854d1608d8fc090bb11ec42e53438bf21d02319c4150c654d0629e8f0b25554cfe37c8f2ca67b182c20344018792100299dc06f18690d461a8880ea673181c3a451f997c23bd48fc878a98a7088462953378e421d22756cead02594b0e8a892c303394cd60378a18a6670e8c1cf8454a6631d3c3b64d7d8f1613846be532f8e3e40243a086070665468e343848b23454cb675c814aa657143479853258c0a1012824d049115d47661be91d88bff17fc992532981b230c27d1cfa3152d41ae29d906b10594c9e14380f2a64b17d42cd5323893a128458653218baa1a6a98fcd391aa6086c62a50c58cba12c42264475882611d23bfc6690efd114e2288453098e431298ece2f0ed94c6e14f829314794c6620984a708a54c5e2858400a58318242004fad8aba3eb28cfc3bd09953ea68cf8b569e6f45fc79681051f51126e27f85e925ea126c42c92c11e6d4c5614790568f87031c3e14f5580de3d52989c41309464212988c5bd0d6928a65f0883d081e031c514530f8fa62f84421885523454c362098188a37346e4443530b879a13ea984c04508054c1e3ad91a51f3a4c167998f02a6071d6c7794ff38eb64b747f98792a603002400d8110a5ff442c58552fd8db2439a97dc4cd09a2142c72447258e4a1e5297ccee725ef4bbc1c746639d8a49d43318776a3a3126c8e852f5893615aa8e8c85523a1414e26590530999433e8678814a5e709ac67f41b997ee33840dc8ce8a5e305fc0bd8328a5df203c976ceb51fb14bae19b8d10a5d3)))) (q (q (q (ReplayFast.packedGroup 6 0x4414626803f19d633c41788cfd0b4a207c5f580231cba16d42e08cf719ea2084224c02707b60eba011c20f21d2336431a9105189a00fc678881f17d632fc0118cf51c9211249b392c28047083c8748cd90c6a4414626803f19d633c41788cfd0b4a008c410c82110d633bc2f8c1b5039e07a46718cf70b960f6c35585f08047008c10790e919b218d48828c4d007e33c41788cfd0b4a0ebc1ed8cf703d233ba40fd0e919b218d41078039103e44146758c4d19e24e540e88ce304be42a46465395841e00e48d7d3670329207e8748cd9041e00e431a91af03c6207c9bcd1f926cf0b8c67752e380f60034059481fa72a02ca321c81f0c8543a610c8cfe988f083c8df85bf21d2311c88281e11a1e086c6774c47989a078462351f9a3f2312295ac1ed0675301601c8c049a0f00ec86c433d867a341a943c1e10e8547e668b821b19e1467610780b885e30bc48a85105a20a088410d8ceaa20b33e41098d02989b3114626821518853e5e1af8e8a902b20544654b6193de232a4ccc1170a0e17a424f806f13323dc25a1c0a918e127a61ac828b0726203c75a89e916d23e5c5ba881113e2441427284e3106a203441e85071c8a1cdc36c85df1cfe04140958141027a018c037851701b2039c5a1845d24622d828c8c06f093e17a41c98811105627c489ad3791ee13e5e5d6913516d12eb69ba8f96902b2eb440a51359f262c7a882d187020a042c9748ab4a143046c52b48b1a6ea203a339c67311621f4c42180c70cf64282842c50f0952441484251218a261c8c19790e2a1b716b41d78171a1b605c2887c06b221d42060239190a0cb21ec29a88d8a0bf01bc24380ec9fcf417c27d4fe38786121c2304f8b8d0e419257fc7550f112bf638f8fe295eb3f643c342b98eba0ae2578d12123512ba61b487d695c33e2c44c4a8d8a8e14243808c15226a303a502c10527451efe5028a8d0f7e2bc457a47bf8f7e127424b889915c22ba442b8eb526ce45fc7f38afe940b1efc23c810b233a04f40738afd13e221645024afd821604aa578c7bf15af11e479e4a0591324e6a075c10b140a04f43e28eb513e2203c09580eb0729281607480e7110f0e547ea812a909f221c44788911d6a3a3c7bc884e92270e941f0484f821604f48fc812a8f7f2b5c9d087bf15d202ac4898afd0a22213c546810b027a1f043e287c71d6a20f44f88837101e04ac031806f00da2b84502860b24622bc42079399074a101c1e092b5250d213e9d0891315fa213c9d44e658a2204142a387010999244e3df8ae90156150c9d0908100de2b8448981051e7a3bb425483a515e239949cc49138f7e2ba40558913027a1f1441a925f93e242c2840c7bf15d202ac8408a8d207f042c81f813ca1031efc57485432742305c08285090a8e3cf473f8eed0e12497c61082e718551efe9d08913083e3894570850500de14248e18af107861efc57e9081151a4b8c7b8812b020a3bb41d283e10c2e223485752e395ae2b841e1806f0a0a4e843dd89f10c2e20441f083e51fa20e942ef8a051dda3054176810f05ea4b8c3985081878601bc282810b02561edc3dd8eb50fe6185c09e82d307c20f947e880a70152168c0b890db07611efe9d08e2515c214248e18af1078601bc28285490f7e2a34085812b0f6e1eec75a861707c20e948ea90808f7f141438093a3099204141d287be909f1c0442753a9a7424e9e0b38ee8a74b129479e412d8156151c2848f750f8a27c40968105017649c45ec4aff92261c043838afd1d862bfa9d1c70126554e864898af50a7e381c42b8ed71d6a4e84546939f028602a451e83491e122bfa9d0c53f226d4e7e0b78d1ca73b00d403d800d01694e6e79e8af4a47f1eac09e49138db2244c57a923f26cf127424b93669047208c1d849138db239fc0828913027a467675a880f1f1e2b5a489c6d901562ba47968ae11cfe041456b806f122524562439072922704ac4f888111f1d1efe3df812a909f305473f8105074a151c284856112261f149cd89f115e215c4254884f15c1244e60a8e7f008a04142a38913122a3a847d7813d15fe2ba405491ff255a28f421f93650eee4d6c35a872123394e6e3e388370f8a20ac9cc8ae91e5a2b84282806f090e3a5a9ccc54301564a22840cea115fd2f565ea9080a72f3ad47ba536795d23cb45704fb99f72133291fc53f0a02159c42c89f11056215c75a86d902823dd40828ae91e5a153491f8ae0a6bf1f0475a8ef510ae1e1c26b8a2ca6a33bd49b9532d9c224d92990c1051f5d4b3e3aa8fb506e622a47c29238a58b174430852b194521f0290cc82d1d4644f2900c1ff19e147e60728394a3c701bc962519da016475402286f90a1a1d143a083330b6617ec46d86b508761dda8abc62914892f8e4f88be2a2ab1ec440a51358b661d02884c5131e8941ee1b9907aa19f16fc90045a18b424d42865c40f26be117284ec54d07661132795cde31b0209b46b34f1586b24a0277fc6fb1ced3a2e77f88989d0f042c37190b0897712ec79684bc9ceb041473f4e6590761f2c0a14e2f811e02d26fec011002e034a3d2c0c90f49352e1478b329a7748bc09f8291052e283a04cc09901a534de2bf92ce9a4f13ec31493209a473dd478f915c99f718bc8da879299bf337c8ab91551add337e69d8d4b042a34da115c6bd0455337605c85510125) (ReplayFast.packedGroup 6 0x31ba51ac67f165128c60379040945f01cc60b4a278a9e1322476c5110e81239e0f3936c91bf292c80a44f785d237ec124408d811a13dc8bc486b90d6235e1cf91d491ab181c364486b8a1a21aa28ecef51d6a3f647784285851a3d3a012c025274e01ac142813f1eb6203c4088eb513e23dd428e8a6302363dc452c451d9eb62044224c9f1106a0ebe08d9078850b47fc14284a91d8e3b04712813f01720ebc224829f145e299c055901d02b20a9c65280c914bd112653e8a6b14c2407405581590a390ebe7ad880f1d6a20941d78a4114c240148ea43af94be4c848054285850a47541cf86f9027e14448ff854b075e0cc474e8c4b218e470c51388ed11ce290446f43afa3aa402c022839f0df214448ff854b2602289c86c8b9a804b0ebc035854b050a009451f91ff0a22112451a806f11aa235c8058a27020a28dc0a287b70255289e8ea86f91d12289c21f85fb20cd289e8ea86f91d1210fc3a088450eed112609f8ec11c4a4c6c8018a30804b04fc14281b5089228d4760931b1c4a400c05c8c6718e207840ea81ed03de315462b8bdf004a3212224c13f147a11247cd8a42889301bc2a5875b1d0228e42438449051612cc6ae8ef3110e371c1738a26947b28f498d856523221c3438783551f3e290a52dc499175d295e37c877a94830a7c1b18d7d1e2128c605c8a2f854e319a1c2c38524163482475c4ed25290ebe03583af11d61d6c73c93a68cc71d6c33148eb850a04fc14588eb1d822974037888714620cac6ca8c2103ae359479e86bf095a459c6e682771959221e085888691d704fc1458a2f050a152c53e82a7148229742878d950ae20cac71284a9146227a44758a6e9483141c2b28d9509ca0cac8128a30945f4e9c7b18a810e4604fc142832f1fb60a2c1538d9491d7213c075810b01564ae409e86d924be1f12474c5111df922361e184850cf6461484c456580de17a424f8f57111a223c30b8e8f22690ae637982b88a3b032461e43d59c2e42e21d7c06b027e0ebc28e82a705160f542888efd1e5d1476145922505161d541b38783050a3e3c7a7880d1dea3ed4386851d251e29b228ec32f1fb510b628887230c0e0cbc3a443d59f3629e21d7c279027d0d4e3aa8f4e80d704fc1a98a7514f629fc0358f9b150501ae0358a410f0604fc1ea83af069e10461ac8dd087ab3f1c09f43c5865a1c8c74d43538a024d5c09f406b860201ac1e28a7514f60cdc1a98dc0878b01ac8b78a2e8107046c389920707aa41d2035c06b14fe295c53a889910b227c44ce80830662215477a850d0e0240247fa406b94ae29d42808553023623ac47487132326296c184850b14ca14ec70084971e72215442b91490aca452c082882500d6019436c84cf074a02ac9cc8107085a147420883c51efd41e68c392e72069295e09f8a571f2940161d2939894af29ec53f811b13e23dc452d850f0a8e295a7fbd2cb0dd1383608d8e0c9feb2e645414fdb8a224ce253dca7b027d3e564088f5a94f73e542888fdb0f6e27c475a8811027a232c0558a7b14d229927edcf95025601b4041834f1b820cc41978a2f14820d5c157811b22623d6c26b8fda9f2b04140858a2f1f0f1c0473f4d7d9dea20f433d848d1af9310623f863b0e9e4cc433d8c41112d3da641984308ce719cc7b440258b96168c0124f4f9f2a1e22783d2b11f5d3a8e2828f4e9d2b0dfc9294e5d9c3a3dc252cce2514b139568c7915088930a2c1e180c92196112408d8a368f9b150c05587cd1c1133f672c936a975f03145d74cf780124c049304cf5803a002c088926099df3cf473f8c150b66011481d83f509661842676d0611d46053a675c551225d338e3d9841a99b3046c4494cbf8fe61eda646cf831c1d06762a791d50df2402c3a18e99073e16cc022930109e61c8438e935b0b361ad40ce45a1806e430a013c0270b412ebe14780ab175d3136383935c988f004c00e8129243d118603783c30192121c079901308c1310e5f18f709033206442a84d90acd2fae38f808521de1e525e1c46f02c92e5645387408357157c0d549fd8a0244c24cec5011337046c802486ba3aa1be42a785bd20f120867fa803721810c0e7c383028277006400e813b21f1207e2598f3c903710a48ef47e186ae3c1a2f8c1171f8111260378ff71ee10ebe541837f13350bc62a7875b1d290bbe14580c90786432a160c6ed1e0506c614581a58d0e4d820cec6250eed065e7b782e525d1011e16a82be8063188435c866e804707fc6788cef008e33d42d3802321d2336431a820f05c6311c01881e703c207a45f58ceb19ee0bbc2f8403199fa0b8c2d383d3032a39540cb8003000e010c01c8c430afe160c2da8cbf17d610ac67b803110361f843f681a519fa06740e08ce303620c041878b9519d9067679689fc806300c41d7404799de43a466c8047041e17040ce82e319e1008e8748cd900460b040f08cee85df21a440e84488583008c8748cd90c6a083c1608cf7133a2f0c9bc42c1a1d2336410782c1008606541778cf08583207c5f590e919b2083c6058cf507b618d465f82f123f2310c215935310361f848d7800726ce46fc0cb8cfd0b0633bc41081a5859633b41608301061e338c02785cb03820692410caa50a9a4202178c03f032a4d9c6784023a1d2336431a820f220a313401f8cf1235e083c8748cd90c6a)) (q (ReplayFast.packedGroup 6 0x126c47948c9873e002c00e8eed182a0444459c2ed05e63702452c39f001600747768c150f431c1c08845679aa6321c10b8d8882c703040b18567073e1e847768105111f150c34b47a1903e0e7c5d68967182a1c1c67a469780de305a340c40f0b1b150c94e456782c603041148787073e0e8c4a9856712ae0d748fe922311520a4c75a88dd1eea29844a545678aaa002c00c881f129602d420784810a863dd405587c10f8e20dc21886350b1a159c4aa458d8ea62eac4054567989a33d20b1c0c10452058c4a78f9312a5058e3c380c102c6120c27e8f910ad5130e6c08d9d042a37820b1c22912f21e1c1e180c1090e03247c7880d1022200c41e8ef5105611747f191fd1fa214844c188d30cee164c00c858d00260834069835905163f1c91c88c511ca058c15081b3193609b464b440788f6103c1e18f00880718d46d343a9816a02ac64143978a9e132a061c079080503061148943018224cc27f87870916030c467853f0ace21843d98a3c818303041d489470a961d6c481840681831e1c4a483970eaa0ea44a38ec1018113067c684d082c70dfc9c840c381860e5c0b184c10a961d6c203c397127608a44a184070a0e157c1cf813b1cf2241c08d9207111e3a3c93f812e880f157c1cf83a10bbe17a448f850f080e018c09d8e79120e305436c908a8983251c1d4c753073e15147768c15020a0e9e36c8ed282c708a44a189330f0e030c49d848d0a7e0e5c0b1893309fe1e1c49d848d0a7e159c42c89f1106a0e7c1d085c922ba481c36c891f0bbe12ec98b43978f0e24ec2468229128625243aa867b213222bc46483971e3624ca1cbc7870452250c49d89490cf61d5484c88ab105622b44218f73072e247c45485930b1a1a5c2aa800b0032389449380b5081e02ac2a18ba90f410e5e24685030bd20f0c46f40c384521e1c46b894312921c3c3aa80c31266122c27f853f1149030e3aa896f0183247c1e188b30aaa0e7c1cb800b0032207c49380b5081e120405585431dda04147d787c1107a136c405845d0d0a1a0426084c3174e030406183a7075125be1cf83a11499235e1cf83a111ae24cc40f896f149b143c25a92c092df249c055800b003202d41cf8013123e3bb460a8cf500f60bcc0378bd89207298c4938ec1123e157c1d1875b0a9614dc3c3800b0032004c71780ab00f6034c03780c917a1235e29f839f0742235c031806f123e1824285840691af1e1c24582291286410c42c89f120ea058e48385630032004c069888b11720dfc092816f02c5098e1bf8e79024a4e3a114c7870016164c00c80130452240c46b896f0916251c29e904310c21ecc526820d01a6032444588b914be03cc13e8a6722420dfc03d826294cf297c7f2890694bf01bc52f8513123d297e1cf83a100c601bc99e891e949b1e1c245904310c21ecc4678a3d80da262e0649326925720f47f1491b815240aa481c78712de122c11488651206235c4a3853d1c82246c45c89071482144c495891e92e31c04796496f90ca08a449949039306122c29f8e07226e215c4818eb502820e7c0828a6492570e7c2418e07226e4754286885711e2251c75a892a92d72154926492b8e022934267491ba0922e6245ec53f0a8a22f2484c5350eed231e2aa841f081e150c7ba80ab016a1f045d1880a88fb11f49b18855268d226e28890168453226c114435b8a2229a2114c35b0452231c4328ee51179231e1cf91d5131522f61cf896e845324ac2b08865045204945374229873e151411488bd1222246c082835d12123b7a114c3ad0452260a44dc89b06b6235c463892b9256215c44c886511890d6e1cf835b12d621943eb896fa3aa25f24b6d0cd219125ae6d287cf12573b5c75a839f1d42397c08289098db2391a45eceb71221226e38f850d147e157c90f839f23aa002c00e88bd02220d3444d84ca917b143438f87011d3a42fc26484cf09d2226e2938d1d02ae1e52432c39f001600747768c150e0204423c3c39f1256226c3c3897110ca25b4288871f147a25ac45e8a3f12123d6c4078eb51d42297a4b5cfc71255219643288bd0f0e25c444d892b147a25ac4b78a6d14bb141c521cf5b1faa45324b5c89b147a0e7c75087c5106a27c460a88f58db242c2432c507113621944b78a3d25ad2216790900690cb051c3c389711136156c52e4787925623d4432896f073e299c44d896b12121e1c442839f24f240d24b5c89b0f0e22141cf812512d625b4387850724f21cd24b5c72314851e1e44d892b1dea25ac45e875506ba47f45cc878712da24243868511147d25ae5f092271255219644d839f001600747768111073e226c60a86d90e0225b4432870f0a0e3f2244dc89b12e224ac4b58a6b15d222f2535c92b179a226c4b88a6b12de25ac28092ab10aa3bd490289090e9e049453791fb12d929be2868723243d29ae44d897112d6226442a8ef512560e7c8fe8a67a3aa25b244dc96b14ce29ac44d811b14db3d8c4844a6b92d61404495896f1f224aaa533c92b11eb3f1c45e489b873e445c44d88f5020a153c82a4a658a1a1c042674a63896643ca530c4b30a9219842264a5d8a96297252fd1d512dd29763ad813a94b31c3c5784a4b8a9e04442684a438ab6144490f4a418e4628fe2b08125243d28f61cf927e947314b427d46458c3616a43228c0923c128de6288c590432) (ReplayFast.packedGroup 6 0xe3c4078ed70a8a1dac36c850d0e8207a46f24a8182ae0e023f0cbcf15061d6c1a68359150229d43a583171ba11d2e197871f0e960dfc0b3474b8abe0ca43f0874a979f2a0c3ad834d06b21d8415f830d1ba129d61ac875b069a29d25e0cea122561f6253acdc114ea0cda5d7c5091d092eae2ea83d08fc314d409281650e561f825d4d11f1cbd2e9e00e800b073e04448fb4ba3899a1324476839f0b664c045f5435186a2232a5cdc3371b812e562a2874d0a4e3ad476b814114aa1daa53cce530b7e4dba191c323172a0e041aa875b14f12e563ad8ae9869a1042541c75b069a3702137c7911ba1099e1ac8db91a160e2c214880d04de32a212dc25b04ce35dc9bd8ca884df200c1374a7d822e43423a5c74b02d51f86194830524a50c8e1ac87e106fe1d6c1a6876106460b0c0858cd086471d6c1a68a810fc20dfc092872b0abe0c8c194816f0e9607541458d968e971d2c288833a922f44c426b8e0c8fc31d6c54087e106aa1e4448b8761057e0d341578a7d1b6124664018f58922f1d6c0858e8b15f20a2c1c5880f10223ad44f88f7502562bb471292428fc31d8415f8a810eb60d343b187e1122e24645748337066629145418af915e314049ab4a838e3e1d6c48c89170ec223b404286fd15061a4c6008af306b203240aa8cae95d30d646dc4a838a1a1c7c29a85270abe17545ca405b9a16346402d8c8f04ce09dc1998d0103aa339a02dd37b19e209b412d8ce71a02075402d4a818eb64a7a53fc27704da329c9bd8d7294fb0d5c1578daf02b2329c133827307160cfc53dc803101929e61a68a758ec637446e083150f22359c6f18f2b04ee083404b8cb494df33f41934a6d855e36aa0c6c5a923ba0632535c15902d5299e0f4925894c71aec8b646c18b5e1b043084a618c421a6a526c1d723d528f66cd8c61043635ba4c4ce49219e13222f7c5ef23bd26164c28b1e930f15fc2c0869888db004c00c80d0885305640b34425884a32046f484291bd5109e2ae846d0a6d10962128df1084e321a212c4250856320a4c2c9e916e5206640c816c8f47124c58646498f4619224c1ce1b070125e62a4854b23ad25ce11f82a692df1a4c52845d78d7e45b20bdc17b0bad25ae24b906292cf25447f9494b851e252a4b2c5072299257e2a29330806700cc86d40bb8a1202ea4aec72b19f5255e4a8934a8b5b16a473643b18b5a0ec2476c71f11d9011e18680468d17106434548e78072239a20ec24712bd027604e841c92ab153474449539ab6030240bc8170181254689380c08a07140c7aa42fb82360bea4a7c0c92345114e2a7845289b7155426d494b819248d2488c47f2429240e06492369203154486248ff8a96459247ec54724e10ec601983b087133ddc7f1405f871206cc02f8e588b47125c9c045218a8616342908fa51ee9061601a8e8c805f168c0179175030923ce020844b1ea64362472c2df02022f9a46fc2c70596355246ec54d233d235e66b8cc49193480c46448d38b524782321c5a70c860ec2464c161027304e410248b3990637c41118d50911b14fc5e048198a96059c2bb478789da3bea176c2f305da342a371ceed05da3052339c841115622322cbc71302363dfa265c4c905ea132a2b5c39f00160074088926d099d14e603180ec89fb1a1c84d44c1891a19ca25ec4fd1eca20f44b544bb8192049a25bc54d23ed123e055927a845314fc24580c7037f4c3c3e1881882c71d5479240c3820a1b641c640c1837e058c06082290186142c24788630a7e215c4308eb51ef205047ad8105073e132c267854f0db227dc48c448f8186142c1cf8b9f096e2442061cf93173e030c395850b147e3f1c46240c3873e002c1d08013091e143c4b784b5018512de52e8f5b020a204488184ce891f3e6c4c143a98e260d5c722439786ae4112114c39702c608a43c3800b0032123c25b897312fa123425e86d91e5a12ec1d4895c897b397c1c688a1020a1f248bf8f7512b912de1cf85970b0a3bb460a88b30e15123e0b1847d8016142c1cf847c872f06fc0b1839f10c614fc42b8eb502820414247850b072d123e29f886310ae3ad40a081051dae0e7c285917f099e1b6472f8f7512cd120e1cf800b08fb00742a7847d099506fe0b18229073e06fc4bc8eed182a041436c88a513120e362a28ea10f96228c78441bf8a160e7c005801d037e04141c6854f08fb1e84264438d8a0215a44c441bf8a160e7c26584cf0a72153c36c88991e1626220b1c2290f0e0e7c0b188c908fa153c24181bf12f2254c24484fd25ea215c75a853f226e05042478900837f1e1c11480c102c6232423e8483096e06fc8e4838c896f1e1c114848309fe12242b587870452120c42b8eb5096e041483044b78a9e0e7c26886d90e0e21644f888350a9e42c408588d28907153c1cf8951130a25cc28184830ad6215c75a853f226e050447f848f820a415223ec8c902c603043c3847d12a225cc4c384831f223ff223ec2290f0e0e7c1d1847d12f2254c4c484891ffa1d4c29e88571dae457c3b689650c6a153425e844c88fb08a4935839f08fa153446b8753091e06fc6ef86e311a6372417382e509a1123e2a2886313ee215c36c8eb5098111f6114926b0f0e12dc2478bcf1bde06fc2f4895512961d4c23e46e3a4d60b14371926d1bee3b0c0df48d792fa126c4aa48d391fa))) (q (q (ReplayFast.packedGroup 6 0x33e2148c29117d92f9e48d8898840b08149018bd381360572268c54f09a1087672a84c88423084410e8c5c97a32f4469f46138ba2184a5e8cd71042e319a5e7cc551a7e084c69c4bc981fa00dc0884bb99b9e333c1668d44976f00e40ca4baf84fa46dc10f821d190d2e9e22a935b22b51e1e3c3898c974701448f880d2973b19fc9b04b798b16398a3bfc5510efd2b5e38f805b0f292a3e0648f8a950716946fa4a7f86ae3d6453d838e8ea3013c2e5c5cb10951bde37b89a48c3b1d4430e876c90e721cc7004a7989c6461a53ac51123850bee4f882fb020a2592539c5e9093e1aca4fac35906d60dc44d449a58a261c7c7ee496d8c5227b2453c54520b1222660a8bd31cfd1f5640788ca8ed3141441589f11e851d2e04b80d2839315fc0e4470b8dd61b5a300c54d1f59170e28684fa896715347f044958e121332232c545254a397a1e6c50923010c863b087631e0645ea12fc25f1acd0c0e00190c0859f042c89142bf86d60684181425b8642397a0c0c4951772457a089d0cf14f1017e3e48f7480b7016c15f8113150a096c293805f1c7a059c38f87630a6a04941bf816523963a5202fc11300b62a6c12d870b00bd044e02d805f057e044c0c08ad502de22243e08be10a6a21ec41689b883032edc02f411384b6017c44487cb114625b402d825b00be149c71e88890f8a2194167810b0fea060428882bf0e3e15142af8c1702261d2c27d89051e6a0f240378ace8227016c12d805f0a4e14442b882bf02263f0428283cd159e38942548ad109662b4a1e6ce3d024a059a167c25b0a4e144438f87d48303149c28885710e3e157c0bf82ad1c422f04007801d01fe0d5427d80850baa119416882cf1e6a0f4436c818123a618041f485c2857f0f343b08301057e1d6c1a689f4879b096c02f805b079a2a6c385c50d08cf2e548b843cd84b614442938e3d00b6046c47788f10e3e1d6c1a687610ec61f542cd8167079a2a642598a9706b62a74385836b0192119a385c79102b2229a1e6c71f079a1a4c6008157010912ce02f8f750f8e20dc3e289f10f8202ac29385110e3e1f542b884790a8a1d843ad874d0aaa4e6495c840f074a4dbc405810509a604ba22ac0052121096e3ad834d273e12cc3ad834d00be151402d87610a4e096c54f8a9d1a3a14245d78b95020a1edc0a089650f962a144518f0922be1b6454b92ad0e163a540b3425b8966017c02d85270a1215c423c825b238612a44448a311a961f1c5878b1b0f5e01bc8e2425b8966017c2a284551c4a096c45087c91ea1096e02f854500b62694539876904b62c8a539c05b04b62c9222ac52700b6017c284857108f215d425984b902ce042c44487c513e228c45878b251d46115408d8e9515b128c644487c513e220d474349a59f462c6a259c75b069a017c02d87610e9a149c7bd92bb09661424534805f0a8a016c4d2825b14622c224d2ca31160d096e2aa875b069a017c2a2874d04b512ce2a28a99152a155479e8baf096604142d08a970282103c03787c1173a202a23bc50d0fa911b61d080c108da1a4423b48a78cfe032465947d5876a1bf43a0478f84d233a2367c8650edd16c63ea814a876b16cc2d884c880bf29d402f89a50216016c3ad8527165e26fc0b38e3d1672141c96c405f876a269402d875b23620d345978e950d9e1d6c3b087630abe0afc56d82af1b6236ac19b871f010a14440ab8a7f00be3582367c75b0ec214d42938e3d10f60afc56d833714d90ed653a875b076a016c59744558f1e1e4433b87610eb614c4293855f1d0a1c2c96d83bb08aa028401e813d02221f0407c8e15107a13ec05f9076876b1e3c4d2805b0ec21d6c293855f0a123cf43678baf0e1615fc96d83b5114e470c1dd8a82914f042c3c7875b163a150c7a887c513e22c9c25484651472044c8c38ea316a50ed629385090d9e1d6c3b08baf0e164b6c2bf83b50f1e19dc4d2805b0e9a157c22c88a7098e29cc58e8a838a1214c42938e2508aa00f4088800f01f24352539c54309b61f047a849538a2e3d42453c57f0a4e4604264800f01f20edc86a470b8a4e1d6c8a1856b0f1e1d843858f352302175407c8a388d9f149c3c8850917461bf45d38ee90f1e016c3b0875b0a6a157c1a68945114e1a4c2ea8b271472059c0648467024a0dac56d43b594ea11e41da86cf1e7a1d6c2468b808d9f0ed453a87610eb62b5c5c0897d12f62de434984790a4e127c24c8b4d16ce29cc36743b588f229d43ad8691076a3cf45bc43b5890e11e453a8ad70902254c3b0875b0a62149c4bd8b67076a2d3253ad1b113490ed61da8f02934b016c3ad8aa0911714fc24e888a86470dc452d425b881e3dd45e4911880b71d6c1a6835904b6016c137c16f1a25016e3ad832304de016c7e389a480b71e443ad834d0ec60dfc02d825b02dd1f867e1876c84df1f843ad834d1b820cdc7c7850d172a203a12dc7e10eb60d3412d82678e5e2e6a12dc7e106461d6c1a687630e9a09bc547833706be36e43c88dbf04b6099a137c7e10eb60d342938e3d02ce149c71e85110e3e0d6413744678a4e14442b88e3d0e3e1d8c2af8085195e0554233426f8abe3744137815702b229d2237c16b1a39119e27d84670baa11bc7bd869a94eb017c6f18cb504ee359a02fc5d900bd0c8e3ad834d06460d6453a8a830fc20ccc5e7871f0e9a) (ReplayFast.packedGroup 6 0x14fc3aa935f02811476406851d101d398e75a8e058a52381272cd00b020a391a720c50d1df9257e391832f1d3113763aa8e40875b0f141d68f3b15f10eb61ae85570a8a1d3c1d6838f1c5e3b9c406880f020a13744058eb51dae4e8c0a1895f08462b9a537c7230a1a0cbc73e8a6e9cab20344078ef51d6a3f643c64e4b8216391e1b38e45a5ee38ba720c10b1c5f3b9c1c784e509ae3f5a710c723065a1d1a70dd00b020a2b826d8c357122d34ce5608bc19f323d4250dc607066236c43a3477b8eb614342a786f920164754804877b073e0b9469948f98a1a4cbc37e88f892b72b9c0d08a1a902b20545e0495995ce2d9c5b1895b12b215f270bc47301812f067cb87be91f3016c527850d265e1bb478188f912f62434157810b1781384e3af900b0df214348c0930101f21ad44f685d10e81380633493649a674c0402d8e790e3e3c9c3c9850d0ac23a643a091811e660ccc09b9156818745fc0618f2c9527321c549810b1c012a4e6ab91b11525321e5c48afb190e2b022a8c50d20161be42a8875b201234cc7fd877a9c0f1efc57c854516c138067cb8a929bef18943364df5a47244ac9644df18cbe23fc150924693df009463389ef250137be2728ea29bd735dc3df4de98cd2356a6f2c555205137764ec83ad1355373e1ab8a929b7f0d9c78b4db18e4207d615081f49b5f44a450e48839f1e220c7da4dab80c20c926d3c5d51c6936861b1838a9b3701b499a487b8eaa0d7443d4d97869243b26c1c70500493606252905080c313ec2ec806098cf319c012427984f22e226bfc7451cd21d226bbc28d06ce0a149778390850b19f41b3828493a726b44e989cf06be0a2c064838b22aa3f4a6b9c5511a660d2c3bd4d6f815648fc7094d6980b639e243dc87b072127767e389dc946712942578b7d14662d4a6b2c2a11b39199e3e785cf9d6a3e142e746558cce195262bc26918ad34067f190131a01358646589dc85af04941bf872b1aa20b5c1944a33890a28ca6aec5491ab712947f04d5583de07646a84d5385aa0ca26a8c72b06fe47d20fcc4ed09de07e26a4cefb0ca63df2678c48119e12f4e34f8eb117a532061258c81049d11b61d1846c83f31e5429a815e80230044004807b03f1290679a8a4e868b18d41a245cf9dae173a424c2ad10911dbe288871f024a0dfc52092f10edd34ce3348f469a330d7c9ac92ef0fc12d865b081409a27152c528875b0df6432447687770662399a5edcbdb22991f86146863b0fc1173e3ec85cf1d41343e0c7922c9a0301bc24380f299f7032467cc5550a0e457424383c30f6a20f48c4859699cf1a1c2408ce697c745741ab8be299cf484484d4cc581923f8a5e1c16722812e761958dc094730a3c5ce46398f6a1edc77a8eb51fb23c922bec11b0a8a1d4c1ab8f5b14fe20344078f8310063b5c3ec83431cbe1db415a861f0c721b9c43f857d0e36068c185483993de3dd22e5c713023615143a98f5b06ae29747c4880d101e20440848107056a3e0c4018eb51dae20d44f8830b068644f472f876d240e41d402780870dc2187c2e5445f8cfe123406486b108be03c431a8eea8ce7127c339882b0fcd052685b81488fd302ac7cc81428fcf141c0378fb2864f0cac15441df86560c9c61a81df03ae36822b7c7dd06fe049439584af0ade39e474a8535178628e2141c8ad1ee6339a0fac607031e07d2112d197049502be057863f03fe0a0c11287e70fd2200c41c904f198933d61be8a5a99e302ac2a1840f14523da2311c71f23a6188a2d1c28f0156168a675cef51e81339e33e931499af266c87e8cd88d1f3dd432c87c0894f129c67585bd0d1d0e2683d868701920e22392c5cd0e910c861908724994f04f43d580f4981317a43d2c3c3051e1e9253dc49f1c95259e53d923890f729ec1a047dd994e21ea382c0a905264112379c1ff18110d161a282fc8d0b1a1430d8a828c6716943a987dd0fb20d0c9c98203226504e6981834925ba1bcc382875b0abe254432e855112ce1c947818f7d1306105431981390a6d33463ee8a7b1e2933161b592389967016c5274a33819628ca657cd330416469a653c5351cf1326e1b18f2898cf02a409e420986fa082231bc0a90502319a2f2c2970152317a2d8c3710b610d46465881113e220d44078ed71d6a15143a983510db6050489e876d0212041c05186370bca1b8439b84e50e22443c74945e58bca1784425910f02323a4a3b7cad7065a1dba64bcf6121fa461a646c357239e3d6c26c84d7191a2032647c0a918f5321e3a98a7e98ef01b444349f3a53227cc7164427863a109a4c4cddd1a92088c63b44cb84a6092496d9254863b3924265431b863a0c6c67e4427a31e262492592fa876315247d6409980ba14dc213809882e305c41d84c859dda110479e4c81807e4962637cc7b1bc2086c6c041ada60a06b262ccc591b59316e69882cd198531666a282c91b9d314632b865d23aa27b40228fdf21b1312e2dd91510ef1084e6ce82131b0128f651e8d6904ae356251ec25504ba360a238c3a1074611c4060475d8a9e1d74378877a8daf359412a8d7889a3115400a80050a9e4604268850b21b1084e1098c7a8d1f14c434786b4842b28f410a86d7042631e236bcd7f042b088410a8c5a8b334c0462542bb8b321c9c00f82bb0dad312e35a937c987b008c6874c098046)) (q (ReplayFast.packedGroup 6 0x26bc1b089b089b311ac64d871c88d714342af871f19664cbc62386fd0d221bb406a8f03192a032445d43998a1a13dc46088c505831c7c659932f0dfa0b02115cfc7045614fc1cc8fcf0f7d0e6629f8d571f9e042c4d1422b93aa0e644d5410d809a04347e3822b0f0613dc35083618f0613dc9058798845713648f4846b17122bec1b085450f9a08ac2ac446b8e0214345e6871f134a311c37e85f308d624344a681171cba382226cc16d0ffa13644d891950b0e355a26cc7010a1a2f3438f89a5188e1bf485f85f30102339426c846a8ffb1c0428684f71182231438f86fd0be611aa086cfc7102a043237ec50d0dfa17f43a0447b88f641ca38ec9a7191a26c2350cc9b135d161e08293a313a115f67578afa89ef37744ed44d982f206e445a446b9e6a4a4a220d0611d6a215c9a7836509b233b21ccc9a1021627641cc86d9114e203c9ac43999342042c08d8545073234644e5439993423cb44e28505032f0a34812412d940a0502086c04d13b222fc46189d50afa26aa026c04d0a2204348ff854b0df2402c8ea846b008a0e2c096835b251e3dec2f98f4d207622243a185870b7a065c1a584e905421a8446a438ba3aa1be4452854b23fe158439188e9024a300423b836307d22222096d00b23aa0114082846b0df222948ff854b0a221584096811106c640ec3a0870d09ee1c72096c8a5025a11040cb900b020a22941ac83990716287c4b4471d8e3a0a7c3fe8aef0a8635bc80f80bf06aa38523fec91906ae2ad43b7c83907151c763df8b6f158e046c0a287fd1c1d13de1ae92f886c71be44aa88f8832f402c8ea80450df222942a591ff0a220d8c81d87410e861c840cb833109d24c42220d00b23aa011408286f9114a47fc1cc903b0e86065c3a6835d1c5d0e6680591d50df247fc2a587671c02110421f8363004a1de40bc817d01523fec51b412da0161be42a591ff0ece144413e8293025a00940bf801702f205f41a48e0109ee0be21b1d1d520161be44aa8e01087e1de43bb8ffb0ebe27b474d43538152329a096d00b23aa011437c812d20761d043a187210e3a0cc4996922e825b475437c89551c0210fc69d8777108a42fa086c04d0a8e1dbc235812d021a0d6c837842d078a12b40d38367143a0a2c085838b203e20442a189f11b5d069e5ba8a25159a150c167410d88d604b4145836310ca0d9c3aa810d050a1374562410d8e46049460085470a221584380832d1cfe30547109217021e04341da83eb0ba221ec1a98e6d0c220ab433b8325034e33f400f80cd07310d8e3918125180211ac5c7835906c60d345488acd065e042c1c58db91a16203c40881591d6a27c4654813d01b204aa1b1c5110e02305471083a50bbe0fac1c88b57102201bc282849f210d04b62a388b106b641bc7bd84ad025a2a0c1b187011cfe39dc0828892916322c41b38a7f0eaa245a53fc7011cfe041453f4a1f828a203a096c5471ef60d6c5828b7516ae046c2a1806f0a0a287c1a6812c95232e3c5128acd053e31da48bceab09ba2a42458cb8f160a0a7c08d83570716203440788111f063ad44f889171eea3dc45668b7512e22d5a3b7cbad0099163e4078dbe88d7219423585471ef60d6c43285110e3e1dbc2c7847700b64cbc67b86ed24f91e4e45888ca88d7151c2b0871f1c7a163c02d8ad70f26054c0ab862908d614da2c7c5470e3e11dc71e85110ac21c0485f88ed19de163c2e8815717d52a4e36c92b8943f151c7bd87011cfe39dc0828d9b182d0d8e5418a1d06c61c6408d810b051636844088e5513e21a1c7b88b46943b2acc0d88ab89127046c50e81b1028a287c3fe8892943b2d0450e850519ad2a0e57681b115e529fe1528dea94433d7c70a497d81564ae247bc6d900660b4a441c06d00de28642168ae48e0b223c5a843ad8a0a4d12026c04d1cb20134772804d075a0d9c38284dd157d1c161b384dd11f623dc0bb46838a1a1c047dc417786ba151438287550516220c7c7828525660d4c82287170e2a203c34180ab150605da28ec3630a3a0e424bdc29f14410576031913a809b0574026491986ae0e2c80f880d0a3224624acc35725ee29fa46ad1d5073e402c37c854f1e9a314446a415d9c361dec0ae48f99c2635ca0aec16f2016475402286f90a9e14342b088f915f61c8c0928e4109f646049ad8ac102ba3d7c14583c7110e01bc5a748f9a01604145218f5b0a0a203c5a78eb5267e3dd45b4404d809a23e44ac816f232a25ec1e2929e92f72a4c5778a0515c125667cb88f9809a23e457d8b890a8a0f1469948f986022e242a28c871eb6203c75a8f75028208ae5028b68809b2bc4115816f0c1e2be44ac8359009a23e24acc60f1c0e25640858a8a92b33a045738a051c0d08ae4ac83010e3e14340b7835711f21c0485f804d0e82288c14581ab12f625f4115902c91f323e402d80c112b71a44527404d8a8a1c7c28687011d3a42fc3a0828b07164114406880f0156200c75a87d91d420414798895b00992566145895906ae046c1c5880d101e20447c18eb513e23dd46d88f7116ce2afc4b88b4c92b314342a2895906be1d4c822838b015620344078b6310063ad47ac8141140a2aea4acc545060248ac1ab92b307221b644078eb5028204147988958872f0a2c1cb4e818f7e48ac57c4e7d8772133a736c701181e0ed47104e6986ba) (ReplayFast.packedGroup 6 0x151c2ad872b06fe049451f8c0125e20e440308a1705ae45fa1cbc1771196204416f85e90a12151c85089f1106a4a8414f834d072e2bb41bf8410872f016c2a383970db2305473f8f2d079a0ef49ad8ae307620dfc510439782ee141c85790b1204a04148bf8aaa87230494395832b1aa2393c0d4862b1e6a473404c435d8cfe123487a42eda1423e5214dc5eb0536204416fc835228e4b9c3994285946205da0d8c7071dd2151c284855b0eb631349b480d7069219bc155862502a61e5a0bbc177050a0e5c16f82ed06ba3b040d8883886bb0d740bbc2ed05be01340bb835909b214243ad80d71d660a143b385470ab60e4424183371b8605640a98cad0a6e496c6bc84d11d8233dc4448f9d04e63732268c177009a0a2c26844d98eb61d9c9748f6f020a0d244f744d1866e37046ca834b055208dc1138973047a083c0da8d451af2372c638802b0b52187c05586490fbd0e5e026817706b20d9c575435d850a0b7c176835d06ae134414f84d925d2041428e839689b30a1402692a116e6201455844d1809a21121aec177009a2bac58187bf0a8602ac1ae829f20890a1626c804d05da0b7c2848a69051605dc142870725d23cb408284d110722c0a26cc04d05da0b7c145817706b216642848eb30eb629a426c84408b333cf43838c4d087e305226ccf3d083e151c2ad83371b8236546e1834b055208dc0a9820f036a351429b8171086a37121cbc04d20422dca142c2ed05be142414582850b310e4626c817705da013442983910f9a4a3c4e94391809a4a844ee42df82ee01341c887d516022dc42a180ab072d0b7616e82df1cfd0e46145804d06b221ec1768391101e204475a89f10fd2046c621837516a62b248bf83b31e5a12bc08286e305e604f409580e71b751c2638492ac90f70bb40bb804d175a2c02429c177009a3f1c4d648459e762e3241cc2ed009a2d541ba850515960a345214815a6a22e6226cc177009a13644e7481385ca204a306c3b50c190b6619482d705b239fa087c10f11b91666176850914d201345c685991595204e1738e7e8f3311942408a92870b404c82f428d820a4ba20bbc04d051a0bb40bb83850faa1e645c5828b024a151c284835911962034409883d1dea1ebc7b98ecb172215bc395837f08be30045be9245079e2d4c24f806f20e230b23eacbad05d90e16146804d070a27843cc8b8b02ee0bb46d287d3108628cc79e43858faa1e641c287e9a6ea0bb23ccc177103e0bb22c3c5430fd105de3cc8177051a0bb402687fd1722161c5b947fd824a1cac1bf8e791d2a14d43b191cb02c9161e1ac85450b0d1f561768da50e3b4dd43e743678a86161a0bbc28d009a0d9c5b8896312c205da1b3c54306ce161e14580ab208911060b38eb287271c1c60a92e9021e152c6268bc321b10a36176828d08821424176804d02ce3acc1c9428d88820bb4284804d1ec60a345b98a69171a1c7456592e9020a161a38ec04d05da14245348b8d0b33042c2c3c8cb102227c4095806f1c4a2d52146c543009a11041768f630a120a3456592e9020a05042c38eb50faa2e32146cf63009a042c2c38b8d051a0d64810458785da152c0268ec10ae22d5423c828b0b3111061b382ed0a12161c145828525d20414722428586ce0bb4534854b0ece013472387fd08820a1440685191afa41146c1871d014237a23ccd3a705d9161e176879925d206c4145804d0b0e1ff4220880d101e3bd475a90471eea139426b902515611ff60858ac28f3306c40828587809a35dc5b580ab0b0e04f2350c06f194d06c6176804d1d824a3c350810525d206c438ec10b156d1c2e38387788d430bb4284854b0ae211e49478ec1009a0a2c0d88b4516ba16660378ffe83630a2c02681b10d0e03246808b3e8b1f145c22e45879d6a163a2a8c687198913de2ae872d261513660268eaf15d511ee207847a87273f1c4f142ed8726013427b8af109b20bb418085508afb259c78a4551809a0e4c5c3875506ba25d44bb82c5071e3914773880d10220414084810709ca135c38a880313e2111c099834306822d2c034820110a513de27b8ee523622b2a27bc393009a2e1c7258abc89b32bc4026839312ee25d45c3817717090bb61c982ed009a3e5c7728b0287272bc402683931f8e275a1c9c60f05db013457b835f023605bc1458c4307262d2c4078eb506ea3dd455e8b6522fe0bb479644d18a3a37aa1c2c80f009a35821bac10b12b10d8638f86fd0e021bb438f805b24f9043618b92c4809b013408682a58a8e226a115c71f0a22474c4bc410d809a0434115850d0a9e1be480591d51e9a17cc1cf8045054a1c8c77e86fd1fbe42ec2cc42a582d64d341c2422b821a01341528e1b04560d84268837513c91346805930109a10d86805810513aa23041b084d1a0164754022839f0df2153c286855f14a21d6c9ae855101ae0aac32990d909a245145d3444186ce3b6a152c04d021a08ac152900b020a1104235900b020a39a438e42a588d6402c08282a50afa38646f5446ba3aa0e7c80586f90a9e143438f8a510eb64d7423b87410c423b14793870b2602166a115ce1b04550e661a48d970efe05fc35a43619aee276a115c3c504563f1c8058105054b26ac15289da84571d6c8058f6f05ca3a72086c04d021a0f140b6929e821b01340868fc7045605b41cc84d908d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18407585990e0e3cb45a881770a0e151c28484c9074a4ba4082876700de04ac3db87bb1d6a185c633813d069219a405084531ab611e474b8b7a836316641c941978b3206c2075c547032e2f0c075829302ee0ca41ae91f3068d0d76030829301d6151c284804d1ec60cdc1ae80ab18e2487495e435d85b22a22194c0eb052600b42c38aae81d7065c2a380eb17850a7e387832881d705dc07591f3053d0ca6207867b08fe18e48c384e31c7e3fc4976883e853f03ac950810b02ee03ac2a3819705260184284804d13d23d8c9458337199e115418192bd18e2034c656829f01b2221a075c197052600b41948e4b021605dc4f485431ea2305c3e087c50f8e3ad441e8837101e018c055854302ee142407582df072a177c06f923113e62dea14cc7f921cd065e0ae835d0532065c0bb80610a12059c75989a713322ab21aec15d005a0a4c0cb829902ee01842a3804d0d520d1c3318f63066e31c46e485e901562a921a3d2a115690a660cb802d00c2142414c89a3068e11045634299832e00b4554817700c20a647b187bf05162f8a0cbc17706ba47cc1ae8197052600b40308547009a163c33184270c62150c321810b1f420d54371d01b071d190e19b838106b2370a318cfc71385163e0bb835d032e042c26ed2850a0e27c416f90070bd227221aec197052600b403085090d521ccc0b38eb309ba3b8c4e68ed1138d065e0bb858f05260d74149802d00c214243ad8f6301ae222436c81968c334a844f4458f852600b41948e4b09bb042c0bb870513d1109e284854700c215c423c8177009a17a41ef8dc910220cdc96f838e865301847b1802d06ea1efa149ce250a120a4c0b3898d00c10a4e213802d00c23d8c149829905da0574556429982ba2b1a149c5090a8e15c423c91c30216109c09280611ec6107c01688a50ab60a4c36c84cd255a35cc8c193010d6a1cb42ec84fb06520f041aa84dd071e20344078811107a3ad44f8813d02560364037858e8527213c08581770a0e42c470590af0f6e1eec27090251d6a1fcc30b829f05320a4c09e82d30bde03940b883e08b1f2d242c78f508c27104c27b90b48bdf05745a842ed893e0bb2213c04d066e107c01680610a12151c2b891c308f2109c3ad8d730db2013433181771b92065c6e089fb069606d4145820f1b8236541ca82371022351485081710f7e3d24543419782ee141c4279035215e065c3df442782ee057421385ef10220e5446580db0f7e2dec67c8b508bdf05dc21388110f8a0e3c09e810b1b9d109e284854721420b7c3df85e915c900b6030802d0a12151c5348f7b0ece1e4a016c5470a1201847bd8a69274e00b47b184270a8602ac0ae81430f8a17bc5e08aac8bdf14242a3857108f201bc34b92a30ed1109e3718176805b14242a38061131a4e9c5348f7b114a1d9c2ad87310eb6469444486f10e0e4dfc67b86a9260e46cc1788ecf24fa0d540a9815902ae0d2c7be85370c3218c401641eb871e390c705402d809a0cdc01680ab0ede30e413e80df049a1b245eb81eb084d00b6026833702ee00b456f8375154900b6351806f0bde0a8412686c91c9207ac60d8c1f17ae00b432145ef8102109c3098c1f17ae30742f78bfc8e630184284854714d23dec3b387310f271c1c97484c9181e34f42de80b9004a3fec5a147318a12151c5348f7b0d521cc2399c5a101751cc6026833702ee31c405586e382ba27a2354c5090a8e00f405a845511f91a462408f068d17150462046498516352a2d4c1c10d51165e2408a288a3b12ac345450390c605da026c72f009913d634686890d2203042cd44d994a21a24346937101823aea041c5070105134624f8502892b141c2cb448394ba05da208c545257d01860308ee8877b151c28482530496024495e439181264af2177c507106a27c487392e722510186030815d9f3605da030cbad05de0b64582817702ba01842848359071e0a2c40788111d6a27c416f8f750bbe2dd40878391144a0cac1de80251b0614642be43bd831e0a843988d8f072f45fc1798f2c8723151c28487bd1f5244a21b4c177072a203c4088eb5106a319c9738e0a834f02ac3cc415d82ee3e6c03082ef07222eb40bb85090e5e2b344c283970216069c2a186d90d2e305c1de815d16ad0d1e0bb8507068e0da436c8e751e390ef617781770e5e2b344c28b7f01d625f21cbc1770e5e2b344c2810b109e38cc85843918a1229a4030436789ea1c9c84f42ef975a018479e8479173e4aec2848a6902ee4e9c3fe82ef077a150c2838367020a3c8a1b3c17700c2142453492bb173e2eb41c893a71e7a11e43fe82ef077a0e5c1aa8366877b2d7c67d8b4085df2bb457982ef15c50e5e95d80c1173e14245348547092a414c0048320872305dc02d872f274e39e41a68b9a85db05dc2a3850925510186176817700c22eb47cd8b8e85db01843c982ed02ee0d763978f9b25422612176c1771e7a11e42a385091c4a3e6c9548b5680c30d745d680610b0e2db2030c35d00c21efc16cc5470a120bb40bb406182ce0dfc5748509021e1c242a3855b0e560dfc0928a3f18024bc41c8806105b235421aec17702ce151c28487932542232c14d880d102220f441a89f121420b7c2f48397077a2bb45a0872b024a30047a283c106ba2d7a1dec3bd15c645fc796810511e90ef6284810f0e12) (ReplayFast.packedGroup 6 0x42c750937306e61f1477a905b13e2139426b812e81ef042c0f580210e1e1ab407b8b351e7a159458884a91c4a2c9c14f8b1c81ef1c3c085834d06e63ed40ae88a913e20bbc75a812b01ee04f40728d6483d700845518b3d14622cea0bbc177173106ce2d08f6c831715143da87b71dea3b5c45393970f0a1db436f868482ef4284455415d8f8a22ac57a40f78042284c3568a10814b0a2413d408389560d9c92240698d0e12040649212809f03ac589404d8a8a3b32016c0ab141100867e381771f2603dc041875b0ece00b40268069132e0294180816b0042062c02740f7805a0134034899706522762052c0a50a0621847bc8069009a3a2c1a38394814b0294034804d02ee141c0168997117e230c4d5827f06be2f6c1d481050db203dc4ec854f11d6133207bc5cb02ed0296034808324163a2a041c1b300d32bc4010806904fe0e544078eb503d6146495f4069809a00b403482c511c2238c1ac838f101a20447c18803106a0a6c0418a3b009a3d8c1bf829481070d640bb85070e26046c2e59277205e0c1c185859f0d9a068c7fb4069858a05dc01680f706b20e3c406880f1022200c75a89f101060c040ae81eb03fe4b24194897f130227a428c87571fb20cfc5c48143020e042415b87071e5a02943f78b4f0f3e04640348e9281070d640bb802d071e20444f88835101e3ad440680f702ba07ac9648afb13d2146c28f830901062d3a010caf1004103de026802d02ba29da027c95d1cf205ac90040218406008407b804d0696016c016804f134228ac1bf88d903fe0d648da8d7a809f042c1ac86e31f7a013a101cf99009a00b41018abf065228aa101c04d050a042c0358fd903d70d642be40f7809a0d2c1338176809b013401680f703d60d2423741b3805a06ca0f5c1770a0e4d5c016804d03d63f1c4d041eb809a05dc28381eb06ca4b920f5c10b02ee141c016884f05160e544439025101e01bc8578eb5138a1b6409e8f2d0156272a0d9c15d13b5013e0bb810b009d013602681b3005a07ac0b7828b1a220c9c68241eb83660d6407b83490cbe1a8c1c7880d101e200c75a8fb10e9a0d0407b870706920b143b3820f005a05bc68b8d1b1eea169432586cd10e2220437441b395e2013407b8f63004300b41ac8177071e2034407881110063ad441a89f102ba2b044bf898102163d448c390b1228e04ac09e8fd90a86045408c86d90dca1b74010834316d208041018f2d1096178c5a7418b858a344417182e705ca0b546708d31198634242d586cd020e1ba472682b682e7063c19582fc81ef2bc4026802d031603dc7e3822681ef05cc026818b01ee1d4c0bb8fc70a8a013401681eb02d6275468883591f1e0cac3f088111322272c41a89f114e2030c4e2418b82e605dc016818b171247cc5c0418b82ee00b40ae897f13020d445c140f7805a03dc02d929f1cf205aa07bc02d02ee03dc142810b171235dc5c040f781ee2afa0b9c17303163f1c02681b3005a089e30789d883170b14351804d060215143a9835903163e3a0f5c04d005a183a0cbc12506fe1cac0cb41b382e60b140ae86a3009a0c04016835917120e3c2a287530317203440788031d6a3b5c7508e5f0eda041c7ba863282e7057416f834d009a00b47e3817313b20d641bf826e82e73f1c026802d050a183c4d040f79f962b02027c38f03d6204427289f1230d01360bb850726ae0574016804f009a2bec3ad854f01ee2a2c1a4857b0e0e1dfc3df92a115cd03de0bb8359071e20444f88835101e3ad44068803005a243c485815d15f6042c8c390b11ea204ac8a3813d1fb2045408c86d90dca1b742a1802106862b9c100820325ba212c2f087be809b05dc016804d0e260dd42418f5b06ae07ac08288110db2153c4f884cd20ea142c07b834906d103de0378aa6809f05dc016804f15f2242c48783590a8a0a143a98f8f15162034407881110063ad476b883513e21f641a181411cbe03dc9c986cd0402080c08486e10fde1fc43cf8867009604642e287111d2606cc39b806300ce177c2f08a0307aa1efa027c1770a0e00b438983750236120c7ad8357020a041c084880d102207ac7c1883513e21b64183830b02e640bc83a82ad033e070402785df00c60e4c1ef818f05fe07dc11e822702de2eec5de8ce1189e33fc24a818b010e0e6c84443df805a05dc46885cb14450f560c782a103ed0e4e0168177157e23ec2e543698a0e046c7ad835f101a20440f58bdb1f060bec36c8105060e343c19c435da2c238121a3c35f04fe264a194c35919a10bb605c854d23590b7e016817706b22b045c485451f890b6624f83de85371d641018342852b0d3c6e8429387aa41f20d8c2a917d9065e6a98d5081d712346044061896a3fb2016c177052647cc0bb829300c203ac01681b10c320184075802d036205dc14992e9020a1c1c79684dc805b05dc030802d01d6065c14a89e90a860a4c974810516c10a5603080eb02ee0a4c28392e9020a1d9c14d8025052a408c2728368853703ac0308349005a065c3838f2d05b205dc149829b05da2e7450c42d985b20a4c1768ae4852705740bb850700c203ac9748105005a0a4c0d892e113bd0a4e03080eb25d204140bb8293005a065c4f4854302821f1c41b8c1700c61f142a385090e0e13241d2806f273217bc5bd84a91db2177c16f4293805a)) (q (ReplayFast.packedGroup 6 0x80e010854f0ac224cc085806f0256305c3da85431dea2c5c872836316590676010880515a9017e9d3819d00be080a091cfa7114a152c334917f1e5a048c9808faa82470ecc25790a2807b1424092854b0ab619a4252841309662fd4226803d0776184c0a88153024506ce037806d140d017e010854b0a120e2c19d8f3d08f2017c59d82cf0eaa2ccc0d98b1b04fe150c7ba928b0f8209be592867b09b506ce0108b33021638948e18b0f052a2c940958c170cf60f0c3da851718c5017e0da838b004204fc02f81b30aae141c4528509024a152c2ad810b00420a1415d8fa725163fe43aa827b05be0a7c7ba89290f8a1ad441a92fd04dd0b7e28388a50042248c58a86b50cf609bc36c8bfa84f70084591827b16310aee38780210e661aa415d8565160e3b847ba42bb80422c342478b18850b1c3c1c585090216008471291c3052a04ac3da87b71dea3ad47ec82b70f0906ce2848ec1251e29a415087330d52155c08580210eaa06cc5838b0904f7150c207828483670084037812b17be306460b87b50156036c28b883d122a2c5202fc5090a96042c010827b166e06cc1d28c150db20aec58980331c4a0b4c4c2805f0fed0aee2b284e51d2106ce01082bb1626389494589851652103c0d942bb8aca13941f3427b80423b045348b13111e2612137c55b0a960f3409b8bf9081a229400780151cfe305402282bb00360e942848125021609bc38782df04f60ec427b84190b363e9c01081b30aca2c1a13dcc15074a1c3c010827b0366159458a8f2d16110b7e3878557081a00843aa82850a862c647968413161a2c8c2438c8a84df008459b840d182a0e9473f85090ab600840d98b1f1e5a09bc21a8b130b4217442f4849f00de30ca167c5091d8229a413f42b78cfa1a1c59142a5882642720ced3a7033a080a13fc021163602ac399827f161d06ce2a180ab1eea126465d419d8366042c09282a50a96333c22a8509257a31c40ce855b004202ac58d87550a0e0adc7608ff925162c6458a867b02c609ec6e68bfb1152145c71a86d91cc50ade01085a11eda2c1a152c10b199e14240ce8e25238629a42d08c21052b042c010806f161e2c34584816304f622a428b9124850b042c7a887c10f8a202c4f884df230d09ee246863914f2483a137d2ad214906ce0ce854b021614246678455036638944c292bd1ca106ce01081b31625080e1018337021609bc4028021120e0cdc8ff84790a96156c1b186f915a202ac44792b9159e4a2c569426f80422b741578021129214442a5855b06c6402c58f84551e4e02ac95e8c6a84070e0c88d810b00422b741578ccf1e4e36b20f5d0831d45062e79683b30cc212c479b86d908a242bc05091b882bb12a41e38e2b2336320a07bc02101ee05744dc81eb0042062c58b8a9b165e2cc43a7810b0a8a080c0928723248a2c8475087c11bca137c2698fc0840700840c58b171662080c56a422799b22832101c02115362cbc08580ab027a33ac3e041eb80422a6c0108b0b165e0eb456a8021165e042c2a2838d0db2257c5178a0c8317008459780c300422c2c54d810b00de05bc1a6827a82bb0a940ae80211542062c54b922b153a008454b80ab0a8e3dec1428a94831700845518aa10e9e062c5428e250e46049460083c100420d6c54e8aa10a8a2a54282806f093e07ac082820283d739fc77686d9074a1dac86b83e0831700845518aa11c4a046c010835b153a151454a81eb020a062a0f5c74f227e3af20aec1eb004204fc0ae826f0e46049460083c10a8e07ac0858021044e2c74055813d0f8220f414a9245164e120471f867b1ef62cd214ac021163a02ac58882858e6609fe354927a844f0494010894510ca14442ad8955044e00840858b1100de080e1a6820284f72fc42d08cc084df008456d811b021600841378b1d015604f43e287c70fea27c441b8ea302562c44031806d1426182c9188b2709024e6447b92b884df046c010835b1c4a2cd4588818b9d4649743da415d83d6062c0ae42279ff212bc79686ed04dd062e092872318021d3c2a2810b0ab600840c5822704f648ac13f9245162a4dcc1c682cf1afa1b64504835514dd09fe91580210e662c1c037834d185509ee1e0854500422c649cb80ab105204f43e387cb106e228c3b586d9182a0e949448b23078e2c343d185051e1d089e133822684df19542cd84152139099e7dd9372844f030c010854502161a5c586418b8e4615142a3810b06b63dec23b83a7111105760f5802103160574113922b100a2b42113c0210f7e2c649cb88a91e8105760f5834d1c4a00840ae8805159d05760378ba90db2057473f418b8e9e15142a3810b00421a8c1ad906f1ef611e425687330d52062c055813d17be1f2c03788a316122a4c3b5418b8e9e042c0108b0715a224844928b150a0a1c640c5913083d7008459e81eb0e46049460083c10a8a00840858227166e48ac58f8e2516261414037849f1ea20e343e286d91056244c60a42278602151c010835b085a2c7c7bd808101561aa44418bde83d7008459e8add0042042c08d81eb166e48ac58f8e25162614147e041eb8a8e00841ad8b1f1ef64e5c58987b71d4503de01080f7165e2a6c59886ad165903de010813f03d603dc0108a9f0e1e2a84097c65926e503de0f580f7025d080e669815d8b4230aa097c0211672) (ReplayFast.packedGroup 6 0x399435041199c4a1524288857108f223a43b38e01004a058c05491c302321c640108b090cf61d541b7878d11523ad4502813c82c70084567811980de0462095c0210a9214442b8847923860d6c7128b37161a2c8c3df850500de04ac08d87190a2a204c80884e6809f0004027854502560f1401093a30e0204141ff412b80420d6c7128b0d27460f14282806f020a1efc08ac11b2259013e01085490a2215c423c91c306b6389459a8b27167a2c4433d83c30a0a01bc9d188130e020f140828e9b0e862b6c14f870d0bbe046c420918b09cd00069d293a70042207c027800116662c9433f81148233008408c41158042389458783c300de2ccc24f8267153e042c09587b50f6e20f475a895308b50006010881f009e04547b1875b04f600040758ad322ba1c4c3da816306d63e0c7068a988003008459187bf0aaa121c1e18713000109ee02781150eb63d8c010881f1c4a2c34567811b06d6058c54a810b192d058e28480210ab60d24409813f05da120a08ac021103e013c712856302c601bc08a849f007a04661a492e9027e041414b8352822b3894027881f02c6008459b8b230aae1c3c24383c30003008449c893500de141c20f8267153a042c81f812b182e028c05387b50f7614547bf8617022a04641f283e10002179c411426780420d24974813f020a02a40958f1f0955058e0108563161a2c4c584803d069204fc0b180a911523ad425540cf8e1e0e22027d3a5274e013c40f834d019e0084712826716722ccc5878b2515b2151424f850500de0f0c08d912d020a3bb41d283e1104e032433f892a84cf013c010881f069a099c067827b10260d9484a848e86cb2c8c3df855507864dcc5e3849484f715247128b0d0a120b62133ce25166a2c9c588849f0fce20c43d3915d15b615bc79e417b964e2c4467c8ada819f3a54131817b032d013e2a4855b009e0d9425291c30aee13ac0b38e3b019e47341d88629103e2de43b2404f8042389440f8267166e013c59d4267903e008471284dd1c4a099c586827b1645137e586915d0f7d137659c8b35164e19cc58844db97e6423a02bc0571c75135e3aa834284f709ec9b944d38c6a30ba264c021124511be01089b287ff30541d28563007a0e5c1ff8b3d16263a8424f84b287ff0ffc24f846f16210ffe60a83a509922b6c14f83fe89933a8423784b383d61f12255c28d0279123e0758ad2856f0adc51a4483854e179216cd22b05b21b6472f825b113a17a4850848e85b348ac73f81051d421f1416c8483091f2b3c1cb8ad0890742843e28ea088df20545674469a4562c6a22bc7131f990b3e31d82ce876f12349c3405f8a122c6c59c8943127e017c0558f75034e4dcc23287c5164a3bd436c8b991cfe305456c8105074a049427b8083161e114c0f54083876e020a229cb0f09262c6a1edc1170a0241a21bac37507b50f6670883d88117022c520444180422cca206c02116590f9e2af8791013503fe07f82bc87b7376461283db1ba50f7e1f383df081910d601c819a884f0084497411f823e4e2a1d0c3a10746385a1f3c3e71875103665080dd1b310f9e63080e318e90036006911c87bf03a406d8cb087b327fc32880b8811716dc04543d78cca35221ddc22318f50a8e10782a2864f1aec193422f812208bc88a409b8a6e026c34f43ad8eb645ca1d5c8d3109a16a2193c5cd064d02ce10780b287532fc462480e71a290e9e3838e528737149c72d43958a5240021c9c021141d0e3e0108b2a871b144c040438b8b6a395a02cc32500b10da61b48dbc86eb0dd46ea83dd18450dd61eb83d9184d0da66b181bb1a850d9e31690bc85bf027416f4207841e081a192c5611fcd0486090832486cb360427591c286c71d04391833283531d8c79a917b03520e021afc4eb09da177487543518ba61cfc1a843598d4a171a1abc5b921590d4639d8ce4868f0cc43a4432995aa0684506432788d238da14ec97b16560a7450642fda31a377a177c54b24910b9606280c9136d0b7e05e820c859f150499842bba4b63982102c12504090ac601085430a8a2c7214fcc1507660e94588849f03d701bc282882b13e207aa14cc021137648ac4da405f80422ce402f89bc852b008405589b4850b083c153403d84fe00f414c820f052a02a463d80b9053e0a148bf429f954e01bc615803525c50a561078295041e02a463d8c8501710a6601e827f0216334c107829588aa429c647428588aa429a13fc18b00790676107819c84f720f42a8420398f2080c31e863f1639080e59a864116310676629915325b6115a0c5c20f0695048e010813e807b00f4091814500422a6c085837d022e156478e851917dd05160a393a6824700f40a38021274e2cc2027c04f165103de86f937280bf43c49b9403d81ee008409f805f1536267c0108aa30042152c2ad88f1007a0e2c8058363150a041454b8b99028a22a201ec5090042152c54f870f02ee2a1401e868f152d00f609285090ab6008447788f1007a29a454c8a9d0ce62a547fc812280bf03dc02f816f00422cc44dc813f033a04943aa82031616062c391900b23aa4cfc9228455008a2c5c4638b20831700845988b2d0e1e062c3478b16831700845988b2d0e1e141c585875502de24b4498810b083e19a40c58f2d07662cac36c8d251a5a0a645fd85a70756186c15886792219))) (q (q (ReplayFast.packedGroup 6 0x441687d113e21f3c76b87530b620ab41b885450ab2041408b8e5f00d61b6490481731419050e1e6813f0002017c597816f0fba01ae0008ad506d605ec1c7806b227a3dd40508b17018615343308b0b263233ec590406b95aa046c38987c10f8a3e0c0358329061501ae08d8713106a27c479f920720ea0c2c2ef8063033e0f5202fc02100be01ac08cd10b04cd0226790896480d7017c1e6806b0a7e13fc0008a2d10ae216475a89f10282050c08280a102de3dd458e854d22fe2c443dc915d004a284c56d827b031e0a8409290650cc22f4c126405fa56e21847bc8f8f00be4adc42b8eb510aa2f84000816b01123a8489e8105023220b429e8295131e45fc3dc846e823304641958d10823327d43eb89a881134adc42c89f1106a215c76b8eb510aa200c7c1853d0aa60c044fa838117621d4c4fb82d91d4244f486981750c3a1b6c37081070212022416d405f80be0464000860e83f30c1474a4119a56e215c75a8ea1020a21644f8882b13ee13fc4b58ad10a9a45fc08c8ace80bf154c29e92b710aa0b6442b8eb51d42050c014885913e220d44018f8313ee1b8436d875300be07e41aa81750fb20d0c159861f010e0b6e90390750ea2115a16cc39d097e434a0fcc9f70db200040b792b710ae3ad429e81f905b6057a0fcc1f91c09059629e82d902ca0b6e27784f908ce1e5216cc53506b909c60108b2e8317062c75041a7a202397a0bdc021000248ac84a8b17072e2c2a08cc06f0231058e2858e7c823312745ea405fa63a4ada027c2db27263422012c49f00de20d441589f117aa1342000c001009e017c0128ec700b6059c73c846a81af2a746068a9e80034e9c012834b009e152c02f805b006600042ad8e79066e142406b839102c61ccc44486d902f6394408c417b80422a5c7b58a9482c714242ad854b00b60e4473c833725160d6c36c937f02c60464634817a83173c7c4b2417b80421efc56981a702f64e1208cc02116362b44283810b22620abc08c416380422a7454b8a99034e058c9c2417b81922b4a0b1c0c9153102be5428965153d013e1a6802582c600941a4805f0eb6152c000804e804b058c3b38349004a017c3ad817b006600840008b331636062c24c89bd1cf202bc56c418b80422ccc1918b1a82c709c416c818b02f600cc02f816300422c3c0558649227a1eac1af418b831609c416c863b02f6017c0b1802109323cf4254868116490b660bd805f02c60b42138c17b0042017c00081631635062e0bd803300be058c220417ba74e3ba4019805f000205ec1a483b082f7017c16e88132156151c019802102f6062c915827101564a2c89e8f1f09bd09c679e84790066008459180ab257244f417987c71dda20dc802418b8a8e008456d8f750f8a1f1c4f8883722ba2594588810525163bb4802829e82f7017c16e8813215600042a385090066008458c82d9163900ce9d3803304e2008402f817b00b600042ad8e7903160cdc2848547173e0e4458787331ed5062e010818b027e017c0bd805b00020f0c1a6403384e2062c02f817b00b64aec000855b0e5e3cf42848547173e4e9c1c884791cf21ccc01983371ed509c60bd805f25760304010800109920d4c58d827106990d4e010800100be4aec58a817b00b62e7c9d38b071cf20d4a0bdc05f02c60084000817b1636017c95d8b25173e0e24587417b828a0f840bd93a687130e240d3417b80be204c16e90ab173e008495d817b1612348c569417b80be4aec010818b027e0d245cf881305ba42ac0bd8f3d08f2000415880ab25720bcc77683a51c5a20ec3e5913c82f7008414f80c902f50f860108001136a0004010805f25762c5416e8813173e42ac583835399f62b420c5c18b041e017c0008353069d0f36107834e86a71d6c76083528787152c32f8777149e47fc26c86bf002e00240bc817d016a093211acce904aa3412027c04f14a21bec11a877687631d6c2a5855b0a12313406b82ab0cde412c0a9862486a714243838352871320f42034365851e3062169c547251504f605482811889017e2b1805f04fd00ce0108a95161202ac085813d257240fc3e287c70db201b43fa883705a600cc9cc405f80be1c041b285110002151c4098c0f076a1d0a1b2c05f1e7a204c60a83f50e8509be3868fda83d7141c97241a781561f04419813d01734a8c9cc405f804202e459d87550aae000458d854301563dd43e087c50f9609bc2298b0f00de017c0d38349153e1ccc354810b172607ac29183a5084230543b98bdc80bf000459d8b3908d2017c599426f8a863cf423c84b5095209bc22041a79e7a11e41a5813f01524ba43838105182a04f41d284b28173069c2b180b9069209fa05cc0010172008409f834b06ca2c7c056881318e10d963878021259e04fa0d3c02106ca0e2459e922b166e3cf40d3873887130d94387868e86cb00840008985163a1c3c097435f80de4a0a1adc54b0ab60f3473f8777000e194c5d3435381ae2222168c02116710a7e0108b2684f7008459a4267804226fa0d4c1a906bd013e38f851111da0b9c3a440018a920004288857502ce013c2a485110ae215bc71282671a2611aa133c34d02c7204c74e412b851e19fc230404f809e158c13f4119997e0b42027c04f00021bec474812b00421d9c70080250a9214442b884791c4a0a5c05481191626) (ReplayFast.packedGroup 6 0xa417c41a180520bda0cbc02906950636014834c8303112c1ab417b8052324a0bac00126d105ce0148bca82cb0a3c22f415b80520bea09fc33103e900ce0198df0827b2544253413989e625b2098c0011ba1041e2868e6c814f127c3d240a58192339a04cc4f10131028e6f78fb480cb1fac0524029800201940148021069204fc213816303fe028c0538139162e4b243e08be1100620b44dc8f6315aa0dac19f82ad189a1dcc32b864d0359029e051800100ca00a40108349027e2cc43aa8373100e37d44dc8b170cba05bc0ff81310de608141c140a3800205bc0148349004204fc0ff82a723422f1409e4065804214fc014834917ce04fa026d00d028100a60008029009a09c2027c68708c100a6027804d00520422027c021009a013c81c8ada809f0f147db82d1009b008402680290002013c598404d8042013c000815b165a24b4498834f041e019435182c50e1e15143a783731f6a013445488ab0db61b8475a8f851dae20d44f88f3f1eea44f40a087d905361db432380a3014e041c43782db21b9058e010893282c3008456a415b8042013c0328001079a0584010813f00022e640ad88ab05423cfc1134161878a2b520adc021027e1514000836f173222a44558eb51f0a3b5c79f913d09ae4cc405081fd0c6a09340c78226825b00844e0404f8042056c1a78029000205bc09680650d4614044b58b1f0cc234b4027839723262c4a027c5012682169495588571dae21545dd853d0aa60b14718856921a6187408384230c8e06344378ce10fda013a0adc501268214f495588571dae4cc42d288551dea200c3a98553058a0b641b98fb5053641fc0ba87150e2e1ada099cbd104222f3a098c8c919e504b6280853d12364aaa039cc5d044634e2032c073000201940148b2f04f22e02039c0290002019403980211661046601089b880e700040328021071e01cc596802100023b2c45488ab1dae0b3c58b83970a9a0094585407380e622a476540738042000475a8ed71d420b3c08293a3162d0196014806500e604260108b3c80e70194807827a80cb042403985012556215477a8065078a4394220410980e614047f792aa80e700a4039810380422cda039c02100e60f14032407380522cec27f8181163e0e5c2a6849b16250196010806480cf3b244dd40658052019403980670f7d01ce08190390a7a140444c818110ae01cc5684103966e14f428088990302215c58f80739d6a04b2035c16b1a41019e81c8b3680cb00a40328add10f22b62032c02900020e0c0b78f5c80231c7c19880111cee181c94986ff14a60c843c881a88023181c0084029804200a202fc17d222618aa014c05f0002019401483c5165900a6032805f00520f1459c402980ca0f1402f8029221626f2014c53d00ca00a41bf81971132215c75a8ed71e121b640fc816480cb00a4000806500ce2cbc039800100d62cac2a2800113722b541b68f670ab21f3c0828ed72746457c58b407380520194035800100ce00a45068b2f00ca1c7c2a280730a2605bc14e806d182e0414380816310be01e40d8407396162cac50685ed00e6141456a811b06520a741b581cb0fc61f947c18e8f105e0c2c09884e1020a0f8c1d28a6480cf019c0818adb220e099a081c06702060192035c71f0e02143437e8e9d134a13a416a806a8207140495588571dae3ad429e871f1d423c2494981050db2149c74f406780ce019438f8701010f14343a0406780ce3a74032406780ca0b9c16a802909d20b8c39f871f0abe019c4a3894514262bf49d184cd099e0d4429385b318063b143ca86110372055c1fc406785aa13a408182e70e7e019c2fe860500d74e8c267839f077e002457e406789d21cfc38f855f099a133c2928527073e16cc7628a4f0f2a18441fc83f510be058c1f5815b08e638dc34d8595003e027c0508e3080cb00a402f8a1116721d4c0008b2d15b2046c280853d128224f46ab88990212041c42a885710b23e0c4018eb51dae27c41b581a1057e0d0c14d913d1cbe1db4099830b056a021c2d280670e36212a014c02900ca050c08c401186561cac73b8ef90022294c37786ff08da13d403541438e021434710411980be000459680290c1e0582032c065023200044dc8b2f00520cac1a7818f06e2199c41641198002019402f8b2d125e180c2fd89331e6a39e4014406582860584014834f0a02063c303832b02324aac3a9806510ae076475a85cf1d420d54082831f27460ab42d8829882c3017c59c92cd1379050e014832b032e35540e983c500be0f3459c8065027d01ae0d48a4e80530004014805f165a1c04000802900be2cb45978e770e3e0cc473d8b0b0a1a2cac56a811b069e0dac0c785cf0f6e01ac44b88a110061f243ec88491d4101ae000915f162e3cc40828ea2805300a41a740658ea614fc44c885510ae200c75a8ed71d4244f472f876d020a028436c83448053017c29f80291672226442b8eb5028204149d18f75163900a6014871f06621c0473d850d14364c8c000816f0e8e14fc0c7889910ae3ad42e78b951d4238141aa89f5020a1e6c0b0932b14c63432014c7530a7e0b1449e894115b2140444c811b06d6215442b885910063ad476b89f106820d0c89e8ea11cbe1db415982b5040200a42d281330dce21fc032879c80bf008402f8001079a04fc59781431372)) (q (ReplayFast.packedGroup 6 0xe8e1d1812288e3083c6fb446d9b2e048a1cfc39f024511a6640812288cf083c5db445f841e312a0e4c20f0391116e1078cdc889f083c5e24135841e04d20c2c20f03090aae10782aa8867083c602442f841e3d2a213c20f237d108e107862e8397072c0914421a4e6048a205c20f0b750ffe107885087eb083c2c843eb841e498a1f2c20f18150f8e1078c0686930d2409143e18ca6048a122c2450245091e1238122847708ec09141918322048a11fc23f024508de11b81228487090c09142398472048a11ec23d024509061208122816302c409142338466048a118c231024508b61168122831f063c09142a18542048a1ecc20f0ce1094e1298122849b093409143d78cca048a124c2490245065e107819687ab033c591424b8cd2048a108cf3d0a8e1424000900b0df247543ae81a304961de4022875f087e43641089026834700042de8703182906760ce84cb024500be0d1802e879f120403484e1151d0b661ce87468017002c16c421180160842111c00b04450046005801080bf002c02f40838016020a1e1c00b07b1022e005808a80b3002c02c43bb80163c4a090c00b02410ec60058a408733002c1cc436180160d821d1c00b0ca90e860058682873f002c1eb439d801627b21cbc00b0ded04e600581388643002c1904389801625ba1b7c00b17d50bc600582f086db002c57e435d801617fa1adc00b26910d660058a4486af002c349435380161ad21a8c00b1e090d3e0058f7c869b002c79a434b801619421a4c00b1c210d16005859a803f002c00f4219a0ba200422b40738ace4c7c10c8072868304440228a26864b31647938bb885f70b1401e42f597ca094216ac0211369027e00584fb064a055404f42a5801634dc33685950c42290213ecd4d07763782127c27d049e12042458b6284fb123424c84a116b1093e5bb849716b5092e0008f18843735e46e5821b18e1089601b9308840b197c091401b804223bc00d85010216013429f8885116d06666b6826d1bf105fe6708d09059234c200dc42705f605e40bf8009003604440008db2832b1b141284163816a094209dc8df11ad03060be81790866454c091406d8496337c09140318e320b5200ec021153900668d58195007e0852009c0211535002e010800b127601b42a7834b08fa229448f849b02c5002e03680c1251e153c2ae80130052002c3b8813a801701b41cf800b003a292a009c0130b2600641064013801600640368951016a007400980310cbe094410a82a10e164b1a018c00b003201b44a880b50246066401882128333048c005801900da254405a80c1251e16141288215033207840b78c3c80db01b4010894680db00841a5806d02c613fc102896b124d01b61128585040a164c335806d073e006412780010a123bb460a856b1bf60bd41a2424f8042161410285930cd6251c493893b0c7605bc696420581824e942a680c1073e002c1d1801302c6081422784a302de01ec6278bf701b2093a102c20502c611141d080bf049f0084026824e840b153403680c1073e388c152933302de02841a0827d00420812018c58500620d221a5c06d0042250a1a4c6c508e10d1610682508277058c026813a8687152c945424f87b622e2112d28f018101b60368105073e00840858a6511e101b61278021119e01b4112424f8042297c112c86502c622f402682251171081649d8933123e08147014215842a093c0914341902e03046828d2d004224ec49984a10d5634a469584a324d50cfe2228ea484a309448de812286531d6c52b4141a7123382068c3a5085d0256259814080bb026404a805d01a10c7e0108b168603013449742ff804224da17dc02111dd0be6246848716190bde01088cc81d303a406d80e318d903a665580e918710bce04b917c85d3314c7468cde843b3d2c10e42e78a0a49ba171c20923a10b763b086f485b71c8439242d98a9e4992152c4a305490a0e1418eca85ab0de403442998216141c14c42bb85760832167c5fb266d0b0603a9250857f018c845415b86f241f40ad88aa82971c740a542b78cfa279c7f490b280cb0de433e8064856b1c4c3ff42b399d24bcc64a42118ca638444f69342832716040c98210829f045c9048e1d029d0a361468fae854f013401e429d802e00240bc817d086602d4330824a85370ba497d4299a00e387483642958da6495a13fc06d01d909e666c83791002291a0e2d1ed0389089628081171d5a45da111c601079e102a032c065174901c6038898a81e70a3c06480f283534a6c9688b0c81af05fc0bc81a8815f0894129404da362088c13c856302de4bac0108223015e09e402688ef11e20a52057c223004209e4542889910b227c441a88571dae09fc54f80af206a481c08286d901ad09fe1118e1b04fd09e62b1816f0fba0136111802115460084111853f009a296454f404d9132215c75a853f009a008444c88571dae140429f8aa11d4e15a44b58278852b143416040d780422a7406b8f2d0a162a5c266915f0a9e2a8213fc021153a226442b8ed71d6a2a8472f8ea122be09e636c810526562a5a138c3391b81089e3ad81b0844700a42b1939e8423196c8b44205a38e478a100c6a3056d04f609e8ef283ff00046e041fd805209fa0fcc59d06b107d6014833683a700a466d41cb800223fa0d8c0291edd06b601482fe8353) (ReplayFast.packedGroup 6 0xd6c04e809b149d001e28880191c7a1c7c8e980090abe001c3a486cf013e0d34094c5d1021b055c0b3409f8032001c288871f0e920c445278ec514c1006618885270456293a003c01505d6000c11885110622000471e85710626463c3118e25087e10dc25b81671c7a002438f85110abe027c02d830317562922001c5110e3e474c00a8009062200042af82a50eb63b1c80e8a5123fe1bec37582ab06960cfc16d85d507fe0064226832f08be000c00383d509f6054c09440ff87160ca200ad0c911da05d400483110e3e1444000855f02c607bc086833103d217ec301832f07620e2c1ac8f33057a03fc007801507a21a7c8e18316871718b4310806c862f188c036410d83de058c476838b03de058c476831100021d8c1f185110a4e15c471e87630a6a07bc0b190c911da05d400483110002157c3c8831707de043218bc55f0c4616bc23886c1062e2a042e8438b862200045278e571cce0e2c2c08328821b0ca41c085b502190fbe2af8157065217442da83b087c70214733838b065107be86488ed062207bc154416391da182c2fc8cee80130c4428880010036058c71280090df605d20b1c01b1a26144418882ff000200248e18021123a04ac494400982fa05e400480170c46058a1bdc02112890d7601082e486232e7c40f871f0a8e11dc546888905b3006c1b0429390aa0b62145c28b051e2cd207fc73f09f60c4407f41038816040a06bc5890afe035a02ec54d08ea4144111805c81af143406b424f849e2ed20cac27d089e07720c4c195089902f61f18423017a0fba09ec135000a44e200cc0190899045e010846715360d74010846715361404009801b022e062455190f70fa62f84421885524764aac4a78a97154204f454c4189a1c200842338a9b05260dec550853d10da410c54a848b03122a62233c02108ce4a3c54c4467973e0324010881f091e2a5a149c02108d6267c2338a9905262a6c40f8a970173165c3488833017111ae0108467153203241498a9b103e2a5c2358ec1091f2a5423d806f19c6211a235c02105262a6c2338a990192207c54b8a9f00262a840528aa31ad211ac19b8ca888d700841498a9b08ce2a6440f8a97153e2a840528aa31ad22a14055801306d6023463981591dd1119e010829315364aec01e429380422a7c149835d809a267a149c02106ba2a8c1be829286bb008427f906b152e004c98192d315410a4e87888552352146414940838a3a142c92284f70e4e020c1ae83f0882b0ecc79689011f4e1bc420a834485b314ec5f441af8ec606ba06bc0d705b1064e150819280e3121c03840f3891a03ca194cf8100d90b9e08d82e68627153c194429586260a5206bc0d700350ef600083bc889b084c124425398a6094a0d6c105055a06b2209c06f16110f5e0108b08874700840d941bb80422c3a02bc4130a92015a0c3c1bb030d03a60748c5f193e03746c8439d940e124c5044341809a2cb212bc1e708cd089e113846a848b013456a423f800205ba02bc05709b601ea02bc05100ad08ce5f088550fa6210c92684d5209907f601080130052000411981190df22cbc5d0835515ae07f2119d1b1002507d68b18012835f157c3148a4e822300a41534045808a08140c6404582220114122818d00261dcc09d4111808a04440d7830d03ea402c0c641af858601141198245047e004c0d7844d04ae0c5669c8cc7059a36320afd0370da22394023815e85871dcc0c641af9a7e33241668da8808b01140888233047e00a40d781fb9ad20a9a0d7c00102d633fc682816b04aa095c674831500d50116088802900360cdc199850d031a1dcc12583d707c247541ce804511b61d02088c18d0466091411f801300521dcc5dc8c5905863c9c2c587271d32004c3b98c59177203f46ca802906820c0c088850b006e49d40fd81af0dad0c5e2af830d062e3ccc2e883a28887157495343d588861fea09dc13b1a820f546db444d9bce353c1668cd487f3316c67043d5859a332a1ddc49709320e3a1ccc14100250b266ba82c91b190bd632683ba802700a400082f5002506260c4853112b50bd688582f4872f00040b5437b8e3e006c5288f0d12ae0e5c33b8a99152e12f454a42f5809a00a4010899e859700845064177873a170a0a1c021009a2cba097c1590641040e217844c814731ac61f82cb1911019e081802100ce00f401081030146019e0268066814700840518b3302060e3c0a189bb025e4ba43838509020a151c38781770f7e04947da92cf115222ac75a89f11f5e44a458c8a0f0e123cb41958399161a48a41ea412f96661c3c0978b34828700840518b331f7e040a051c02102060bfc05189bb02863b24108838e8287008405189bb0206050c4578eb906f60f143df41438206008459a874f014626ec0a18d93071d050e01080a31376040c77787bf0e0239fc60a8143008a059c33a903b094a476459140a38042040c17f804d071e084459a8f87020a1c0460a817326e63a8477a87c5173227c43df81250e46050c1fc80a31619083e10790fe85e7083c17a42a5841e0a9200cc20f0031048e10782f28017002c091421d841e0872174c20f05d1064e0c98122853b0a7409140af815e048a05bc20f016d120e1078fea875b0eb4091447d841e429a176c20f05d90ef61de812287330e64091413f827e048a019c0330245)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce01c803703fa30fc0098c55059a322403e86d1008e31fc04d8c5d00520ccc1878c568087026c03c40378052010c01b807d067500de0218029066e08fc0398e6f01f200dc08f8895271a0c6492285a080e700a4021833b03b6026c93383970565010e1108037005201cc0218e6f0606073c07c850d0e3e1d0427d83f300fd010e01c8221002600a403e83330e46037490d804318a903760148bc880fb026c0f681e700f304cc0b540738abe073a01cc09b0052028401c8073008a093404381ed00fa08fc95a8bbf00f101f606e809b014201cc0228039049a021c0f6807d002600a4000816d19fe0504368804704ba348419a813b861e1e3a06ec09b014201cc0228039049a021c0f680291042021c03e800102de057c01c839880fb026c0508073008a00e4126807d0052021c0f6813b0675021e11f8d1080e700e404d80a100e604cc03e82c3010e085c11f8ce080fb00e4050809b00fa04cc0f882a280fb00e4050809b008a09340f8807d0d7a0aa203ec09b0142011401c824d03e20374028817b00760ff403e417b813602840228039049a05ec36386a301ba3a0c21281991b12362c6c38d850b4e066c3534199808a02842128045037a066430f81a0837b37b41368d6a8343169c323819b90e230440de417b813602840228039049a07c415440dd813602840228039049a29340bd80dd1b1609dc6ac417b8136327465e826d1931037604d80a1008a00e412681f105521b1c06e82731be505ae022824c810f026c69c801300520b2418a8d79256a0a54043413b871a07ba01cc16b02f600e4014813b033608fc2bf91ef046905ae04d8039027605ec6b880db247a327209dc09b027608fc67f413b82f607440b58d5f04d632941348d9f027634120b5c25503a2026c12c8a3d193233a409dc00114d504460f3843481f701341c7409b831a004c014800101f604443ad8d69044e026c52783370341026e0cb818d01f600a40888d69044e158411680130d3e115404d813a8223044407dc18d005200040b581f508aa03ec2a781f3070e2ecc15d41f3831a153c0f941f5800205ac0fa4227832e08b4014937f044e0cdc11541f38abe0aea03fc1f300fd09760148ad7039d08ae00980290649089e0e78227031907f60098c6b18aa0b1c61f41ef80520a6203cc03700f202040298e6b0e3e073e08882a5039e00040b5801303de07f41fc41ef800205ac67081b50a1a004c01481ef1a4a47541e6804503fa05c4696817f085639c462741cf800205ac0fe822b1a0a344419781cf19d2097494842a5800205ac0c6850d002600a437c854f23aa460c729817e810b0cbc042429986c61d0a12bc3ff238109262a4857684631444167421d8a12152c000855b0eb606c400d821d05da0bc4142844c82ef05dc6ce422b83ca4a1a110c6f9031907be26384c5230605fa0f4c5291211071637887030689003e0079179023d06be2858415076617d420041a1854e013485591bb02c1010e0218a67010d007608b801c82ef2ebc0bb82211bc200a46e5825701ca30da0bbc19718f5042e0108b1a81371dd43b8925b0135031e79e800305a21cbc550810b0a0e05dc6b48267110a031c15884a5053d031e063829882ef2a840008adb066e37fc53641638342333400e415382de1bca094c35526aa27d2089c17902fa01b2086c2f91646127c58440ff8c420d3a05ac723221102b6092837f0e560c8474a82630b02472a04fc2b90691027625a83a281232c1c2408b0881172ca42408b1e810b1c8c2888748807f144c3a0924106a1009e25a932480330134506401590d2207405680268013467464740038006002418885110552006401f8a4f002a002438f854708ee1bb41ab4019862214440048003055200fc77481670a8e006202dc33121c500fe38f87610ec6016c1ac834680331444188871f0abe3aa4527815702a6349a001c5470006000400c80ff0006000400c806d04a6024452787630419006628880150e3e00fc3a482eb19660054288871f007e1d2417585711c7a006404284428033144438f803f0e92005417580030002006404582150127157c02d839081171c7c3a482eb013a0f9c56b4019802a144438f803f0e920bac2df8e3d0006002418880010abe006410a862d0d3617540bb8085821a2b5a00cc01505d614442b88e3d0abe10e456b805b003100fe00a85bf1c7a14442b8800300120c44000855f06de02142fd860b07620d340458215007e024c04f84b90872006600c8536813f470c05a408b86ce118c1f34085810a00542df80090e7a14442b88003000e0c4438f80010226109c234858b076235fc1b383271c55021600a80090b7e1bbc0008511000638f4042834506de17341f78166810b0dbc0d7801982a6059a003c00105dd000e00380030a220c4419f862300120842003c5110e3e474c00a80090622470c31186eb0711000e2888311002a00640008003000e09240948e2501161cf40428021013d021628880190ae20c4400a80010006001c1248129086e3894045873d06620c440b1808520661a7c00681f682c70f9c65941298c4e157c311875b05bd027e2af8081013e06dc18d81c4813f283c503812b1415022e0008003000e092428880190ae238f438f80090622157c3a486cf013e12e421b83e70252022a04fc0090a221c7c3a4855f1c4a) (ReplayFast.packedGroup 6 0x1acc43e88771d1e20bc41a84d10a8e2f52018c06f0836049c58d881f088100b6010802d0a1201740188b07103e470c586820101071a740364031815a00b479e808316220174589803107ae12b41418b0c806302940188b0f078a2b3a056c02d01221c1c041409183463cf42848a27008e10fc4444083810626cc153805d805a2474048805d1622152c0ba81ef0b6e026c79e800b073e092c34a84b880bb00b4284854701222c3400181bb010626cc5188a95123a48ac9b98b07107a043c384805d1cfe1b6472f81a71142227c56787b11ee60494395856f02ca30041eb84f7069a088a02ec02d01222c3400181bb010626cc5188a9524562c1c3848509021e156c48e810503162b3c092872b0ade0b7416b85d919fa0d341ab805c812300b440f8b0725760f5c2078091013a18d42c6408d873e092c1ab84b881070514016c15f25fe11ba00cc021005a00644c7910b059500b601680210332282c25680ad0f06158c0468a1305f627e43a782f70a8e19d483781670106090c17b8021015a0234509874f005a1e0c2b182fb13f2066450584ad0a8e41bc33a8167010602040d98c348107056c092808282b72844500833902b5066601080ad033209545034199804200b440f8a09015a023450984b50a8e41bc0528a10805b0664287808d015a0e4c0108a131c4a282401684990d160574505419980420664505824d04a106660108a0704aa02b2046c021015a0bdc0468a0704a6282c0ed83930ce606620edc02104a6282c0468a070a0a02040d982f7103e2824016854310ba0e9428481db144e1c1c354833b17ad0956010812b0aa203245078847103e1ecc016905e84a70234126928f04a30084121808103660e4c154828f182509360408021036612b41c982a906c9090e503849f073a207c507408d86860084760839314161234056867b0f06023450484af03530aa4147869d1b45023620f80ad0042282c33d802d0d461e0c154828f0d3a0324632808d194506661088a10815b008450a8003049a02b430a8a1103520e8c0408198815b00841218a09142a000c17b92bb141602e44c780ad01bd09360108243141228541268a130a96001c760928b0c6a0e4c4818a0a849b00841218a09173e48ac1c942439c4a008450a80210006284440f81a90c2a05fa04cc39b013108fe00d850d0e3e08fc1b08744847f2b5c286871f00360b643a0836d0c0e0c34199423d934a1a34344835082fb26ac7e38ad482f3013418f417782f205f40394123824603940bb80d8846f0ffc0fe400180020dd20c4c001031108d60008d348227000408941638002058a116c00106d108ae00082fc844f0004210422180020a7210fc00105e5030600080c0843b000436a400b8002002a10bc00105d1064e0008192815f0004057421580020f7a109c0010751080e00083ac83fb000410941f5800226220f9c0010eb90676000819c83df000492441dd800208520edc00110d5074600082f0839f000412941c78002351a0e1c001222106f60008c72837300046eb41b580021df20d0c00104a1066e0008bfe833300046134197800231220cac0011a1506360008c7a82ff00046ef417b800232d20bbc21f014505c60008dc082d7000412f415f809a2c2a007c001001e19740ee407380e6003a09dc001238103f60008dd0801f0004125807d04a2003c64240b180023caa036c0011bc5003e000824b04a2003c00080b104961e843bc400f80fa4e94007807d0496001c2b180fd007a0004125881f00da0aa4195870708d9003e007807d0496001c1c18a2102cd003e000824b04a2003c03e800701fa04ea0a0c021009a2a6a09dc387067904ce010893e82470004657411f8002095a07cc02106d60912072c0011b39038e0008c29184a2f6430d881a81bb00046b340d98002353204ed2bb0abe037406c8001103e023463d809d01c61d2c0288c2b01ca039c6ce8d1d1bb60a842b681510245038e000821518de0a8204ec001103e023463d809d174630aa04ec00101ce02746ed40d9800203740018cb504c6037c000881f01b603646ce40df800209c206cc0010542467463d827d01b2078c61540db8002207c06f80db01c630ac63d8ddb096a4e7206ec001257603541ae8cb4816f010405b40a38002378204dc00124920ffc10e408780020084054919d07b2080a03fc001191d0026000881f001101f60b7804480f300046ed40738002469a035c0010985011e0008778808b000468e40438002065201cc00103b900de0008c2a8057000413e4029800231ba009c177000308fc0c68013189e00dc5fb81970002036464a40018ece00dc5fb8013189e000411b80e51a0900060228d2d006e2fdc04d8cff0026313c0218ce1005234bc000841f0b5a21c43ed802b036a0c140dc4001806e2fdc0098c4f0002175c0738d28805309b46748e831a56071c35286448027026c014800102de00e40098243229e1bca009c09b19fe004c014800107f234440a086d102be011c035825d02760cda01cc00102de00dc009802908aa39c423e8dfb047a090c20f81c319c205fc0b884c71a4900de0438079013600a411f80370da2011c12e833b03da076c51e8d04806f00e411f8073006e0e6203cc23f002600dc01c83f900e700a49574039806e00e4009802900fa01cc08888e70b06028c023825d0675)) (q (ReplayFast.packedGroup 6 0x4a2c13d808194720a7a036c5510059017e27d8f451b4d011609491e6800b1be402382050cba46740238205008a0a8c87d86c50d8607b40ea8004808b011c102812303fa030409e8eff01be0204151801902de0e8c1484041850e069201bc1e7083900ae11f803f0049005601089a8800302dc00a80dd00560004142805f233900ae05b82a303b20114142401581c2005401580dd006e02da00ac0dd016e005407080378d8a1b0c000401581c203740738001016e1afc05180e5006e01040a981b902fe0634036801503f1039e05b81e50545039605b81cd0545037607280b70546037401581e102e1039605b919d00260a12071c0210401037606e80e1850a02da06ec0dd016e1b1408540dd816e112c06e80e10d8a1b0c47940e187b207241fa83eb078503760c083cb078e0fa48bc80e081b3008459040b785020392058c52b02e6040a02fc4b1045600b2021c2eb05350016002804182fe00dc0e080dc800b0014151817f006e037403c80e7031a08e40a680d90756028a002c0010d460a84009805f005a39240218005008202c409a813a8163028c459821f03ea0f7407140439c924364021405f80020a8400980e1016e084c214924f0a160ee406a8f5f0582055402f81590d7202c20acc1a103c2086a070c03700f203840bd415387a608ac0098e4880ff467403f40e381c6066a022c0dd0d7a01b413b817b008a10a413a80fc82430e044c18120829b0a8c1204001880a00020a2c03104f6059c518801d22fe3cb418492d505c242ac3df4141841a0682099c3390329047e0ba8f630e0e047a097c3bb162e128458c412b804226da093d28f01763b0414f403f8c0a269438f8513035608f437f803f0b120ec208fc33702e103fe00381750b6e3e7c07f904a822b11241c740f3804226ea078c021164502f6249808f80422c6201cc02116510006000802c805306dc0fb80188027004c0148041011e02ca014c039002614bc29480288073112c32786b9040e00e41f281cd016100e6103813a8027004c01c811f002616e421f80f10072207c1d9802d046e0794219816f1a562fdc1ee8d28802703cc2178013007210f40b98029817a00a2087c707008d004e01c80f30b82004c219810b831a00dc073807881e700e401540f180720f94078843f0546073a078c0f107ca00e400c80f302e610ec01540f3822e060c06c40f187ca00e409d803907fe0e6a01cc44b103e00e411781528073112c02082170896010471c803881db06240e340df8c0a144c37d823503a617cc17a40db809a2cc2018c0210061034639581251e8902e67128057805a127c02b40998a7e06fa044cb9f005901261128048806304cc018840d068226f404c808908f2128424b849d0882042c016930d1676364c0d78b38811300c41a089bd081a022404c8031068205b405c810b094634a205cc031068226f420680c510e502660188341137a03140b6840d01b603542458229192219fc22080990962042c42d823304ca053204cc031068226f42068089911600b2018c0310882192404480b901b6032433f8a390216034459d869d076e1ea443a80f301e2279c35880630142177c31a8099025600b204cc5490a1e12bc2048cb9072a0262068c031088202e406d8a39021603444de8e250049034601884410172036c51c810b1c4a031e53e802c81733ba40b380890172389402bc4a5005a015c99d40b98062110405c8b3b0c92042c05582d3005a0d7c7dd87a88173022477480251c4a042c0558e2b004a38941e384a90a1e466c0ac815518fa3d14395836b15b1022601884410932127c08580779c4a00b2018cee9103e042c0558031137a02e440c921905a100c640f810b0156150c087807701b6103c01880251d820224168403180ee00c406d407781da037c56c92bb1676043c40f810b0156158c2878ec105a20bec7a08279018e2a7c454801905422094304913b031e01dc05780d107e1043e06f8ad91dd2207c08580ab08f2120422980db25762cec1bc83c70a1e207c7158159233606f2076c81f021602ac0168f3d095a036c0648385080d037e0308031251e036a030c0251ef6149c73c4031903e042c24080c908b202ac59d8b97034a4ddc14387a91066006401880ed273200b403183a500c1036e0108b248173207c58d84ad01722c92063c2d10c82148205dc025274d022689e84030139009603e8003011a00840258b3901b62cd40168089163a12440378547004a1eb414591c4811301f4001808d0042012c59c80db166a00b40448125212a2b6a044c04b00fa000c0468021167200b406d8b350bd2031c037849f212a2b6c1bf872b0ade30d4040828b03bd01ee2a281a714aa0222025c02d00de01f40258f3d0ade01ec00180df006e03940f681fe80f701f42a38509006e3afc4ca807b02f601540b5404b80fa036c04680870a8a043c154802d0a0a01bc01b873303e2075c0f180bb21260b140bf80dd01b204140258115030d043e2a38509005a01bc01b8733273a0c740ce40db80fa026e28485471e7a3ba404e86c525b6039414080db044204bc0bd408d815a02343ad802d1cf21dec2a781b10136050410e8021048a03ec1a082af0bd236d204dc75b03864a32046c175000e16dc2a580ad0eb606c479e81f30036026c04640ad8eb606c400d81d080bb01bc24f85e9051e) (ReplayFast.packedGroup 6 0xc4062811d1ece4e0c3e889f10053010c8ae802c80274e9c00940178062003400b87bf01e604747b380c5270604543e8401782ce008400b928f01aa0b9464a40178026031400b83db02f9005e00980c5004e00c4389811d06ee3d9c15a87cf0fa2006475a88351e7e141c2f88e1f0822481c185811700c60a840c785df033e00a2009c031002a04642e491930db200b4796919505a900360068381001a27d407e400b800e05d42db850f131a003c383801b01fe002c0ab83c90025003603e80370d46011c013800d006214242a59095214200b44558309174a047c024400d8a12152c001821123aa1be4048928b002e05dc6fe838306d6003495e80348093008458f8a39068600e2023c07d008e00dc1c1836b0261011e03e8037008b0094001850f0062151c03d40438042141c4b29131020a111c54d403b801e080a01bc02100762b740218161048a00dc00a8ad104120a4a021c0451c4a01140108047008500ee0228043001e008401d8203008f2b441a18a3915a500ee0108161048a005401b8ad1018a168a01bc02102c2091400a803b15a601140218e29017e128401b4045808600b40228015018a127c023803702c1011e0238045002a010c0078021120a080c07f8ad106aa296a023c045002a008456e837d005a010c67a8a7b09820b8c568803115a6058425291fe808b010c010808d048a2b7433e828f008a00b43518021008e00c402b8a7315a221f405580c0808f00844828210808b0a3c56e802d009e2b4a021c045004e0084023803100860124568849900a200b402585e915ba488415b40518042091456880ab01bd01260138047006200840228245009200b4025805d0cfa2b72024c0211c4a0912021c027008e00c40108045048a2b4c075894b008600b2023c045004209140018add06e600840138045048a000c56e867d0e9e0a3c3c488ad10861ebc7b9905715a2011c53a8ad2808f1524147846102ca12bc016404593ea005402287d702c101164fa80150296009a021ce2515a100de010888d06fa2b740a380368077122433f80cb013100de1aa8f9f0e5627d201acc7f265232da00fc0e300cd004e2af872909f500360068019008e004c601901900aa0c0c805833b0459003600780370076004c05782a10a9e00341fb804300ea0fb41fd81d703da011c00f81a10722024c8cc853100ce11cc028401f8a9e010c00d925b0092131c029801f041a1a7c15d813702021d7c0228167024200d468f40538de2025c81e847302c6014602c80788093153c0f484cd08aa0aea006c037002600ec1df939d001a16040a04047821e00de00782051a0e153c28583f7212e15cc02f8d28806b059c2b9805e802700ec00785c123b6153c0098035022200da021c55b0a5614b4297855d02d2093a01bc00f040a3cf402f8dc6806b091c11d8043031e48f407440138026078c1d380468027476c6018f3d0d96017c0b78d28801f003c009854f00920142009c0130416000401a800f0a9e467432e8073088a00dc05880b308b61d6c03382971b2901460078636809306d43af820f00d5004e11b800f8546012414280130a9e003c2118050801f003c8ce80ec80a30ffc0da401380a2004c40f828480270144032802d090e127c24e854f071e19740098e2301b10146032802d00a2019401684870926127c05e928f00a5019603f8479050a0a8c32e80130c1224042288405082e120a02fc021025d0166246849900a7008458a4051893a124c18f404983c60002013c021014604240138b2f02863b2413340278042009c13d805f163a020405b9085016e12a401380770a22158c051837b130e01242ed8e270a4a14cc20c81390d3244242fc8e7300a60e8401e40498146009c4c38021016e12a41e3805f163a09ec03b85110ab604241bd80652462151c33a804900a2473467a813904ce033402c4065817e009c05b84a9078e09ec03b80a302120084305801900ca2b6c33a802100be2c74013827b00ee028c08480b919ea099a05cc7230a22156c0aa84fa80bf02dc01380770a22156c051837b0a9212bc12480b904ce034c9898e29130e05440aa813900bd034e05b84af0a92009c13d80770a22028c084829f0cf6123414780c90d3a06a49c38cb90c160b0443a80d322f2134c35840b9828e02dc2578167049102de05b80a30212009c7dd827a816f009c13d828f0146042433e802d093e02dc14f87a910ea1ac431a80b900de03d205cc021014202ac6ae8b1c816f00b4013827b0146042424280c9270e1ea425d402780ee028c084928f053e008440f8b1d090202ac064916b107e211c41287b327320e94013905f0059009e29c802680ef008405b8b2f014601dc033881f163a4a3c14f848101560ac408480b9074a037494440b98146042401080b7165e01dc033928f053e207c58e84811dda04147d780b90f81037641980b9907a45aa03bc0a302120084351828b016e2cbc0188077053e02e458e84990156037401680df8a1e057206ec67d14e621f4060c7b106bd01de01081a501d601dc58e40b781460424018804d0a7e40c413340a38042028c0a1826722162cba051c0a304ce02ec05b80c104f6059c2bc40c1804228e4246867f163a1f0c2a484af0f5221d40a48164816f02ec0518267024e09ec01083231c4a2c72051c021004a389458e8547173e))) (q (q (ReplayFast.packedGroup 5 0x260028001011e002c013854b00123d8c16a8bc3018d002e002808f0cfe0004004872b091a0324005812518020f04846937280170014047848d0cfe0b543e1937280130014047867f08b2020a002c81f08b200040108005163e00240138ec1002a00b4423806f019e121c3d9898b006210b400c40098042207c22c8005163e00045cf802d0aa2211c42187b3115a13f4018842d00e20062002c81f000202ec7bd872b00c23b0425a852701aa0b540139219013a028494b82148003003400880050002019c3df80250012002c0134009808a019a000c011000a026c002928f103e00440008009009a008456e8b1f011600e405580c9081e008c00c80170079008e13f87a90f5a20f44f8845d09aa266a00bc021103e2c7c9478039081e02ac2a1808b002e18d42188833107a41cc0444017831e0a8440f83bc80130014008800d001e00240338087004a000c009c1451da900160008011001a008407d830101b6009405680270026001407c8809018605e2009c02500561c7c11f851300b500160108245023602b4013816f00621c4c51880f9022e069c3a98f89031604cc0c786d9035900060108011002609141bc804d02de00142a2874f148e22a476b8017015200043b68197030a008a00bc279003200343c1806705f6045c00b8607066204fc38080d6802f1e0c033811704f200640c78379148e22ac4f88835006208648ae8965240e00bc6704005802605bc0108011048a0de438c811b009a24c4496800d0f06019c013800f000a081401880290a0e1ed43d38cd71f063bd4448801908ae0c1c3c58735240e0a8436682610f02340a009c013001a1e0c0338021103e4a3c5698b1506f2005c0138ec10706104c0558c31273a31fa00bc021002600343c18067251e2b4c1bc881f162a004402682fb0e9e291c13c8117115222ac00c8ed7106a27c48ac8017066208c409f4017875e00c2009c00d0f06019c008804d0042004c0b0881f15a2005c01382fb022e1d3c2078041014a120400c803119160cc41374017903e2b4400781cb0e9a0dcc1e740159d8201b2009c3790d0e1c643c588ad108600343c1806700260de434387190f1622b4421806d002200343c18067009a0bec08b83790d0e1c643c588ab1e7e336400c801500d205e200ac60909620ecc7968971080a1b6415f803080272e7c0364011a74e004c0068017004e00340108015071e24bc0b089b913d63b747b38b31022e1f4400889f1141a00fc173802c802b009c44c885913e214040068021221600544dd88b71dee27f44ce812d022e004400c4017800a03cc885838e8027005c9d38013018a00d41ed8160806b) (ReplayFast.packedGroup 4 0x460028021001a002c58a800100222ca47b1922b004d00460028021001a002c58a800900fa0dcc33e8aff11523ad476b915f051a009a005c005001a008403e881f1646002400081250ac214243848011004e151400987010062030c01692690015004e40f8021182a39fc79683a5020a00b40868094802323a47b18707006200e4796837314f600b2006c00100fa00249d2928f0a12004c03381252452151c00880312516003401640118a8e0044083401381a20092008c12501690036306800b8bd205fa004c1fb0001001603e8009000a1204055802715261192004c00d0062001422c80010042002400c800b000e3d8c00886350cfe11fc14485eb0d5e21d441e82e52465002e0048019001a00c400284590016019c00f82890bd60324488400b801200640028ec1019202ac143800a8013003c002841f0002002400880671d8208140e582a1032600cc0898353031e06442fb86a924c21b240ee84550d3d00462a5800f044e001c7b1863519e203ca006c003000a000406480ab0012019c2168019050e2e7c005c481074600b4077901308f5002651c8005800a002c03380010012389401680eb014e00c42ef85ed010a0062005c009000a000c01d800b001a004c012400d8192116406a817a8017000c01880090076009c06180eb0059)) (q (ReplayFast.packedGroup 3 0xdc40b3882d029e07ac3e78019003a3ad47c2832b000e009c2088ea10fb2063c08282ad02c5001e00780070f0e1a5404f400b8016009c0068009000a03dc095400d8012059c00685df000600c4005802700221b6412d40118a8e14241da920d17ea2222006c003006200242a3817f0bd200b40b3920c801705d43838003006200043958efb001e001c1f08fa106aa05d400d800b0d2a0712005c009000a008454c81eb02550026002800d00120044078800b004e003c102810e80170014006800100fa0044078806100720dcc010800b162a002409285611eea1f044018ef50fb2417415680310a221c8c216832d1b55) (ReplayFast.packedGroup 1 0x1f40008009070e00848f280fc80030014005800101e22e7c05d40018016000c01880090002008494782ff1376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28174 : (runProg 6 (evenMask 217) (s28174,get4 s28174 0) p28174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h28 h29 h30 h64 h72 h76 h78 h87 h93 h96 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28174 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z5353 u96 96),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1884,Z6788,Z1884,Z1884⟩,Z2668⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3845,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5507,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u8 Z2053 8),(R (R Z7021 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2801⟩,⟨⟨(R u65 Z449 65),Z4460,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z5705,Z1360,Z1360⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7334 u16 16) u30 30),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u106 Z2988 106)⟩,⟨⟨Z883,Z4707,Z883,Z883⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5864,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5408,Z1111,Z1111⟩,⟨Z1949,(R (R (R Z6847 u28 28) u64 64) u128 128),Z1949,Z1949⟩,(R u113 Z2708 113)⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1240,(R Z5615 u96 96),Z1240,Z1240⟩,⟨(R u8 Z2069 8),(R Z7109 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 Z554 107),(R Z4557 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R Z5769 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2309 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u23 Z941 23),Z5242,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7673,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,Z5452,Z1137,Z1137⟩,⟨Z1982,(R Z6917 u16 16),Z1982,Z1982⟩,Z2754⟩,⟨⟨(R u8 Z304 8),Z4234,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1304,Z5646,Z1304,Z1304⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7179 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2878⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4579 u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5794,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u45 Z2337 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z999,(R Z5276 u96 96),Z999,Z999⟩,⟨Z1784,Z6304,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1155 23),Z5484,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2021,(R Z6973 u30 30),Z2021,Z2021⟩,Z2776⟩,⟨⟨(R u8 Z360 8),Z4349,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1343,Z5676,Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2957⟩,⟨⟨Z774,Z4637,Z774,Z774⟩,⟨Z1578,Z5822,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7513 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1026,Z5310,Z1026,Z1026⟩,⟨Z1859,Z6735,Z1859,Z1859⟩,⟨Z2633,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2633,Z2633⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R Z5374 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1888,Z6810,Z1888,Z1888⟩,Z2673⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1208 23),Z5590,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2057,(R (R Z7036 u64 64) u128 128),Z2057,Z2057⟩,Z2815⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4488,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1384 u28 28),(R Z5754 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R u106 Z2992 106)⟩,⟨⟨Z906,Z4724,Z906,Z906⟩,⟨(R (R Z1624 u87 87) u93 93),Z5868,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2511 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R Z5433 u96 96),Z1124,Z1124⟩,⟨Z1959,(R Z6853 u30 30),Z1959,Z1959⟩,(R u113 Z2718 113)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3882,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z5621,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2080,(R (R Z7128 u28 28) u30 30),Z2080,Z2080⟩,Z2852⟩,⟨⟨(R Z559 u76 76),(R Z4562 u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,(R Z5773 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z971,(R Z5248 u96 96),Z971,Z971⟩,⟨Z1744,Z6089,Z1744,Z1744⟩,⟨(R u49 Z2529 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨Z1142,(R Z5466 u96 96),Z1142,Z1142⟩,⟨Z1987,(R (R Z6923 u16 16) u30 30),Z1987,Z1987⟩,Z2759⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4254,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1316,Z5650,Z1316,Z1316⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z7237 u64 64) u128 128),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4588 u96 96),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1563,Z5801,Z1563,Z1563⟩,⟨(R u109 Z2357 109),(R Z7456 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1008,Z5284,Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3794,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1159 23),Z5489,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2032,(R Z6982 u28 28),Z2032,Z2032⟩,Z2780⟩,⟨⟨(R u8 Z369 8),Z4361,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1347,Z5683,Z1347,Z1347⟩,⟨(R u107 Z2227 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2971 u42 42)⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4646,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1582,Z5831,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7545 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1030,(R Z5317 u96 96),Z1030,Z1030⟩,⟨Z1864,(R Z6764 u16 16),Z1864,Z1864⟩,⟨Z2645,(R (R Z7822 u64 64) u128 128),Z2645,Z2645⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R Z5379 u96 96),Z1096,Z1096⟩,⟨(R u45 Z1899 45),Z6821,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2677⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1213 8),Z5596,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2061,(R Z7062 u16 16),Z2061,Z2061⟩,Z2821⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4496,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1389,(R Z5759 u96 96),Z1389,Z1389⟩,⟨(R u107 Z2274 107),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5872,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7646 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z5442,Z1128,Z1128⟩,⟨Z1967,(R (R Z6862 u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2726 113)⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R u29 Z1261 29),Z5629,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2087,(R Z7139 u30 30),Z2087,Z2087⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4571 u96 96),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1454,(R Z5782 u96 96),Z1454,Z1454⟩,⟨(R u109 Z2325 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z986,Z5257,Z986,Z986⟩,⟨(R Z1756 u42 42),(R Z6261 u16 16),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2550 113),(R Z7702 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R Z5471 u96 96),Z1146,Z1146⟩,⟨Z1992,(R Z6936 u28 28),Z1992,Z1992⟩,Z2768⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4295,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5664 u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z7257 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u113 Z2928 113)⟩,⟨⟨Z752,Z4608,Z752,Z752⟩,⟨(R (R Z1570 u78 78) u93 93),Z5813,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2363 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z1018,Z5291,Z1018,Z1018⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3813,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 Z1163 23),Z5499,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2043,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2043,Z2043⟩,Z2784⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4432 u96 96),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1351,Z5689,Z1351,Z1351⟩,⟨(R u107 Z2235 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4672,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5835,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R Z2482 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3191⟩,⟨⟨Z1034,Z5323,Z1034,Z1034⟩,⟨Z1870,(R (R Z6770 u16 16) u30 30),Z1870,Z1870⟩,⟨Z2651,(R (R Z7839 u64 64) u128 128),Z2651,Z2651⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5389,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R (R Z6828 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2681⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1218 8),(R Z5610 u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2065 8),(R (R Z7094 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4508,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1393,(R Z5764 u96 96),Z1393,Z1393⟩,⟨(R u45 Z2300 45),(R (R Z7367 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z932,Z5219,Z932,Z932⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5989 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7654 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,Z5447,Z1133,Z1133⟩,⟨Z1973,(R Z6891 u28 28),Z1973,Z1973⟩,Z2745⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4216 u96 96),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1284,Z5636,Z1284,Z1284⟩,⟨(R Z2098 u72 72),Z7160,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2870⟩,⟨⟨(R u109 Z659 109),(R Z4575 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5786 u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2329,(R (R Z7422 u64 64) u128 128),Z2329,Z2329⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z992,(R Z5272 u96 96),Z992,Z992⟩,⟨(R u106 Z1772 106),(R Z6288 u16 16),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2554 113),(R (R Z7733 u28 28) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1151 23),Z5478,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1996,(R Z6961 u28 28),Z1996,Z1996⟩,Z2772⟩,⟨⟨(R u8 Z354 8),(R Z4330 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1337,(R Z5669 u96 96),Z1337,Z1337⟩,⟨(R u43 Z2214 43),(R Z7294 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨Z758,Z4629,Z758,Z758⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5818,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1022,Z5305,Z1022,Z1022⟩,⟨Z1850,(R Z6722 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z7782 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3829,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1168 23),Z5503,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2049,(R Z7005 u30 30),Z2049,Z2049⟩,Z2792⟩,⟨⟨(R u65 Z434 65),Z4450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5700,Z1355,Z1355⟩,⟨(R u107 Z2240 107),(R Z7328 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1590 23),Z5845,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2486 u128 128),(R (R (R Z7596 u28 28) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1039,(R Z5342 u96 96),Z1039,Z1039⟩,⟨Z1877,Z6779,Z1877,Z1877⟩,⟨Z2662,(R (R Z7850 u64 64) u128 128),Z2662,Z2662⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z5358,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1885,Z6794,Z1885,Z1885⟩,Z2669⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3854,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1205 23),Z5508,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2054,(R (R Z7026 u64 64) u128 128),Z2054,Z2054⟩,(R u23 Z2802 23)⟩,⟨⟨(R Z455 u105 105),Z4468,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1381 u28 28),Z5706,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2250 43),(R Z7339 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u106 Z2989 106)⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z5865,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2508 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5410,Z1114,Z1114⟩,⟨Z1953,(R Z6849 u30 30),Z1953,Z1953⟩,(R u113 Z2712 113)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3879,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5616 u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2076,Z7115,Z2076,Z2076⟩,Z2840⟩,⟨⟨(R u107 Z556 107),(R Z4558 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,(R Z5770 u96 96),Z1409,Z1409⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7381 u16 16),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u23 Z954 23),Z5243,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6037 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z7675,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,Z5453,Z1138,Z1138⟩,⟨Z1983,(R Z6919 u16 16),Z1983,Z1983⟩,Z2755⟩,⟨⟨(R u8 Z307 8),Z4235,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1305 u93 93),Z5647,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2879⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4580 u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5795,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7444 u28 28) u30 30),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1001,Z5277,Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z6332,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,(R (R (R Z7747 u28 28) u64 64) u128 128),Z2574,Z2574⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u23 Z1156 23),Z5485,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,Z6978,Z2025,Z2025⟩,Z2777⟩,⟨⟨(R u8 Z363 8),Z4351,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1344,Z5678,Z1344,Z1344⟩,⟨(R u43 Z2223 43),(R Z7307 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2959⟩,⟨⟨Z775,Z4639,Z775,Z775⟩,⟨Z1579,Z5828,Z1579,Z1579⟩,⟨Z2435,(R (R Z7522 u28 28) u30 30),Z2435,Z2435⟩,(R u109 Z3145 109)⟩,⟨⟨Z1027,Z5311,Z1027,Z1027⟩,⟨Z1861,Z6736,Z1861,Z1861⟩,⟨Z2636,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2636,Z2636⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1093 u93 93),(R Z5375 u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1889,Z6815,Z1889,Z1889⟩,Z2674⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5593,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u8 Z2058 8),(R Z7053 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2816⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4493,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1385 u28 28),(R Z5756 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R (R Z7353 u16 16) u28 28) u30 30),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z2994⟩,⟨⟨Z907,Z4732,Z907,Z907⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5869,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2512 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,Z5438,Z1125,Z1125⟩,⟨Z1962,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1962,Z1962⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3883,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5623,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2081,(R Z7131 u28 28),Z2081,Z2081⟩,Z2853⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4564 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1441,(R Z5779 u96 96),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z983 u87 87),Z5253,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1752 u42 42),(R (R Z6097 u64 64) u128 128),(R Z1752 u42 42),(R Z1752 u42 42)⟩,⟨(R u49 Z2531 49),(R (R Z7688 u28 28) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3393⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨Z1143,(R Z5468 u96 96),Z1143,Z1143⟩,⟨Z1988,(R Z6926 u16 16),Z1988,Z1988⟩,Z2760⟩,⟨⟨(R u23 Z320 23),Z4256,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1317,Z5651,Z1317,Z1317⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z7247 u64 64) u128 128),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4592,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z5808,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2358 109),(R Z7457 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z1014 u28 28),Z5287,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1819 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3799,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u23 Z1160 23),Z5490,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2034,(R (R Z6991 u64 64) u128 128),Z2034,Z2034⟩,Z2781⟩,⟨⟨(R u8 Z372 8),Z4363,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1348,Z5684,Z1348,Z1348⟩,⟨(R u107 Z2228 107),(R Z7320 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4656,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5832,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7551 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1031,Z5318,Z1031,Z1031⟩,⟨Z1866,(R Z6766 u16 16),Z1866,Z1866⟩,⟨Z2646,(R (R Z7829 u64 64) u128 128),Z2646,Z2646⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R Z5380 u96 96),Z1098,Z1098⟩,⟨(R u109 Z1918 109),Z6823,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2678⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1215 8),Z5597,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2062 8),(R Z7066 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2827⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1390,(R Z5760 u96 96),Z1390,Z1390⟩,⟨(R u107 Z2276 107),(R (R Z7362 u16 16) u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z922,Z5210,Z922,Z922⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5953,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7647 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R Z5444 u96 96),Z1130,Z1130⟩,⟨Z1969,Z6869,Z1969,Z1969⟩,Z2731⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z3934 u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1266 29),Z5630,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2089,(R Z7142 u30 30),Z2089,Z2089⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4572 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5783 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2326 109),Z7399,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z988 u87 87),(R Z5268 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u106 Z1768 106),(R Z6264 u16 16),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2551 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R Z5472 u96 96),Z1147,Z1147⟩,⟨Z1993,(R Z6937 u30 30),Z1993,Z1993⟩,Z2769⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4296,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5665 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2210 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z753,Z4612,Z753,Z753⟩,⟨(R (R Z1571 u78 78) u96 96),Z5814,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7485 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1019,Z5295,Z1019,Z1019⟩,⟨Z1837,(R Z6715 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7776 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3817,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1164 23),Z5500,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,(R Z7001 u30 30),Z2044,Z2044⟩,Z2785⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4436,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1352,Z5691,Z1352,Z1352⟩,⟨(R u107 Z2236 107),(R Z7324 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2979⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5836,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨Z2483,(R Z7579 u30 30),Z2483,Z2483⟩,Z3202⟩,⟨⟨Z1035,Z5324,Z1035,Z1035⟩,⟨Z1873,(R Z6773 u16 16),Z1873,Z1873⟩,⟨Z2659,(R (R Z7841 u64 64) u128 128),Z2659,Z2659⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z6841 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,(R Z5612 u96 96),Z1219,Z1219⟩,⟨Z2066,Z7095,Z2066,Z2066⟩,(R Z2836 u87 87)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4512,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1394,(R Z5765 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u43 Z3019 43)⟩,⟨⟨Z933,Z5220,Z933,Z933⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5991 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7656 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,Z5449,Z1134,Z1134⟩,⟨Z1975,(R Z6892 u30 30),Z1975,Z1975⟩,Z2748⟩,⟨⟨(R Z298 u78 78),Z4226,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1296,Z5643,Z1296,Z1296⟩,⟨(R Z2099 u72 72),(R (R Z7169 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2872⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4576 u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5787 u96 96),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2331 45),(R Z7425 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3087⟩,⟨⟨Z993,(R Z5273 u96 96),Z993,Z993⟩,⟨(R u106 Z1774 106),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2555 113),(R (R Z7735 u28 28) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1152 23),Z5479,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2017,(R Z6962 u30 30),Z2017,Z2017⟩,Z2773⟩,⟨⟨(R u8 Z356 8),(R Z4332 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1338,(R Z5670 u96 96),Z1338,Z1338⟩,⟨(R u43 Z2216 43),(R Z7299 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2947⟩,⟨⟨Z767,Z4631,Z767,Z767⟩,⟨(R u29 Z1575 29),Z5819,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7507,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z1853,Z6726,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3830,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1173 23),Z5504,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2050,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2050,Z2050⟩,Z2795⟩,⟨⟨(R u65 Z437 65),Z4451,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5701,Z1356,Z1356⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7329 u16 16),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z2985⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z5849,Z1591,Z1591⟩,⟨(R u49 Z2502 49),(R Z7597 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1041,Z5343,Z1041,Z1041⟩,⟨Z1878,Z6781,Z1878,Z1878⟩,Z2663,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5359,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1886,Z6801,Z1886,Z1886⟩,Z2671⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R u23 Z1206 23),(R Z5588 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2055,(R (R Z7030 u64 64) u128 128),Z2055,Z2055⟩,Z2804⟩,⟨⟨Z459,(R Z4474 u96 96),Z459,Z459⟩,⟨(R Z1382 u28 28),Z5707,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2990⟩,⟨⟨Z904,Z4712,Z904,Z904⟩,⟨(R (R Z1621 u93 93) u96 96),Z5866,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2509 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u30 30),Z5417,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1955,(R Z6850 u30 30),Z1955,Z1955⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z255 14),Z3880,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1249 u87 87) u96 96),Z5617,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2077,(R (R Z7117 u64 64) u128 128),Z2077,Z2077⟩,Z2841⟩,⟨⟨(R u107 Z557 107),(R Z4559 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,(R Z5771 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z960,Z5245,Z960,Z960⟩,⟨Z1731,(R Z6040 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R Z5464 u96 96),Z1139,Z1139⟩,⟨Z1985,(R Z6920 u16 16),Z1985,Z1985⟩,Z2756⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4236,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1307,Z5648,Z1307,Z1307⟩,⟨(R u106 Z2199 106),(R (R Z7201 u64 64) u128 128),(R u106 Z2199 106),(R u106 Z2199 106)⟩,Z2882⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4582 u96 96),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5799,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1002,Z5280,Z1002,Z1002⟩,⟨Z1807,Z6476,Z1807,Z1807⟩,⟨Z2575,(R (R (R Z7753 u28 28) u64 64) u128 128),Z2575,Z2575⟩,Z3454⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3773,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u23 Z1157 23),Z5486,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2028,Z6979,Z2028,Z2028⟩,Z2778⟩,⟨⟨(R u8 Z365 8),Z4352,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1345,Z5679,Z1345,Z1345⟩,⟨(R u43 Z2224 43),(R Z7308 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2961⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨(R u23 Z1580 23),Z5829,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2456 u64 64),(R (R (R Z7530 u28 28) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1028,Z5314,Z1028,Z1028⟩,⟨Z1862,Z6740,Z1862,Z1862⟩,⟨Z2639,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2639,Z2639⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5377 u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1890,(R Z6819 u28 28),Z1890,Z1890⟩,Z2675⟩,⟨⟨(R u65 Z221 65),Z3862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1210 23),Z5594,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u8 Z2059 8),(R Z7055 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2818⟩,⟨⟨(R u106 Z495 106),Z4494,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1387,(R Z5757 u96 96),Z1387,Z1387⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z7356 u16 16) u28 28),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z2999⟩,⟨⟨Z908,Z5193,Z908,Z908⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5870,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,Z5440,Z1126,Z1126⟩,⟨Z1965,Z6857,Z1965,Z1965⟩,(R u113 Z2720 113)⟩,⟨⟨(R u8 Z263 8),Z3884,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1254,Z5624,Z1254,Z1254⟩,⟨Z2083,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2083,Z2083⟩,(R Z2862 u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4569 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1443,(R Z5780 u96 96),Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z984 u87 87),Z5255,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,(R Z6236 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,(R Z5469 u96 96),Z1144,Z1144⟩,⟨Z1990,(R Z6928 u16 16),Z1990,Z1990⟩,Z2762⟩,⟨⟨Z341,(R Z4274 u96 96),Z341,Z341⟩,⟨Z1327,Z5652,Z1327,Z1327⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z7248 u28 28) u30 30),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4602,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z5809,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3105⟩,⟨⟨Z1016,Z5288,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R (R Z6628 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7767 u28 28) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3800,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u23 Z1161 23),Z5491,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2035,(R Z6995 u28 28),Z2035,Z2035⟩,Z2782⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4366,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1349,Z5685,Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R Z7321 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u106 Z2975 106)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4664,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u29 Z1584 29),Z5833,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2476,(R (R Z7563 u64 64) u128 128),Z2476,Z2476⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1032,Z5320,Z1032,Z1032⟩,⟨Z1867,(R Z6767 u16 16),Z1867,Z1867⟩,⟨Z2647,(R (R Z7831 u64 64) u128 128),Z2647,Z2647⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,(R Z5381 u96 96),Z1099,Z1099⟩,⟨(R u109 Z1924 109),Z6824,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2679⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1216,(R Z5608 u96 96),Z1216,Z1216⟩,⟨Z2063,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2063,Z2063⟩,Z2830⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4500,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1391,(R Z5761 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z930,(R Z5212 u96 96),Z930,Z930⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5972,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,Z5445,Z1131,Z1131⟩,⟨Z1970,(R (R Z6873 u64 64) u128 128),Z1970,Z1970⟩,Z2734⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4190,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1267 29),Z5631,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2092,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4573 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1461 u96 96),(R Z5784 u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2327 109),Z7406,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z989,(R Z5269 u96 96),Z989,Z989⟩,⟨Z1769,(R Z6272 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1149 23),Z5473,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,(R (R Z6945 u64 64) u128 128),Z1994,Z1994⟩,Z2770⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4322,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1334,(R Z5667 u96 96),Z1334,Z1334⟩,⟨(R u43 Z2212 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z755,Z4616,Z755,Z755⟩,⟨Z1572,Z5815,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1020,Z5303,Z1020,Z1020⟩,⟨Z1847,Z6719,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z7777 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨Z177,Z3826,Z177,Z177⟩,⟨(R u23 Z1166 23),Z5501,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,(R Z7003 u30 30),Z2046,Z2046⟩,Z2786⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4444,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1353,Z5698,Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R Z7325 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4697,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1588 29),Z5837,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2484 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3203⟩,⟨⟨Z1037,Z5325,Z1037,Z1037⟩,⟨Z1875,(R Z6777 u16 16),Z1875,Z1875⟩,⟨Z2660,(R (R Z7845 u64 64) u128 128),Z2660,Z2660⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5395,Z1107,Z1107⟩,⟨Z1939,(R Z6843 u28 28),Z1939,Z1939⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1220 8),(R Z5613 u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),(R (R Z7106 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u43 Z531 43),(R Z4554 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R Z5766 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z934,Z5221,Z934,Z934⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5993 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1135,Z5450,Z1135,Z1135⟩,⟨Z1980,(R (R Z6900 u64 64) u128 128),Z1980,Z1980⟩,Z2749⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4228,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1301 u93 93),Z5644,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R Z2100 u72 72),(R (R Z7171 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4577 u96 96),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1477 29),(R Z5788 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z7429,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3093⟩,⟨⟨Z995,(R Z5274 u96 96),Z995,Z995⟩,⟨(R u106 Z1775 106),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2556 113),(R (R Z7736 u28 28) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1153 23),Z5480,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2018,(R (R Z6970 u64 64) u128 128),Z2018,Z2018⟩,Z2774⟩,⟨⟨(R u8 Z357 8),Z4336,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1339,(R Z5671 u96 96),Z1339,Z1339⟩,⟨(R u43 Z2217 43),(R Z7300 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2950⟩,⟨⟨Z772,Z4632,Z772,Z772⟩,⟨(R u29 Z1576 29),Z5820,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7509,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1024,Z5307,Z1024,Z1024⟩,⟨Z1856,Z6727,Z1856,Z1856⟩,⟨Z2626,(R Z7787 u30 30),Z2626,Z2626⟩,Z3495⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3831,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z5505,Z1201,Z1201⟩,⟨Z2051,Z7010,Z2051,Z2051⟩,(R u23 Z2796 23)⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5702,Z1357,Z1357⟩,⟨(R u43 Z2247 43),(R Z7330 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4704,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1592 23),Z5850,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2505 49),(R Z7599 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1042,Z5344,Z1042,Z1042⟩,⟨Z1879,(R Z6783 u28 28),Z1879,Z1879⟩,Z2665,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5373 u96 96),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1887,Z6806,Z1887,Z1887⟩,Z2672⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5589,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u8 Z2056 8),(R (R Z7033 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u23 Z2807 23)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4476 u96 96),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1383 u28 28),(R Z5753 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7344 u16 16) u30 30),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u106 Z2991 106)⟩,⟨⟨Z905,Z4716,Z905,Z905⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z5867,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1123,Z5431,Z1123,Z1123⟩,⟨Z1956,(R Z6851 u30 30),Z1956,Z1956⟩,(R u113 Z2714 113)⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3881,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z5620,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2078,(R Z7119 u30 30),Z2078,Z2078⟩,Z2843⟩,⟨⟨(R u107 Z558 107),(R Z4560 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,(R Z5772 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z7386 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z970,Z5246,Z970,Z970⟩,⟨Z1743,Z6073,Z1743,Z1743⟩,⟨(R u49 Z2528 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R Z5465 u96 96),Z1140,Z1140⟩,⟨Z1986,(R (R Z6922 u16 16) u28 28),Z1986,Z1986⟩,Z2757⟩,⟨⟨(R u8 Z309 8),Z4248,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1315,Z5649,Z1315,Z1315⟩,⟨(R u106 Z2201 106),(R (R Z7226 u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z2885⟩,⟨⟨Z724,(R Z4584 u96 96),Z724,Z724⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5800,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7455 u30 30),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3102⟩,⟨⟨Z1005,Z5281,Z1005,Z1005⟩,⟨(R u107 Z1815 107),(R (R (R Z6565 u28 28) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3774,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1158 23),Z5487,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2029,(R (R Z6981 u64 64) u128 128),Z2029,Z2029⟩,Z2779⟩,⟨⟨(R u8 Z366 8),Z4354,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1346,Z5682,Z1346,Z1346⟩,⟨(R u43 Z2225 43),(R (R Z7311 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2970 u42 42)⟩,⟨⟨(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),Z4644,(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u23 Z1581 23),Z5830,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2457 u16 16),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩,⟨⟨Z1029,Z5315,Z1029,Z1029⟩,⟨Z1863,Z6745,Z1863,Z1863⟩,⟨Z2642,(R (R Z7817 u64 64) u128 128),Z2642,Z2642⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5378 u96 96),Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z6820 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2676⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5595,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2060,(R (R Z7059 u16 16) u30 30),Z2060,Z2060⟩,Z2819⟩,⟨⟨(R u106 Z505 106),Z4495,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,(R Z5758 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2273 107),(R (R Z7358 u16 16) u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z920,(R Z5198 u96 96),Z920,Z920⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5871,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7643 u28 28) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3248⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5441,Z1127,Z1127⟩,⟨Z1966,Z6860,Z1966,Z1966⟩,(R u113 Z2725 113)⟩,⟨⟨(R u14 Z267 14),Z3885,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1255 29),Z5628,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2086,(R Z7137 u30 30),Z2086,Z2086⟩,Z2863⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4570 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1448,(R Z5781 u96 96),Z1448,Z1448⟩,⟨(R u109 Z2321 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3052⟩,⟨⟨(R Z985 u87 87),Z5256,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1755 u42 42),(R (R Z6257 u16 16) u30 30),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2549 113),(R Z7697 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,(R Z5470 u96 96),Z1145,Z1145⟩,⟨Z1991,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1991,Z1991⟩,Z2763⟩,⟨⟨Z344,(R Z4276 u96 96),Z344,Z344⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5663 u96 96),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z749 u16 16),Z4604,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z5810,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1017,Z5289,Z1017,Z1017⟩,⟨(R u107 Z1828 107),(R (R Z6669 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R (R Z7768 u28 28) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3810,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u23 Z1162 23),Z5493,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2041,(R Z6997 u28 28),Z2041,Z2041⟩,Z2783⟩,⟨⟨(R u8 Z376 8),(R Z4430 u96 96),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1350,Z5686,Z1350,Z1350⟩,⟨(R u107 Z2230 107),(R (R Z7322 u16 16) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2976⟩,⟨⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),Z4668,(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u29 Z1585 29),Z5834,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2479,(R Z7569 u30 30),Z2479,Z2479⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1033,Z5322,Z1033,Z1033⟩,⟨Z1869,(R (R Z6769 u16 16) u28 28),Z1869,Z1869⟩,⟨Z2648,(R (R Z7836 u64 64) u128 128),Z2648,Z2648⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5388,Z1101,Z1101⟩,⟨(R u109 Z1925 109),Z6826,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2680⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1217 8),(R Z5609 u96 96),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2064 8),Z7083,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2834⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4506,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1392,(R Z5763 u96 96),Z1392,Z1392⟩,⟨(R u45 Z2299 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3016 43)⟩,⟨⟨Z931,Z5217,Z931,Z931⟩,⟨Z1678,Z5984,Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z7652 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1132,Z5446,Z1132,Z1132⟩,⟨Z1972,(R (R Z6880 u64 64) u128 128),Z1972,Z1972⟩,Z2736⟩,⟨⟨(R Z296 u72 72),(R Z4214 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1278,Z5635,Z1278,Z1278⟩,⟨Z2096,(R (R Z7151 u64 64) u128 128),Z2096,Z2096⟩,Z2869⟩,⟨⟨(R u109 Z657 109),(R Z4574 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5785 u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z7414 u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z990,(R Z5270 u96 96),Z990,Z990⟩,⟨(R u106 Z1771 106),(R Z6280 u16 16),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2553 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1150 23),Z5476,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1995,(R (R Z6958 u64 64) u128 128),Z1995,Z1995⟩,Z2771⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4324,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1336,(R Z5668 u96 96),Z1336,Z1336⟩,⟨(R u43 Z2213 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2942 u105 105)⟩,⟨⟨Z756,Z4620,Z756,Z756⟩,⟨(R u29 Z1573 29),Z5816,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7489,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z1021,Z5304,Z1021,Z1021⟩,⟨Z1849,(R Z6721 u28 28),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,⟨(R u23 Z1167 23),Z5502,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2048,(R Z7004 u30 30),Z2048,Z2048⟩,Z2787⟩,⟨⟨(R u1 Z414 1),Z4449,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,Z5699,Z1354,Z1354⟩,⟨(R u107 Z2239 107),(R Z7327 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4699,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1589 23),Z5843,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2485 u128 128),(R (R Z7588 u28 28) u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1038,Z5326,Z1038,Z1038⟩,⟨Z1876,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1876,Z1876⟩,⟨Z2661,(R (R Z7848 u64 64) u128 128),Z2661,Z2661⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨Z1943,(R Z6844 u28 28),Z1943,Z1943⟩,(R u49 Z2688 49)⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R u8 Z1221 8),(R Z5614 u96 96),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2068 8),(R Z7108 u28 28),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z4556 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R Z5767 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2307 45),(R Z7371 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z936,(R Z5237 u96 96),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5995 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1136,Z5451,Z1136,Z1136⟩,⟨Z1981,(R (R Z6916 u64 64) u128 128),Z1981,Z1981⟩,Z2750⟩,⟨⟨Z300,Z4233,Z300,Z300⟩,⟨(R Z1302 u93 93),Z5645,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2876⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4578 u96 96),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5793,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7433 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3098⟩,⟨⟨Z996,(R Z5275 u96 96),Z996,Z996⟩,⟨Z1780,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R Z7738 u28 28) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1154 23),Z5481,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2020,(R Z6972 u28 28),Z2020,Z2020⟩,Z2775⟩,⟨⟨(R u8 Z359 8),Z4342,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1340,Z5672,Z1340,Z1340⟩,⟨(R u43 Z2218 43),(R Z7305 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2953⟩,⟨⟨Z773,Z4636,Z773,Z773⟩,⟨(R u23 Z1577 23),Z5821,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1025,Z5309,Z1025,Z1025⟩,⟨Z1858,(R (R Z6730 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2628,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3496⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3842,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1203 23),Z5506,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2052,(R (R Z7015 u64 64) u128 128),Z2052,Z2052⟩,(R u23 Z2797 23)⟩,⟨⟨(R u65 Z446 65),Z4456,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5703,Z1358,Z1358⟩,⟨(R u43 Z2248 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2987⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4705,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,Z5852,Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R Z7601 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3209⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5348,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1880,(R Z6784 u30 30),Z1880,Z1880⟩,Z2666,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28174 ok28174)
