import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 13153894412) (lf 57349)) (node (lf 1302559) (lf 1134999473396146216) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 9371864807339775852568) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 138546787385402) (lf 876647) (lf 876647))) (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 11409817642) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 918839882200645667) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 918844280247222300) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258153) (lf 950349691261059092) (lf 7047258153) (lf 7047258153))) (node (node (lf 113809185431687) (lf 3342701) (lf 107763548586026) (lf 113809185431687)) (node (lf 16040419471) (lf 900799095143366672) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 918821191845249054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960233) (lf 1062965522885083192) (lf 16040960233) (lf 16040960233))) (node (node (lf 954862087250813074) (lf 83567380480024) (lf 130855037943876) (lf 954862087250813074)) (node (lf 4228276247) (lf 756688302966538264) (lf 4228276247) (lf 4228276247)) (node (lf 1826967) (lf 9298059827641410191404) (lf 1826967) (lf 1826967)) (node (lf 8255266875) (lf 104462731952136) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1335443) (lf 3522845) (lf 8707610878401625505806) (lf 1335443)) (node (lf 8191210140627843072142) (lf 1135001675037114412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 954849988058529820) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9298086860234290741312) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3195211) (lf 15570567272) (lf 110511187435657)) (node (lf 57728186064937) (lf 1135012667535679552) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181279307) (lf 1144030862041055260) (lf 7181279307) (lf 7181279307)) (node (lf 7181262891) (lf 107762877620292) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 3449251) (lf 13153894448) (lf 44531361882121)) (node (lf 1369121227708629008) (lf 7084306408210998558736) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858316945) (lf 9371720700947792756776) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846348531) (lf 15972810835) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546503) (lf 98959536447516) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 7084261376612771282968) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 954862082686664756) (lf 614427) (lf 614427)) (node (lf 16980549853) (lf 1062927584632881164) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 8707745986390446866446) (lf 13221568645)) (node (lf 1351843) (lf 98962489499700) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 864785690750451740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 9372081008709192351820) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3359063) (lf 101166076067876) (lf 11476787339)) (node (lf 1044936279962468488) (lf 1144026468625399884) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132458639373) (lf 7527046288075924013086) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429720636300764741676) (lf 91265035534374) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936836693155233928) (lf 3473791) (lf 8707691962986127622194) (lf 936836693155233928)) (node (lf 133052920774802) (lf 810727104206766096) (lf 133052920774802) (lf 133052920774802)) (node (lf 1990867) (lf 7527136365566029725736) (lf 1990867) (lf 1990867)) (node (lf 68727329169461) (lf 6124958618387998687240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520954912905) (lf 116561319460892) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716906541208) (lf 7084324427007554584600) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056347) (lf 7822347327737772490804) (lf 2056347) (lf 2056347)) (node (lf 2089213) (lf 134151156957196) (lf 2089213) (lf 2089213)))) (node (node (node (lf 10134610055) (lf 3309875) (lf 8707691946493453205524) (lf 10134610055)) (node (lf 125906229502117) (lf 116553870237754) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 1144013269854748700) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 1044957718224109576) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 7674674288259443916838) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 139651063988320) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963875027697860) (lf 927828389891883038) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324303) (lf 122608297689136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 900827137522073616) (lf 8707718987882426777656) (lf 46731190542357)) (node (lf 134702322573461) (lf 9371810759746200797200) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 9297969755648862617644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 8560027915313891016712) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 86867861594142) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 918817891968040984) (lf 69823350956063) (lf 69823350956063)) (node (lf 138553297895628) (lf 954873077803057210) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178761) (lf 393228) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 15972810764) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 107213926907948) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 9371900836136794882072) (lf 12953575609) (lf 12953575609)) (node (lf 942147) (lf 7600959383852160712768) (lf 942147) (lf 942147))) (node (node (lf 92918464454791) (lf 3547567) (lf 114359947362352) (lf 92918464454791)) (node (lf 26940786663433) (lf 927847087293972544) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 1144024264971190300) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 14966489108) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480971) (lf 3285391) (lf 130853293113386) (lf 10671480971)) (node (lf 16040583311) (lf 79171279880208) (lf 16040583311) (lf 16040583311)) (node (lf 44535523155985) (lf 954849988864278558) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958097) (lf 12751462462) (lf 1958097) (lf 1958097))) (node (node (lf 1677910035) (lf 918841536568459288) (lf 129757942218856) (lf 1677910035)) (node (lf 1396149973103722518) (lf 864774695634042904) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9076798002143725928598) (lf 9371864818334892130348) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 129751499767816) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 872488965) (lf 3473695) (lf 936826793187737614) (lf 872488965)) (node (lf 106113677910161) (lf 98966985719860) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 774711497837576220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 9371900858127027437632) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 936856485370658884) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 918844288233209928) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 6346436652957855711262) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 127558315409512) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 15972810800) (lf 10035389073414974177288)) (node (lf 1466419) (lf 756683908678221840) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 7527082322370501181480) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1044957721847988286) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 3892600860) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 711652310450946072) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 7379562419573154644020) (lf 1810643) (lf 1810643)) (node (lf 69827243663423) (lf 9932275724) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 882795696851320965) (lf 3260715) (lf 1098966279941685268) (lf 882795696851320965)) (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 954857684640038940) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 1135023662652194900) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820593553129611) (lf 3490135) (lf 104464611000356) (lf 909820593553129611)) (node (lf 10994736873683535806474) (lf 1144027568137027662) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827885064449117683724) (lf 9371720695450234617886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 14966636582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422740499) (lf 107215269134371) (lf 129754318340146) (lf 3422740499)) (node (lf 64325255864371) (lf 918813493921529872) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 9371810772940340330536) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 8707502788712033533960) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007061) (lf 138551552344092) (lf 119309428007061) (lf 119309428007061)) (node (lf 32439015923739) (lf 9371720692151699734552) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 9371900851529957670964) (lf 6510321741) (lf 6510321741)) (node (lf 17047716032) (lf 1062939679260966924) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 134150351650836) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 6442999866) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 113254932627484) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 116009617113100) (lf 15638257863) (lf 15638257863))) (node (node (lf 43431850270731) (lf 3228003) (lf 114360350015526) (lf 43431850270731)) (node (lf 59926403915789) (lf 6641512492847125954576) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 1144001175226892318) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648386740300103758) (lf 127558314950704) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 83417800140907063963435012) (lf 107212048171024) (lf 8560226100085774745656) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 7600977371862391160848) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 954857684640153644) (lf 581655) (lf 581655)) (node (lf 206715971502136) (lf 8560036922513145774088) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 2080595987) (lf 1144021518340046878) (lf 2080595987) (lf 2080595987)) (node (lf 8523341855) (lf 1134990677303050264) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 927853678659469370) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 127550328537100) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1062963868517138444) (lf 1335429)) (node (lf 105014166282395) (lf 878307491996762156) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 756691601501437980) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 9371846814931498893376) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3260741) (lf 882806692772347960) (lf 110512261111943)) (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 1135019264605519900) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 122606687879206) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 3359091) (lf 1098976173398310960) (lf 1187857)) (node (lf 130854635782286) (lf 6641539514444890226704) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750395977) (lf 1144001175227203614) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 14966882372) (lf 1908945) (lf 1908945))) (node (node (lf 188435) (lf 83569326710808) (lf 8560172060188781084734) (lf 188435)) (node (lf 3825639449) (lf 954846689523630104) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 9371900847131911159852) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 8707745983091911983112) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 7674674275065304383502) (lf 1409392645)) (node (lf 105563922088088) (lf 864790088998453300) (lf 105563922088088) (lf 105563922088088)) (node (lf 112713432342661) (lf 900812289282998300) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 9371873840927309676616) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399556) (lf 3293521) (lf 91270471270436) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 1135017070347386952) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 7379454321087469649950) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 90165523906596) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992841) (lf 3416479) (lf 1044942872669356080) (lf 88520417992841)) (node (lf 3959840787) (lf 7084324422609508073488) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 900812289283145768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329415253) (lf 747672307484426248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1261038683667218440) (lf 105557411520540) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 6641584554839210524696) (lf 3825541145) (lf 3825541145)) (node (lf 1827019) (lf 864790090944610356) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 10737811468) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 93468420816916) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 105564055535674) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181895) (lf 98959939239964) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 116009617580070) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3490139) (lf 134151425392676) (lf 24740957921293)) (node (lf 15771984011) (lf 116561319559252) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 7600869293167915466782) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980484301) (lf 93464058789930) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 107212047613968) (lf 107764488110136) (lf 12013723795)) (node (lf 31339638464533) (lf 1134986279256539152) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 954855486422417448) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 10738532360) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 107212987383838) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104749883086422042) (lf 7527082313574408159256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 900825483422728250) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 1044926379994693644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209159) (lf 3391803) (lf 90170691289124) (lf 40133852209159)) (node (lf 6912548903) (lf 138546787147834) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 139646432919580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1728524) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 8707745999584586399782) (lf 9961376916589078724614)) (node (lf 129753983303844) (lf 9297843639466133225488) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 7822284265248361283614) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958123) (lf 14161428530) (lf 1958123) (lf 1958123))) (node (node (lf 117108257235091) (lf 107212584484888) (lf 114361960628286) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 927820694518611984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777863) (lf 7379562415175108132908) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 9127198728) (lf 2056315) (lf 2056315))) (node (node (lf 86871821664394) (lf 864783491727163427) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117023) (lf 7600923333064909127704) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 1144026463994478650) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 1098976173398310924) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 87970460073998) (lf 1335431)) (node (lf 105014032031895) (lf 94568939520044) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 864777994168942620) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 9298077853035035983936) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325701) (lf 3342663) (lf 1098979474886524984) (lf 92919001325701)) (node (lf 31338833158153) (lf 105559559266368) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 1135020364117164060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 101165807853624) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3252619) (lf 1044936275599491120) (lf 26939175854089)) (node (lf 35737416605713) (lf 9297870661063897497616) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 7379472340983537303592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13651140117478999998514) (lf 15571083368) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 10268893331) (lf 107212987154460) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 6198817661073102192664) (lf 532537) (lf 532537)) (node (lf 680011) (lf 864790088797077556) (lf 680011) (lf 680011)) (node (lf 1711436585663037532) (lf 828740400519954444) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 114358739402766) (lf 4630683653)) (node (lf 303139) (lf 954862082686615587) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1134999473395925020) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 954875277631717452) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3424597) (lf 828752495148138532) (lf 5033271307)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 9297915704756752678942) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 950363985986175012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87970662170760) (lf 3359103) (lf 1062977062656868400) (lf 87970662170760)) (node (lf 98968060313746) (lf 9371720687753653223440) (lf 98968060313746) (lf 98968060313746)) (node (lf 942163) (lf 92365419659304) (lf 942163) (lf 942163)) (node (lf 7852564565) (lf 936823494652559368) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462613) (lf 109964249595932) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 756688306724732952) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 9371846808334429126708) (lf 2056403) (lf 2056403)) (node (lf 17114783983) (lf 114359947362316) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 1098959680723877908) (lf 9597689991)) (node (lf 125905692598437) (lf 112163272884282) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 927840484519739420) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 9127485448) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 1044926379994775590) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 138551552344160) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 9371756724247253647390) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 679984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15944596496403) (lf 79169333968912) (lf 130854232637496) (lf 15944596496403)) (node (lf 101716973740197) (lf 7600923328666862616592) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 9372080988917983051816) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 6125057697579801018376) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7969822186296669536392) (lf 918841536971112478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 9297969744653746339864) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 105559559241786) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 11408850956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 1044925284241702948) (lf 40133852274697)) (node (lf 15503515783) (lf 139646432993338) (lf 15503515783) (lf 15503515783)) (node (lf 12101424440460528091144) (lf 954868679756480540) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 950349690858405902) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3178861) (lf 828755793683021866) (lf 9731956875)) (node (lf 11476983951) (lf 774698303697944592) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 7822320294045380313118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 950363987328352312) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 134153170223166) (lf 117110136316053)) (node (lf 3825623079) (lf 1134986279256850448) (lf 3825623079) (lf 3825623079)) (node (lf 2023635) (lf 864785692898099244) (lf 2023635) (lf 2023635)) (node (lf 8389615675) (lf 1062924286098276360) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279072873654468628) (lf 954855485616971816) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356228145) (lf 9371810764144247308312) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 1144027563506122810) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 936849882931986444) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 13959299084) (lf 90117)) (node (lf 10551960965571011592206) (lf 810742501865848876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 927825092565123096) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 139646433230906) (lf 843843) (lf 843843))) (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 101165807632432) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 918839888039215168) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 954873077803057180) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 950350790772703252) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671497359) (lf 3162479) (lf 114360618450986) (lf 10671497359)) (node (lf 12819161231) (lf 918813493921284112) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 9298077834343338311710) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1071972722139840568) (lf 1958125) (lf 1958125))) (node (node (lf 954862087049461892) (lf 107212584730648) (lf 127557308317776) (lf 954862087049461892)) (node (lf 1396149973103820838) (lf 774702701744455704) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2023623) (lf 9371846803936382615596) (lf 2023623) (lf 2023623)) (node (lf 17114833147) (lf 107761266884616) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3359007) (lf 828740400520232974) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1135001672419401772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042054213) (lf 86867861291036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925283) (lf 9371873836529263165504) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3293515) (lf 15839002732) (lf 110512261177481)) (node (lf 57727649128457) (lf 1135014321366990912) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996939) (lf 138546787385372) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 114359947386960) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 3473785) (lf 13959299120) (lf 44533509398541)) (node (lf 1369129474381414416) (lf 7379454313390888255504) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027448521) (lf 810740295796162600) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 15973638254) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 98966985670684) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 7379409281792660979736) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 98962489425972) (lf 1007643) (lf 1007643)) (node (lf 16980484317) (lf 81367081844748) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 8781713106670514438158) (lf 11074183301)) (node (lf 1368227) (lf 107214464090164) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 900814488306286620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 954876377143345230) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3408215) (lf 7010591500505180471332) (lf 13624270987)) (node (lf 1044936279962452104) (lf 954876383787122766) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 7822194193255813709854) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 122606686961702) (lf 15906726093) (lf 15906726093))) (node (node (lf 114359947894920) (lf 3506559) (lf 9002839868166017318962) (lf 114359947894920)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 7822284270745919422504) (lf 1728659) (lf 1728659)) (node (lf 112434676543674628493180980) (lf 78074452492296) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715631349909) (lf 10939531292) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532782744) (lf 7822194189957278826520) (lf 105565532782744) (lf 105565532782744)) (node (lf 9224371956932425629850) (lf 9371873829932193398836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833089) (lf 765702099425329164) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 9002839851673342902292) (lf 11208351879)) (node (lf 125905692565637) (lf 116561319460922) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 105557411708956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 116008409006092) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136398098436) (lf 3539297) (lf 8560118003799113007142) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1144052856904466556) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815690) (lf 954849988058759198) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438291535) (lf 122608700391472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801155093) (lf 918841536031588368) (lf 8781505964177399201848) (lf 46732801155093)) (node (lf 101716973625493) (lf 7527172381168909221904) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 9371756731943835041836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654554599654) (lf 747672308155727880) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1946378259) (lf 107212987695134) (lf 1946378259) (lf 1946378259)) (node (lf 4228341791) (lf 927825091356999704) (lf 4228341791) (lf 4228341791)) (node (lf 794719) (lf 109957605818426) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 104457765781516) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 16375513100) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 864785690750451747) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575585) (lf 1134990677303361560) (lf 12953575585) (lf 12953575585)) (node (lf 106994141370981130044981282) (lf 7822320312737077985344) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499207) (lf 3178821) (lf 127554087092272) (lf 110510650499207)) (node (lf 57727649128487) (lf 927848738507571264) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 927853678659469340) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 950363984912433172) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480967) (lf 3309935) (lf 134151828045866) (lf 10671480967)) (node (lf 104465014505614) (lf 1134986279256293392) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412361) (lf 9298113863140357341214) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941737) (lf 14966833214) (lf 1941737) (lf 1941737))) (node (node (lf 2080579607) (lf 927848735823216664) (lf 130857453863016) (lf 2080579607)) (node (lf 1515577) (lf 900803493189877784) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 927836087681400876) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 130851011411976) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1062927584633159694) (lf 1409359877)) (node (lf 106113677861009) (lf 107214463778868) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681115943859833552900) (lf 810740295393411100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1135012667535917120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 3457359) (lf 1044949473497514064) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 927851487487967304) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 6641584558137745408030) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 130856850292846) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 16375513136) (lf 10035389090457605750796)) (node (lf 3959857203) (lf 9297915697060171284496) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 810740298346299432) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566579) (lf 936856480203276356) (lf 8389566579) (lf 8389566579))) (node (node (lf 1261021641035644936) (lf 10939219996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737953443865) (lf 9297870665461944008728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 7527136372163099492404) (lf 1810635) (lf 1810635)) (node (lf 1720444884832075870) (lf 1098959680723648524) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1105927) (lf 3309867) (lf 90169885884436) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1144013269854871604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912811079) (lf 94564442800156) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 1144030862041153620) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559947) (lf 3539287) (lf 114360215797796) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 116554675683363) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947084) (lf 810734798238023710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 1004407181648838694) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 113262784528419) (lf 134152364916786) (lf 10134659219)) (node (lf 29140480991253) (lf 927820693310488592) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879364) (lf 7822338313941447966760) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461525) (lf 738678308946083848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349897) (lf 139648916504604) (lf 101715631349897) (lf 101715631349897)) (node (lf 67623924949035) (lf 810731499703140376) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389402717) (lf 1135006070466150452) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 91262686642188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 8707800032884510294036) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 13087014970) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 116553870163996) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 116010422517772) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3260771) (lf 127554489745446) (lf 43432789811215)) (node (lf 130303739125925) (lf 684626312090026000) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 7379562407478526738462) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740300070990) (lf 130849266360368) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 83418980840614172431630340) (lf 1135014318145765392) (lf 8707800052675719594040) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 918813495263854608) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1540282755110715414) (lf 94564442914860) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 25233883192) (lf 8707610875103090622472) (lf 25233883192) (lf 25233883192))) (node (node (lf 3959676955) (lf 810740302842593320) (lf 3959676955) (lf 3959676955)) (node (lf 11732696719620923932702) (lf 1143997876692008984) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1827023) (lf 954875276826345530) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 129749620228108) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1071986461069115404) (lf 1597573)) (node (lf 88521357582479) (lf 918841537910636588) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 774706000279355420) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 7600977398250670227520) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3293509) (lf 936849888300892216) (lf 84122371432581)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 1144026463994478620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 10738098224) (lf 15638012073) (lf 15638012073))) (node (node (lf 9346855575561) (lf 3178869) (lf 12348489776) (lf 9346855575561)) (node (lf 130854635749518) (lf 711647909854298128) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535388905489) (lf 9372080983420424912926) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 13959323728) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 2080563207) (lf 107212585041944) (lf 8781695118660283990078) (lf 2080563207)) (node (lf 466997) (lf 83569326391320) (lf 466997) (lf 466997)) (node (lf 761931) (lf 1135001672419639340) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 9002893888271801679880) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8707691943194918322190) (lf 2483134469)) (node (lf 105563922088080) (lf 878307492533633076) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 918826688060915740) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1135017065582428232) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3342673) (lf 8560036937906308562980) (lf 1138699)) (node (lf 101716168319113) (lf 1144024269602144328) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 7527028273677414498334) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 122606552743972) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 3441021) (lf 1062957271447273520) (lf 114908697059465)) (node (lf 7718002739) (lf 7822194185559232315408) (lf 7718002739) (lf 7718002739)) (node (lf 1728595) (lf 918826688061063208) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 74770012012552) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261038683667202056) (lf 105564055535644) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288703145) (lf 756688304174596120) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 9298023803242437673012) (lf 2056415) (lf 2056415)) (node (lf 17114816759) (lf 101165807632396) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 801722100888240148) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 105557613084730) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912794631) (lf 864790088797028380) (lf 6912794631) (lf 6912794631)) (node (lf 15369543845) (lf 122606285029384) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3539291) (lf 828753594659766310) (lf 42333143965709)) (node (lf 1053936882281627786) (lf 1135023667417153620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 7822230222052832739358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484269) (lf 14161362986) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 711647910458277904) (lf 114361557975096) (lf 12013756563)) (node (lf 64325255864357) (lf 1143993478645497872) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 9371900844932887904296) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 855771899257929736) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6789122479188201341064) (lf 864780749256523806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124557991190806554) (lf 7600869289869380583448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820701) (lf 918839882200645690) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 1062940778772611084) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271621) (lf 3440955) (lf 828752502127525924) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 138551552344122) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 900825483422728220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1826828) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 8707800042780114944038) (lf 9961593089371192508422)) (node (lf 15839109290) (lf 9371630615761105649680) (lf 15839109290) (lf 15839109290)) (node (lf 100949364644900102929465358) (lf 864777996316704798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 12348710968) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 774702701744513048) (lf 127556100358206) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 954842292282884112) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 7527136367765052981292) (lf 2023641) (lf 2023641)) (node (lf 8523849851) (lf 855758700152225800) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237020685) (lf 864783498371137576) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 7822284261949826400280) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 954876376337989690) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 12348489740) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 10738581518) (lf 1597575)) (node (lf 8191075032088930599054) (lf 94564442988588) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 900806791724777500) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9371864829330008408128) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3375433) (lf 12751994942) (lf 110511187370117)) (node (lf 57728185999397) (lf 107215269396544) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 1144027563506122780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 1310803) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898505) (lf 3375481) (lf 1062950674377408560) (lf 44531361898505)) (node (lf 35737416572945) (lf 9371657637358869921808) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 7527046293573482151976) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577896691) (lf 15838576723) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 107213658325020) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 6346391613663047041048) (lf 3825541145) (lf 3825541145)) (node (lf 1007699) (lf 900818886352912436) (lf 1007699) (lf 1007699)) (node (lf 16980599029) (lf 9529573388) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 129751902421006) (lf 4630814725)) (node (lf 319523) (lf 954862082686738484) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1144006672784883740) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 9371900864724097204300) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3473749) (lf 11006246948) (lf 2885804043)) (node (lf 828755251310133384) (lf 112163273048140) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 9371702681051725103134) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1004407181514620964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936836693155233928) (lf 3383707) (lf 1071984262045827120) (lf 936836693155233928)) (node (lf 133052988022946) (lf 810727101656629264) (lf 133052988022946) (lf 133052988022946)) (node (lf 679955) (lf 1134999473396072488) (lf 679955) (lf 679955)) (node (lf 7852564533) (lf 1044909887320064008) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520954929289) (lf 112163272884252) (lf 88520954929289) (lf 88520954929289)) (node (lf 864792845361676440) (lf 9371702677753190219800) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 7822338320538517733428) (lf 1728667) (lf 1728667)) (node (lf 17114718399) (lf 127554087092236) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 97866467393556) (lf 10134560903)) (node (lf 99517145063557) (lf 113262784528442) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 954862082686615580) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 14161084424) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 1062940778772693030) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 139646433230883) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629957) (lf 864777994169171998) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1728560) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509587) (lf 107212047859728) (lf 134152767569976) (lf 46731190509587)) (node (lf 134702591025331) (lf 7822284257551779889168) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 7084360466799689891884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 738665108900970504) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7969822190145161576584) (lf 927848736225869854) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956091) (lf 9371756720948718764056) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1135012667535654970) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 1062942977795899404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 91270202916902) (lf 40134926016521)) (node (lf 1035920284480454790) (lf 139651063988282) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532526851584983048) (lf 105559559241756) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274569) (lf 122605076348942) (lf 7047274569) (lf 7047274569))) (node (node (lf 113809185431691) (lf 3195245) (lf 11408900138) (lf 113809185431691)) (node (lf 16040419495) (lf 810727101253779472) (lf 16040419495) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 900806793335734302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2089199) (lf 1004407182856798264) (lf 2089199) (lf 2089199))) (node (node (lf 117110136283269) (lf 878300893584719896) (lf 114362363281476) (lf 117110136283269)) (node (lf 4228325415) (lf 1143993478645809168) (lf 4228325415) (lf 4228325415)) (node (lf 1728663) (lf 9298023798844391161900) (lf 1728663) (lf 1728663)) (node (lf 8523833459) (lf 1071931485487235080) (lf 8523833459) (lf 8523833459))) (node (node (lf 1279072873654468620) (lf 92365419511843) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 9371846792941266337816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 116554675683386) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 1062950674377408524) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 15570108428) (lf 90119)) (node (lf 10551960982613777399830) (lf 94561892663331) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926222979120) (lf 954846690329395224) (lf 175926222979120) (lf 175926222979120)) (node (lf 843811) (lf 1144052852273938490) (lf 843811) (lf 843811))) (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 1310768) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 918839882200670272) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 109957605818396) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 116008409235476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124972175) (lf 3211631) (lf 127554758180906) (lf 113810124972175)) (node (lf 16040583335) (lf 927820693310242832) (lf 16040583335) (lf 16040583335)) (node (lf 44535523156041) (lf 9371864810638310735902) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960209) (lf 12751364158) (lf 16040960209) (lf 16040960209))) (node (node (lf 954862087250813060) (lf 864780748853870616) (lf 129756331606096) (lf 954862087250813060)) (node (lf 1396149973103820822) (lf 810731499300290584) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1630359) (lf 918828888426643500) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 114358336749576) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 9529851918) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 46734412128261) (lf 1134993975837704220) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 954868680561950784) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3391821) (lf 15973220462) (lf 110512261243017)) (node (lf 57728185999369) (lf 1144019869408149568) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 139646433230876) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 127554087092307) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398537) (lf 3506553) (lf 15570108464) (lf 44533509398537)) (node (lf 1369129474381381648) (lf 7527028265980833103888) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858284177) (lf 7084360464600666636328) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 16376291444) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301653) (lf 98960543219740) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 7526983234382605828120) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1135006070465839156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703836) (lf 801722100888010764) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 10738630676) (lf 13221666949)) (node (lf 1400995) (lf 1135014320561684532) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 918828887084204060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1135020364117311566) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3424599) (lf 7674674287159932289060) (lf 11476885643)) (node (lf 1400875) (lf 113262784675918) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 774706003769131038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 950360687585460262) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 3539327) (lf 104465550524466) (lf 3422724115)) (node (lf 31339638579237) (lf 864770297587777552) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 864783493874843688) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 7010402333927667777544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307817394325) (lf 13087014940) (lf 119307817394325) (lf 119307817394325)) (node (lf 864792845361676440) (lf 774702705234247704) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 954862083492184116) (lf 1810525) (lf 1810525)) (node (lf 2089153) (lf 90163174998028) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 104463537258516) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 6442926115) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 109955995090972) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 10738098188) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3162467) (lf 8707691956389057855526) (lf 1171471)) (node (lf 59926672416805) (lf 684626310076760080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 86867861520414) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648386740300103782) (lf 114354779979824) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190509573) (lf 89619862126608) (lf 7674728341350577111096) (lf 46731190509573)) (node (lf 134702591025317) (lf 900799096754339856) (lf 134702591025317) (lf 134702591025317)) (node (lf 680007) (lf 864785690750566444) (lf 680007) (lf 680007)) (node (lf 7852597305) (lf 6789149491433807593480) (lf 7852597305) (lf 7852597305))) (node (node (lf 1946378251) (lf 1134996726899245086) (lf 1946378251) (lf 1946378251)) (node (lf 8523341883) (lf 954846689523875864) (lf 8523341883) (lf 8523341883)) (node (lf 778319) (lf 1135017065582231610) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 107756703318028) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1044939574134423564) (lf 1138821)) (node (lf 88521357615255) (lf 864785697394393132) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526433) (lf 1143997876692320280) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 900825485033406528) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325703) (lf 3195205) (lf 11946688562) (lf 92919001325703)) (node (lf 31338833174537) (lf 954868679756480547) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 954875276826345500) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1062965520469164052) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892837519) (lf 3342703) (lf 828760191729549360) (lf 13892837519)) (node (lf 130854635782310) (lf 1143993478645252112) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535523123217) (lf 9371900839435329765406) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906709713) (lf 13154017348) (lf 15906709713) (lf 15906709713))) (node (node (lf 204823) (lf 954870333587488792) (lf 130857722298476) (lf 204823)) (node (lf 4362543157) (lf 918817891967795224) (lf 4362543157) (lf 4362543157)) (node (lf 14564368537) (lf 954857685445673004) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513322) (lf 7231979435594699227144) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 101164599672846) (lf 2483101701)) (node (lf 864779649745617040) (lf 864790088797028387) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 92362869375004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1144019866924875840) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793297612932) (lf 3539279) (lf 747687701318516772) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 954873085252239432) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 756691602709479454) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 950350791846445092) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 3375485) (lf 882809985133166640) (lf 10035389090457605750792)) (node (lf 3557187603) (lf 9371702673355143708688) (lf 3557187603) (lf 3557187603)) (node (lf 14027432081) (lf 9297969753449839362088) (lf 14027432081) (lf 14027432081)) (node (lf 7852679253) (lf 1099008065611399276) (lf 7852679253) (lf 7852679253))) (node (node (lf 1261038683667218452) (lf 4496769052) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 9371657641756916432920) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 7600923348458071916596) (lf 2056413) (lf 2056413)) (node (lf 1720444884831944766) (lf 90170691190796) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 8560036929110215540756) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 1144021519816441908) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 1135001672419213340) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 9372081013107238862932) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3359067) (lf 127554355527716) (lf 42333143932939)) (node (lf 11611234443) (lf 116559172075604) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 7084360459103108497438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 1044951123167608870) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 13087014947) (lf 9003074055346641010738) (lf 10403094675)) (node (lf 64324987412517) (lf 954842291477364752) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200348022960848916) (lf 918826689403387944) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461493) (lf 87970057420808) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307817394313) (lf 139651063988252) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 7084360455804573614104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 1144013269855109172) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 11140382732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3522871) (lf 9003074038853966594068) (lf 1122313)) (node (lf 8412526040113556504708) (lf 138546787074083) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 6442926108) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 116010825220108) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789794827) (lf 3309923) (lf 129753513033766) (lf 43432789794827)) (node (lf 11611226276) (lf 7084234350616960499728) (lf 11611226276) (lf 11611226276)) (node (lf 61028197523471) (lf 7527136360068471586846) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718443) (lf 130856849883184) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371454885892) (lf 1144021517400522768) (lf 8781587028970692018232) (lf 83418980840616371454885892)) (node (lf 1098979476296319140) (lf 9298077826646756917264) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777875) (lf 1135001672419328044) (lf 1777875) (lf 1777875)) (node (lf 25233784888) (lf 93467615510536) (lf 25233784888) (lf 25233784888))) (node (node (lf 10671579283) (lf 92363473502248) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 7379562404179991855128) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 112156629106746) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 828760191729549324) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1099008059235991564) (lf 1138823)) (node (lf 105014166282391) (lf 954870334929666092) (lf 105014166282391) (lf 105014166282391)) (node (lf 581699) (lf 810734797835190300) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 7822338327135587500096) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3342661) (lf 1044936279357980728) (lf 92918464454789)) (node (lf 26940786647049) (lf 105559559241763) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 954876376337989660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 14161281072) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854093) (lf 3309941) (lf 855785088431358000) (lf 26939175854093)) (node (lf 35737416605737) (lf 7084261372214724771856) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395921) (lf 774711498777133096) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 14161674320) (lf 7852679219) (lf 7852679219))) (node (node (lf 253975) (lf 1135014318682636312) (lf 8781713136357328388164) (lf 253975)) (node (lf 4362543145) (lf 1134990677302804504) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 1144008871808598060) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 8781713103371979554824) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 104463134605326) (lf 4630618117)) (node (lf 864779649745617040) (lf 918841538447507508) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853765) (lf 954855485616750620) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1144024264971386952) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3375445) (lf 93469494558756) (lf 1006739467)) (node (lf 128105521160357) (lf 927853686511222860) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 7822176178857304195102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 14161313828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817679) (lf 3506557) (lf 1071964470836232240) (lf 114909770817679)) (node (lf 92487031319405306755432466) (lf 774698307187736592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 927833887450021928) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 9126903816) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954929301) (lf 105557613084700) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 7084306412609045069848) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 9371810779537410097204) (lf 1826971) (lf 1826971)) (node (lf 17114816751) (lf 1310732) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 828743699055116308) (lf 2617368583)) (node (lf 99517413531813) (lf 107215269134394) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 900818886352863260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 1004392885984198664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 3318163) (lf 11140464678) (lf 42334217707533)) (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 810734800788160542) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 14966669354) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 878288798419763216) (lf 127555697705016) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7379562399781945344016) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 1134999473396383784) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 936836692550746120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7969714099905612644488) (lf 878307491057238046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7822230218754297856024) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 927847081589604410) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 93461709930508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 3506491) (lf 11007164452) (lf 40133852209157)) (node (lf 11342766215) (lf 139646432919587) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 918839882200645660) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 134154579509260) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593097067841052682) (lf 3309929) (lf 8707908129171172032550) (lf 9961593097067841052682)) (node (lf 15839109284) (lf 711647907975233552) (lf 15839109284) (lf 15839109284)) (node (lf 131405532717199) (lf 9298023791147809767454) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 14161477688) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 129755123646526) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 9298113855443775946768) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777815) (lf 7600923344060025405484) (lf 1777815) (lf 1777815)) (node (lf 8389615731) (lf 882780298319101960) (lf 8389615731) (lf 8389615731))) (node (node (lf 1279038238836817932) (lf 878307491728326696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139650863194270) (lf 864774697781821464) (lf 139650863194270) (lf 139650863194270)) (node (lf 193520556818524) (lf 113256140750906) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211535) (lf 855785088431357964) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 936836692953399310) (lf 1204363)) (node (lf 8191210140627843104918) (lf 107213927219244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 918821190502694940) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7822347334334842257472) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3424585) (lf 13154648132) (lf 110512261111941)) (node (lf 57727112224777) (lf 1135012667535654947) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 116554675683356) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1728672) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398543) (lf 3408249) (lf 1098979471933243440) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 6346436645261274316816) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858317001) (lf 7822194198753371848744) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 15839420524) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 94568939094044) (lf 10268893319) (lf 10268893319)) (node (lf 466985) (lf 6641539518842936737816) (lf 466985) (lf 466985)) (node (lf 679963) (lf 918833285130829876) (lf 679963) (lf 679963)) (node (lf 16980599021) (lf 855761998686830604) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 134149948997646) (lf 10000343173)) (node (lf 352291) (lf 954870335466537012) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 810742494416699420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1135019264605683788) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3490133) (lf 1044925280483147812) (lf 5033287691)) (node (lf 1044936279962468516) (lf 1135019269370642508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 774706001218994206) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 1044951123033391140) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114358941237384) (lf 3408255) (lf 1071986461069115440) (lf 114358941237384)) (node (lf 1089970077883973778) (lf 7084360451406527102992) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1745107) (lf 1144006672785031208) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 1062924286097981448) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715631349911) (lf 113262784528412) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532881064) (lf 6641602569237720039448) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056395) (lf 9298077846437966217268) (lf 2056395) (lf 2056395)) (node (lf 140204578889919) (lf 129753110380556) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 8707664924895688933396) (lf 11208302727)) (node (lf 125906229469349) (lf 116553870164003) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 98962489376796) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 14966390792) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 101166210285606) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 139648916504672) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 900806791725006878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 1826864) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944596496389) (lf 864780748316999696) (lf 7231979461982978293816) (lf 15944596496389)) (node (lf 99517816152213) (lf 864770299735310352) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 7822230229749414133804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 6789140484234552836104) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7969822190145161560200) (lf 954870333990141982) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592287) (lf 864774695634288664) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1144019866924613690) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 97859890708492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 11141382182) (lf 40134926082057)) (node (lf 1384489) (lf 900825489529700416) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023240) (lf 1135012667535654940) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274537) (lf 950360685974847502) (lf 7047274537) (lf 7047274537))) (node (node (lf 87420906365063) (lf 3244397) (lf 101166478721066) (lf 87420906365063)) (node (lf 12819193999) (lf 79168729743376) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 9298059819944828796958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958095) (lf 936849883133509688) (lf 1958095) (lf 1958095))) (node (node (lf 810731505810817156) (lf 83566776311832) (lf 127556503011396) (lf 810731505810817156)) (node (lf 4228325399) (lf 9372080975723843518480) (lf 4228325399) (lf 4228325399)) (node (lf 1827015) (lf 9371810775139363586092) (lf 1827015) (lf 1827015)) (node (lf 8523833451) (lf 101164197019656) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164980977407000588) (lf 92365419733032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 918817893310365720) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942181) (lf 1135023662652096570) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 1098979471933243404) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155659) (lf 3277077) (lf 15838576652) (lf 155659)) (node (lf 10551960982613777399822) (lf 94562496757804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389089) (lf 9298113859841822457880) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 7527172407557188288576) (lf 942187) (lf 942187))) (node (node (lf 84122371432583) (lf 3522881) (lf 104464342564912) (lf 84122371432583)) (node (lf 31339370061863) (lf 918841539252813888) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 1135017065582231580) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 14161182740) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892722831) (lf 3244399) (lf 129753781469226) (lf 13892722831)) (node (lf 16040386703) (lf 954842291477118992) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 927828391100006430) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958121) (lf 14161526846) (lf 1958121) (lf 1958121))) (node (node (lf 1237015) (lf 878307490654584856) (lf 134154378182736) (lf 1237015)) (node (lf 1396146674166186006) (lf 83566776254488) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2023575) (lf 9298077842039919706156) (lf 2023575) (lf 2023575)) (node (lf 16980599019) (lf 127552476479496) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3440927) (lf 855761998687109134) (lf 1089541)) (node (lf 106113677910169) (lf 1144008871808360492) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 1144001175226662940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 9298113881832055013440) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 3457357) (lf 16375873652) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 1144021520621748288) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302214667) (lf 1144052852273938460) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 127557510103144) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035244958226898321416) (lf 3539321) (lf 15838576688) (lf 10035244958226898321416)) (node (lf 11215908654132547092496) (lf 7600815242275805528080) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448465) (lf 7379508369780556333096) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 16376389748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 107214463729692) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 7822131139562495524888) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 1144013269854797876) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 828743699054886924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 855771900063236116) (lf 13221798021)) (node (lf 1466531) (lf 1144013269854748707) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 927836086473162780) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1144027563506270286) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3473751) (lf 8560118002699601379364) (lf 13624500363)) (node (lf 10994520700901422022666) (lf 1135020368882270286) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344237589254090412032012) (lf 9297933719155262193694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 14161330214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812127763) (lf 13086703651) (lf 114361155321906) (lf 1812127763)) (node (lf 31339638579221) (lf 900799095143612432) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 9298023796645367906344) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 8559928836122088685576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094446217) (lf 138549404860444) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 9297933715856727310360) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 9298113875234985246772) (lf 6510321749) (lf 6510321749)) (node (lf 2072769) (lf 11006148620) (lf 2072769) (lf 2072769)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 129752305074196) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 10939531322) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 112155286781980) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 14161281036) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 3195235) (lf 107763280150566) (lf 17043571204107)) (node (lf 59926672416781) (lf 5829855753602429288464) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298815684) (lf 1134993975837933598) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648378493627318350) (lf 122609505796144) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46732801187861) (lf 79171280199696) (lf 8707746009480191049784) (lf 46732801187861)) (node (lf 134702591025301) (lf 9298059812248247402512) (lf 134702591025301) (lf 134702591025301)) (node (lf 679959) (lf 900814488306401324) (lf 679959) (lf 679959)) (node (lf 25233883240) (lf 91268592222216) (lf 25233883240) (lf 25233883240))) (node (node (lf 3959660571) (lf 1135014319085289502) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705567) (lf 83569326637080) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1144024264971190330) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 114354578391052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1044949469739221004) (lf 1204357)) (node (lf 88521357615247) (lf 864785690951942188) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115624272032) (lf 9372080980121890029592) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925349) (lf 9298059838636526469184) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3227973) (lf 12349341752) (lf 110511187370119)) (node (lf 57728185999399) (lf 954868685058244672) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 112156629106716) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 122606553661476) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 11945787440) (lf 7600770206283894702214)) (node (lf 130853293572238) (lf 6346391609265000529936) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412305) (lf 1134993975838244894) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941713) (lf 14161576004) (lf 1941713) (lf 1941713))) (node (node (lf 2080563219) (lf 83569326448664) (lf 134156257230956) (lf 2080563219)) (node (lf 3825639465) (lf 927825091356753944) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 9298113870836938735660) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 8781505937789120135176) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 7010591488410552565774) (lf 4630585349)) (node (lf 88521290481808) (lf 864790095440904244) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 864783491727163420) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 9372081002112122585152) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399558) (lf 3244369) (lf 6789149506826970382372) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 109964249792584) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 7084306415907579953182) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1004393987374891044) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605734408) (lf 3391869) (lf 1044939574134423600) (lf 10035389090457605734408)) (node (lf 7717953587) (lf 774698304637599760) (lf 7717953587) (lf 7717953587)) (node (lf 14027399313) (lf 864783491727310888) (lf 14027399313) (lf 14027399313)) (node (lf 7852679221) (lf 87970057125896) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330428896601853558792) (lf 13086703644) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 6346436649659320827928) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 7822284277342989189172) (lf 1810587) (lf 1810587)) (node (lf 1720444884026638398) (lf 93469226123276) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 8707610881700160389140) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 105557411708963) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 1144008871808172060) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 1144052852273938528) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 3391835) (lf 129753378816036) (lf 15944059559941)) (node (lf 15772000427) (lf 116554675683395) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 7379508364282998194206) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1044957720237375526) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 79169333723152) (lf 104465953177656) (lf 12013707411)) (node (lf 64324987412501) (lf 79171280125968) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 9371864816135868874792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664330421) (lf 828750301493657608) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428072601) (lf 86865915363358) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104751532957843482) (lf 7379508360984463310872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 9372080995515052818484) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 882796790993436684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 765702107344224292) (lf 13745036271623)) (node (lf 1368103) (lf 138549404860474) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 138546787074076) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 679948) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794823) (lf 3342691) (lf 8560172046994641551398) (lf 43432789794823)) (node (lf 129753983303844) (lf 684626314640162832) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929465414) (lf 7600923336363444011038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 134154579509296) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190675) (lf 89620398440472) (lf 9003074058645175894072) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 9371864802941729341456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827033) (lf 1144008871808286764) (lf 1827033) (lf 1827033)) (node (lf 206715971502136) (lf 828737101985349640) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10671579275) (lf 107213658472488) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 7527136356769936703512) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 1135019264605519930) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 11945787404) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 8707529813608332689422) (lf 1204359)) (node (lf 105014166282383) (lf 94564442800163) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 86865311154204) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 918839883542921280) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3293511) (lf 1071957877122252856) (lf 110510650499205)) (node (lf 57727649128485) (lf 105564055797824) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 113256140750876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 14966587440) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 3342709) (lf 936849882931986480) (lf 44531361898509)) (node (lf 26941055115281) (lf 711647912404434960) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 7084324435803647606824) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332403) (lf 15570985064) (lf 8255332403) (lf 8255332403))) (node (node (lf 188423) (lf 1144021517937393688) (lf 8781713142954398154832) (lf 188423)) (node (lf 4362543129) (lf 1143997876691763224) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 9372080991117006307372) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 87970459795468) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 107761669537806) (lf 2483200005)) (node (lf 105563922038928) (lf 927848737702264884) (lf 105563922038928) (lf 105563922038928)) (node (lf 125907571875973) (lf 92365419511836) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 9372081006510169096264) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3391829) (lf 8707628904894762926116) (lf 2885787659)) (node (lf 128104447385737) (lf 954875282128011340) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 756691605259616286) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 14966620196) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817673) (lf 3539325) (lf 1062963868517138480) (lf 114909770817673)) (node (lf 133602810945683) (lf 9297933711458680799248) (lf 133602810945683) (lf 133602810945683)) (node (lf 680003) (lf 954855485616898088) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 855758700151930888) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122774184073) (lf 107215269134364) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 7527028270378879615000) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 7822320306140008218676) (lf 1728715) (lf 1728715)) (node (lf 17114816703) (lf 104464342564876) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4764852231) (lf 3326257) (lf 9932505108) (lf 4764852231)) (node (lf 95119098552453) (lf 109964249595962) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 918833285130780700) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 74772361117704) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3375457) (lf 882796790993518630) (lf 42334217805837)) (node (lf 26941055131685) (lf 138546787385379) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 9297969747952281223198) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 116010825220144) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 79168729800720) (lf 129754720993336) (lf 1220629)) (node (lf 64324987297813) (lf 7527136352371890192400) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1144006672785342504) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513849524) (lf 1044923083607834632) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7969822190145161576596) (lf 900827138461597726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362592315) (lf 810731502253277208) (lf 4362592315) (lf 4362592315)) (node (lf 6241755165) (lf 954868679756480570) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 828755793682972684) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 936838893184614436) (lf 22541666230281)) (node (lf 15503532199) (lf 139648916504634) (lf 15503532199) (lf 15503532199)) (node (lf 12101532530700077023300) (lf 927847081589604380) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 122606285078542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 3342697) (lf 9003056034351061729318) (lf 87420906365067)) (node (lf 12819194023) (lf 756683904920027152) (lf 12819194023) (lf 12819194023)) (node (lf 131405532684431) (lf 9371810767442782191646) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958119) (lf 14966784056) (lf 1958119) (lf 1958119))) (node (node (lf 117108257235077) (lf 774702703288090648) (lf 130854635290686) (lf 117108257235077)) (node (lf 4228325427) (lf 9371900831738748370960) (lf 4228325427) (lf 4228325427)) (node (lf 1728711) (lf 7822284272944942678060) (lf 1728711) (lf 1728711)) (node (lf 8389615723) (lf 1044909887320358920) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164980977407000588) (lf 918841537642201128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 9298023787849274884120) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 1135020364117164090) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 882806686598234124) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 8560036925811680657422) (lf 1597579)) (node (lf 8191210140627843104910) (lf 1135001672419213347) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 927828389891653660) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 927847082797678656) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3457353) (lf 13959954512) (lf 92919001391241)) (node (lf 31339370061833) (lf 1135012670153392192) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 1135023662652096540) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 1826976) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175837705) (lf 3424633) (lf 12751192112) (lf 26939175837705)) (node (lf 1369129474381414440) (lf 756683906128085008) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027448525) (lf 774711501327269928) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 15839518828) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 107213926793244) (lf 10671546515) (lf 10671546515)) (node (lf 466969) (lf 711652307900809240) (lf 466969) (lf 466969)) (node (lf 1007691) (lf 927840484519788596) (lf 1007691) (lf 1007691)) (node (lf 16980549869) (lf 936826793187459084) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 7674728318260832927758) (lf 11074084997)) (node (lf 417827) (lf 98966986031156) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 94561892663324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1144026463994642508) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 3539285) (lf 97867541135396) (lf 10403045515)) (node (lf 1044928033423917192) (lf 1144026466477916236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 7084324430306089467934) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 1044957720103157796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114359947894926) (lf 3441023) (lf 101167015591986) (lf 114359947894926)) (node (lf 1089970077883973778) (lf 7822230214356251344912) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728707) (lf 7379562412976084877352) (lf 1728707) (lf 1728707)) (node (lf 68727329300565) (lf 720654014831771656) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 101715094462601) (lf 116559171977244) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532881048) (lf 774702702684110872) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 9371864822732938641460) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 130852622024716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 101165002326036) (lf 13355786375)) (node (lf 99517413499013) (lf 116559171977274) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 1135006070465789980) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 1004407179635572744) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 7010591501604692099110) (lf 81000834017453136398098442)) (node (lf 59926403964965) (lf 139646433230915) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769924) (lf 918821190502924318) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 104459175182384) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 878307490117713936) (lf 8560145035292481929272) (lf 29139004497941)) (node (lf 134702322573477) (lf 9298023783451228373008) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 810742497369554988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 90169080578056) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 86867861331998) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 900803493190123544) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 918844280247222330) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 101158828245004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 93469226172458) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 900827140743299136) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532530700077006856) (lf 1144019866924613660) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258185) (lf 14161133582) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731956871) (lf 3309933) (lf 104465013653546) (lf 9731956871)) (node (lf 16040583339) (lf 864770297587531792) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 9371846796239801221150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 1044951124375568440) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 89620398686232) (lf 129755526299716) (lf 954846693886673028)) (node (lf 4228276263) (lf 711652306021744664) (lf 4228276263) (lf 4228276263)) (node (lf 2023647) (lf 900814489917128748) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 8560117987306438590472) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654419468) (lf 107213658783784) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 9298077831044803428376) (lf 175926223028280) (lf 175926223028280)) (node (lf 827459) (lf 1144030862041055290) (lf 827459) (lf 827459)) (node (lf 3522833) (lf 12751192076) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p39549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641ff4d159a2a4c74654531f82c206b298ed31d1a3d4bb62f483e925d94c7661492bb83c217a42e685f511ae24ec41192bb233d4c6e1da81d2a6331cdc3b553038a7a1d3c98151ad872646b2985c39924dd4b362f3930a9a43178c3bf83e5255d34566148d15259a1f146904d1598524b346908d171a2a0f5c1f9909aa62f178c2e685f511be23844428d15262b0f5c1ff52cd9a3e179c2e685f511ae24ec49c92cd07ca3452966c5e70f5a1dfc68a438387320f7c2f385cd259905261c1838902920cd2989c1790abd4c4629384fea61f1dcc94d530d82be07e2985c3e50f5942a621090a8a613191c133530783da0092976c77325da467a982c5170be54c0e2ee855ea60324ec49c929ca5ff17342fa52fd820608da97dc88511c2237c2fa52f98bea062c4718205105b222441652f7870a21a64908868a5eb17342fa92f3835a4bc646d92ef92422042956c93b25594bb68da929aa5d71dfc97352e990fa221449d88e11046237c10285970be94b9e1ef9299a5324a72934d26912714b9637c84f8a5634ac441152e38f161e2431552e18a821e2439352df8bc614442f952dd820a13ea96dc53d0bb6157a96cc53d0abd4b5e216855aa5ab065494852d381ca04e2968c53d0ab54b3e47088dea59b4a942fa52cb831a06b2964c1e703f14b1e0fc92c5a4ea203a931c1e10316498c10252c3a37606b2058c1a108b61622057c0af001602c2960c39707fd4afe411893b10fa100295ec16124f714d493d52bb87c6345295cc7790f294ade19591448de71bb4379862aa56b178c8d088d71276208c8cf52b38bce4aba958c93b11ad4ab62f392aca55f17d446b893b255b24e43d652ab83de03dc10d52a986560772940c535250121b6444886ca54f4684952c3ff2547237c4708884a5074a0c45b52a191ae4a7e49d8938a53b179c1ef87aca537179c1f487aca53324e449d887d07fd4a5e0f58779252b17a40ca832b07c60f344388931104a0812949c931125d4a462f483d903d6081245cc9331172153a947c8d923414a3645e88e1126a1e52945c0d300f23cba944c795239a468245cc92111714a1e29a854f23aa4682942c92f250724c449e52818a9e06b493fc8b71262203a93ec5e70ee6499c4978931127a1eb293dc54f1172248440d81f8a4f31e542fa91cda39a24ba93bc5a30f2920ae470882aa4eb24c440c52738ed649c646f88e1124949be1ee86d724db0ffc935c82324d324ec43e52678ee61e52932c1e10dae498e0fc88231276205a127c03b049d49862ed842d0ab9497e1d781b0a4bb020441cc83912521f8292dc6750ce61622034c2430cea01a292cc6e507be0c7a92bc2cf0c554956492925391c2204a928c859105d493e418892b10a20c82926c9070dc9487e18e921f1061492e06285c286c3091c1b052438c9e1d52422c0550472211413985f90c0209349219246908b08e441c883b125224ac4178845049a17ec923524980c216221b0c14f06c20cfa923c0bb0591491620984c30855490e421882e912723544495241a43a20ba91fc459093148f622d8024a477104c2a48428a473053c19c52378d321afa91ac0b5022a036248bc58b0b111b16362862a80d301a413d46ad808a1ab23eec7dd122d1fb649587ec8f971f2c0045233822a0c72918c8391252213c18e47cd8f9a0022917d215064948b6209863d0a9210aa915c58b0abd48a626d84d30b8521664948858902b06c43efc7df1029489e2de84e2922b1f6448a52258d32196435f860b11f224a4472444588321112911d21f11f548863f6921f92562142480c7dd120148764948838a4370904023865304d520f647c86c08fa31f4441e5219909a19be30587dd11dd13de20d806509ee19bc23146a58d4a1a9c2e1521787f20c7a90ac8391252213a909c84f0641484638f8754a3f309048fc520f9076217e49588448fab1f5442f47eb90861faa906c419008e194c22048098832011c32984428fb31f6440448439252210a905c83b10b724ac42d5209809609ea273c5db09b9138627385ab09c1481e25784e2a40b163c24c520391fe1fc646a87f0a4031fbc447c919111d0cfe38f833ea3ff0904023865304d147f647e8833923220ca8fdc6b3018e0b4a8fcc6510e3e0cfc007826ca3ef0c0438948e98fa223a430551f5908624a447c51f3847a015413951f19276208a8f7c56b104e248446251ed809e197413951eb818e170a8f4c71f0c861d4a8f3c40323cb247c4908880a3c7248c44fc90f113d4786145827f1ec1477e2f591c08683091c1a051dda362088c8edc1ef0049126e24d857109291ab620c85590c9e1112355c6ad0d56170a8ecc58f03b1475e2c781daa3ab23648e9c931116d47462e681f70be6473e40c91cd926223628e5c49f098d472625985008f7b17b42c487bd0b85471e1f98d3ca38b0fcc6ff51c3876e05e40ec51c188ae13fa8dfc4ab09b946f67b18f6f051e3dda8ddc823127620328dcc5e903d61dfc10391b78f5a46d641588e1128507760f383cc83a707742ba81d2a367031416951b1833e07b411151af874a0ffa36bc5e903c2469a363c6c70dae18aa8d6c32b070946ae0528496a3530e7c3b551a787ba467a8d2c1d503ae027c1de51a3876e07628d0c5e30b8e17d28cfc195040946762e48515098d466e2e485e30a2a17c28ccc239049d) (q (ReplayFast.packedGroup 6 0x176499b82370a5e35940f3877903f207ec3cb815724c235cc25c84bf1e26169299cc0f701fa009299bc1491af6157c5e085e325fe236449888b7233e35dc29e8b1d11be23844928a051ae224bc40c88d7127623342ec8d6503ce1de40fc81fb1d361e5c2d28157097249846b9519f8bb24ce2502c3b11409157e0a48d7b0bb22c742af858f1af235c4341919ea613176493d455f8abe35e28cfd3bf1047178c2fa455f963a05246bd930927c635dc29e85e30bb217d446b88d911be24ec49888e1104620644928d6503ce4f740fc81fb0e52055c2af92db0b5a35cc9c780d30cf21a0c5988d7127ca17b4112852f014232fc24c81e1233e160c1ea9336a7d3178c93985f4a7cf472c6ba53e58a5e02840ea858509314f8e2f185d90e6a17d446f88e1124a4e629eec77924f14dc60c59370a7b724c440c81fe90270ec403e8683102606c29ecc7730bb21cdc9e9c76b123a4eee498892f0f294df648e8766a61305243e453038bd2062c10252698ba605849644d6791be238444283ad08092ce61209308965f055c96c4a07a4d20ff2502c6830ed924e63c387850c5522762d785c10f492196490889c90434bc40d94495831a06c20a4d3bb163a05243e084948d034ec41fd44958ae21a042c7858b075a12549ed85e30b9a4f4c5e48d9125fe0584408c8e3259215364448820892b0eb45df8d6b1ad2173429a81612342236446f88db1262238449088b7124a20442a6876d0366107c33c806d00ee12542978b2e8d034df46b3937d1ad505269dd8b1d16721f041d693dd075a178c9818a05140e35bc97f88d711be24ec470886512722214492876d0d020522981c3ad0b9a178c97f92eb11b22f24498881925924c340ab81611ac64c0c6c84d67a7b235fa59cd3bb1ace1f0459c53df8336089405081d496732c741d68b3927ba2c741d685e325fe235c46f893b11c2208c44293df1ade32f49f0c1e127352ce61d68b38a3831bf48e053dfa7a60ffc1ec8cc896732ce49eecd6b27b74bac6ca4b39875a178c97f88df11c22214202831b27aa2ce49e98b2ea7ab08940508d838a5e040c0a04d678f822c749dd93d527b6360c6b383ad25d54f6e9dd8b1d1ad64f666ca8683075a1dfc1ed93d78eda4ab448d53d58f824df69be8d831ace4f4e2e693d18bc61dfc2fa930111ad217648c885ca6fb178c1d692ff0d064df2966c77f25994f3e2e693c0a79b1dfc1f292a8a72b4e5459853cb81a63ee29e4c225033617bc08181410436021c04993c783da476a9e2c225033617bc0828527043616fc37e84fca78708940cd85ef0b5e040c10d537da6fa237a9e0c77f07ce4aca9ddd3bb0f8235f296ec5ef08ae149496e53bf91be2384492938ea77b1a0c03d842108fd4c4e2c69312a77735949dc8d78a38317bc8e053b98b9a34828e0c10d23814ede29a854ca76b066c11293b38bde0f540818220a76349d443f4813a6fa204a9d7c5d326dd4d462eb9350a75b059c0fc527b82ce49ea9d5c7291a2d4ea643483888faf002446a87d6a74f17340f092f98bd24be2989c74f26254e960c581ac9a2f14f42ee8d16a74702849d0c52f02814e7e03b81b0a73b35f49cdc5e907d2467a9ccc39d0ed54e5e29a81570a9d4e566b980d30a2a3ee29c9c8d9126220640fd53918d064e3e1ce876ca5cb115c9724bbd892622f62c281d48fff238445e43ab91121ffa1d0c3ab07422ef2454c93b11514e362d1859503f14e2e29484e0a71314d40b3873d0ba6153a96bc53d25ad4e1e069850902554e1629e9260a7071a0c03d84490a1a11f29c0c3df07fd4dfe2f192ff254646ba2adc4330ab548ae29e85dd0e9e48aa9bec8e1124a1db29bdc15703be07e2989c53d0bba4c4a8ded0d9054a46f20a4c67d075a0f7c94e91af08061dec3be814891df0c6c20241498516182c0a488ef10f6218a9bcc52323bd4dde0c68387052206c29bac6d126e7177c3d253718ef24d8a9b7c16103f14db629e9312a6d7499c9b4c76b268b4d14497526b87b2062c1ff926b25214d9e96281aca6cb1dfc9b1c3e7236f179c8db53618bb214d40b087350a9e4d7e997876aa6bb1dcc9aa53398a6a058499c535ba6ae0dbc9acc7490ea218aa9abc17b02e600929aac73724f14c360f3930ca6a717743d2535181a607da9a7c4ab0b854d362df84e4a697468439e9272a55f178c2e58773255d4d260d692550ed54d1e0b385d30e7a49ea9a2c93112394d0e40f88e112694d063bc933f8e6e1e528dbd1b704094cf62c681d6a67714d499cc7350a9d4af62ec873525794cde37d87bea66b055c0fc53338b1a4b6a998c0a123ad4cbe8e9891ca65b024c0438024a6571cf43b5532983d64c9a93cc5e30b9649e2993c385079a219e4338871926221c295dc93b10c94a0694f891aa4db1124460c93b118215aa68fc75f0ec218aa68ec3dd24da4b5268dc329070934662d1929a9a2f16342af4d158e521daa443c889110d22ae48788aa99531b44614c52d09c52c766148d151a2e2c7465492bb1a3d2ebe0b0873525012c761148227163a347c5d785e30b9a17d40c6839f11b2237c46d92f512622384490815702c220644528925102234743b581b10a7a1ca403c8d190b1649842b08d1b083e034c992d19d264716840fd532180f206c298bc72906dd345e68f8d1707324c5c614531d8bc64bfc46f88e1110a) (ReplayFast.packedGroup 6 0x5523eecbc1073e1f729ffc15702c235dc2ee874f2852158c2c5841f1ae211e422485271ae91f763ee8c41178235e42e693fe8fbb2f041cf87dca85b0f54111542ba41a0dd2a14c15702be4b643a78d5aa623175c0b0931f08424c423eec7dd18822f046bc9429031a13be3c793ed11b64bbc43288d9114a235c45485cd141e282c98f81ad1aee055c0af815d02b217746ad874f0a5e149c29685631ae235d46b9841f00e211248e5849f019a11dc26284ef0fae23fc47b5429978206345e08c411af635e49f688db25de231c46c88a511ae17342f187dd035a05740ac94239152283c50591a90eda1ccc395852f1ae201c423684730cf62304293852d0b3235d46b984c7098a13bc066869928071f5c46647dd978235e41cf8bc1188217343ee93fea60b0e7c98f47dd97820e7c5e0818d25d2500ca118d77178231046bc93ed11b64bbc46388d70bc601b43c7811104fa06b40ab815f260a1f746b8542788da23023eed1a90eda18c423688c10a723b943a183270fba215aa12c58b25b1508e5e08c411af24fb446d92ef11b2474c46b85cd0bc601b4974853502c24edc20f9423034e23042358d710d26126aa11cbc1031a4c7aa10c39f283f231c3b6540397820e7ca01541d8bb24ae2a01d403188235ec2ec8bc127fe35e2a01c06d26e208c2982c8d71152162c3499403270a12646ba8d73088e127c98284f0a8371ca48d454198d5e0b4aa0bc7352351500635b9400a82b011c329826ca8274bbc46d85f6a82347c446b85f6a81f127c27754058cf20b0a9f6c5cd0be54f961ea92aea7a713142cf8796a5eb4bd406e538184da0b0a9bbc4ab09f54dc6081813ca62349fc9db530581ca04f297dc25d04b6111297ac7cf0fdd4ba62af8c40a5cb115c248528982ae4b6a943c39b27fd49ee01e80410ab9498e02f8588a48f1ca40ab8560a48b1adc3cb523787364dda904c5e5280947b62c693eca3c3172c9e951dd8ba649ea8e8c5cb2511470e2f192f4a373178c974493b8bd2498a498c5e325f524ae1219208925317bc8ee49218bc6474248fc58f27c924660f593709223171c943490f87324e02486c3e72371242629192e4920717ac98848fb8bc64c12127c63f049d02c62f780b091ef18bc91b48ed8476491a475c6392489239e14491e091c30a448f648898b1a470a103c5e9040d17de2f185f6866b08fc19a4273847609ca164c23d05910b1e11e82c6859708f416544278826109a214c413085110ae209842a849b08e412642538472094a278c5e509e1153e29a854e8a9714d42a547ad8bce1eb2105c5e90415080e2f48202841317a410447ab8bce1eaa3d8c5e70f6113be2f284ee89e71794279425184720942125c239049521de44488769193238446448a191c2228240fc8e1103d1f3e48c87ce900b246440247e592321f92465c92b1195225e49588968f9b24ac3e6488d92562232401c92b100520c6495883091cb24ac47d48a7921e229a3fec90f0ff9228e49088a2918f248448f48c592622312452c93111491c6649d871890f724ec463486f927621ba3edc87b0fb5235643d890c91a721ec47b48b390f622ca44ac87b112912a646a84a888ab235422a48b191aa22c23fcc8d50ff11f9e46a87e6900f242440348cf9252233a3e5c9290f95234649489028fe724a43f9471992221c62305c8eb0c15233e472860a919b23b430548cb91ce182a2d2c8d30b49232646885a4918f23342d248c5919e16922b5c8c70ad5230e465856a914723142b548a1919215aa44cc8c30ad512a645184a8912f22842544455912e11523edc89908a900263ed80088fa71f4c00447cf8f9e00229b1c77f03d64d8aa06c195040b17a410245f38bc617caa05c01d06794b5e2c585db25ad50260cd821c8f5f179c3d751a78bd2469a2adc5dd0ab54f7e2c793dea383148c8e05239848e48e2916c03924590cfe123833ea3f30d7c8fc51c98bd64722136c24104d909ae120826a887b106421e44438832110a393c5410e4d46ce12291b282ab150c0aa42678482099a134c24104d10996120826484f7090c13d45638a7a158a2aec53d0ab9158629e8560896b107425a443f883210fa220c419088113ee2f584fa88c7106c23142d3848a0b4a27ec5eb09f913e62f584f889ff17ac27f45018bd614023dfc5ed0f7d0cf6123833c8673091c19c433b848e0cea110c5ef0441086e2f7821a843b17bc10e421f8bde087a970c75f25c147ee12291faa36317bc8d85407833207529dec5132779088e2f78222a80b080c2d084f0a807115c2928498a803127c26253ff831a17c62f181b125e217c29fec81523414fee25584e2902b205447153f9a5021daa9f3c5030a52148c9f38d72a7ef172c9b553f5831a0e222adc53d0e96156a9f9c6670d294fc61aa835721814fbe4388824a7db075c0ed817126594aae2f792aaa7d71adc27048198e8220629f1c67909214cde9668d64a613176496452ff8e824c22930c1e125d9206629a85d91031237e3ff8934917307840fc48b78ee617643ca48198f2a059c45c455f829235ec2ec8b1d0abe2f0440c88b71aee162c6bc8d710beb178c2fa88df11c2249450248b7a33e22dc49888d91af224be2f192fe903305246bd855f178235e42f192ff11b224c445b919f1aee14f458e88df11c224945028d71125e206446b893b119a))) (q (ReplayFast.packedGroup 6 0x4c1a8dfc2231afb042408580249aef147c255944e941f00dc0cd849d0b7e516c2784a0ba9321e923bac4a30942500a211cd771af2171c2118d650f8234846be455f8a3e46fa211cd790abe35c46bb91a111b6231c46c92930b8e283c5058d7b0e6a5194a2584230ece19ec93c87990eea1ddc41ec8cf107952e646387668d371a6c43d54b78d061d9aa5ac38b0ed552ce37e8902a92309d40355457a56217caa11c09f03a54f6e0ef8222a12315c42c281d89f77061c101455f9af235dc2e380371882157c34993db2122055ca118d73272a140c29785f3166223640698fbb23a6153c9c487651ab60edc7d953959882515c9ca50918d2600dc052858f0b8e074c0ea83b70b0a356c24c93890a0642429edcc410abe1a4c01b80a51af235dc2e394a32922055c0e194231ae652cc59880d30a2a17cc9ed88d8a9671a4c297849b05860114a56c6530889508e3498037014a171c294849b083e508aa48c037014a52448ec54a38b1e16140cd84990a5e08caa48c03707160edc9a58d5aa3d30dac8f48374a8db22ac46e54298336076aa0dc56909e12f062c28bc0a5cb0f8c0f5940c9f7b086c65f4bc1892e19e43b34037806e2cc46bc94ad1aee2f0428b92e50b1635c25e0cc411af22f0401b8b3127da236c977941b28522f046208037166235e49f688db118e2364a568d771f7a17742c5946d1ae65244a58546d8da214a421684e0a8532f046208037166235e49f688db25de52b46bb8fbd0bba50a42c5941a9f7b2f046bc803716623104a5193ed11b64bbc7de941b9ae23efe03c94609f7b35e46bd8c41006e2cc4a5193ed11b222942e6946d25d209f42328693283635cc9ca80d327ce3eec319870f0e121f247de8fbf0f4e1ae432c868511e2234437254b181a6523aa0dcbc1188235e49f688db118e52b46bb941b25ad52b66bc8c4128da00dc59894ad2962140c28793951aea1b442ef93faa96331045e093ed295f236c9779305831a4c12a56cc41178205846bc85cd1af6528c9f688d92957474c99d52e5806e2cc497485030a2e14542878d711ae635d4349842d25c952a6368852909ba529e2de87a4a94b179c0c688a112861eaaa51c503006e2cc428b85150a1e35c46b98d7508ae12aca50c6fd09f1527e93d82c2a8cf148ca33549d90ca11e2a35c7290a9511fe3948563083e11fca358478a93715a40d854998b7a1392a4bc0e50445524620f92d10e521d3ca48481d8996229c40e549580b202a2a49c8ab10515246a488d5aa72f1ca49cb549187521daaa47c5d724ea22940fb85a1098d5236256862aa9174e2439e935ea91308142d187ac813b0274a43c43509254e6e8f8929f1a3334649cd548587521cf40b19348a9071ca496c5481927a4a4ca0e547f87524f62a3ec8e511e551163b988a3114224fc4998925288951ee3b987aaa8f311a43b348998a6a126424d8447083e22648e9854aa4ab518492a9468a8ef05841cf90aaa8eb00740be54738fbe2512a38c6190ea551bea309255235151b601b8236a8d715a43b281b0965f1dfc3d646ab8e522cba27ac6ab09ea12d2a34c39f0ed9516e072945aa8cf115c27d545ba8b6088aa32c4212895518e25784dea8c306341cf81b0a8bf112427848cb919623caa2ec041087d516e1f99337a66e35f2a2cc3f30445515e0518142a88b1eac3b387910dbe19e435b8712a0ef041c27e4037806e140c9748d7920ee35cc28885071ae235d4051944528a3041c0a05445806e35e483b8d730a2235c428192e90146141c6ba82312377041409e50779af200dc2818bc120ee35c42858d7509565144620944500da46ec6bd94558da24d662ef84e2a37717342558a0d142246ec411815702c2057c46b8d771ab647c4a2a84fb09fa15c422e86ef26b24b6aa2ac0e5020a32fca29c18b03c2080aa22c5cd028203940828cbf03165112a28c0371af241dc6b8850b1aea12ac2818231020a513e37e84fca89b1dcc3c85077a5d235e401b85031782028c349849b083e10b46bb85c7234223648e99077276d512e2e38735234251268ea854aa88f1734a22c82303c2235c8f88202a377172ca2280e5020a32fc0c581e1035646ec101544589fa1b7c37c8d7d0ee6208c46b9443a53e1eaaa11d3b723a6236441153ff843e161c2e087be9177229c45d5307a76e42468e987dd91b217ca01bcbc1031a00dc5e08d790bee236c97784ef873e06b201bc0370fba4ba45e08a0d142213bc0368089012a028c09993071af217dc46d88651ae24bbc46b85e303620ea46ad8c4127fe35ec2938d75089211f43b288c10b3649e2277cbc1031a31045e0815d02b213bc01b852d212113be6bc85cd178200dc2fb88db25de231c46c88a511ae178c1c581b109de508c6bd5095833e0092848cbc10fba42441cf8f4ea12300dc3ee92e9178206a429787111ae242541618473241a4242a20c7730f594c1e0c3818b197e4aac983821aa87f16fc280543ba71a1e5201bcbc1073e00daa09c64f0881487e997854a8ebb12ac27c47578eba18443ab50ab8e6a1744849d35f0a9d41de0b08c40806f35e401b943b1782504c0d94037a8761f74974811104fa424c7aa82b90566028c8559077211235c433f8037243e4662a1ec49f09e150ee3ee943980da050aa1bc5a109e150d60728202a867171c39a94318be647542a7542f833e) (q (ReplayFast.packedGroup 6 0x51fc6ae88db25de231c0c6839f28d246a49cf86790e524e02a8ecd8d2a3a2f0aa8fc3e9274d54769d383e31ad1546e0af94ecaa331dcc1f3941d250a1eb23aec6f90eb94d960c581e126c9545e96381aaaa2b47c49728d6ca55b4ab446b51d5a3aa4e22a89c3b100ee06ca947d275251d06162ef86d109b906060c2800f0301544603682c2aa1f1454490c0d31241542e0b091c2a9e306348e14bc98ba653c48d04719806e1f1c38c49778e6a1e524b9c52d02791c6699185d30a6a00dca85897312ee2f145e385e323421f1446b88d911b62f2494f9293118e512c39a87730f5a1eac3b3876b27321e441be83770cb218cc34c88a30e32233c23488f10d0954360f287d6aa1706341cf81612156470c6c95509a83a4a4c4125507801a02a2a82c87b102d540e39493baaa03057c1c891c2a9ff2f249668bbea9fb030401254afa95e4682a7dc161073e470aa7cc10d0a0153de8d088d923a6467aa7ac773103153ce8e7892ea9e3236493a88b8a6474c8c6258c490b8e30fc69087c1189d53be28a8d64a9db0e440d6539f87624e7aa75c72927cd53a69cd88d6a9cf4aec40654e58a3e13f2a71c41d0b85538639a9278a9bf19443a954dba836208aa6cc3e9255d53462e385f2a99f1be427c54b5a56246828dad1b50f5d52c6a2b92e4a947161c1115485a342506e1f181eb11ae47c4a064d1990d621a441587db927e3462348c68b0d2218aa004c7db00114f9e46391a8a73b1a8c3155395a4e246a2939d27323414c8e624932318994e0658e8d7391b64bbc46b92bb031a06b40d8815700da35ca991d32317054cde94985d10f294c8e62592e9a342236c46394169f7b19ac6bcc00b04f535ce1b782c1065209bc1c34d71831a52126b2c077250d225644a88369ab7192c2204cbf83c20812620c19526c522ee2e791cb1176152a506ca0d0a952f063bc887a966307bc084821a9423153c506d1d326f921de45089248d97205c8f888a90847506c1014149879a21dc49b4037806e108c2c68d79141a28440a48d650bba4ba45e08d71188217346ad815702e205dc3658cbf03b601b404f808d1662009428b882311c60eac9918d73124204a40ef81e101ca3ef26b9c0d31ae61b4425784e4a64735e462085cd006e108c6b292e9029216343658cbf03b6027c598882311b6219446c8bc11ae2145c6ad8157083e52c46b9843929b132fe6bc8c410b9a00dc6b2819b197e078441188d70f8247c49ce46cb9af231042e686cb0e524c8a365c037084635946ad8177178235e42ee858d25a21b2c62085cd1046235c94f94cf266d356e01b84231aca4c4c6ad85dd0b1a4b6439494c71af231046bdc5cd1ae92f066bc842325d2052462085cd1af6208c46d88c727021ca42ac8bc0a70335e462085cd006e108c6b292e9029235ec41188d902ae17742c692d725a235cc9ca841f0a0614bca588b309af735e462085cd25d200dc0528693084635942ee81490b1a157496c9385123e074c20f87291ae64e5459894b501a6247445293e69acb052401b84230b1a35e46bd85cb25d231049c0882311ae23648f892751aca528c0eb54c9917252368e78822a703172c01b83b71ab61cdc991d4b51aeb24949678822941f1c743aa455f81d640720a4c4231af200dc5068a1126464c4c2ee8c41029253240bb81c103864e046b894db0e8a1d2c2ac826d0abe145c2888b311ae61b44a46455fa99231046bc85cd1046236493a81570abe53446b9455f806e108c9919313299205dca6d874b04da15643a28d79188217349c08d711046235c94f88a9038607040a485dd141a2844368855f1aea1124a468233141e1392a46c52d05861374344948ca9b735e49c08d71006e108ca648177264617742c692d10d96536c281850b0a2235d49fd8d72a9b700dc211858d264617749688c41270253240e181c102ee0524a6d8441241a537632282c2a9b74c8c01b8423299205dc9c0858d0bba4b4420f8c41029235e42e68d711046236c43281c303824c4c21c826d29b6537433c8477089235d438387110eb9537601b842326464c4ca6481770b1a1774968843904da31040e181c105860522a6dcd71088e501423b46cb8da21b2c2205381806e53240e181c1084605dc9918c4102924c4c2c6855b0d264e02a64cd7918821734991803708464c4c6ad85dd0b1a4b6439494c9104553666b8841f1882052421185dd1af200dc036809f01322cc422085170da211e42248d7529af147c9fd54d5918e1daa991c4231af200dc6bd85cb1046235c46c91f124ea31046b293232947055c0bc8d5b271a4d526b2c037030e066c65f81e1040a0f8c6b253239af64ba4a518d711af2172c41188db118e535462088d92526229493a8037084616340ec809f1662145c991941d1ac94c8e01b858d0e524b6c2b08d73083e034c99184c6a9ab00dc1db94b50e6e356aa51d2e91af2172c01b84230b1a1a4c052882311b2236c93a88c71882528c4448d5b0e6e4d54a5a938d02ae0762a69c5830931534601b88b903fe32fc069822516612f06a5a80370b1a02945e091d6a99f1e0c3d254cd88ae13e2a65d2ab23d9532646d88c7298f0e4c3b5543ba4ea4a4ca1d54c5a5b6530e3948766a983167c26554bfa59e17caa5ec49f10f552ee2c381d6a8b716fc271540f8892503aa27c09f05854c1e2e385110842) (ReplayFast.packedGroup 6 0x2cfc3e28b42ab9356841c5818d125e236c97781b1081a57242068fb4ab93047c842532591b2229493a85cd2649131617c82be88ab22942f186310cba115434284c511e21ae446755c78a2e01e4ae2c5f72b874bc4a3055c1876614e457d48cb91961a12adfc92f104617dc57d85c90a2e315c9c28c54ab7b010c2b145398f8a14e2aa2c043008e15722c8c7291af514e6ad083b3071609f4aa285910a72518497788db125e56fa2c8c18d035a470c97795be8a7304441c58b3f2b7e231c3b68869031a0e2cade85910a76348429c55bf927e4b3462855bd805606342f188c711461dac32d805108da18c4abf4b3f805606342f1838b0b9a35ec49781591a42235c46d92bb118e1db431885391146196c028846d2afd14e61c58a4b07ee14e4ade832510a621743e88b3eab7b10347495545948e0ecc66c8a4d14925512a97c19507d254bca9655b991ae56ce94f92cd179554b6a7488229b7b172c2e48dbca9b3231c97795b2a70b162c96b93850e52055ca964a4b847608fc1c34a47ab4228e41dc83b3148e1f1c3e28bd929b22f6a523c40d07161f1c3e28a471b9e547c62f4a47832a15142e5882311ae236446d91f1253e229446392ef261e46a4a3481b11496291c399872b0cf201b463081e104060394adc8b43028214b42978dbf1b7256ee33d87d8ab7301b403c80eb1b72370cadbc58b27014b4e9698202ab6b172c2f955b3a3521aac0d655b18c921d52ad5d2d12b564b62ad7c11909e1568620695a0ab53176c2b155a1ab42426c1d98da307ca56a2ad6c7550c9e1572ad5c04502f956a63e28dccaa8b08a4aa251b587d246d49f055a78a5e1a4c24c55a584ee19daad1c52f241956861d983ed07de3354acfcdcd1882368a0d0c585034213ecacec4b30049566e27f84fd0b0a16fc11155998b164e12353c6a7096956562c58498aa8b0fb4aa25573811203fc09c5339ab064ce48edd5830442087c0d091daaa8b560cab981030342087c09c81ef012a0092603c0f901fe00925eac0950112009251ccc07076628e41c58bd51b8a1f1c6e5936118b9371e28b95449b831e4406a94c0967f0cd4470838688ab166424f84a111822334028845494732f54aca8b3f11b6231c8d48a3928d12cfe60383b30f8e371c51dc5cb104528e61d98c072b2a1f1c6e3827d0e561ccc59f8a390f8a372251cc5cb1046235c94f8db7147628e498787730f56334c32c8685238223c46e095978dc2233aa90c61106752cfe60383b30f8e56546e387330e56172c5ea818d147628e41c5867b167e36ec28885f311ae236446d88a525de1f6628885cb0bc617c40d6802b08da01c423988c10b3214ec26384c50d7223343ec9520967f178c1c5882311ae236c97781b100f211b423a8b3f118214b42068ea2ab2b2f548d088db118e505c5ea87c7180e0ecc1c5818d2a16317aac9c68511a620da5eac3b30f8e301c1dc838b17ae2f545ec92738e6a49caac8c2292ae552d60ca81e107d252d4102558f8842171c8e588a50fb956363bf92acab1715d42c28496ab1314ac24d4d7b9af646a2ac3c18b2a15040622f810109f535c63278496980f35c4603838b2695556605195588013196c00453e9832a54aa603c3b9180e2e440c693e9194231aca95d2cd10da54aa9f4c7c327d156169668d0ca7d335c41c595850e6e172c9f45585980e327aac1c1ed033e0872ac0c741122155e62978142a85f07b4a1755658ed64d143cc4d71980e0ee45c98c071ae23272a94c18b23e9301eab283b907661034abc8c070f861d5ca9490a6980f0e2c1dc948b0f8e301a9b3c18d26cd55fe342808111eb1f9c47a557d831a47d29b3c15f0b9a4d9c98644f3893e13ca603cc0727b23022abdc7292691559eab0956725c955e60af9044a12b068484a55778206087a961c1e1258555d639e9092a79b4f34438893d259955ce1f695718206088243bc8770ed955be1f68220a4db1794936535f8e6a4d7aab6c1e1260555ae06985d703f555a63bc8796a6bf4d7c2a55561832a5582ab3c82b10d555961dc83b30301558e39b93dcaac30f8c8d6555f8b964da2946c5d10e6a4a342a7555d85a60c043c587beaab71aec3cb55598d2614bc24d53698e6e4da29fbc73727ed555e2e58d20aaab1cdc39a8dc4aaa71b4c17a554daa9a5554aa990faaaab0b5c1718fd8aaa70b747f0554da176553485a555185ae0b94883554f85be449aaa6c2d91f8d552e02195498ca209b2aa3c6d305dd4b0e0c592c32605551603c85f0aa87165441155418cd2199c2c4553f8b8e153aa9ec6510eb14ab695685f2aa7706348d652f3a5e6466aa9cd2f1104554de204909aaa6b10849db526791be499aa99c73727f31dcc9fc87acaa631dac938d2710be522ee21088baaa5f165c2ca91b690db21b44a2552d831a4d22a95c3e5235954a639e8737180d549e8d49281a5024b329b4d36926814bde97b893e90cf063419583e5279a219c1c2485f90be2142a91d523123a549639a876aaa474a4c39a941caa4305b406687d6aa3b079c2ec81faa72b3e5c79f811f20314e0622b8523093122e62e688b8a3730f740ca91b907fd4c8e2e58cc38e6e2cce9ca88228e3300dc991871916652f0e977946096672f0c6c6951d1666330a8fac15f2385357634e86370d8247d41644b3384522ccc2e6840d0f8a1f1c4118d911b1e)))) (q (q (ReplayFast.packedGroup 6 0x211a72fc6430d2939760f593029cab191c15b8e53807e09a242fc71305630ac47674701813e08c22bfc2d910bd15be3808e5f1d1215bc2bf83651dba1034729457f9dba15bc380857f05ea1c2c72a457f8ade3a24380827d0b6a16cc2bf85810482097c130835906c61c9c0aa8e5d05120a8c7648f191cc219ac179827d2bd1398616782cd2c163982748cc25194654bc6534e61ac3209ea72ace551cc20a5475f4e55852e39522b7c56f1db93a3e1668024956f31ac1f28ca08adf1c0413e8e5f1d123a3c7678e91076a16d42c085a70ade102475d870b0e0e097c1ac83631d560c3418992d902aa0b3402c8ab69d1f3a3c74484091cbd3a3e74787011e320a2c72f8e89076a1c0413e85b50b023adc764824104be0d641b1805d02aa09ec74b82cd2c153aa6338827a9d2f017413d80a70ce2582c07c83109d1f1c0472f8e89049210347474e919d121c0413e83651dba3a5c75b8ecf2bcd3a3e13e8e8f04fe0a5c7488ecf1d513aee38582f49d133a243804eaf95ea2c34a978b089d5716c42d3848d2b1e30a40574e8984fa3b7477b82a1053e0a1c78c8e5d1d9e3b2255bc5a70b6213947448e731e4e3c7c55b8f109cbf3a7c77385ed0bde397c1fa8ee09cbf3b8c773870104fa16cc2bf85ed0bde3b2c1218eab03960fd47578e5f0cd60a5413d8ebb0036018c130835906ca1c9c31582cf0de20c4277dc1c304613b2e7718ee70bda17bc1fa87011d960a2472f81cb1d553b8e77387012c2e09f42f685ef07ea3b8477d8287053e3b8ab0bcedd1dee0a8478c4e539ca60a54747560b8c3609e401256098cd609eaafcc05d00b20c3aaf4c27b00361b12af3c2971e313ca636987a49ddb33c42108cea96372c6c1ec8b529dcf17b42f78ee71dd3585cb098cf6956f15242618ab69dc73b2c72f8ecf8cd63b0e02e827a9d671a741644e5585463952757ce5f05463ca2755c5ef04613a5e75b8edd04fe3b2273dce7b1d2e3abc14b8ece9d2f0a2c13f8ebe9cf73acc77482851d8539de089804d00fd1c0673b870105da09547718f0a9cef57a42058e9e8e031c04af48e7305aa3c2c17e82f705fe102c74b8e771d223aac08a80552c011c0638085ed0bde3bb473d83e31ddb1c04b054ee38bda17bcb0583e31cf70f9465d470187aa0b34af482550766103c73d87011d6d39ee2f585ef05f20aec09895f88e030d0c16a8e732bee20c442895e90766095417a83f70e020bec38582c31cf648cc7768ee90cb20b5436a86cf0e1e579c77184650082110273dc31f1cf51c0615e870106254906920960cab7f091c13a95bf0c4a0092af4d6092c353b9e1ef85ed0bde0f5c1ee8ce89dc73acc7738ee91dc611bcaf4561b8bda554c3e45619803618aab04c2552c1217b42f783f51e1558262f685ef2c1217b42f79619195e0f9c6a456198bda17bc1ec83db1975585e1f483e519b558560279604ac270f8c6ee4235839608d2b08c69f0591564e31a86592b260932b07c6590d09583602a9604ac1717b42f78cad07d234f2b04cd2f195a0f8469e560780aa09cab02c66104e5580e02a865d04e558063309214abff172c3b992acabfb4e4c2f955fb8bde08caafcc059021d57de019824aabeb46c4205821aabe70d4486855f1852e0a747b755ef806a109c90080daabdb00b48cc55eb8c9a0bac3e386dcabcb18ecaf291fd0d8157a632c95e690bf02dc42f55e78c6a564caf2c0332331578e244920c90bf1a7c190885f0591578602a95e0a4430c8491080dcabc3197490ac321242a09caaefc5f90c021b02433c39110cd55de1f69576a82303ac2879411040d5776224850b09e12ade55c8ab7004955de1149576abb7123432280410885576628585f2abaf053405f8024a44b18bc91255d58b1a024c0bb81d4aba71734ae8d2a51045573e7f090bb05d2449aac7c0410c8a12342204f638bba177c2224f598a22563a4d0c9a1052e0a2c1518f589343268414e82851ec526864d08f5aab9b433480282e3224957061ba95bf829e0d02adcc00d003a05faad9d11f21920b948ba55a1807e193413452718756238a8eec227043904be069812ea19719441334bd997b2035c0688b4897b32bf406a8c6697a7432c80182e322452f4651c83c0967f01841e04ae983ce47723eed2750fb9291e8d985c2934b49c43b649a1852242b24bdc01d030507fe326826683fb175c06b81fc83eb03445a7409d83ea165c0ff406194720ee41d9838b2b42291c0308b9d081a10243e28bdb12f60274394876b2b66246a4bdc06107720ecc3e28bdb0f8e2f643b995a10b964ab41f28bca813b25ec4bc8503013a2f4496b8bcf0a2e142c5748bd32672041404a8140813b140c4bd89790a0e144428a8bd3179e2ba422b858b013a4ce2400cbdb0b9a56e441145398b2617ca22ac69327010186ae0841f08322cfc20695a1148e28e42a283b3071609f429c8c15134626944d08afb2b8e0634adf8c5511ae236446d858b270a10d495d88c725de536462b91a928d251840d685af0b8a177428a807300de317c3958455070e0e240a283d502da560c10f821d100201843e580b30049570659f95a114720ecc1c595c10222571c0c695bf18aa236c2c588c725de46a492381acab832cfcae055cb8b9217caae4c3f126714b7e2e492de967f568429c83b32b9209f449788db25de51841c5818d2386) (q (ReplayFast.packedGroup 6 0x530635d80d529825c3ab8cc39908094f4e2ea93d2ae2f4d0c0fd46cb81d6127c36581fa89674b1c2595715875a0c6c201543d8a0e50f2b89c39923715bfe17c82f08c1705143054d3f873a34fab62c49f2dfd55561db96c48e9b1d34aaa8dcaae23392c9898dcc9ae3163c05283b704aa4244785837523d235c2b87c5d52ab51d361a195550e7a39223a3c74d0e8e18aab86c5cf0842152c3b28476ae170f64b84c3a5235e5354440570783d60f9c3bf96cd0f5a24f449f8871118e1d9c1a483ccae0b0e9497554c38cf2530a8f3d1e70ed51ace35984b4ae0714248e55701858a0f3ab7fc50909e15bf612a83c2a47b106c91e56d58e6e5b52b7dc88108055be637e8712adef1a4c38956f58ee61de46ee56f387321daab78c49f2c9d5a1e2ea9686addb0ebc46392ef10d251a48d484b324be0e141c48715028a5bb2b77c8e1009e4972b76c3352416238242dc83b10b60cd2b75c6fb0f7d5ba63eb883eadcf21f444092bb118e4bbc1c291a9069e06b2b72c52523bd4d8e9b18e2cadc7028c24c56e18df25a62b6fc6270ea95b7603e81b0adb7430489f834b20bd05260a492b8adb3496c13d56d78c3618943b1965aac3b1894310841d2c395b5639a8dc8ada7140438484faada30bdc15e5579814255e2a6ed29f0f5d52b602394ac887f10fc21e920d00825372b67c6832d9b1dfc1f393d6ad970d8cb64c04304d50f4e19482c507a54c0e8f8929f26055b1e02196a0ad8b09541ba55c1ab820db2b61c6a905a51336120824505d91326264859309995b061f183e91c055afe12a82ecad7b095417a56bb87260e7c5ed56b98c9a09aab5bc71d0f195ad607584f09dc30fa477056b380b2029ab12c7732c4a5102b58c71f2cfd5abe2b987be978317a45e056ada52e34e2b55c50302815aa61ea92ac88ab162c22a56a780da0502b52c5072b955a8e1c99532ad431934136569f8d6e0bcab4ec65104d55a6e4098cfaa7cf4f9c49956998a4e13f2331c6490ea502161c28389066a198c04247db904e1f6ab4bc39f118e21a48d483852d2b1ca4194836ead27149c83bc6fd20ed5a4634185cf08421dbab47c0c106255a362e4873d289159f6b3e892cad1716848ce568990de0f3ab43c7792ab55a161f38b2ea89b1cd435d944cad070ecc207521f8a46487a979c18d25e55a0602e80aaa893144421094490be559fe3288754acfb4a7ca204dc1a52622942ea86bb1b8159ee28892acacf309041b5567787264d2ab3ac1b10eda01b433c82c0ace71724411567187ce5632b37d539274959b693d81d4acd74d143b4566983164d8ab33c3df07ae33a2a49d49309e1599618c8404a9831654a6053038f5a168c9815663875e1db2b30d3450f21597e344868f25c55976b2e87370e6a36bab2ecdb30e7a389ab2dc41b0a7e1622a03c58d02e2501a97dd2fb0585596615a8487009105560cc8154a97715cca5d5657833a01aaa48c45b292151462939450acab04fc3848310a0af4484895854920ad22f62b888bcaca7116c035562d814258b4b0f56518932124c3228444ac9f14d42e788c4ac9b26fc4e08024ac9705e4b24460b8e721cb419a80858faa182a041c0830002021290fc6fd29991dbe90f876e978307ac5e05649876e508ab23c37506d61c7c1a049e593ca279c0125645833a023c0ea5643814a0edc0e956418e6a49f2b1fc5d508424d7ab1ec5e7253e23042cd87acac77173ca9a5593852e564aaf2c2e92bc9578614595e0ac171734a96529583d64a52aaec0c12ab9546e0c6951aa953177ca5451d18e824742940c3b3250157d6121960aabe30a6caf854318b8e50c2af5c6a92bd557ce0cf95f4aa9f0d54af951dd85ae553a254c4170951225e20b88968f33193c3cc490983364772127c5ed121108e611c824e91d700d4475554b86d2552a2adc58b0ab558e63bf83db0f5958de19483d12b3b0b141794baf8bb22eba5e4c1671791245e27f84fd08be567227ac53d122d030e2e180c309e958d62c285750d261c2424c446380be120c2314f0b9e160dd2453c515099a229ca684819a5fe168c40c5633844a066c0ed92ab265958c624f95dcac5f45c41fc9152ac57455c1a4918e947b58ac51e8735148958b630d861313421a52b15c73d0e6e2b4ab14c52d09bd589e1da840eac4b24f49498790ac47041c27d562188321894309858d0aba4b440bc8754ac3b1e342e1561781ca01b409c49a18a5e5872473c9a12c2e239c85982951ed1587e20c841b0b1e125a0c2c52d030946ae2c7841908361a4c8d548dd91ba141c2888aaa91bb2ad42858aa8830b106420e8184914f229c46e561d8832106c050858f092558662939618ac37106420e85df0da213927ebcfdf1ff60b6c7eb5619883a106ca67561793423ddc85e828321b157a69f691cf2619579e06b809ca503095416144b3875e06b207dc0fb096613ea660c0d101a633023ccc55908851e4e3c985950f3149466b792ed1ad94856a7485f29e4f16542d192f89e334a04a344f1186ea1924785c36b0e3e1d4a378c6f70de218aa77bcaa7153654bc4ea4ee789ae4832755c5ed0bde0fd47554ee39a861cd46a34ee187c62d4a767c6b50c553b2e02a921491c308ec4704ec9a4a20cd275fc24505a618840124ebb90b20cd275bc71506693a5e7398e971d6d3aae7738f0a9d2f0b8c76e4e898fca) (ReplayFast.packedGroup 6 0x5e43214ea38daa0bd2321d2d72b123a8c32196de9d4716342ed9599085a02840b88493247a12bc97d49b190d626c45c481e117ea10fc51d88d723e214b40ca96728edf22f40e9849307161dba5f6d30f18fd26d6224850508f110fe751886b136a389439a85352b0e17644d88bf50bd2065421f852f0142163c44c86790ece283448d841f1182111c249443f9c4a1cd429a8e171c1a1084b1f854b141a0e2c1c9839d116a19e46d88d451182592404f846d058610fc1b48f92936b3a8c43585e9136a2fb463a8e15032a14d439a944b1476235c46d92d31182231ca3c8e0697db492451d8bed25a7235c8f881e1014250d25f6ca3b11ae47c49728beca493172c2f48c792ec21cd429780a10b1e2ef60ca8899177a1a4c8d2c39d185d2fb66eb94651ba126d675189b110d62fbc5c489b517e61cd4a32881923422fb45e688db2492231c9cc8bb480c7018c13d4fbba80e009248fd391271e383433c891e9d475cd44358ea3234a0e2c75283931b613a960f089b110d628ec46b88db23e2231c7528fbb0b1a027c96981daad23055c45c51a59d465cd443591a51b62559c6ec51a5936221ac51d88db118e3a942c691a49f7707841de969101424cc47dd93a0ad23585cb44cda9272234928d2ca3b11b249d446b91f103c222e4b488157013e4694969c18725a53a96b0b8bcc9d4726c44358ea31d4a2fd4b25839d1a893a96b9a8ea31476235c8f889b110d63a94b2592e5073a34ba752cbef17ba28ec46c81e10bd23a927ddc0e51f753a8eb9a81e110d617a4b44964b2d22385c6ec8d450ef24b9441288271d46231c29793911c195a460f08a3b11ae236c8f888c7032a4b94101876d1a5e039434193a32d215a264d8886b17de2fd45ee89b514763a64b445735936221acac38b891476236c4638e9318a6585e39b94c69d27592c0bc8c2f271e4e4433c891f18e526c64358e93136238aaa1cc39f10ed3a4e749852d1362062c435839f28724b946ec5439904e4bbca1c81b09d275cd44d8886b1d26385a9a1c5d926853a4e1cf85d903c204442f48dd90ef2585c97283e30a5e149c4128827105220b47068e1f24ea21c446388ab2722127ca07951d079e16942bf8e92ae6b26c4ac356a7ab320d9c96b53438d765d149a18796ac2f1de40f0818b0bd23a8c412880f2e81561e4358c7a936321ac4d896171c32561c0f0818b125e235c8f8820301ca236c977852d2d4e5182b0bc9b110d6585c6ed53778a424dda4d8d58703c224bc4d8818b11ae47c410180e52e7926c60d189b0ab0f21acac38c7cace75cd41015617a83659caac3c86b03465d7463149b193620e7cac34ea58ef24f74b448ea30eca1c4475255879476236c97788d723e2585a4d8c86b17124c8c2e5886b1712208c46d92ef118e062c4da85e9136231cc1cf941728c251a474c8c7900da19e4451858b088e14bc24c49b190d62e2463a9465073e26c24dad587136a28ec46b91f103c20f0c0519435832a50d49d0571d8e521582b44c8d924ea07842f487792e3a5472ac3c86b18c621acbae49b5871621acbaf89b52ec628ec46b88d911b6229446392ef2b0e5d940c5950b1c2a2a3454896891af55d965f7946517e5561e5f695871c155d8e63a976198f25194639575f86860efa4dac545071621acbaf83c3136228ec46d92ef11ae47c40f0838b2c2e0654b05940d04062fe41ea80e50df604e415683129363172c63a89b513622e24288818b1046235c46c88db2a62229446392ef2d11585e0f0818b2c2d5d7e1c58c7317da07840c5892f11ae236c8f892ef2c2f080cb0b81b0aebb07ac5c4975b87c64be2bacd4f32a3942aeba98924977b163c2e590ab26be54c40ab841f0a062ef2babd4b9127d5d5604f8142a5075104941972caea74b3c51d57518dbe51ea87ccc0702713f5e35b8fd705c20b9c87c56cd8e6a4f7297dc52b085a137a924c0a30d264becaac406580ca49229ddd3bb12794be62e592f8acdf172cb375691a5ca3742b44d4690e561cccadd53efa7de0f3aa9ad68911ad182e2e78535032a17a4341969127225b3443b891b123a112c95d929f23a60e143d695350efa182aba7c52d02855d3639a9398ae9710049d8d3b103f55d26aa187ac90d75ca41cc886aae8f02640ba81d290d749bc43557458bae035c0fd486b90d631bab93c5d12e131cd495c486ba61621aa905c52d09c121ae435972918d921aeb84834303d35ca451d88e3110e236c46388d7257647c41cc83dd032a21acb9391a707121db420182090e5607a402a865d05160cd49058272ae8719eca015741840606c407296a69d47176493a929303f61e5c25c84bf1d46231292fc80d24bd5cfe3a884390ac55cf6296813e9193232443a571d91ae2364949971cae77221c487476f883e1dbab9cc3350bfa094ab9bc31908015cd6072813eae671cd4b795731a5264fac3c9572f81a207ea95fd6ed104d012621a927b2a8a0122102d2bf0409503e282940eae5b174499d5589885a0284ac4572b8fa25812b70c4ab2dc15c26b84972926163142b94c3991a395c969528a3aa93b527446d486b832a0e1443592cf10565c92b84d7132e120e949378ca2ae4f5bcc48d892523e24b3cb92d1a72e47165c41157218ee249e2b8fc5cb2a615c261ee87372e115c762ea887b09721e5ab8dd2eb18dd490e2ae924325b1))) (q (ReplayFast.packedGroup 6 0x7628f4d1e905855e066c482551a9d5dfe2e59340aefb1a1c315577b8db62822a71c53f29c55de637c94e4aeef070416054dfa9be0daaa6ed4dd11ad5dd62878e08a7171b449c557738da214a426e57718a821d62bb7c0eb0a1e4822b3cc2472cf15db65af931316b55dae04791d8aed3041c2909767895613f2bb2c6db0f495d8e39e94c6aec313842718559294d5d7e3bc975d8b96224651d91cd0f2d201e4038890aeab171c2a557498a8615041a0489984ea595a0f4c89903d14c661d29318ae8f147c2715707814a4762b48c06d03b15a262948712acef0ea49fb54e5895653929a7c5eb269d10ee21d855cace70b9c3c956238956487aabdd59925ae055cabd5561aa5e379aa67c58300d5223644688f2a65f51a41cf8f938cf235ca654c4ab0a3a533229cc82923e222ac46b853909e1108e0758422953312ac12748778a4e533a305c45d120510fe22b8466836f10fc7c993630c162a6443b956100da027cb398a9b152e36c46a28683074e588c0db81c718f64cbc8f684af1951588e6a283a70d0631ecb11932f9c4a1cf49c4932f0ed1588e6a286830bbe163496d855d0e52107cb1184491c3e12ac654c5df19515276285949d2bb1588e3b491e308f521de54c93630c163e4c21f85e92626558404f96731c4a35140ca85350d060e7443b84470892387c29084ab2c4559ce9b19561087e2a647c996730f825d52b39c09f2ebe246c94f8c63259a1f0463f5561ae9e182aa64d67312792a669b195791531519e1db9746953310fc7c987c115323832305cf930c16519a9c0c6df061d182e7c994c90c164e04b3b8e14a703182ca6493811f2614442e4968d0be6235c95d95611bad182ea64938108ca182c9b18f930bd236ac6d785110b9214d40ca85f311ae236c46088c708925a246d6809f28a147568ea91a0ab131a0c1d3876ca9933e4c21f94c918ea1f04b058e1aa9934e047c985110b9217cc46c88db24ea231ca6495892d2210fc9b18a958b1a58ec54a5691aa5a31fab1dc729298d53267c9860b11ae47c49728d98a7033e4c9c09467ab1238b43058db1032a54ac6ec5381ab12519c7c9975d0c164e0254ac5dd15294e067c9975526c602842c78f9318fe314c63185c92ce24e04b8354679f262a66708960b18e52a56b4892d8916b1734a64460ba6c63e4c21f83432626519cac49749152a2a6470b8e251c5a22d404f8d4507d20e7430548b59f265d2463d81e12b1238b49b1843f2626389429a8e1728ce06541f497611a8a59240ab963b116a47c494f963d04161ebc223844901ca1b7c4818e1eae935624a338f932e925d7670d960b18e95d269b1843f26263e4c28885c90be6236c46393912ec659240ab975d260e5d22bb1cd492c1630babb0c1951f2617a4341839d10ee1124a288e1eaebf4e44617575d82ae31d49838c78a8cf4d8cabc9466aeab173441188d723e2582c9728ddca8cf5624a338f931c1a582c7085731833205bc0ea5467887e3e4c9b1958928ce31fa9c0c6790a0e4e0463b5467ae6217a46398c7518f6318c2e781eb0efe59c49668507127a31dcb278107093a519ab98d31318f14d8e9b197311f2610fc5fa87c117f24f3c5ee561382c2153a9b1d58903163e4c9b195892e623e4cb0993a6ae93582c714574187c6375a9b1d3631bb11dbe051876ea843508446d57358e521d72b98cf932b1231fca978c7aae534b642b1858b24195b8621d8562adbf1144a01567390e20f3ab1fc64b0889584e1f49612ab131f0421f55878e525bcaa59d29923720ffaa55c043030551e603682c08f3301143cc50778a06142c6498c9b095641daa1ac8d5108150960ab92c8a8271574a0992d89aeb4f5c3b685951ae94d4e96983fea677239448253378b1e05dc02452fba66a4b62969c87d110a4a7c9679748a49304e40a180e50a0613c27c9d7132e523e4a8dcc87f24ea4e327c9d30b18d93a4e958892e97db0a24b0a4bbd8786423a506c3bf211d26c61fc908491330e948dc476f8a56050a3aec5dd2849190e3a7935288cf041ca59443f90d610fc7158c7d0b9a208c46b91f125ca376a21fc43f1362190c39a85d10a6a21ac296876f08ce22643ae891b116a4e44a63933b1a8a36c40ab96488ebb06542f4929f11824c3c22384490eba38b244cc52d0e6a2fb23b7c43f0a5a26c432187350ba217a4050858f032a226433c87670ede24740ab94aa88cf119c21f886b1d25119e21f89b12b0e190c4358bbd18e614b439a85d10bd2065423386832eaa30ba233c5350ece283448d892511824b3c23385f29d4b1de499b4bbd887e14b44d8958710d6190c050858f0e6a17442f48bbc97db28eca2588d9083e5cc248fc1572611190e435843f1362190c63c81e11c4a28ec46d88c711ae47c429692d31c1606549c882031a86039404f813a8c8710fc43585e90a5a190c5f685d91d26247c7528db10e6e0e4c9ec8195298e38b448d891d25261e542cd88c1088e11243aec75d1c3d3a9648f843f0a5a2fb475297550779247e435843f0a5a190c5f68e930bb61634b25817925b21ca47c98d45123e2474949941d1bb13e4e394886b14764f7446d94b90d0634ba749c1e10a5a38340ca8a3b11ae47c4b394bed887e14b4321886b2b0e31cc5f68c53252e318a5f6c5cb1d26246c492929f259e2fb4aec8c77020e5b82321d59902ee) (q (ReplayFast.packedGroup 6 0x1774b3657e38336089495594672c92055c0b781f9004a077cbf158618f1e617e1fb87c8a4e70e64939585da3fe1582c2dc1a70ed5616670d88e3110e0ebc98a8df0b0af4c2c68255fd831a536244ac5cd03ce0344afe4239912a08e2adec0472b79615684a8588a493112424f9248b0a7027c09c45938a16164caee88a91156235c4a085f30b2a1eb2bdcc50f2f71164e2cf859325594fe639a93f8aab71764aad412b8b9a034418c812aa76f05849db536384624d8aa6ed4dd125d61463e787f701e1613e39a8910b09b040c99c927b0271612e1d795d2ae1f5d142d1970e99871764661574380e25d0ac24c5c11d91584e2e99612b08f0784ab558458ba605840fb58438a1a517ac20c5d7307f034cb81447f8b82086a0d9c1610b9a20442f941a788fe055c0d981ab0eca069ac1ec1e72ad560ee2ee85c2b07347c465f48bb8e6a22eac1bc09903b1359e6b3892e825704ac2f946cb83c2034c28486cab06b061c3b5838b03ad60ce04f81d8adf74bbcb7d583187aa46fa97cc1eb25f110c62df85af0a5610c426f4a0b8bbe1b6c50556c98ca25b22c17c3ad0d062692c16c5db085a1372c15c3f3021a1efc2de85c10a0216141115575874a55d2b20c5d12c81475e1db80a523ad60a66be82fd2b0520864108822948f47ec3548a46b04f24bc46d92ef2a35535608981aaa0ff609c83f48738ef21cdc1d2832b10e6165c9b44873879a5354439507fa0fe335ac13c7370e7a342a7d8cfb102263d32070d20101c1554623995eea0ff1cd466942dda0e241fc16e8fb0a3bb090c122830ea16b42d4aa891dd21f542d685d90cf05b642d246fc735283a237cb9654cd83de086a9f8d3f120bd42fea66834906a642faa66d0c1069a44fa9f8d3f122b51bbe37794cca75b0e3493751e98ba64eb25bbc2af2c112dd60e781bd0b112dce04c817504b647a25adc40d21092d3606b86bb200d2c1e5b98b0716ee2dd43e28b5a960f2d349668943259e2c1ac12c5112d0e4734ae54b07925e2c1ac11c6833043142c4d254db8b9a536a0eec77903b92dd65838b73125e2dd45bb973bae76238a5bac7c116e9607e4988400b0270e64973524d91d249325bacb7530262d32c0ed41d02ae0ca43948370b0371dccc0558198746057c1ef94b2b02f249cc0ac8873021604e5b99753aea660461cc9314b01f0b14178580d8b9624c4bf55753aea622120a4c779029113be0c684eeb0170e5c9735809875e4a62a51d4a30f7d601e1d792eab00b49d4ba251a38af615b48d158038d9a18aaa4ec4492939600693d9412a5fb141cae597ad11ad3b2610e92fd044526c684d89b1211d17ee2fd86071d92094a767c53f0a8216dc2dc8eceafff191422157fd897611c4213443d890e10f2bfdc4e90a315fe684d83c721015ce6423883310ba5ce2bd3d7a704d55fde36a84e0afeb01a413d80670b1149068fe825284a3490412857f39c1a143470f505ba0ea421413f907c86af0d5c82590d1069e42fa1abc35720b60d34834435786ae0d2c8a557f1822e3ec2bf7c015001a029abf6c71b0e460dca0b5c14502d55fae1cb9314a5970e5c96557e98b1e48f4012808f09255f9e0ca81eb0efe0cac99357e583da086abf1c19d044a03f410d53378142163c2ed842d2b3214ac99b849302e2518c91e4915828a152438a816b122a1d0a403c16b100e10aa0b4c14502d105360a681f0afc3171c2e485cd19195f7e0ca9446afbb1d0457457db8482090c1dc82baafb329ac56c8a43252e278abebc5d70bb238f2beac67913495f4e648850719315f461159578af9f1cdcb8f531b8456028498d5271a33604ae938812aadbf473c984444f889e5b7aaebc1db03ae016401e95d6af9b00fcbe5c64704d555be0cd82272add59b62c681772cd95f2638f833aaf8f066cac8420b83d606541f1820a8fbb175406987dd2a395b261b496c8af8b0134014811301015f0e0e580a6ab9f143cada48bfa712059c45f854d01393f1eae78fc6ad1f5a3c16941a78ad2069c23e536d8b1a4db2024c58b00915f0635882d2af7f452c868834522b5451e1959146af7b455cbddc37922915ee62fb92a12c715ede1d7876aab5b16342ed95ad25b55ed68d091cd28395ece1b2969caf63017415480acaf5f42e4863828b215d573ebd795cf05c6401abd7c2e905ca3f827e3d0cf1f8e573a211c8a923e2108abd6c5e50b9252f259fcb3f077d5eae2c2821aaed31bf4bb457a991ae4a7cb1c88db031a0f7cb7657a7801e002c19e861904f55e9617596a0840b0f740ca81e104095e8e4439314af43062ca8052b1a5ca4ac451d54dfa9be0dbabcfc3d525695e5e287820711ae5e5a5e8cbd1077d52460489490accf0f74b3356458b1e5912af9c1ed2be551162f394449cc3090c73054d9873e5362adfc14f2b7d4e161cf93848343067c0d0579d8b9623eabcdc4ad0d695e6694f9684a36f06548db57978a1e17dabcac6d509c95e4e28b85f6af231c4438584e0af1f14a4271475b8ca21d6a7e3c2e71f8d5e36323804304d95e2e13b82c0af13107420c84e4a97f1dcc3cb50299f3e047c8144f2783160fa4a968f270b2e46daa1bcc0702790826a5f8942840f22a48f880eb0412081c2b49436af0f1914389558b814a562abc2c39f07262f32951d2a30bed5c1e1db9706af0719b43b1577d8d1a5df2ac5c58f2b16) (ReplayFast.packedGroup 6 0x505e54d894b0a1e5344a0b94812b771f045515481ab6a23649499341146626dc20c941d2d9a1ca4a908a92a82f53444a5850f0832106c4c385f32902236c0368079118e29fc34984970b162a4c3e09417154553462e689b6a903261c4a5850f2b8617ca9d2c7830bda177ca71539381a24e4a965c561152542fe0d989b69d4b235cb5241b383662a4a732d0bf2f7d36261f183e513d1082610492cc9593515c65f4ac783d6079c4cc4ac5a8365a92561c3ed12111fae3bc85d92a3a4c243cb8031016e03743f58eb2956b179424f85d72ad6034c40b8e6510f52aae3bf877915c52a2e6c4981094b7078496393a4946f0584965494b92962b124ded5250e6a3a9448e494b92962a2c4de892f11c6221cc088a5a93b716342ae498b82ae613a4a5ca5b15922b1c4a589db25622b124a5c9bd15922b1ca408a3714b6252c4c583b50336089c6c78ac30e6a237ca0e8157126a24cc0eb92cf0ffe231c562858f29a25d543b3846f1555252e5648ac714b626f43bc9481073e06344a591c31589252e9b08ac3129610642088157158a478449787290e661cac46b88d911b6158c2b088a5118e4bbc2ed858b0eda2ad4add8aaa95932b1452d87c3159234842e689bcaa771ca4a90c58d3139520652d8393158a557c56387c329022b22a7dc2b72f9952069e689bca84f49d4c2354198b7216cc2c453d7812e050a8fec6990c761afc8fe95ec8dd707ec09486e983be525a300c6e90c021baa99ec5dd25a14bce2e685070be6601446c46c58d9e1b1248ac69912294b76318847324754ace15997b2a16305e4acc4f2f822a3cba0d6c18d073e54e40d64e99876a363a6cbd4410e6a52026c9c39d211d363e0bc933c9b0f17346c0c77f256526d693a951c8ad7112429a8421118215ac44d88ab136935b634193d69ac354841354cc79ebe0a248584c4d87da17bc08195772b2231342dd81ef0aea161cbfa86170ce20b4c1884c4d820655dc185831303de50625e3c2450486040c1f6830a944b0f9461f499f944a0024627852d133a267c3e38037187e601c9e48b8280e70f940394b6fa59a30fa039c07325992cde10d85bf25b928966258c4f187e31142e4877f07ca4ab42838511188e10fc6214a23831a601c1ef890f144322041cc8b6e90db04346bb4599860213e2140c281223100266cb8bc71b2600246638d6d07c6622a004cd931b2e2f1c0048d6107220634c464591a9b2236a039c86d2a7500266268d97178e00240398229006e0e5c2cc8d9280e731340048d97178e16446c9892f11ae238c94f888700e600dc1cb98a08b23364c6cb8bc70b2200dc1cb8c4d0b3324bc4718887314116462cc8c4d1b2624bc46b817b1b2e2f1c2e6892f11b6231c9778a211b02162c21a85910ac128866cb8bc70bc60d0c1cf85f5143e2c740308e98943f0634a34942728c116666268d97178e06346c794fb1b2501ce5128a212b926262004cd97178e364c2f18b37031a288c50f839f2b8e3604c528d8f270a162c6c385c92336145497988d711b226942f8953102ae2294039806f0e52158420f8c4d01a661040ac84c70b32128c00488c0b14b365c5e38d93073e0634a858c4caa2b107cc204d97b14a00dc6b68d932a2a468446b929f259a1f146cb58a59ada54546c991a13147605447158978d6e1392a8acd93312e2cdc6c78c4d1ada079ca8a8d87313f61f48cd55159b261734a8a8d812b32055c408892f1b256256069919b239e0272a8ad897166e364cbc988d924ea3134a8a8cc731262c74c4f9895006d628698a8d6cb13f066c6c985cd0b1a089c1dc8d6d284a075ac4ec1790ac162666b692cd1b2d5456a8a88d6b12f3134c4e8cc7032a364cc4b8d81313224bca2388db01ca231c9c898531639625ec4b97d1006d6276c4b97c7006d62661159898b1370e643b65899806e625e6268d93125e62564718887302235b2c49c8db3123231c9c8588f832a34641c4588da3ea3132c45d3a7189962260cd81030435621e3bf9812b10b0ebc9b048cb8e721cb44654cc18aea56424dac9b500da492245dc0d311752c3e6608b0eb1075514aa458818486090415e587f81a63fcac3ed1cf2ad54ca60ca9328a58b4b140d5536787224d9ac3dc73d15d161e61cb9877831a61d693492c5263d61ce3af833ab0e3438c14b90d2b0df06349cf586d90564b92c35c58d0bde066cab7966d2dae35f2a71c01f004607c4a7146cb8bae1b2a95bc3d7256d4ca61959328a3e701548f980f10ff220fa21cc43925c5245633084e901e61b9c46a87fa900f152431c8145122a1aec40358698b1a4b42c33d08105b6421291dc0392475619690e8912ab7b176cade4eb7828a3adac31c1a3078561860208d5ab0af615c6465859a43a2382c2bc0d5160d41bec2b90849f5b41bc7d782d71f5941be17182d920dd615e7da82d921015f8e23280a896df2dbcb764abf99262afcc2b5781925e353e6a788da957f324c55f8c0107ee38fcc2c892eadcf0ffc6c4c8811a9f4bbc9654b6f831a5b9a55fcc931a9e36fc55f8b6f1c7e24bc471888730c239046c49718a76735f44944d8986360c64bc095531b11353e71f937f07ae37c255fce3f125e238c44388d924ea17340cd8ac1157e0894c318dbf2fc6353c1d693b307fd618e1128e3f125e23648e9819b30c239045608abf26fe4e241ea8e3b2672))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6456887530e6a40f2103c4230366252c260855f040e22ec3e183e30d9522ee6c482078a1e22ec2e685f311ae081c4ec86cb274a56344f448bb958e50444cc46cb93b2279c40e96cd13b9157e4a584c10a1e06cc00986250046184c11387c5133624242d787c72c421d4c2af9627030628f49ee904915a6059c522455fac422aac4e089cd0b8e2752260c1b30f8a25b49dc89508847252c2118ac5138a1b2c4b444238846163c0d9894b098225444aa896903ce17bc9f188bb12d616bc3bc962125fa14d458344c18982108c2c781b30c4a184c2af89c513c6034c2f788bb0b5e4f8cb10875315b22b4439a8fc08abf108c2c78013003e252c24f81b30bca008c00d96a511b249d4c1e89990bde157c45d85af03be593cb2689212c4122ee85f85a787e224222afc77f0ef227343e189c88983252c0d98227158e26644f1987d2d49108e25b81b31296007c00d85310abe089c563810f084626644aa89d713c6034c28487dd1eb2279c49089dc8847127c20c94b10a1203ac2118f9f207e235c26080d3137223ec4e2455f896e14c44a58419003e006c2d388bb0402043c2af896912c2141c85448bb8b4e06cc4a585350f8e1f1455588bb12a225a40f392fc91772aac2a284b70bc2173c29a849f0bca14fc28488bb0bde58740ef85a525fa15344e28ad901a654722d3c4b70a6206cc4a593cb0b1a53443e387c52c422aac2d390bf158e266455a8954a9a3252c00f801b0402043c2af94b192a225a42e685072961157e284855ea7972b444e08b070a0e4f2a490c94b083216342ee855d02ae4f8c4aa850912414f8e0d985ef03361f0cb6b4921958e266449089e2917726644aa89d71176279a951cad50e6a2b8a558c735156146ae15a96ca93ff16b43df499b87da06ca23ed4d12e1106ce23e81b3129655c44ff84e707320f5c4cd8971301a4f8c3e089c8933746ac4d0899b12a2143c951971493ff271420c81e72ab256ec2e9899307320f5c8d589a113fe25a418d83fb10fe49d4ab581fb1576034429484e10daa2872addc1e7083210744c98ad107320f5c8d589a113fe25a418d83fb10fe49d4ab58abb0bb65dcc40e5559aae21064c3c955915a155c62c7858b2ae227141cc899330ee2b42ab8c0130046007c00d84e712e259341d783d7254d4f8e20c841b139a55c41ed8d750a5e4f8aad7c31b1acd55c64a897b913995566545981102ae2204a758560a66b08940cd9334a9b30894998c19b266153469a29524a903231cb79543987ae5d2aa0bc1e70832162cacc85610e5250744b5956b157949a6a799268a5a31764984854d126e4ae2942d28525a14cd61f99570a6230894ab852cb831a50e2942c74f02f942fe0cd96d6a01f4274850846f213d3f9e21098409787176494294be88fb06cc23e89b909ce2aba553c07b1f0922b620c896b27ba5b3439495a9160d11f64a581b308fa142cc5185f689cf628c497447d836611f455d88ad0a5a061456c89c509ce24cc4638419083a137c2ed973315a1139e2ec877908321074a0e87970e6a1adc2738ad093eb0fcc0818310929314b4bfb48ad957606cc4b488ad302221f4440929f118e58e457083990f822b6440e952515a122b64c98079115a2f0c44048adafd6264a40ec5db2c4111f64a581b31292252c25b853108fa19e44b488ad0a0a127ca0786df138a079c2eb80d30e2655ac35b881c88fb25a4282849f089227d4553847d113622a494f940f09e25ad4b1c86df01ca278c57083f31f0a0ac41894aa78a0a11244b4849f138a079c069956b102e22a4ad78fe693eb25a44e280d3201d25264a489ff129b60448f29390929327144a4930b13c525264e2827d129208944c988ad0a0a127c4a684490822503c27883af0bae079c1eb9811031a2a2c43e887f02b2057495d9275071207ec02a960d019a5ba24a4c505093e112445684f1129203942ba81870336264c1cc9311300e4c545688ae1110253641f985af043d2526282849f089213c4072822107e6621c57048adb02a22b20d9ca9b129625244af850f036627d4a688aa71aca261a553c94912be06cc4fa894b1536143ca6885f311b621949c18a7f118e236420c841b0b1e4e3c9cc8679092214a454389b70e52229493a841903ce4d44c2081570a924b2a4a4ca9b1296252485f94d1154d42fe285850714fe2a1c0c28aa327ba5b3439492d715252a9e1048aa693ab0f9495649498366252c4fa894914fe58b4297898707621f0453f841908362a8c2e596cd1526162c249806d27ba491c410494993ea142c3e08aa3312656d20d9c94b282e257c0d9898715361064aac8a7f0a16275446b8949253e4b3455349d5a9a217ca4a4c4192ab229fc285894913aa066c04f88d9252656ec2e589b726825074519873511122a4a4a4d41b0bed06cea0b895f1296520454d84192ab229fc28581b3150e1064aac8a7f0a1642fc2e484192ab229fc28589490bba26dc0f393ed2bd2236451992750e9e4cd42b149498a8a25242088aa3136e570e2e4850b2b6a2364949934111b64bbc45288d70ef219fc33d81e727ba4bf43b2872b0ace1f620d9c419083a14b44db81b30bb6137aa40d41712be1064aac8a7f12960e7ca408a87030a26dc55185d930422a6aa40d4810b922a6aa40c505073e269454d537d8f2a4a4c9be5417a82e2a9c4db93b91535) (q (ReplayFast.packedGroup 6 0xfcc37f810d30561ecca5149478dfe066c1f9810d3056088c30dc583287d07de36a852d12921c4caed813c81df02d407792f4819f174c067816503ed164618a8d6688230edcc1941b38e521cd4a908b06834b06cc56c418588321ca439b8735134e54844e04071830a06940388a7b2a5e29aa0d2c7c5030a01c452a930b135d01c60c2807114d504be009801b0152261c54389b712be4a2c53f407192aa17bc0c286250c3601c4097819b034a295c2c7965b0f8a1d8a0d2c12f030a252cbe3956f07da256c0728909135e16bc0ef85cd1046235c46c88a924ea58c4aee8a590b3e07ec0d280d114e65decbc4412f830a252c097898314ae142c208818d2b8e256cabb9591135e16bc2ba859127d910460c28411130522b61ae835f0ac52086068900a8fb30584488412f830a260c097841194c622b40c28a632342236c97784ef130504be4c184190b1626bc49788db118e4bbc4b54071830a252c20c841b14aa04bc4c183af00e2104403687d91046236c4108a630b16125c33c941e904306144c187d91046236c9779305135d1f662e689ae882326bc1d784190b9a24bc41088db02ae05844638a630b165c743b5407194ae29544c189a10a1617dc46d88c72de626bc2e6850b130617dc46c91d3132e11cc9db8a6311b64bbc20c872900e2158c0c4c15709dd01c62e6850b0bee23648e98473276e298c03880750cfe19ec46d92ef118e4a4c45288d711520ebc4a384110bba176c5398a5926321cac9e9849f2c62131c3ec86b9016a0624a0149a18a1650842fb49978a165712097c955030a29544d7892f11c6221c0978a09132e295c1cc8405063226844ad4997830a26bc52a812f1412252c4cb8a7b125e236493a85cd0336142c1f9899b12b604ac06880e527b607ea4cdc19b262104be0c28a550732061452a89af125e236c46396f3030a29544d7892f11b6231c3b68729083204bc5158737269629cc53185dd30d104be49788e30756236c46384190c4a54845319525025e29ca4cbc383135d04be09789ef076e0954ae0412f8cf2106420d868314ae52a42c7961f0922268452c806d0a06256c18d812e932b520446d498d8aea3b224c4c77329c125b65588aac92d746a492384ee92c7161c7644955830a2742490c39907be4d4a48cc2a105363d6a46ed40f11523a9245dc1572d2122b60b089ae8d970e5ca85456b8b9254b22afc54920cd13061948386884717349b7420782ae1ca496841b38e6a2b420d2c5d90832107494998970f2d06160c281a5138a06cc55d81e71326106420e961b15b24af456885db09be1c3cbc441b3834a081c4b489c503ce06144c981b31296179425b849f0bae034c284856b08462b643e1855f15c22b443bf85352a0a6112211c0d3093e179421184c08ad725a44c98013003602a42988aaf00f23ce2211c77f0bae079ca8e88171cde21ea103c1a5138a079c0c289930366252c2f2820715b21de42ec92bd15a2108c4f1891915c20f8c72e88250ad62aec24f88c507de3c122b5c419083a22b2211c1e715b217643bc85e5083208a421187c515c2510449e9275252622eca8e87971576130c24f8ea11189108e1f284c0840f06cc0c281a50f862b8410389e307ca08a44c989c50026008c211817f15a205841f69046884733042114207834a06cc0c289930f862b849b289c4834b06140d9894b040e15ac3e381a5132a17340f384192d9a4f7451d898d0e52236493a86cb03f226240ab95a8834b069449748ad8bb658a20d2c8d90b9a22ec0d28507115922ee20c841d0a5a482c26f86b70bb64a4c93a81e703f20584ab48ad2834b173446c9275261a4a4c46b85e50832188400f8abd146a1de49ee96cd2a3a4c2439487971572055c2b086b70b162aa422485f513ee0184b5e82d314260b9c7eb82e11da2069446048ad8b9a236493a81e703f6235c0f388ad2f5a1f1455548ad88323c3478984c30e1e3c6a365d29324ea17340f387792a3a4bf43cb84c31e1915ae10385cd03ce06cc4a584190ad61b2c4b587792d9a28ec58388d924ea4a4ca8e93090f2e055c456941712c614c446e84c31e564bf2365c5cd0f8634844b6456b840e06140d9894b0d9625542b58997131a5b3445d456b8b9a143c2f988d923a6106420e88950ad61f1c490919f0fba2854bca8ab88ad717342f988d924ea079c2b585df0f862b0456a80d3308915ae2e685f311b2474c2b587c5254525562e6850f0be6236493a84190f8e24849ee87dd26121ca40ab85630bb61f1456049218f8a2b8a45dc7c313291b2e9dc82068ad7584c9ee8ad28abf162c211c5dd0832004c01192850ab9081e0d982070b961f1c4e44207836634843e289cc830b06cc4a582071342108c2af89b90a161f144e681852ce25f1c4cc41858b92172c4dd81851391157e21182070366252c3e2855f0b9a26842b589e915664b9428594568ad717343bf93cf13ae142c6c492ac8abf06ccbe38206884706cc103894b138a108c260c7c515c1108ebe389e3032a0f8c4d08aaf045617942118abb0ad62b4426095672626290a260c9e308322b64bec953b2a31108e0c2881d15b2365c56842078366108c10382270f8a0fb448485af15c22714011862930d60f945688d970f8e2b62211c20708462aec4b4894b003e006c08789e301d613044868ae08983189430993a5103a) (ReplayFast.packedGroup 6 0x181c78794ad23fe12dc17980dd09ae18260918f148c0f1c54209863d0fae23a432b892a8bfb0b1c1e385fb9e0e0c1479145198d3e584432c884d11aa1b92183c3071d690c3e1458ebc860f0b1c1e383cb1dea3a1c7838145060e101c74e43079d8e00c416c80b7058a0c1c36f9611108e1f445f68e5b1d3a00fc15981cb0a320c3a183cf0704820b142a0853f1e460b2c13082f30d4606a43158f170cae0a2c3dd80b707ea0c241008e7f022a47ca165cf231e0e0b6405b823d006e1eec1fa8309040239fc08a805507fe03c443e87f7253e1f3c3d88a26858f0b6405b82c705963ad477a83651d0e1fec79242cb85b202dc1a180330596051474342cb8bf65ce416542c785b202dc162823d068616ec2db853f0a8617f4163882f0d2e20b401881450d7a0cd4304860706f20ddc16588470f9e012c76382430ce20c1c13d80c9060a009412d8eb8905b17f41bc83771d060c1474542c790860b1a2fec5fd1e451fee37786bd8faa212416345fd85b202dcb0888471086213c1cc87fb0bfa3a1a34bc0330526092a2fec85d10660b6405b823d068600c40a2833506f20ddc2fe860904a61f3c02586bd04fa1a5a35ed2330d7a39e475683031d711fee16c80b72c22210c42783991e2e1b9e150831e8d7b1a5c1558ec68d2f582476346658606032232fc3791d8d181601f82b32f85180ea56978f101117e690e8bec8a372fb414492308a3304c4b5942e9856a5f2a172c53d0a8652aa16fc0412c7d0a1631a82850cba1a120d4c66503510b5e32c924c8353150429f86412739051e0268119010103d636282f081673a1c0d48e5a80a71c44385870705aa0b9405980531fd644f489b902b016a045c27480f522663f1c72a91ff1ef209f4155804d1ace436a07ac7070e161c4417280b300a60b5420f979101ea39547e340f59fd644dc25e902b227a13a408b813d1ef22da423891df16c5014e0598711224602cc38582e5204a02cc383870b22520b5416b80531f960bdc7ea82df1f8a191c72a82ab23fe09a47998fe5004e046c457405389d21a6433c83d505aa0b8417484bf016a045c07a87f70fea1fec34b88e5112e22cc46a893d127e146c28c86e70c0221942f185f90c06181432f86bd0b961dcc41688a3118a014c0a387cf006a00a423d482d9d820bdc76840f5822e02d425f84e901e603d4000804d00ae014c41c882d120a242c3f688b101b6146c497983911ad20b630085e9118622844168943291120e67588e551cad1a5e34c87f50ff6239446a86e70c0217e4a2086bc85af13a434c86610d2e1b9c483888f05ae045c48a42d784fa0b547e386471caa47fc1348f331fca009c55640b38e0e1c2c38882e505aa0b5c17b883901663f1c38890031f361c1c804811d1caa191c34c8d7904fa47fc13480271b120a2479a4d899e623f3c457c4bb115d35e62748fcd0d2f1984b0694350dcd02ce16a901120263f4c7d0811d09d2015433086971caa3cf40598bec8d2f198402a82d51f9209fcb0680b3907e21043fc88d501e61b9c059869705a520e616b870b05ca0b541738fc705ee1c4438587070c8e395441c804304d246148768f89231a40ec13e811d009e35e4b0648399caa191c17b87110e161c1c6c4826904fa0ad473b8029023e3a940268ea120d6465c879916b2c1a06a441c4ea5a066408480b90430352013c5f68839907201fa750d18d009a02d408f84e901e61fdc3e887e517da2ac482781a921c939de7c28f951ed63d2408e80b51cdf01542748d679ace58326c4c7111caa04f417b870b0e0e011cbc88d891f0a3e547c88f49023a12f42748b6923f613f26c4cd89051243b26c4c047230a047c592919521e241045f6804f1af302d42748d67907e1fe40794b2588e212f4592869316c50b5e383870b05ca0b5418782d70cd6191c1558d7904d10b9617e82db85ca359c80382db1fb1359e17282e705b2441a172d1271fc20b8487d42d785ae0b8c17382d9216d0b5e1728fc905ae3f6a172c2db05ca3f0a660cabf1c352b563c987970e6a175471c4a05918e2812562cff9158a3fea564d3f12a9e412c1a99068958f558c70c4ac589763fda560c69f2c2a483c164491580aa2452457caad08e2223c45797fa922b02d448a42dd9f5a0b7255ed2a128f510a62398428957318bc32c88f728fa1a1255ac3e32fcd1f7628a87dc956717449af4ab1805239da557c5c929dd22660468898955b18e4bfe463f8b925122215c63f08551bbe1a78eb6896312c43774aab8c7a48ea539c03f2f6129662e697d690d71e3c4354a57807e4aca359c0c70d652916b0c8070810b15a40424a43831a5a5a51ec5dd2ec128d62ea944c942b0ae4b2c48a78b92229a509c0a32b4d10ae01d842a94135df4294871309ba10bc37849f7857a072c15f49efaa124b924f4c5cd1591279e28a927093bb0784b9749d98336575499c49d7856a5eca4eac04306c6099221dc5db08750a3614689d5237a0a8414f8f6893ab0a347b290d30546438a146c28d13aa0a241458f7e93ab0a347b7829122310a36143828f051a3dda140c9d505025ebc143828f217927564ea987105260a6c86c49d5a15e42b415090b2850309fc142828084cf099c132860f001a0b4a4e8cfa71f560d247d249a1971a2f849e68c00932f143c44a45e18ac217824adc1030625255637f982a9297))) (q (ReplayFast.packedGroup 6 0x339a187c30f065e17ec9bf87830ee24a5470045ffa52a37f22fec7b7213517ee3c1937f1a1d121e1df82ca880f1edc8a7432f87e61e2419d92b70f120cec203830f0f06121c1128e0116a2173419781cf03860e342e687830b5a251c6fb850f269654c4a418dfc865f1e0c1c68a7114da44fc19789470df637dc8ac91130a1e54c418c962f134a1ca438792252c55121e1fb85c11d920c3c3c18be902be29c453687890676101c100819f0426121c29fc38d205a44fc82f832d02fa009c01e8ff31efa02d4089804d30a1121e1fb83be880f0fdc2e0838d07e608740cd8a0c861f1e0c3c48c6f06760f5c1959145061e0fcc61243c990de21f2187c78318de0cac1eb877103d60f34c36887485970cac89f42538c76490436042498ef2079c46483ce83e70dd43cf8f1080670c3c1298343049200cc1e4824b106221440f9870f0c120c820f9c30f07920b2c0f98f1d080e121c262c4c31e1d101e29e8487096e12fc2038f14890f579434c8f2283e73c74187825304920bd41a180330792092c4188851106e240416581f31da614cc1a1863b163a14f47918f171cfe1a642fd95932bca3c3c23284b728ba131221ec1cb015d101e322843c8793092475a425384a609260f98ed30792092416a84070c0d09261e4830f03e63b4c58e82eb1e3a07cc769830f07922c7417585a904920b2c1a185b9090e0d641b287a51d0e3c947918ef11e2e1c5411f86990c6e00c429e86590a7e1cd44fc866f10163a740b5840d30c514fe5009224890f0c3c1e48b1d04c2092429f853d0a82121a29fc53f1de9151e2e395308a7f16a42dc81f31da60c3c1e48b1d05d61e941af878f059609242db853d1e463a1c78b8ef1157223dc11f846511fa202444784e51e1e23ac20984c30a8e11bc91287170f8e1f046a68d41157e0fe495644878ea6121a1e4c5fd04b60c3c16581f31da6091429f85430792030401280590b6e14f42d486030bfd0f262fe860704b60974124830f059607cc76982450a8214fc2a185770af215ec1e486711dea0a9c33b806b0c560b44012467185520acc7818e7d1dfe3b1432c865f822a3b2a1e4c25b04ba092416581f31da609142a0853f0a8615dc2bc857b0ada0e2c1e481d9011a0aa4012867705a218aa1e4c38b0bfa181c12a824903e63b4c29e8399006e1c64207865f05520f24763465f85ee0b02303c2e71e3917f612e8249059607cc76985410a7a15dc2bc85a50cee0a9c2fe879f0ea517f612484879e2e3bd43b28f24880f193420342498b5217f42db848709ca0c3c165853d0ce20adc72a82d51e3a3a1c7918f0f0c7217ec01884c311fa181c6a5888f02c215242138e9d176e3c94124846503963bc477a8e5f0cd6197a338c5fd090e0c3c16585fe8ccb18e42fd46079866095462245ff9e3a396c7438f231e1e0b9c08f80290c72130c2fd88fd11fe223c3f287f111d60374071800502c201fa2fec64703e63b4c2d282eb0d12101e134800d2d850c3e0f98ed304fa101c14485ff061e0bac2fe430f8bfe101c385830e8bff101c13f8eb5080e0a2c143823b05963a1c77a8f1d1e463c5c1ac83650d3219842438ef11e4a3c3c38a86370a92104c466889311d517f6ad08e5a880f101c76345fb8d32130c3604407880e17ec3358eb5052e3c5a2fdc40704fa09ec02e8eb5052a396a203c27d080e3b0c72d85fb03e63b4c20385a51d0e0a7c15180311e3a3c9477a8f1706b20be42438ef11cfe3c3c11f8145016a013420985490f96222c47545fb86ca396c14f8ef4890f16dc29e85a9295a202424384e28b4b09142a0853f0d52193431544078cd6101c1518f16880f396c306827d03e63b4c122853f0a8600fc02e8e8f04d10b2e0f98ed306020b2a187c27f061d0f2e14596028597101c01982cb07963ad416a834304fe092c41888511cfe14ce08a8320879707cc1e58ed2859707cc76983cb080e00cc1658ef50a6609fc75a4533868614f475a8e7f00aa045405a82e304962c74417883514721fcc3f8803701e249bc91a440783e63b4c17f840706b207cc76982fb1de23c1c1bf8ec6880f0b2c77a43cb85f63b1a165c1f31da60bec0f98ed305fe0b2a1e4ce7f058e3c5a183c28705423b32165cec706f63c1a163c1152bc1094e1718eb4806700cc0188e8084930d7c79241f383e65d2477841f39d0e0c1c01982d9016e08f41a1814503e65844423884b1066092c129827d052e09fc2ff87d700963b1cb048f1683e717ec18382c70bfa3c8c1e383cb03e6092477c83091cf90926019814504920b1476382ed1e0e3a7420382ca83e707cc13f8ec683e700cc1e483cb05b202dc1a185332bee211441788351062394442187f110a20b2491a92330d4207ccbd185a48bf70c1c124832907160daa183ceb5058e0f1c30385fb060d195e10b8230860f197c183463d91320092303c3070cbe02dc16c961110961b7c16383c70c0e098412f863d0cd60b1478b82f3054215fc091870f1e2918f612080b7058a08f42dd85b70a8214fc29e85430c563b3c364963f1d0e3c1c7878031028a104c3eb804b0cca0092303c60705b22c74150829f1e2e395472d46078556095415491a305b202dcb088843109e0e6429e87190dce3a9a183c2d9016e0c1c75a85fd0d3e5844423884b1dea1fc416c80b7058a08f429e8365054e3a1c7928031028a) (q (ReplayFast.packedGroup 6 0x46ba3ead80d195e172c69087c51975015e02b8c2d03c24bb469e930b0f8a34ba3e9cd7b073e51a40ac9461009a1f4c3eb87d5107e0cc637788e1070d015e3c78201256230dc02b8776829305e40a44057a61635142ec89fb13fa0f8c02b8d51066224ec5dc817913de1ca497280bd104a0ca432dc87103b90cc64fe89fb261635142ec83e303d61de40ca815713de1ca439587330cb6246c4068817125a1e5c9728825104e21c443481dd079e0ca4198869d017a2ee41cf946128d20574a8e8389016e013c350c65d2805196e8f8886f1cba07745dc8149865202f61da836e80af17641f181eb0ef206542f485350e6a237ca0e937d029205940ad892d126a0ccc8f8886f178223043ff820b079e1a8405e80570cb6152c319940290171b04480880a8eef20c43bb8d2a906320c42d38d3b2ace32e2418ccab1a5a4ac469147779aaa5ab465b413b8b7e16bc290810509be010409d412b8b9a5cbcb9b812b03be20c234dc7770d361e5a418c0e5285920b646c919a896717642594189a5de062452143fba7620fea340c6812e5d20461db836e8ff7173440891a08fe730d469b84e71aa11fc61db983687b30f64ae847cb8bb250ea3dac86525de526c23c471786be5a7238ac639006a109a373c6e7023a049479f46e79e9a046c80c46bd873e0e645da46a38c6a0a748cc469f85221a7a16fc6db05bd1a7e01496ee8d2f0cdc39346718bb64d3a322c3932db515360f385d92e2e5072243d7f9211911de121824506190cbe984881b25de13ba05cc7c501710606b35941c82c70034a3a40b982c6121c32281e70172060423b854d0b1a0cbc46c86968a9b1e0c3b8869e88ef1e243c181e70bb21dc42d686710d3d06060b184870c8a079c2ec80b90ee20604351854c830302e40b184870c8a079c5e692bd1b5e28bc51987b50bb216f43b885ad1b621a5c93c88d911b61ca493a9293065e231c43292ef26121e5c2b8858b02ae1adc6d485630bea107c692965f08ee08dc59e90a10eca060223bca2d146221dc6d687130a16112429684772b8636aa351c15f26aa2fd234fd65d0d3e4f746d8469f95d24d547124697947636c2338c53f02ae15360fc854d126e4d02322c48701721dc43e28d9926aa376231dc45916e9058e243816318a231b42d3c7372156531a0b1c5a718ba058c95884868b4f058c94b848682c7170431d81630b4e121c60a95631845058e0b18487170a558c5c9463b890e02e46318c532ac631ea2ffc3910595058e3e28163017231ea0b1c4870172058c631956318a5060603c851730b5058e24385ff18a2058c2e585ad031a0e7c1f88c15030208a451d8afb11b6371cafe858b18a90fc60f5975a83030e7c0c681a302c61e243c185c10b5a0fc40c0821d0e5215d49218157269117fe24387372e4106062e085ad043a560c2ba95aa82c7068c24387890f0606043ab833b17a217fc39b83a902c6450c1958c6a8bff121c3b88c5b073e1cd48f041638752058c39e9062890f1e0c24380b90f8a31f22fed5671849121e2e084870bfe169c2ff83f30bfa02e43c18ddb0bfe0cac3c4833b090e066c2e085ad043a18ec1c981c3227d17fe2ff85fd0f061dc432245ff8f0617fc05c87c519e917fe24385fd29e61e243c187710b5a078445c91e902ae14fc2ff44878ce217f405c87c50f06376c3c4833b0722121a338c0b90f061f145fb46459c024a54687463b8a7e389c0b387572cba41a2301c00f015517f63c180b90f8a36ca23ec5cd11f5101e1cb821387ae574a05cc7830172084c6e58783042602e462f84e71b4902e63019753017217f42e087b72812084c62e85d903ce0f5c1cc981108fa101c43f8dc5039e0cba301c5c10172252c03885fd03361edca0482250b5a084c3c487830ee228a46288da31676367c2ec95cf11b24a4c3ca87351b4214fc0f4c17702e246fa05cc213061e1edc10983f71e123c1484d8233022207a405c931d19a902e63b881e10bb249bc10286d724ca0e544129275252623140fd8797017212e401882e7244107a61098c5d03d230522fec399042616b43b885c10bfa180c5c295d317ad180e10985ad0ee217042fe860307ee60340c6926b18ba3354c3a81e707e63b246e293150aea0cbc43f460398a22f2cc258da28bfb0fdc1ea83dd07ae31446658bcb1b4617641cb818d1d9224bca858575033e23646d095032b550c3e1eb83dd1995084e2fe8213061e1e0c3c487710b5a0e9439b83ff10fe4a4c99f85d10bb2101c31d81c3039e490c301463b87ee084c1d283bf080d182699681d48bfb084c2fe4603a4f2327229fc58d2485084e1ea878906764adc304860307ba1e2419d83d50f060fdc2e085ad0c76084c11191b1033656ac92183bf071a44fc11f81570ab214fc209915084270e3430186090c7619143c4833b07aa1e0c1fb85c10b5a084c34b826f0ce2490c0e18ec88d2f0e3430186090c76191410983d50f060fdc3c485c10b5a17b43d9965b0426490c76481c302e205dc86e82431af919161ea85c1043a066c3224671a27e0dfc86e464587ee283231dc3dd061e1dc49aa8ce48c13182418746038b820fdc18783dd0c0618263b8860918da4744635460990324d546fd46038aea0f542c68ec9173e4c8c67245fb8e6e456a197c5d90ee216b493a929303f21aac3ca430f865e1e0c18783dd07ae) (ReplayFast.packedGroup 6 0xb14504491f923e0dba6a6c4e717e532ce9dc8cb29a970414bbc4cb39b924d9c6044a638b9a208c46b91f1253e4b94ac24431886231aa52fd713184110c621883c514c6297c6a58dff1a9a375c497839911ae236446d88e323e249d446388870dae1db46718679033634a48e287c1160e37f4659812b0b4e35a42028da10daa0c6c69b8255076e0af4161827501325bfc4944d4d9a961f146ff4d4baa5e338c69389211bad34b6969890e9a5314b49e44d27844e0fb43e38dfd0b4e589c6d04cb38a2e143c6f08a991be532363619802976f0c64b8c4bb59a1a4abc6854bb18a5a1c4a530c94924363a8a52ec50100e12826949969f0f2d25e629496f692630c5c1ce91128d931b24458c2cf05e510c61e2893111622f942188dfd18d6375c2e5818d125e0e5cc0d88d911b6238c93795d31bfe49d494992ef110e338c1ea81b1080a01b463589791d92077c0fd811f12ea2c1a4bcc6fb14c6297c2c387bf12ea16b43b885bd0f161e24583879726421adc5048de092eb040c4b9443197ca0d0c1fb8dfd18d6063449788d711b64aec46392ef14ba338c1f684311a6e28e44ba8d7b073e13bc395967502b209bc4bc914e92eb24bc46d92ef14ba338c2188d37125e235c94f87730f5628e41f688db25de231c5318a5f28d251844ba867900da2c1c16182290206096c8ed443187da06345318a5f073661bc0d88b0700fa08a4abb81031bc210c48ed4a5d925e236c97788c711b249d446b92bb031a172c5308a5d03c2511c277815d0fa602d40fd4903925e236c4638902940f0e7cb3a4a0382ba1f4a4f5c2292d0525e61c383eb066a217443c4975925e236c977986f2a36063446388d7257635ec1cf946909de571c39587332cea1964342815904de23c475d838692631f1c49843a187be0e5c1d0493197ca375c31a87c11bfd18d61cb863490b71dec144885b2c2918d61ef83ff0c6a602a481cd7b073e51a43948f92916331ac5f298271b411bd6068809c8c8337f46358be5198636821e2c3c51c7638e464693b91bd50e861d084030c6b16544984623a5e261ba27ec39f211d0f163e28e151c720f14646445d80fa1a0c92a442b82be06341eb91ad29ce53b2109c38d04250f162738dea87770f7c95743a3a4d64afa1d0d29d072e281a19fc1e70ef24d0a128c3ed267108e6aa2949e842b08e421540198a4e041449b8cb300320854320833f04a20e845ea8d4c8743185412286231a960bb4381879f29ca1b72128c527020a24dc10a833f04a24f146598229077d0cfe120833e84a3085408293c5126e149c1288243067f2f5409e4251857a0aec33c806d17aa49544bc4215803232cc9e283c50dfa149c082864104520eec49b94e52b364de4481821500d211741d083a3067e27ac5db8bb1072e245c8629169206243848b680270c6a094219fc3bb159234a419f96da8743149c08289030ae213f42db93790bde0e82320c8970279117622e96b88c171bd4305445d807e46ea1e2d3c51966006411481050e161c0c481845f08ba0eec13d83a31a4a2ed46178d451a5255f21d1c281051a00fcb5c43a18c8222c200cccb3278a34b41d18d4d0452225ca7d8fc705ea1bf40828019163a00dc1d094fb126e149ca72959b09fa4de4481891707aa16ac2b8845d1cbe49ec1e28ac91a4e357a00cc019002202b438396e4874734b46598229278a041449b8d4d112e2f54a7d82b91f8e0bd41238a0312ea00dc1d196da9a9b0414293813c94072f547e382f51405352e123824106ad34b629396f89a530e341c88bb49a4f0ffc44292cf2fc24a9c2f98db70a2236ea691c4bf158932d682a911d069e4432659c6fd1963041429384fd120616fcbd54caba1a244ac171900a97a316340e39800976f34ac69385111a511d8e38d876296d33aa41854b6384560ee4a114afb80e224dc2f5810529c52ae61458ab895d3013c32e957e957348bcb014aad8ae215cc33b4937883a24da538c2d9220929b61558a338cd6018a518c6f1061928b63fc885489f3106c20e84f900e1289e8898ff305ce455a506c41b083a01c429394a094035b0467289fb87ca34424fccc411b2927a6a978b7e92f7030409f493b848a1bc249bc41b11d601c2378c6fd00e21bc2495c5e52de1245628889e8921744ac80582d92215241e483828b05123cea483cf3105463f42482c905203e0a8c7a0490585160a247a348ff9e663f2c1488fe891f73b7476a82d91ce523de29e983a91d7149c27d4021802200840c148d59afa476a461c58d11852326082969891871774a0a9883267922e62ee8562915f173445748b38f0a502cbe048b1aa821a52024c5dd009122bea4681fa914300344bd4897838200f40be487785ce3b5a43ac1eb27de4b92426c03f04c9212603082c2908b049408c9028907b0f946cb48398c1a51c241bc365219520d60ab9694886f01e46584361886e126a1a9c7890e361efa1a8c5df2ec90d168a790c9068a0d4c1a8917906c241921a2d14f21920d148a2483186860ed403080ae8fff08ac04981d28faf0674bb547d58faa0a6414f90bc8fab446414a90c68eef18dc41e40bd87264f6202bc057196e32b460881e70b961de43c787d517321ddcb6684e714764f7465a8caf11ae2364394858d02f221bc93a9293017a4b6ca8e87971966035c35b963716390f261eb92a90792)))) (q (q (ReplayFast.packedGroup 6 0xf4417087ea8d9706343654893872e5b9a3f9c1dd303a4c22320c47528c110c637c8527020a566a19ac6d50e25033619a80cd086224bc47188870c82243c6044641866a0334218892f11b64bbc1288dc72a365ea46ff4431956e301219ac0cd04a22fcc7128dc71bad03361288a630f822aac0668397031a2a34218892f09ce35eca8091c311ae236446d88e30c8237f43958159257649d4452891f118e4bbc4438d692cc65184202867900da32c43f98255057e09bc1c3833510c22164449884f25ba0c84ab580d32d152a365658acf1bf61a8472440cd831a09445468a911c4a389c6eb839f086217346bd87dd0ef228ec8e1872b0e662c1c46c88db02ba056408192752526231c977951d0f2e51a4a3080cd0d7201b409e852f2e86382a531ca6304a22aac1d18c5a955730146a68be494c72aac58382511c4a33c42188a6323352aae5558251046206dc5d38c5b9a12101c6714c2186364212566c16f21f1244e0f394388e870ccc3188912874707841d143ddb0ca1d0a1d1c397031a4eb48d383dd07452ade6fd98071c95244e3a1985912252aae128936319e11a860c685d9075e079c3bc931507ae2a2c993887d10fe22040ae815906664aec43792752526231c9778389079e5474a0e879728d2518402780b70e661a74350474d91262aaa2b2c11f28c109462b28acd0aca09446698c2118d6089c3a683c50baa1de464e956318b60ed43e28ca1156e4ab428a8511160e4cc46414cd38aca31ac2b28cd3193a1d341e285c92782350a669c56518d6159464f8e150f8a3282658c2a3271d298ea1388d8936b06740ed45658aca09445318d271bf515963e3856504a2298c3e2874d078a26d4be38b068fff05d43ff49b581a6466c9dc88d9136a39322b2c74d078a09442eb8a6303ce1f146db97c72ade043458380e51c92392c72185e707ca127ca20893d1282231445585652d89196e32d893c94c71f1c6588a6319c637f43e292ed1bfd298e53187a70e9a0f1467c8cd3160e034ca8e881724ea5e6446c919b1a11334e53187a719f232c46694cf99a163922669c25104561dfc3a683c50bae354c9e797d119f21444ada92ad11b20f5494996272efe334a6a9c77f0bae34241f39685127a21c494983cf2d0e1e5c162969f1b19298e3e28a631c9532ce9778fbe996307840f38ce2992b041c8fd831093cf034c4f34ad58e1e0bd2568c40d1fe5247e94992752e1d094648f82510f8e37f248fc251123e2b363e38c9e923f247c12887c50f8e4ee472649bf83ce5d1248fc2510f8e3922128c91f04a21f146a9491f84a21e3c48f86410f8a32ca48fc2510e9a0f142ea891f17ca24bc46c88db2526231c97787c51bfe1dccaad8d6928d25184a8f867900da338c9408d37155e17d45838de10452360a48fc2510e9a0f143ee8b070f8a298c114877903ce178c1e285d5125e236493a92932a3a1e5c25c8e9b11890cfe37c8cb084a31d341e28acd15a232746028dfb03ce1de43e28e4b28fe26fc6e2833f259a0f946c6893d24ea21c4949956b079e2b5458382c50d6e3254177825f04a11d363a684b7086237ea3a6c7c5096e10c464e8e4b1c76394472e874d1c7234223a6c7c71c9239441f395192d0a1ca43a6893d24ea21c40ee8329123d3976113822b1a122c1c48680e501d635dc7214e51876a4f346e24e3b9c7612dc2188c050f8a392c1cf83e51ca138ee25b84310f8a38ec7254e578816447a728d537211d38ee602839f137e0f941f6840d229d38e61f6840e9b230b14b4f49bf937e301264ac229180a392c4dfd6691a1110c61e2843105e226fa4e0c6b7301d26fe6c88c79137e1f04ba98c9e937f38e45c88d9118f232843bf929d12864b3c41592d5184226fc58385f70a1e21b464a49bf937e27046944e399b2231e4c068c9f300e1f046504e1583d64bb26c8c7c50f8e327c6a9cca1156e4aba6a1c7c319412ed651d8997a39e35e2405c25f2aa51e062cd87812806065c22888c085e310c45da8d911aa60f1417884e7006e2a4c547899685e310c427383c50862354c71c8bb51b221b5470a81e70b9a389c3bc95631b5e24bc9ee88d711b21ca443792752612055c1788b0710da1bec70e96370a1e0dbc1c583b7134a350c33c86830e2614a4705416b879e0f3434e880b02d50bc636a852d129208949ef82f09c7310c45da84e70b9a34847144e1589ce38524cbcd2910da2c1c4cb8e1c9c2b173469087c11c51372671493cd1b5d36462188bb509ce536c6784d0d8b5a16f426f42f19a1a0bc26a8c301027934360a1813f2bb647da685ce4d279e342a5dac7c50862354c5da8b072772173449788d711b221bc93a8d791b221f1c6db8e4d24f25b541da8d50976b1f1c2188d532f8e2ed468692b11c992ed69e783e517690bc640482f09b8f4ee42038e289aa7371c6a984311b920f126f5c0792939372649788db25de236494988d723e217349dc840725ca38a467886fb0f82389ca3087790f2e01b435b8975160e61bcae38d4312f2382a6e3cd531a9a10c26ddc11f2105354694992750ef24c243ca883503ce35441e84d538f8a354a6bcc1e72e5d354e21883c5196635e449788db25de298c6dd8b071b8e4ee4c3789031aa5371e49788db25de28e49dc986f1aa536ee2968229020604fa6dbc77f0ef239326c4c40d213535e69dc8c089aa3) (q (ReplayFast.packedGroup 6 0x9241188401036e2912200c3f7049208c410281b717510926124838317ce621c124c4010492349c1f98205020624bc46d88c711b249d42c885cd121e0fdc1cc84e72de6260c5d9897f0e521f0437d89f517d2334c8fd9525123e09dc0668be11e5614b42ed87bf0872137a124c205121e30345f383d702060fcc3e086fb13ea302c8bb82c523f617647848f05206a5a4c27582488803243c5e284e7177d08161028383121e2f1457780d106320e649738595080108164c68205125e235c47191f1110e2adc48783990dae59945cd4205921e2f145778205175126361fb8237131a173449788d911b649d44638d2707e61f0437d8f691f964c724c6c90f181a2f1457787c10632034460585d912262f9a487c9c1125e238c443890f131927064c68be703ce5c143bf963907b64bac5eb893d075a21c49498bb9079e095416289c12a8e302a601c3f7146f08c47b4498da61628dc4c64a4589ce2e7a51bc7c11a4d13ae2758c02931b349c51b8dc51f9e24bc47188871fa24c7449788db118e236493a85cd148a0f541fb83d72de62fa44bf87290e6a040c37d89f5019a46c44c682cd1e56425476b87be9f9f37145d48c0b17ce079c3bc981107ae21f443783cf058a27d26e2ca3706860b546e2892f11c6221c7e78fd1b0222e7a7e7c5cd125e0fcc98e88db118e236493a83f7046e1bec7e5c477131a342a7e4c17b0bb65b824c6c3f307ee0f5cb798be90e521cd4066817b1e5626343df4dc595de302c5f383990bb2079c3bc981107ae21f443f89bd10de49d4949956b02d74c24a8e941d0f2e00c4399816a946f0fdc7b48399077e28dc05c82371b8a173449788d911b6238c93a88c7110e0ffc1ea81030df646c4a51833903be44fc0fc876b069e4c545e54dc598162f9c4398bd69a4f2fac2738c0c946f2ea45d585a71739081618c82048fbf28dc0c6880d1a4e4aec2098a4b0fbd0d8604b83608d030c6434044c98a921322465c39925d60f7c2e9890f302652cc43e887f1102168c3be877b02ca056c95d929f24ea231c3d781fb0ed61db432c80cb0e72500c04281972c791f7e0b083af0ba6424cc0383df1b8a4c140c68f95101a1f7cb1e8d27127e4aec493929d0f5e0e243b6877d0cb20a2c4654fc584ee28c2508d4051421232e23488ca9f870e648f343c9b022220446383a50792055c7e0d4830ed53ec6a4893b294430f7c487818d14413eb61ff91e52f6d276611289d89f230f8c7c84fab87d2623a48bc4f9122d3e9e73b93c89d17089474544298c6610a27d2c2fd2ab939de20d8e768fff0ed43ff46a3805a1a8a38ac4c30e293e861af96b09f3f174c9db4c7984a231e221dc58d087512c629184b09f2b0634b764f93844e61aa5b9c3b716e53e463bc93289edf0914c1449dd8bb22772439c3d710e53cbe9ca8fb102323cba7b5c1151f693da61fb83bf0732423a7b2c0e501d635dc6fb4f5ba47a12627acc71f0a7d3d269858cdc9e8f1b5c6734f41a70a33f279fc3af0f971cdc0af87cb123a1daa79ec1031d46613279dc5291e7260b2304c52d240d0d6e112819b255647b42c6817926da18241ad942e9e7312bcacc842d0a5205c4bf44eff893e3bfa304c19b044a4aac3044e778c26189473b49f58df627d2799d2e30f7d27060f385d90ef20f3c4e087969e63106c20e8a5c931b16b42e0898d25b13cae2b985871d6e3b22794c3d7229d3c0e7818b069e371ca49444f03b13e0bc277fc50528bd3be66208e00887705dc21d44079756101c6734eddaf02101c0ab92db19bd3b5e2e091be9dab49d494992772ad53b4620f97029aa7354c7004ecf872e47d41d043c987ae0f248dc91ae9d9b466cc4a989f1d8a23640ab85a3083e4a4cb8e87949d8b034c992919a9d831ca496d4ebda54a466a75dc17102ee35f275cc4350ac1216e5f393cd17ad0e8649788db25de235c94f92bb07be0e5c0c683a12f020e2494e94dd070a06c40ac885a9d6f16bc0ef92fa81f710d424d401981f60062758c22531113ab60b881549d53011c24d4ea79c024adc6e544fb89f601c2752c4330ac1081eacc820725ad084e1098ea1af02057c750421397d6084c5ed4ea3848609141854ea1880e369a45dc5030279049e45d81269a8759240b783b7013e519c6a1945102823a3e0388c069d170edc04f94289d071794a5e4e81afca006273ec5af0b823ca26f0cde106d939e65e48da487f7144410443959aae380c1eb839507f539de378841d29f201c2739c0d716d5382e1eb8a0983ce21c4b808a089b8f066c0ab816f0382382a200c3df2e96371c2004e5fa60e38da477c39511dd0fee0f383fa9cbb1f3c474819708a6228a337c6e10dc619ba728cd95062a355a71dc31106260b34adf4e15ab3a0f3a705c1f91afa077c10d4de1a72e0daa6e3c87d0b464c026e2c3df146e0e5cb7d4db7821a5d9a6a9d3cd1b95353636b8ce89a87090c12082ba8a9f499c2a747f3a4ea21c43f947f182ea1fc2693c5d3263e49fc9db4d0b87e6342cac1807111a9342e1f98955021a161c1104cf9a08a42742a490a699a70fcc1894c5b87e60c42604d07b21160a447a646f38dfe01c437947f3a5261fca14cc29921750dfe89f90dd06fe453a602d113223e0dec86a4ba780ae3552567c05719712b2e0b39580956f1b5c5734aab87ae1fca548d8791c012a36082937694c7) (ReplayFast.packedGroup 6 0x339466a987b12fe3422093c0f510d63804ab38dca81eb343c672887319a900ee01d83830076081407a839925d63ac40f68103044a066c9558a6b14ce201a07ac39901ea0d0c1ef92eb25322d3c5328a690ee6232c70093131bf503d61ef839925d60ffc94c94b31b4622043b981571aa6522c4638dfb0b1a17747e040999ee2044c812403b840a00ec04c80f50f8204ac0939335125e236c46388d909ce5bcc5a88729123e1cd45a48ab7160d04ae3e081e8824f24bc4718887176d03d649788d924ea16442e680f5024e04ac5eb82251d624decb24412b965a266c27391c6824f2f5c5cd93b526fd03d649788e30756221c46c92750b9a066c09583192e5e5cdc2878517080a077c1ea838b0446039408681270b1e38c204cc03b040a026407a87c1039e4cd44a38b7100e20fcc5bc816b169d073e0e7933516820e94a458b070b1a17741e48b4e839f4cd427540f580760c640688fe081332b74570809916f603d40e782d79d6207b4081822503364aac74594670ae218f20e7c09916f62b7475885af15c20b5407a835b1c96174c728839501ae34a455f40f595c208940cd92ab15ba3ac40f6932d0732380c1fb8dcd06720cacc3d913f1c960ef4ab98e72813302641a1839901ea5c442e98e0303ce0f5c34040f58632034472785d91226380a04cc0d11b9a22fc725858d013217741e48e028133373472788731c0500ee102803b039e1f040e781e907e6251c99a892f11b6231c46c9293114a49d446b88a90b9a066c1cc84e72de61db4394863101322d2c4ac895716a21cd40d9872b160e107c2c681791d6e4b6c1118b4901ca141c9e984f30d720b5a04cc94707e610d449788db118e0e643b686792de61ca4273807111c60eac46c92750b9a066cad784392a4a00245378d3b04aa0edc15e82c304ee09d404c8dc7125235f41b882f9066e03d221cc5cd033637cc6b482f11a6e143c0698255076e54443754435925e236c46396f30e52139c2e6819b0b1a05e4a9092db083e56bc7628de91a662224b83806d293a377a0f4c3f3128e4cd449788db118e23648e988a524ea139cb798729086a07a459d961716a110d621a8da50e6a368221ad3892c2e37f20f4c0710b9a066c2c68eb7044607a42d38a291b3e3aec2b092db083e61046ce41e98b1a01c45378df71d76158496d841f308237ba0e7c92f11b6231c693985f039e2f5c75895871cf9073ec2f892f11b2474c0e781e927122e6c49788db118e066c27396f314f629dc394843502ae05d40b78439237e077c2e0950f06a22afa21cc92f11b6231c1cc876d0cf2139c471888707aa5c5469e8255076e5b44aa34435925e236c46396f30e52139caaa95af1a7907a62738dfe839f617c0cd85ef0b1a4c4c2ee96d717364dfc1ea858d125e236c46388d924ea17340cd84e72de629dc3948eb703d24b6201dc439040a251c03883f3266a073c01d8b4f16e205ac3e08b7882d70f5c1cc89bd160e05acc0842538b5e59b20b5c1790b1a17644b2819b10fa21fc43788a92526077495c83290e5206cca17936d25b616bc5b58223237e039421a8eff16c900ee3e08205039e0fcc01d8d6b00120e641eb9811137a453c43e887f11020edc43792752526231c0b5403b840a073c01d9811128e4cd40cd8df51c020e6447785d9080a34e437d82531bda034c28486e91bf6549439a8ed512391ba61db819b02f25c1c2988ff884a717641cc86d512f2378c286844904a637eca92873512362474454927525261e542d1859f03f6045427842538b1a05e444485db25b601b42ae8729083e5bcc8f18478807708140e783f3128e4cd443e887f110221bc93a9293118e219437481e72ad60e6448783b704aa09f41a183d71556430c7228e3d0df61b548b1897922c247f471986990a1a1124129803b08f1243e0f3956b02d65c9c6aa8e3d27224e3c71986790df6220e36a968882d7079cab58343040a05ac4418e4882d70f5c0f3956b02d5220e6aa89831c791ba64408865118e066c6fa8e01073254946fd81790dd234e4444970700da378c28684490ed611e439487fd883e5482374c8830ffa2204463887f24ea0c6c9c88de32b3237b44c686e92ad5073e99a81cf169e2d04275987b12fe2c1a0e7c39907e6382c6af8d6b30f621cc1eb914f2136363400481cf121d382e1f98e0b0f820e6405c86fb0f7e1d7cc088da31c02522c70a891d2631382e1f987c101725bac3af833b1d4e2204463887f07321764a928e150ef2382a70ac5d9252649d46d18dfb267e1cdc9c68ed502ae56b46f64439840a380c5708add033610e45bd822525563ac408181ed100f4cb409c443987ae079c6ca981110fa21fc440886f24ea231cab58abf08721b6c2ef96f30e521e943b88e148873081421c81e7302221fc93a956b252621f443783d7073205ac727443983ce604443f92752ad62afc9498439268e393c72585df0b1a0f22093c0d1024e0272139c66104e650d437240398072201a739d5d51f7537160688e7289d713ac5a04d5b9ab60bd2693c4e71add2f5e2738b529737139c6d34ab78bb64db2522c25513ed27060e19776931b2d3c6fa93871bd9260e2c681792b324b6c7198729296d05ae0f385d90ef226f40b5497f8b1a243e2ee83c889d72d3c4398b78887317649a04401a5b64832124c52d0da21c4a102c20507ee))) (q (ReplayFast.packedGroup 6 0x93466a830f03462cfa187cdcd07da368c1f2839f229d093607a824d1aa6393a126d47f0bb20ea49b48e0284274e14128420581ea00ec7158db128fe38b20eec3910f9503d607a81738f8e049a07ac12701ea335468893cd19c903d607a8ac30b5e07b40b98f9304a207746a994f5107a368a037c73500dd0776701987b1b9905ce5338add279a28fa093c03b1b6238b49e68dd881eb216c606406f8bb249f2022c393291500ee985803b0f8203d201dc12700760ebc49788db118e23640d183f7008a08c40378407123e3a6c68a803b0346011436580cd125e236c97788c711ae178c2738edd143e162c7a4406f824e011403784e71979049e0228d0f13c2277c01d86a119c903d607a803b075e574c022966681eb00ec0228a231a21011602280f50f82049c49788e3110e236c97788c711b249d446b85e301ea0d0c037803b075e068c273978107424c14a308d6f02ae0334036922b080a379c18c8a1f16a61674081974512e62afa093c0f50f821e3c1a1803b075e068c0c68127300e61e41eb9811151603347d6887d1102055c95d88c725de48ac1c283892cc6518471a833311c219fc1ee40f581ea05ccc2f416b9fe6444c17190c081eb077407a803b034608140b580cc840b00ecc428a9082d71bec01d83af03460fdc10283d715163eb40ab872902d508161fb803b03461bec10982051c01084e1f985730aea61243df42058bb21bec1fb803b03460fcc1d782051d92161c3df85ad0ee216f4afe8881103624ccb32970f0f2e2d3c6f686b7185108162ec83f300760ebc0d183f70b5e077c2e095fd0f7e220440d89331e5610140fd87292ce50776037803b1ad6285c50d86a1001103d601d80f5024f288470140458076068c1fb8045024e05cc51b4127808a00ec1d795d307be3a82022c03b075e068c0ee804519aa368c1f983f7077e3ca2022c03b02be07741fb83af03460efc7b4812720be08dc1f992390222040c0f4913f205a225c0be823f1efa009c022804d1fe6454405a841301e21fdc19687ce83bb00ec0ee8dcd300e368a0eec03b085600ecc0c8e0282570ebc7d6406f80de139c0ee812a83d3067c0f68ec8825704ac03741dd8f1e01bc01d83af08560634c3c981107ae3eb443e88812576231c97783850712626c3a19460825700ec1d7842b031a60441eb887d11024aec46392ef0712292cc4d946104de0a4433c806d0256073c01d89fd0d4235520e7c255057d04ae01d8dcb14821a8207ac03b300e393c56d8adf0d4101be07a87c101ea0b5401d83af034606341d1812b125e5e046bd95012a16235c46d88e302ae05640ae8729019a4aec46392ef1f2a221c525989b28c219e403681cf02e6273c2028cb100de2b3a0b9c03b03460ebc0c6950b019a35ec394978102ae0fdc0b941cf8076068c1fb830f02e71bec0b5412b80760e8c0c68e0114ce29ac6728f3f07e6368c095803b0346621406683f307ee1bec0b5815702f605cc2598d7d03be0c4411182cd212905ae1f9816b1d9215d42c389ff25b105ae2d785c12d5e4b62095c03b0346621406685d9075e1ca43a487512de65594379891d0d6e4a4c3ca87710f7e22c468f41278076068c60140f581ea00ec1d781a307ee0634093892f1af65404a858ecf11ae236c39480cd23e23e542ee83d52bfa15d46a68e7d1d91049e01d83af0346380cc0c83df0fbe368c7ca80cd127e4a743b886d30c8503d616a803b075e068c0c680f5125e5e046bd8ecf11ae236c471815902ba4aec46392ef110e292cb3194610cf201b41098a79080a32c469e806f84aa0afc13783870dde218442c806f242503d601d8e013036380a037c92f11b249d42e6803b023e01bca8681fa807703d4273803b0f8205aa01dc0f5125e235c8f8803b1e8e1b5c0e78205024e03d449788db118e23649499275007632f41cc96f32e1e04ac3948ab719bd073e10281dd01ea24bc46d88c7039e049c1db8255289e19e4c4d41dd81ea24bc46b91f10dae073c0b580f5125e236c46388d9114a173401d8205195a164465e9391271e337433c86fb087e220c29780a10936338466f8713083e141ca0041cf81ea139c07a892f11ae47c436b81cf01ea24bc471888700762c4c5db8cbc839f03d449788d723e21b5c16a803b07ee08cc0b587a7024e0d0c07a892f11b6231c2e682051626073c65683b704aa0e64b79876d20e61ca433c86310586093403680a5105e1bec3e08cdd11a2425c67386012a4a52743fe8ce2839f56bc07a416b873200ec07a892f11c6221cb3383fe825724bc46d88c711b24a4c93a970f2a4a0bc2093c0f5125e235c8f886d7007603d449788e3110e0e641ff9667061e1f0407a803b09ce169c67340f5a61603d401d988719c903d6985803b01ea1f0468840f5a61603d4093803b040a2c5c6878399025633940f3877907ae26f4684858d02f205ac65b83b70822061c9939315065221fc9499317283905ae01d8315198a0e641eb87790bb24c54504887e825700ec1cc8d0f0bb2049c58b8d1113c2277c07a820519ca079c3bc83d7137a0ff4684887d10fe16340bc92bb10de4a4c0ee83cf283a1e5c199869d0e521ccc96d936d1a0216ac37d96931a0e3a0c2b38eeb0712198492640f5a61600ec07a4127a616049c01d83f7022208cc1028399211e0edc6108cb6824f4c2c01d8127040a) (q (ReplayFast.packedGroup 6 0xf6c6714fb38a5e4f5a424c34304522f1c0818c4d1cee476c09f809504b61c444244c958dfa3254b494fada5ca3442679ccf30076308a7cac5af26993e4e717803b194d3da628192ac9eb305847a9d6df14753cfe93c87291e7e0f2274cc19b1d313d3e0cd8d8e90eb0f8c43a4f3d8b5e15d479e4f4d925e1f6446c8e27123e0bc2211c2f103ce108a7a4c18d118e4bbc434946928c20e2433c806d04de073a7a3c399254d3d0e96384ee894b24bc46d92ef09de055c4638fbf1ba2162cacc84a512d53cfe0bc858d2a424b6c252c41f1d8a374a227c4170a6e3a0a1c0c86f10f6129472e884705920f441e78381089e228a79dc1790b1a548496d841f3082374a10fc3f3043e08842e085872dd53ca61f9858b25b216b42d786fb29453c269f3941c9e0b00ecb898c249ddb0c64c0f4eeb98f621ac6114ee98a5e5652416c91f10593b761009362956f1ca439a8ab6849b27bc97287290e6a2094128927526da176c1264ed782ae05e446f82509dab055c0bc928d04a12ade55b82509d9f17649c98a3a9d731ca439a8fc904a13ad60bd8ea78b163ae2752d6cd04a12a360828a8d0b0a0882750c1e107c64ad25dac58b1d49296652c8bfd17c22ed45ff4cb38bb65cfa23ec47d1966236a4cbc92f0b9a265a0d3ca3b27ba145c03c88db10ca4bbc0d34e878d764052741c77903ce21ea728c39b2db9392e3b9877f18dd39262f4819523de4b92722c1eb18c538ce463989a9c6300ec18e4e15993200ec7104cf599ea00ec6124e0b819a327a704d6671dd137fe94b8c609bbf07840c58dde9bfb4b3470d4dfb8efe0f3a6fac05d062537ce0b781549bd316541024ddfa75e05849624dc788c625926ddc38b2a450cce75183330049301e603813e9b4300ec60b4ceb968a00ec57e4af5962a00ec57a4b5599d600ec60d4b0196aa00ec5804d8d873e2e526c4cb7104a135a63bc937c87230e446294d5387222e226a6c1e119b534de1c98c149a670e4c62f44e789ce25da693cf4d21160a748384d15a10e3edc08f8f529a131dfca644cf99e9e36ec7d94ce387ca2f72670cb6117472e8c58a4cd597d20f9c5d54cc7971231fc629807318c530a69498976984301cc5ca48d5ab062352601c179298912ce1f084b297af0fa4b514b9b87262e6a5dbc70309f12e8e1f38b448a9f17442a74b9b8ee64cac9a289768d7b0e7435e4b99819a31e24bbc5d112ed2dc62e8873526d51a56232869496d30bac8ff4a8b8316511a4bfc97f15152d9630686170db90a0e14185110a0e3822214c02f08512d2628485151c3d2afe55f89c2968300ec5904a91873e2fd2545d1831f0a11cc8bd4a6f951629bc5484adf807e09aa56dc2d920052afe01d8a969557067cbf244fb8836107427d4a8b95163e6a548d025022e448a545cfe1023a400a53dc0152a0d29de007833894df048c08a903885c73ad476d82e31ce122064408eda94d33ea4800854920152996143828b22a921864308f711fc2048489142839c1a141470f427f850609fc86a48458e3659fa417c82f224a444c1528f709037206c85d8f71053a449208dc84502363dc252ec2ab091e00fcb404a418466428a42dc2312145026642d809884e71a641394a3f8b0e533a51bd22f17d9288e03c8f508237046c8914a2180b6498a141c27f050642ea50dc04f112d223e447922c942f33e41284a09a4361d3ca5649ff8b5a489a4fec5ad2931273e2d7945a931b066c1114983846e087a059c0b31de9201e312841d0de6201a4bfc97f22fa11d47c1497f88de11c47c346d7816a044c36b428385063dc204cc0991fc1046e08d902492cb07340dd85888e4f0d6439348cb802a0034056486191962182489c4eb18f9243e2f7985491eb425411148ef873e2fe2465c125023e400a422c8451f0a04747a148bf8e4a0d02458c78f0d7d038e02b8c3881bf011c272400381be000c071489780520202446c73504a122060198e7090c33cd40918f8490b7216c79a81151e85216e08c811f1f3521661458f66907b3c9478785491d0d20be4178f87053e4552417c2a305423df240dc81b1ebe0a8c866481b852e0a547c3427f998e0a5413f8f66900f106c52e47f788ca11023a1c4730e8503ce026811b01e5109e23787f7084d1ff608e8ecb0642488caef47f7911a583a3efc1cb046d1f2e25d8c808e8700bc319814711ea583a38ac11906411ba605a81170dd1038601a80e1084d1bae01a82e709861c5490080e28dd311bc25e86332bdd1b5e31784c32aa11b2e05a811301b11ae623285308d43385c71284211c1918f631e8b908d034874909465b8cb60f5c1ef8c708cb7318c1f28c7e886f10dc5d1807b173110de03b84368c7b2e5c9fc8b948c0301cc60a4591994a308c6208c6c8acf31b4279cc41194913ae39a8c7889cf1cd4b3544b387b62c4a21cc5d5297d10d606880d716d910ae9668ce688231ac43c644079dda33b21fec73517e50f7696683e50cb50f266eb87351bb50ebe8428fb505c641d21d1c03d2e9d0e8642682650086074a1cac3e9024d0e1601d80d101ae2d5a1c1c43b1e750dc6aeb8220865b0f8c1964333859a2da4188424daad63612093c32d049903d609380f506665b041964333ab3e5b041c9824c865b10246c4430f8b1a3d6496c424da11e102c8a7420587d246da0b9c683030103d60b980f5040a) (ReplayFast.packedGroup 6 0x38441ea8a051e9235221f5c4230b9a00ec6908bf8843f48346ad409d813a1f041fe892f11b64bbc46c92750076108c01b85cd043e376c6bc89bf28c22d7c70c806d12e9087e04e83f3084600ec01b83fd089a24bc46c929324ea17341f58237094a087c93c87970e52619c7958fa487d7108c04e86fb07fa24bc46b886f0f4e080408189f519a60b1413783eb03ce3d4c9ee877907a20c8c0ab872906520f0c153837287d724bc46d92ef118e235c95d803b031a0e7c6bd946909de518473b833110f20faa252c5a30ef23fec675444d925e236493a803b1fae0f247a643fd813a1f0401d8423006e2f740f3809d17ee1de47678aed07e627d464a91fb17e24f74bae8bef07fa1adc29685db09c5112e2e693070842144431f844b089a056c263872d0e721dd204ec5650fd6210c211803b295e03343a7892f11b64bbc46388d911ae4aec01b85cd0bc602746e885f5031a0e7ca3084ef1666287c25294691db20cc46c348438fd6159449788d924ea235c94f803b084600dc2e681e71af226fc7eb81f90e9e17740ab92d90aea37f43688643113a27fc764852d07aa36045b047eb88461f222b2c03b084611ae5ee846b17f1027693a803b013a033496b8fd5245502768e99275007605847cf809d083e035c9c58dd2884717342b284230f8a1f1c79c8c0f1a422fa2211c7c7084621242b2885d108621242e687ea90bb159442e879090932f1c424485d8aca4ee45f448498fa60fb41148ad490871f144978d590c462df23c8c7c5181d108e2b2882d0f8e1e441f688490aca1f147028423181d1e462b28791105b1f1c004479187da21242b287c70b9a1e443f5d3b916a2335469d4423925e236493a88db0b9a079c6bc89bf03f22cac5b6842302ae2814acc8b668f23265c5f446ef8e661cac3374659a4f23eecbae433190ba1f4419845a1a8c201b4a34867920260a342068c088253034c28a89e7196204a22b2c7c50fa616842b28a3b11b2236c45291d3233e094479e865916a61bbc79c8d3c8ddf4bbc46383b1140a544c6f3876b02ae47042c595990e5237e42b095151be119663e98a3b11b2474c8cf82511e7a173479c8a3b11b6231c37791a91476235c94f947b11b64bbc46392bb0e661cac0c6839f28d261bcae38a4b0cb227b46988685238223c4acb8d348ddf28ec46b929f28f6236c97788c725762c7c3c88b3328d213bc43186ef246d1eae12d83748f23231c58f895712b20ec4502876b168e1ccc39591c10cde2d2a2b2c343125e3d64bac88db04a24bbc79e832300c22d6c2b2892f11b64bbc46393b920262cb2191c5cd0ef224bc46c92930f2e49d446b886f1ea6055c93c87292eb2079c2f1803b1aba0dbc19483d105c202dc3f58eb30972210c574884f06463b622d0cbbb0b422faa3a6c6370e5236443c8463784aa0db41ba814f02f635f471d45a18fa60fb451d88db118e4054575877311ae4a7c3d586df10ca2364949927511521e3cbae92790d6e18dc34c872917ca1cac3a68bb320222efc068882d1ff6296404e81df0b4221b44bc815717c62f7c96d95dd0aea525a3a6c72912fa26049c8938f180219645f088cd1d8a1d34c4a501587da27ac79e8bb317ca4e62600c86d25ae2f8c9c18bde97771f4c1a185cd03ce1de480a806116b628ecb66975d11b2236c1289275118e54741738f3d202e627c45b8bbb18024e441038bfaa02f34845794f3d84520fb4ac88f3d2aed2b5646a810304be2b5409f50158ef2079c51d93dd2eba3d4c46b88d90e52055c437929f24ea4a4c1b7951d106a0ca41e882e129fd404e6589460a0231734a5f8d918d6e5af26aec5cd03ce1de43ee93dd125e3d4cbac872911ae23640ab80d101960dbc437929306521e5c6ae83d082771de43d6893d10e24a4c09d48358b9a4f747a988351b213cce13b82fb1e6536460f387790f2e36441e84f398766240a503c18d140d3a0e394815706e92e8e46d88c7265d2ba62ec8e82896712cc5d14a9187322a4227dc41d15d100e61a78038834313ec0d04e77873e4fd2592c3992f091b2e01486ca8e870a8c3a1466585ce1992461d31311851f4e3148e768f031f4c27745e58bca1e02042c415010903be07580ee824304845924ae988763ce2483c29115d123fe48388fe9a5339dc6944ffb8bb25cba6bec10d00e235f27f4d54d2d863f1a09dc77303ce52fc6c883ce820312ac2908101269e07bc0f6813b00493f9628e93fa9e87055c7a147b58f6a236a7d8c19b2e0e05bc0ba8d7d1f6122660cd85730b061fc46be889927652fc69798bf09fb71f046ee4fd98f822d827ebc9bf0845338e2ee858b2bf911ae2e68ce31b0106ae29a81611f3e230423581aa9fab055caf38dd29fa7140c2858a891f4d3da64cd83d514fa37447088fa70efe3da27e8d6a5171937de6208d0e9b0f214c192490d961630941f393c12f2e24342e48c9901ca35dc6484cd5955e35946f7850f10da37da578cbe919aa361c5ca4997972a265c5784fcf984a05845d54fcb8daa3f2629689ce916f079c2ec83e50ee64b3449e927510e24a4cab5951d1bf622dc3cb80cb1ab90dc60cd837128112a6e4e2803b153533de613803b19ed22462e5889124f21aec55b8cde9f8300ec6384be58e6a2f9274cc2271d311dde34c8a4f14a612dc43687770dc637527ddc72b0eed3ede2878e1299c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274008852f27be218c04e801129b20e2c0cd8225035602849ef858f0a5e4aac09485cd00765cc40ba80212ca248f430a8a891506111428397d50935008604e801127be53641b38157025200ec25b82f111be34a454f86d1113a3ac2008c129007600440fe8843048e18541208627145e00843ac835683fb027499a8011025200ec6e4809d044a006409485cd0076266c7b48fd3119a0f54b46958d1b690046094809d007607f41238615002209045478a7d08861374264885d1506055c31f872906e513263e084c889bb00ec547846b1b762a7a264c52d00763ac455285af0b7e0f946cb84dd0da22a7a0fec09d266a07f2141cd41073a381c6a098231c2507f6421809d0336089495581290b9a00ec75885af0b7e17040f68afb265a07f40ab817526720f54b498f691fa62334ac693071c5107f604e81291d6216fc01d82250b9a59240e988bd0716232446682832b96235c94f81fd259a38a20fec03b0506572c46c88a524ea1734a98872903ce21e473e889d006e1adc0fe80d7099123367038e131c36142c10448c9820a23aa43cc5cd0076548c7078d4730463882431c0211f4d217653e93071505210e694809c906b055c40bd63b25b517960ab93ab298d0e062f28380900300ec0228b3c8f6349d4a1295988ce3170408044c783ce173401d853f098e3c0a29fcd211b6911360f38129013a00ec29f844d12864b3c8d0976d26a20bc2226c1e7007611340ef453f902e49d494f88d903be466c6fe42538b9a07e49478f0283bf4b345b041ab820a2cda094c7c50f8e14fc04e81df07720e2c40081ab0ce224bc46c88db11c6474c46383ab04a64e2412887eb0ed64f643b687291a761a0c6f292d71bde04a4072956e84a7089c0cd8a2b1b4a28a4a9282510dc2094c561453f8f8e079c04e8801044e066c2e6892f11b249d40fc81570fa62b0c2d787b1098e094429f966d0c4e1b823d8c7d3125e236c4638801013a077c0f3838b0356089c2e687b10ed6627c6908dcf149236fcb6a843b0dc1077e3e38801013a089c0cd85cd106a2b0c0ef892f11b249d494981f902ae075c2c6825102ce36946d3877312ed20d604e8801044e066c2e681e7277224bc46c927503f2055c0eb858d04a2059cb668dce9003027411383b51c711fae2d38e048ce32d443388b3a8dc30fb446a4671817a2d4a260c1d70b1e02ac007803f2c8d1276b36825088d7091c30a82410c4e1d4c1b641abaf8e02760d5846b02be027424e8b2529e111ae24e846b035600ec2d387c117ed11ae04e849d164a06acabe803b093a11aa0d5c09d093a00ec0d58b3d179a24bc46d92ef098208dc6cc8b25077e5184841811f0f825d646d944c1893a0274260449d8f8a127449788db25de546c2e6809d035612743d8892f11b64bbc33886e127721faa370c92f11b64bbcae393050dc236e23fdca0704de39da3f5d5c7260a366c370cce304a119c624e809d0ce224bc46d92ef2a3617346d28d211b9d19c624e892f11b64bbca8d8671093a24bc46d92ef013a1b84a7b825109de173404e892f11b222940ab93b9031a571c1cf8b331b361ca42c591c12af615846cf8d9d083e60fa338c671035602742e687b1967634845a146e1998624bc46c929324ea17346d394f70fba3d4c6bc941d04a236fc0ab8d630e52176c10385630daa535c6dc841f1bd6370a338d8270939114629e8670832f1b84a01819708a2228a3bac92f1852236224ec7c50eea2fac24e80bd0f8e2fa23bac7c7093a558c9e68c0e898f059c3fd449d8f8a027440041ab893a131c04e8b252afa131c01d849d17ba558c5fb87c103551276263803b013a2f3449788d70356178c59283bf0eea36b437c87c1119212743d84775807624bc46b85e30eea36ac24f87c10f6300ec6cc8db31de62ba23bac03b125e236c97793051b5e14b49c28da90a16454a2b2c1370921131e3e281ab813a06ac260982700762fe49e68bdc898300ec6da93b91b310fae2e6856483570facc13809d07d624bc46d92ef11b2474c46b8229003201c43e385e30206564479e84c7027e061c128852f277206ac6cd43eb813a08a400c80710982040c79e813f04a214bc296816707d64c1c4d040198a4e1dd42c2819f00311dd608292ab1d01130604e85cd09822f6a2b2c1f9271a077ca1687b0898f373c6d38a4d1e7a3d6412844c18452040c09f850304122f2a211cf3d04a10fae5e78bfb279a2f7a04ec09d084600ec1f58bdd125e06341cf8d7b11ae236ca7887292576231c977815728d2518433c806d07fa0ca41c3923704de073c69743fd86e65bf41b743eb87d61f041fe892f11b64bbc46388d72576027421184c7046e0634277839f1af651a4a3081570e5219e403684c11779131e21183fd295e033449788db25de231c46b92bb07d6027401d84c7031a13bc1cf8d7b28d251840ab87290cf201b40818f291c1e28146a384c1839e095413784c106e5131e49788d92526235c43781e70b9a1de47a9941d0f2e055c39486b72d7a0f0c252d63706dd0ff61fe87c107d50ff6211803b17ee1de404e8a3b2eba235c46c86b710de4a4c41a96bd07850fae211803b0fd60fac49788db07fa52bc06685dd27722d84afe95c70b163842226d3511bf90ff604e87eb0076108c1f5892f11b6040ca5780cd0e9e177473e93b911de57f42ba858b0446) (q (ReplayFast.packedGroup 6 0x236c43288d923a622945298a4f013a375c9c48d9901d221b46e993bd01a618fc98384211a5e1ca40ab8165076e112c1ba970d295a3fda074c129002200ec6eb8dd10b9a0a0c41188d9114a37540748fe71ba503a60088129007602742e68283104623648e98dd72712366452a88db10ca37446ea93831a5e0edc52887a70356235c94f8a53149e066c2ef86d101d254fc39487a5113a0d6c3b8817502de60c43d640e98b9a208c46b853524da064428b88db118e4a7c2f1815702ca0d6c39487672a6219ec33f837d0f5a1ebc2c9877b01d2065a1adc5df0f4a0dd42de880909c90a0e0088129007629443d381ab013a17345a28283004229540cd822514a24aac8f685dd2626374400c8dd52bb234a446b8dd317a222a4924428385060044094803b1bae01146cc4283802204a404e819b0b9a00ec52a8ceb1bae089495593d51ba20a0c082821b0b5e16ec2df85c103da04049968dd3260e055c45e96d28507375452a8dd12bb20b5c46d98911a5d07f6094803b035600446ee41ab835604a4008809d0076376cb7a935d1e7e36620d5c011025200ec6ee81ab002204a404e803b14aa376c6758eb10b5e0d6c05e8d98835704a4008803b1bba0044094809d03fa06aa129c7730ee907f601d8ddb19d6375c4cd93df07aa055c94141ab802204a401d81ab14aa07f20d5c071025200ec008809d0b9a0f246758dd71ba206ac69482d70c7e0a0a0fec011025202740cd803b079233ac6eb8dd1044a041431f821b1ba616bc2dd867083f3173476641b38a2256d20d5c03b1bb653d46cc401183ce04a42e6803b002206ac12981b312ba24bcc4f88d90f622a0a0d9c1b304a606ac094809d03be07f449788d7253e07e43e081e70076627c6fe41f983ce00ecc4f8ac703f107f600881b30991077e29485db085a13ec26f41b384a606ac04e81792b32066cb83931303ce04a42e681b3125e236493a8d7903be627c49788db118e236494988d703ce17342f1803b1c322a045428d410ef25d749c7867d0cb21a6c34c86fb1e41077e49788d7253e00ec0fe87dd1bf906ce12981ab013a05e4acc819b2e0e4c4c2a2801103ce04a401d8b5f16ae2c843bc81df0e5206cc9b685ab0f92093c5ac92fd0a0e5a9478988db0912231c76c8cb11cb1094e008812904a60e04226841703ce627c251444d90022c1a1c0c253035600440948381082f1f042634381896e0bc4294803b2cba1f243ab8a99230e0e0428784171b590e0601d8b5f2fba2cf2129c2530f1e0e0425087c1125e236c46388d9114a235c94f809d03560044094819b0b9a00ec2268dfd02ae034c28a970723824ee47148d491c464e642a491ca894300ec09483810b9a24bc46c92751af200dc8e98253035612dc17885290da64e2c4ff841f28d60d421c0c253002204a42e6803b1a423f62129c4a10b9a24bc46c92751af2236c46388d7035600440f38129013a066c2f1803b313e094c78181fb0946055c0ad81650a6a5b34065970703fa2a745508d4715324e649c78e210e5a1ce433e838089430044094803b160e5b345af41f9807636cc1038daa835706ac094809d09ba1afc2c6853f0f8224bc46d88c711b249d40f385cd0076627c0fc81570942558c40b8e188a7f027435f803b0252173449788d924ea236c46381ab0a7e558c96485e503f9210e1c5969129391afe01d81290356004426384171b5e5b343e08db289bb06ac00884c9825200ec59e93cd2ac62d843e08b5e8943079c01d8db3313e4f747608daa882f24bc46c91d303ce4e2478141ab83ce04a404e803b03564c4c20b84a10992627c70c44c9807604a425085cd035602740bc892f11b249d46bc803711b6231c20b87dd27ba381c39493912aaa3502250c417013a06ac094801102f215142e6803b16022d5cbb681df0a22609439485f3006e236caaa88c727222c8220bc09d035604a4008858d262605e42a285cd00764b6c39481df125e4f7446c88db1c1e49d446384c883bf04a404e803b27ba5db20d5c011025200ec0d581df094213743ee84170f82389a20bc7dd0b9a208c46c92751af2079c3e0950f0b9a208c46c9275025200ec20b8e0e89bb04a43e084a289431f0425044a380760bc4b668e18894300ec5808b0716ae51945af441781a6055c01d8129006e173441188db10ca2364452809d0bc614d406784210c7e4ef40ad919d114e1ca43968739082e128425186bf2aaa23f44f88e5c83bf06ac094803b0022079c2e6882311ae4a7c6fe989f03bd06ae094803b0022173425b82f11046236446d9275118e06ac3e096cd1c1e2d7c264cd79272200dc6a384c18daa5af20d5c1290076173441188d924ea235c94f801103be35e401b86d5025200ec00885cd1046235c94f81df0356236493a8d79006e236c46393b927225af46a441fd80764ee471741ab80764ee470841738982074a008c09d044a55e400840218a5e3e9a008c09d044a04a401d8021003205cc0088243048a29f45418a892d4a235c4548eff281e03949c04011813a0894010801900e200440cd92ab025247b41de809f1ce603f409c4173813a08940108019025200ec2968843048e28bc53e8a890a16451a010c09d0336089400895d50b1a04a40bc80212786504a010c2251e9e0e2c0bc93132c96163401d85db103a4b6c1ad872914fa27cc0b98a9e8023) (ReplayFast.packedGroup 6 0x589a05ec197067e01f440e80111626339c0748ccb017a07f20cbd4db067e01f440e8011047a2c6407487c5032d08f619f807d03f716341f540e98a5a0ed40bc9679070101f600880e900fa033c673407d83f603a449788d7198601f411e81e5a736079211ec07d0f8a330c19f80110b9a08f42fa805700c2240a11ed52f270a379a03eccc3125e236c97788c7067e0044665938523520e7ca30946919ba1ca403e8679195a01846b941fb802203a45cf87c5047903a649788d723e24b94074892f11ae4a7c008828281d34ac419f84171ea6055c2ed93dd0e521de4bae86b729ae178c49788d70b9a081c46d92ef118e4d9c25b801103f60ca421285f500ae01841b780e919a214b41cf8a1f0a163bf2212cccf06de5184a3483b316b60a8c56744178022105c5788790882f4ac400885cd1a421f145d641fb83ce173449788d924ea07ec94988d710de1de4531975c87d74f7478d8f52870308ac21d83b51b1e0664603437d85ce448a19fc7c701390b2617a82f304c2495a11ed60b17d5059e00b860282b7332c6908cd8813b094400880210686059c5e4907f1221008600885cd1046235c8f88021013a36949728cd6813b00842e6882311ae47c404e815b27c207963e28da682b70cfc04ec02104a2173441188d9252600441be907f283900860f28021013a033eb0580cb8f8a381204ec33f03c900860f2809d076a094401080cb0f8a173441188d924ea27740f088db118e235c8f885350022178c928984f0e6a512c0ab93e1032a4e64451876700ae11a46b88de68197173441188d924ea27740f080cf2526235c454886f23e214d42f197b51ea61de422787dd17825474394873f0e62055c0ad869b01960dbc19483d1047a0b24423884b0f9e23a4254819308a65dba19fcea104a107962e6882311ae4a7c00881e5050710ac129c7c51a25079612880111d4a094c0fe41e380223fec2d18890813b0944010809d2342078c46b91f103ca4b945f441e584a200848d088db118e07840088111045e4ad4a9283d50716103a0f1c8db25de236493a88d723e207840b0818b28a65354c22409d84a200442e6882311b2474c94981e32e5a027467341e380223f3c0b09727173d077e3098806807b00fc01e837480431f14010825103c607943e38e7904a2078c0f2802103c24bfc0ef8da68043078c12881e5004254bc5a940218f8e00840f08283076a08acbcf840e8507468446c91d329c21dcc8cf8bea83cb0044589801103ca07f63e28ce883cb00443e38ce729ea332c39a87d9173e0ed411593e5081d078e0f187c703ca0944008833f05065f740fe8b108507011466b41fd8022237c0ab828283cb078c3e387c504a200440f281fd076a094400885cd0456103c1ea83811a262cbc3bf92ad127e140c4638d43159e4e44be88cfc870300441da822b081e0f542e687791b2e3b5439a8b6326364df4567868319fd0cfe19f87c706b5065e0cb8d1286fb00446658acb19cd0d6e0088bab26ce335a19fc0111eb25f745ce4283aa462d8c1ce8ace83fb5b3458c41e580225b3404e41e3a90a09420efd4b504a1065e9e68cd681d30044588936715cd02769348baa8043582c7024011802204a401d80e91bba008404e87c11bb5027600881290076169c6cc4021802200ec0948197013a4c4c0ef8021128e3752010c011025200ec0cb809d2626376c2e681df004228ec46d88c711b2229446b88a902f216340cd8f3b0e524e6469788892e0e01b46e8949d083e15742d785db1ba63bfc072945880432954528858d033600845a28dd1044a4aac19f91ed1d1637541c598231a5d065e0cb803b025200440748fda83bf03a4094803b154a07f20cbc0e9002204a404e803b1bba251c00881290076376c0cb8a3b11b6231c6eb8acb1b320f240748ddd14aa294404e819b03be1bec1f991b1044617049cc87bf113234ba0efc011025200ec5a28dd50a1e28ec46d88c711b2474c46b88a9013a1734072837d1ba2610c2cf8774832f0044094803b01d2065c6ee41ab82ea1eaa0cbd33501390646228845f278d00865288021168903a63d38011025202742e6803b14a206ac141882311b2236c46380e90322375c9898d9903be374c28a835a832303a40088129007606448e08dd483230044094803b0b9a0a0c41188d923a614d407488db118e229446b8a510f4e06ac52a8a53149e02742f1850f06fa1ca439c872d0322374cc2084250a92543c2d181e503c6510c371819686fb1d9ca1895312732152c33c8157071634bc20f958a83231b4429485df29521e9421787870f0a5df40b2c6f10e2503a6008812900761734141882311b6231c46c8a510f4e06ac04e8dd10a2e03a49898d9902ca06446e9835b81a658ec2c68d17267a055c20f948e8323177425586d12e8d059600881290076173404e82831046236c46380e914a21e9c0d58dd10b1a145c46c88a5022237540b28dd30a626104069849f11ba107c26586df267a1adca61871282cb0044094803b0b9a0274141882311b6231c0748a510f4e06ac2ee93131b323744ac48dd50b1a145c46c927511ae4a7c52a8a53149e066c368816502ae3aec37a8393298e1ca439d872f267a0fac20f866f0eee527442b806d063e3cbc0e1911a82cb163496d855d0e52107c421953081d30a0c00881290076374428b85cd1046))) (q (ReplayFast.packedGroup 6 0x318460a96cf18a9114e0c38c6d08a60ed45c387c518e23c9c4248c1688a731b463783c118a2061c1c597d118ca5f3c2888a6118cd061e0c384fb0ade16843e385e5076601840af845310ce1f141978e4e88a7068c22945e5871634e409385a387ca1f146ab45a18ade167e3e3807c8adf13ec0c3856f186e018463687c50a6915be3e3856f00c213ec2c980730f8a558c65345938b4e31ba2b7c1870f8e30b461c87c52aae30ea27dc7c7030e13ec03e856f076614fa2b7c4fb00fa2ee41da853f8f8a03d227dc4fb07660ed45c0453580e63292229c4531c0113ee2798b9517262e14ab18b8689e70ee46168c391856558c61b44dd867e03d2265c01101e913265bf8b8b07ce35b20c3c7c7030d131e2798c22898331c4636952f182d12861f292cd031a3c64250911e89532dfc7c88b84894b37fc61344a38c02309a250c93f05164ea2234c3e52a65114e5f381dd1b45061e0c384530f8a03d41da8469093b38047278b7908a2302a234c40d07160ed4234849d0fa6548c128847d05aa22dc56e8c0d0dc20634784881302f61ca47538e34893b049cb6089fa88fb10dc5bd4469876a0e2c7018be714ce29ac5a7936100ee0634a37881304a249843948de319ca3ad41f6840d11a9114e0c38c6d1612328c13e838b0f8a329496683e5127e4fe446392ef04a24e44642858b08a60ed4c378b9288a70e2c6518c6d07ca4fe412892cd127e231c4e189c5080231741e0956f044e1cdca958ebb3069113e5c38c712cee31420c3c07d030e0ed419687c5089e329c5858b9508a34b34a39986e889f01f40c387c5076a0cb422785cb2aae10aa227c07d089b0cb4aab8b0c8897329c6108c5e886f0f94093442b972e54e4c37432d970e2bf41968c6e830f1f1403e827d07160f042158437194e272462f89c7259a54bca95893f184a061c46383ed044e2424bb188d50b5e127221bc07d0856172caaf842f9a423182215c07d084b31bc2d38c50882f31bc63893f718a110066118ca318da4a5c62e41e59a4e07947a582a320f10e066158c3718665a34618435b86c65ca21a5c4d705e90cf600b833c865b188c51d4323957a24ba170cca7184a3c9c5ca42838ee61cd4b30952484a706541f492f7261d08f62d38c6083fb2eb4abe8cd883f730ec5c08f27182107e64118a3b0b2e16541028ca683cb349c14b82951ead078e6958bb9186e07746aa41a7a1920d2c8a24197881a41f20adc0112afa169c5d540ed8b1a1584ac781d281d30cf473240bd86ea02f41b740cb86ea0d742008560817b0d74c2e407d80fa015c00880bd0b9a348412940bda9b601f602b801119ce54bc065405780fa015c05e80110b9a558c3e2815a80fb015c3bc81e7017a01f419f801127ba5d7451d8f530e521adc46b88d902ae21bc93a951d01d20ed4a90837506de4834194931b07a20b842528b0e81d33d4c51d88d924ea54742f188d702ae4f7439487792eba004407484c3097212fc5748e9b1e263c34206822f0a5e50aa074c0110b9a34843e28d0480af02f402b801101d1015e00880bd00fa337c19f85cd1476236446d891f118e32f40768b9f0b1a05e402b81f91625015e98d8b6319ba4e4402b40ed9476236c97788c7031a51a4a30867900da4a0402b85f5273e168466e8b1300d23ba205ed2b1017a28ec46b85a703c9033e07c82cd2ca902f695887c5017a078403e85cd01da033cc4f81fc819f0ed419f817904564c6c6c7840f2ac2061c06740eda5da37c205ec7c5017a0cb419180bd834e24bc46b88d911b6231c97780bd032e4e9c77081e1123e49448f8945301ca062c00885cd01da0e2c1d981b100ae01b42fa9561081a4e82076d1f128a603949d383d51d4624dc008929f067e17340fd831106260b3c166828301da08f4233860b00d218ac3a881e2850715bc30c874903c6015c034827b0bea0ec403395612cde13d40ab872306dd078e12a827503c508f69308df881db47c4a29818b257603b49308a7914ea280c27741fb8dbe1bf4384947b1bf20e7c283915283c74d5c1ba41a780fa49846f840cf87aa245203ec7c5019e069c03e40cf834e033c9ae87ea80fb3814b05807c819f069c03e80cf24c2369a0d3c7c5034e01f406793cf2ace373a0d3d2b100fb033c008807d19ce03a62d38cca80fb033c008807d19ae0cfc2e6835b0b1a24bc46c88db24ea231c41a92c880fb01f40fd833e80fb033c03e833f0bb600441039563199e069c5ce40cf83c603a406794db01d3078c19f80e902f2176cacc936d0e52004403e8ce719fa24bc28b88db112a52e400486830daa5af465c41e381d20cfc0bc95990bb64db4394801100fa078c0f089ef125e3b3c46d87c5118e494436a9561296e5af402b41e3867e05e42ed959926da1ca400893dd19ba24bc46c88db297249d434181e3195a130465e40e980fa03a411e94db17d2062c7b29446847b03a4008833f00fa2eacae38f4081d301f407492b10f8a065e49788db25de0044088822f017a4e9c0c583d5032d03a6008807d067e08f45cf847d01d108f60088111045e0cfc1038d5d076620c421b8f50832f4e7cb41805681d34e1466e40bda4c22faa03ec197017a033c05e819700fa173407481fdaa5a1f145a940e9925e236c46388d701d2585c0f240e9845624bc46d88c711ae47c419f858d156e05e4c1a8cbf07aa) (q (ReplayFast.packedGroup 6 0x315c252930707aa0f9c12889d91829129662a8c6118ae1dccb3d445f80ee1f1c03e83a70456061c04f97d12fb65d3c3e281b308be31bc6438c9113921724b46851104a259c42518c2488bf01dc3e383a70456027cba797d100fa1f140d984a5082e117c1ea899b07ca305a22fc0770f8e0e9c1158187013e1f14bed8b6302ae0e6c22f84a304a1105e0d993e90726105a29fc0f518b913ee2889076874f13ec29f83a689f7167c1d344a38336532a1d3c4a300ee1f1c4e28ca3186e31743e283a70e6e32943b5891b253e31b45b8968504a23cf461144a380ee1f1c3e284a30fa65f1c79e844b04a2180c11e839d16e1128e03b87c70f8a13cc1ce865909465f4427d465998de31446388bd7182d113e3e38ca30f8a113c652439b984a30541cd8c268367329c6308c711912324c2e59341239a06ca311c5452866188a31ecb97184e31c40c4863787ca0f8c61346239c82397c72645a39e4e31c41f185a28c172e1c5bf93c1172d18060838e8e8bfb510409d894319ca20acab645e58bfa2f9a2d1cc71172e4be461341898312209c46d97232819164e62a876f18ad056e1d497a102b515be4e6833f15c1159e63080111b9914d6581801116d514062c6921b2a8a5a74c344469961a0cfc5bd40778f8e01da109ce57210907e67938cd680ef084c03b850103f2061c03e8e0118161f14727877f07ca10aa109c07703f201f470087c508d237dc727407783f2328c585850100ee061c29a8213172914d60fc8ca318de1f1423485348427571c0f18c87233646841098c908a6b2434653450183f21f142b387c50a0207e40c383c10b1a271c4e48e91044e14d2280c1f904a214040228ca31a664d2a2b3c56700fa112e2258c6e8acf03d4651450198be02746e544c79cca48e4564449d87d2305223ec08d1369117e94185d118c20e4c3a0909287131c3c5db41f983f2117c03e87c508fa01dc263846904aa061c16a849d0711131e3e281f900fa117c23e8077030e2d3c5338e0308d22f9c226839f07aa4d8412884c728c251bc4068729253e5d4431b44c780da01e494086931bc512761978e831e1111f60fc807d00ee117c12a81870f8a280422987f3027620947d6445f894207e2226d441127e231c97788690ff507e63e2807703f209540c3844d08be32946368b9307ca4b340c6839f2a4e24fc39488691a360db222fc44d0f8a07e403b8187040e117c1f68187040e1dcc2e584cd1046235c46c929f252651ec36f89890e9a094222fd557098111363e284690982131c3e284690b96117c2264469830e089c71c445f9a421302226c7c5030e117c71c844c88bf089c2264207840e2e5a0fcc7c503f2329462e844f872611a46364425acfa5dfa0fcc7c50b9607e4212444d8c02309a217c56f089d0e6e69b9532865b0dd40a7836c840f28ec0f1c8db29d62e8a094c1290b0a117c4944129a39214042df88f480ef01dc0948c3900fa3552094c59300ee0cb43e281870736089c10381291aae078c3b9842b0b4634e2215c7ad031224fa1cdc07709e50cb603b87c5187630dc2e58d211859081e1138129177107e6ab1842e815f558c60b407783f20cb40948593044e1f1424e87c5065a061c0fc81290b26089c16a838907624d84128839b00ee3df4057842b040e3fcc06988b71c7d10ae9c2987f1bd90e6e23e8b4e87132bbc5f388b718190cb60fc859300fa1f141968d111a1e33941f2813a865b0e740ca96c11cae32fc41388c710d20e220fcc7c503f217940fc87c5089a0cb45ca8077031a0e6c55795c727fa32441098c86865b10ac2e58d21065911362268b0a88572c3465385cb085507e63e28593044e07e46118c27184a172c6908c1683f3164c3e282270ace07e42604601994e4ac46384593830e18042c9840e8c0701f46168c392ac630aa300c1871b2517f6606813b181517965c98c6d1612114465245a1830e0fbc207459387da13ca29ac3ed06e113ce5d3807d01c50e261c4828b271d04ee2ec813a83f3506c0fc44c98e6a5d5ca2044ab89565b4a0f5c5c91b01061e0c381eb14720ecc03087c709421f1c2528f3d0802164cab185fc89531f0c07a44a5938a26bcab189c883d71f1c0f5427194ee35820f5c18703d601f43e28271094a212407a44a580fa2e9a138c7c503d6061c13884a510920f02252c07d1c02393c68784a5076a59a460544a580fa38041c58ab51b9509c63e281eb030e0b54138884903d612863e283c084e301f41e083b508a60e2c13881271a2210242504127ad82049a138c1e70bb2263c4c88ba9181a5b040ca95192f325a14399872b125a24f449f8943297e21c4434882b1bf60e24105869d04e24864476445399ca498470143c180fa03d20f5c187078221241e083b508a6061c07187c503d60fc65ca8ca3194e3c9c61241eb876a0e2c3bc83f1194a2e4c61183e50bce3c6494d81eb27f21a0c49e893f04a2321443496a7087e39dc6478c970516175424f88c508123b7a1f8c4a507160fc46138f1907ca2cbc34193f91286306c12892cf087e5a9c60f96a5183912963bc83b507162e5c5bf84c907ca5e6421f863d11ae2e3cb538fd08947112c25484a30a6a3172251c4a90946172c9e084a4878313cc1e0456f8b96558c63093c1182913ce229818707165f4427987c52f8e13ee20084fb2abe329c9f48c2489f7) (ReplayFast.packedGroup 6 0x3940ef442f9ef211cc89943e3930e00ec4b843cd92a200ec4af40a98152288c4dc42db85b60bce1798008874f01c428f83958dfa13e2094c79f0ead01861eb832b00c20ffa05ec3d730220cac030c87d110a21bc96783cd1045015e3008138807b265451d40378ee61cf42e393ba8013018400480bd01ea018401d83e28013018401d803700ae02f45e2839f001200f466287c3072a365201ec009017a015c5e28061007600dc01e8719025209361f69682825300ec01b87c31b2a2f1458e8c4d166a11446b5403d80c200ec01b818d143228743a7803d049a2c744098d7f07da3ad446a4009817a015c5e28061001200ec01b8129085d00f6030803b006e08a401e424d80c200ec01b83ed2d0627ac01e4009817a0184004803b006e3314930842e817b018401d803700fa00ec01b80110f8602f466493b9197902f601d80370f8624bc46b91f12c164b946b7405780c200ec01b8057084a02f41268061007600dc2128227143a2864a3386e0849b015c030803b006e109466289f900c200ec01b824d0f860022126c05700c200ec01b8425017a09341d38779086e25da126c061007600dc21281e7262605e40048b63166a3a641268cc4884b01f4989833e817b00ec01b83b5084a0e9c2c6931302f2002405e85d90e524ae421bc92d253e4b34217c7c51b29109601d8037163a0e74a91882c80af018401d803700ae0024989842480af01843c7803b006e015c6b54425867e35aa1f3c3e71a122cba030c425006e01841eb8c3e884b1f146278a2500c106be5218e7728d2055c137867928f206ba030c06118961f1c00492af0f8a313a030cc4b187e1094281803700c22674b898c13085e60347d38b82885f0184b898c1300121f044cf4425884a17dc4718887258200da1e6c5970b2a0f32212c037084a313c5c1842f2e26304a217d33500c110963d380612bfe267c2fb94e9182501866258425182654bc62780610f8a08ca212c061189600f41d385c7084a313c6908c3e884b0184217842507ee251c11b406198962be40308c450a2a572c46b929f086e2dbc627443787c6312c57c8061188a1454ae588e3110e10da030cc4b085e2be4030844f1886145c28f909e889f0fdc2178ca9089e177c3688fe4889f1be43e44061885e0184b118c4280c3312c01b8af90a2e20b401b85cb2b6a236c46393912c2e2c7403087c5189e103c3b996a8885f312c2178c4715f2143c2274425806e089c212444f989630fc1f18c4f259a250c96785f6885f311c57c8c4b0a1e10bc627973b0bed10be57c8c47189630fc3e080093146573a212c03d0e3101e603c97930a2e1ed201ec03d189610bc57c8425046e4c4c0048a3b11c6221c01b8437b02230fa212c343044e10945c18c4523362abc58e806103c510be01e8c4b15f230f42178c452336236c46392ef086e089c5c184ef0b4e571ca63815700125cd46214437807a312c57c842f188a466c46d88c7046e30f42d394c700121ca44618d170386131a217c03d187a2be46258425006e30fcb829563189e1f040044425844e2e0cae38424807b00ec0088037044e2f1401e8d5f03ba12a4004403d807a004401d8037044e2f1459a839f270a36140698ad0825300441cf803b006e10dc6b5403d807600dc3e3803d007600dc2068011025221b46c54129802235fc01d8037044e2f1459a818d1f7e0e7c4068ef324d900f60048011007600dc1138bc5166a35fc03c8a19143a36140698513200614c46b5854d1e6a1ca4205840d0e1200f4a4a8128884b4e1462143e38f8a00da1d3c251006e00ec62443358906122c2c442539c2e00ec64741898076322a0c3ca97029300444d9413b945e00ec4d14127895e4d62076c0ed022a04747fc40eda062048c7cc40e38ee65d7203bc565092d006603b87c701c603b43e28e4f0032212477c8d0e81db0524071801900ee21243e28a0101da17f4688839f024d03b603b87c70032038c0a487c5109228042f280ed0276114a076c0772fa208ac07187c50f8e00640a48849030e380c71a8ed72c9213cc1ce86832a4606048aa82510e522adc0764149803201dc42487c50b22038e00c8077109205243e3807d184a31bc00c818707c6038c0c48b9481c701dc3e3814900fa309463783e304565f442d08c87194e2cbc49f8943118e20ac9c8820b01c60394c2941b38b961cd40d9877309925104b1292ad127a474c2a5846f0f9506ce644863f192505263e3807d0b9600640c381490f8a18f430592af0b4618dc60b414983661dcc00c80770456589c1ea87c72fa201f42e59441255a24fc28188c71a86038c9c88c1b288224fc463839d27324fe41298729029209420d9c01900ee08ac2d087c72fa21ffc03e85cb139a272c64484fb0be6236c463939101c62d8c04f8acc815f14b419a401980321f1c05784a118b902be3e2801901ea113a00cc7c7015e0064067c07d18bd00663e3807d0b9602bc3e28c610ee602bc0d98b85074e01dc7938c150452006462c8c5107ca4ab428585070b2502be3e3807d015e1f140d9844a815f01dc0d987c700fa1f1421780af0452006403883a7047a10941ea9583178e040c0678bd502711096212953307522e1a217c7c700fa1f140d98201085d06ce03b822b074e027cba787c708be36f4be897db16c6055c3e2807d18a206cc62a8c5f134e)))) (q (q (ReplayFast.packedGroup 6 0xc8cbae88db0dbe1adc46394690cf22ec204ec0231e4e008201bc01f006e008417081f9073e24bc46d92ef118e235c2e6809d0bce1dac3b6872925ae3c9c67e85f5143e51842968cb908ea0ecc77e40378042007cb3b815b05c100860108e4f194e0044689801f181e0274bd0892f270a373c46d8e37140a3ce46ac4021806e329407a80210452007c6068d11031617a4652947704a214b408295991c6a5da47238449194a007c606947704a2566471a8101073e355c1d98ef322a62304965880d0c81041668881e1003e30342ec8f428043004c01b8ca501ea176400f8c0d15ba04140ab80210746355c1d88a5b0dc23442082c037194a03d40108d570203007c60683b1194a4d841289599020238d2010c3b30041040600f845d181900de00f803700fa2e5a01bc5e3006e0584080809d125e004446b88db118e4bbc1cf938528d233fc3418a1f19760ecc7794101802605844e58c2704520e7c0d78c710ef226f48f082510e523ae429e85db25ae322429681b30a16326c0808105034211fa0d9c40922a506be00982291396172c99c8a8d1d72326ca98850b1f6632220b0c01f2d7608f400881fc806f00dc03e823c806f172c41188db25de080400f807d09de4ba40ab82512b3232242fa81fb0766081a011c0231c7e01f46494023806e058471e8c910022008a0b0c03702c2323c0d792611a0106be0098c8f073e4d842114161806e3c9c0b08c1d131201bc12841619e4e0274037807d183901be0098f3c806f007c5fe8bff171a00449308ba4804738f4648951f1a05008620783d5003e1f1c0108b9319463294a20893f031a21a497788c7073e06ba010c7c7003e008427e8c0a8043103c1f6845300421de41f685d9003200241ea813f00a6039418487130d6e1e5c49691f1253e082ca208d108043103c1f684530ef2079c00c800907aa1c3c29682db058a0f3c438886f127a24b4b4394411c7d007e009822b006e2d8c04f97db00de1f1400f853f0ffe2b3200fc7c700de008401185cb006e08ac1dc809f0f8a2d8c00c801f2f8e01f4628840f0742318418196ab2b19008611580370f8e1f140378b6302ae592cb418d43004209441ea85030a5e14b41e6406f806e0ee43e3809f16c600641a1801f04565f1c3e2840f07aa0c0c9d181410a5a0f041a18401082e0e6a01bc7c503661f1c0b083a704a20e0401b838b16e100de115803707aa103a01bc06f036605843e383a707020944a2084dd186e00dc615406f82c21f1c1d38381036609442e8806f0456589c1ea8ab724f90e0661d809d1aad06ce3e381611aaa356461c85cd002254b465c406f874e0584115957904a201bcb1387c509ba0e02037c3a70f8e0944115957902c20f543e281b3013a35540378d56836730e40d98c36874f0ed4115858d0f8e05841d381d7033613ca1d3c013076a16340bc813b02e258cc3e383a6876b004c3e38161076a04ec20489d909e50e9e2798161803205841da827d074e1ffc134864d00120e7451343cd8b8e188c72592ac8743127463042678c1a183c169801504f5058613e801902c2099c038416187421f1c13e801900121f142048c4d02c256cc500807d0c6e19620b0c22b00321c3c0b0897b2d850e8613e822b00320e841d3c22b00320024aa68fc70d521c3c4bd82d2872b33b401d8c1c8713048c2bf433f8bb656c42b142bb85760cfc8a0834f22dd0cfe15d8355068e4532177c2f902710aee836905d069241820b9d42f1af905263698008827705cc09d81a5145e05244c283a913660044a9489d2829305cc09d81a5029204ec0b989d305762a7c0d28a2f136647544978a8f11b2236c93a88c715290aee0b9813b145e169c0d2424faa8e002209dc1df034a05cc05e813a83bf00ec4d541a582e62afa097c24504821334097418585de42d40044173848a09040b0c019025f553400440cf80da22ea054c013048a53f2038c1ff05b5008e0118db30076317a011c0cf1b95007e160978d0575006e005819b076a519c0ba87ff02e5004e20d807108ce004c00f80230036061475f81850152586c03881610bba17ac20e8019243e1bf43e995531e62538c11982fd0f36058405485dd0832004c01188b930d205f41b189b1025d06161c482da815306940548aa300762722054ca0d034a01c4009841d00360f3454d85cb03be00ec4d793d127ba27340c2824f07c608dc05441df834a2a6c50683cd074e2a1c4db87dd14a906961d381a50032002431086130dba2b644e28b4d1575069600980230c52007c00d81a5139200444f2952f032a2b8c0ef9446834b01f41d389bb0b9600640048071072a140c29185270be626e44a888d92b8e37040c2897082c30cfc038841d02c206941d3843715462a4c54387350c7e487c53f4437807610dc03886fd034a113c27c8503132a17ca227c33f0b8e172c5694437867e004c011801f0036272439a964c834b2a6c0b0c161138a06940b08a0d00e2107490f83a7086e0944a3289ba886f006400486250c260cfc3a9862112c225b41d386dd155203547434395872a01c20d2c33f139205863e2801900120cfc04e8ad904a2069431286130ea6004c07a856f0a9e2dc40ab81610716264c785826916c620844b4433f886e00ec3e987c11dee10dc3e987c10ade0cfc4f18c4114d510de3e987c1139a2664a9789c483bf) (q (ReplayFast.packedGroup 6 0x4022cec03b14bd166e3e0865a87c3062c1f0930324bd08162f3859d0b3608122f3c5e711461f6a395cfc705e90b261c082c88e330e648a742edaa9a0bb2380c3191fc11be61cc971a8deb113c2f584e08ddf18643068fc48dcf00fc43046e380d60092235c46b02751b8617f871281db03b47ef9023022e445a36ec059015118f631e86dd1f2e048c80c46dd823a5fc236dc6e72112407408c8f5482cf477c0b389168db3095c17a43e783c20f9a36ac38102021a3c38946d389ba0baa305c64d0c151b3e20c84e08d93004461746c7809e49745f646c58d125e2a35fce6d10ee3c02352c2b30a611a761eb97248d372d740088afe8d230c0409f467f8182137233ec4a30b8519ee02a8d668ce31c943c640ad88ca02b20e4c1c1046d06e60dc81c924b519be0b087be8cb30ef41df81c7057d19061498f768a130f1458385150a12390a14ec7d50c820a7485c42f180760bc4712464185461f5231ed0891f72045480e462b80765c1465243d98b920f62314c6fb0621189601d8ae48c471a9432584228c4305c4012461380762e5a301cc5100763662300c6af05a510b66ec803b18d90e461cc8391171109261bd90ec83ef0c8c10d412780760e5c5c94061848214b40818601003210942c98613027a01840938621056e0e9c00487bb0f91049e03081030a5a180409e973d044a184c2c980190482049c46583a707e61f22093c601084a0b6c16681030a5a1804263842d03ee109416d86130b26090417f83a680c314b4300842513fe040c09e8613098e09042f785df024e4d6419185b7095a018490d86430f4a07dc40483310cda0cd2030c6010b260904081852d0c26109409383a707aa04f4b9e82250032095415b87c104921b7c2658b25198e0ffc43e929f0f5e329463880610acd1806081852d0c061b4409e920b13fe12a422786430c01180e081852d0c0608a409f46218a5a1824270813d0bb61802309c03f0279182e32387128c071f24081852d027a00fc22f86fb19a61c4c15485ea8c03028c40445fd8cee04022fac03b002238aa2f5c64d04d210922f4d11f1ffe0b6487f45e586d23e84a1745a386c60d64a1744278c66109a2d0c63308e6241a064c2cd0191105e09f870102790b5616a84168b3f0b5441b426785aa099a038c2d500e102be16a8fe8801302bc004434b8696002200cc01900110ff61fe8008843f087c004459585aa2d922c9cfcb00110cce19980088b230b54729456f85aa230a2b2ca450011073e0e780088ac739f4004454f910600222a5d55500111526b5f80088a630b5442644fd8d92002227dca61001113e6405800889e70b5445942df85be0022277c2d5148d137616a96c2899b0b544ea41f783ee00221c0c3810011132616a8b38898f252400444a985aa5052252ca0b0011128e16a97c089430b54b47449d85aa552223fc2d52d41119e16a96c688bf0b5472a445d85aa3afa229ce61001107fe16a81fe88a30b54aa5444f85aa47fa226c2d523f510de16a91f8820b0414004425784ae002212fc25f001109b616a826c88530b548d942eb85d60022167c2cf00110b36166800884ab0954004426985aa09a2132c2d504c9109636a800888470b5436e42d385aa0b4a17ac2f50011107636c800884b30964004441b8d9e0022131c26300110986130800885db0bb4004435186a2002220cc6db00110b261648008882f5a3c1864085803200242b080848037089c00d83e28813066c1db87f103ae11f40b78d7d080353340124197856a0acc15383b314720b54a0a840d214210347a8840d0a8a4274214888b243a23840cb43eda2ae1d948c4409d9216415c53482d920a215248804085806e0942039ca01084a18dc2604037a0ae29a4173906722fe15248c74021804600dc042809d0802007c5d483ed073e4d841288021196e06349c2969a8043007c04e840117520fb40108085073e4d84128818d13c2277c2ec877300e60fdc088827d0766444c77993850a5a33ec192976910ae341c22494a50dde5112200c08507da498401043ed80e6007c5c98021010a027461183ed186e0ec40c58813190a55ec6c443ed803e2e4c1d9815987d2113204ec09d00e50216039809d003e302c56b8ca300e60d0c0108d0f2cd207840c585e7073e0fa4102939b0fb63464961859b0efa1dec48d815911461dac3b686310109004e00984a28593004c1644191802606421f1c0130dc10f3e0098fb0879b004c799437180260dc21dcc01311a90cce0098332876b004c48743a7802623d21c1c01307050b5e00982d68747004c9d943a1802632321cdc013237d0e0600986c48663004c3a3432380264252170c0131edd0936009977c847b004ca1b422b8026597a105c0132671081e00991da83fb004c34841fb802624e20fcc013265906ce0099356835f004c9ad41a18026347a0b0c01325c5056e0098928820b004c3634101802618aa012c013004901ce010801f01ea2e4c62e807318d900de01b802302020fb400f80110896007c0108011020a4d745c24105804208a400f9677167e103a080c037013b08a400c824d189900de03e801f004600844f48023004200dc04e8101073e06342e585e707ee044451d92e91a422ccc46b88db04a24aec46392ef270a51a4277946118360cc42fa8a1f08ea14b442983251dc904060108773125e) (ReplayFast.packedGroup 6 0x94463787350ba226ac310c01b16662e1a21dc9ab25ae3194ae38b870876089c1f14607816a03c2300cb8900222fd22d4c5a903ce35322d4ce45183105de0bb862086ab18e426186c12406000a1a7c1a10f7d0d261d28d52868f61cc3df407f805201fa15dc2bb06920b9c1a38cb486930d3c4e8434786920d541a39110869341641a49052869f0d3c7f883471ff90d3e1aa834f1fd916962f684ee8af703148f5430b80b201741858601062515b66a2803b186d0ece1208245030906e60dc83b28a9f0dccbf683408a8f0aa476145378f1e14da070cb5d16c21a6c07044bb873e1cd41418ab30976151a29bcb4516be2d7434d92b1162913fe01f8ea881ab0e1406a44b389662c6c67044c98c8a13161b583c089632d2412940d595fe035463a442796822bda20ac6fd021a13fa074c32d01d20f021f8c5730b06124c9f943b388c2595a1bccc2d0d0631921b4c36d07810c1e3648d4485d35fcc28b977485cb3dc47f09127224a409436b912084db271c01d8a9e832f065c0d4caef15ca01f40cb81a90f862bca0d4c1a915ce54bc57741a995de004457241978c4a2bb2070d52f15e903360708537082a0332070c96712a600444a740cd9c922562059c2511bad0216059808506d22202042c53d010a194cbb840b3810a02cc066804705d20d8c44040cd810a011c32980b3076614f4a5680e10952113c1db80cd046e3a72070c0850ca614f4a5682410a821bc42a740b3ae9202ca066c5770ada14acb7140b381663bd205bc2f705b502ce059853d010a52b42dc835100323c9477883490782095413640b384ca0214254836f089e011c29e94ad0a8615dc2b684d707e23b4c2d2868b093202940bf40859db6021406683631dea02cc150829f050e3c5c76382b11cb502ce0d48085032e095400c80cd06d214f41bc8465010a03341b18197035202dc77a86b700760fe47878f070c720bcc0598e7101c202d417e8e7e835316e404280cd032e0da42d4814782921e9205bc147016e3b4a0a3c19705d63c7205bc085019a0d8c77a8241010a03341b18369032e095417282c505e611942bb856d1db602dc3878490816f09040d48a6d05623c3c7388e5b1e4639fc01a80b7053e5844744814685cb00641728ef507323b6c183853d06f33b8c79242e5858a0bcc0d482e5091e3b6c77a8e711d8e3c8c78a828707110b9676d8e711d8e396c79180b705122b02136c399073a3b8a0cbc0cd032e1dbc132c26d1ce1065e2bc856d010a03341b182650aee124424b83f11da60d74154837904da065c2d2426d8c0e3b6a132c0cd0086191c3498268832f1c1433b40cd91020212059c4c51ce1021629e856d05ca02cc01f8197093a099423f86a5014a09b401b8085019a1cba136c6bf0962109c73183551ce9065e2a0853d2a7a0b94059803f0a7a065cb5c80a5056609b441e8b9884db1cfc1d28ef4832f02cc01f82410a860b6c0cb808f059a00920cbc0190aee15b405994fb09223a7409b8236816702cc00c8196816715b42bb84970c8e124c17285410a7a15ec13684c9142a47643ac80b2832f15b42bb84970c8e150429e875905ca15ec3d791d9016714f441e80b3032d1ebe2b68577092e0ad41de44b18d7e3a341aa8f2c884f1adc17386bf1d0a0d5477743799cda39ac1bc8e6887e339c416c8eda832f09445f9803b1721056629e801909de1f142084071806a1c3c385870300e21e448828427221101c601a82d90f2244a42139124804700641a1807114723fcc1aa8fa880171eec3d786b70f6a002c3e3801905da193421181970452007c20680230f8a1c3c1f880190f8a0bb43c884bd0b2a113c023844109621f2c0ac85072ebe31a20accca502b2308a3e5cb930a0e2e3a3ddc6b700161f1c00c819701ae008e3e280228b2b448421ac2d92201065e00c8435032e5d7c5ec41979b8a323c06a8b0880171c0c3d7840b00321ed43dd800b032e3fcc2f4870b0b2a0ddc7f74595803240143e38ff31f421d94485400b8f5e1ed43dd87c700321f2c1348595001609ec205830c8f9719343ddc2ed0f6b1aa400c87b50c921e7c21147b58f5e57ac38587b08e9b09dc25044358e9a10d464847b1803232acae68765081a05aa196c375065a053c73283c0884f12f421347af8f1a1aa400c87c7084619341d747ab875e00623c8d10315b6448a3c6d06f00311df613e8213a14a084c84f908107123ed21d9c01904da0ecc13445d58bae1754651477786e60d5c1e0477582f2276a39ec2790ced0a96152891886eb0dd456483c086e316341b846e3a2f21cf48a745718af615dc2a186e280d715c42ba806a8edf19343aec04304d11d3621a80d516151d1e354864d08451cbe39f8c528acf1aa439743c18e8e1f1c3a387c50e8e0f0429f8c51182a3104630453f8a7e00443a387c50f8e159c62f85cb1a42314229fc7470f8a14fa038c07105d91d26386872a8e8f180c39f8db118a6004466685cd278236d43e092b11b650f7e1ef840310fa221494f92cf2a864a723a0cd4f14751cfe01d873f18c20fdcc4386028e7f00ec1fb87c118be180c1cc869d18b91cf63b291728e77321464e875d194508160ca82048ddf187437745a1805e16820cbc19700311ce60c68e508027089400942838ba20a0a398c44d003106ae1db81aa8e5f0b4c00c472dacf204ea2f3c2470e3e))) (q (ReplayFast.packedGroup 6 0x482a124c9790d2658d4902970702de48f20fcc1f90a5a3c7478f82db2416273c3118973008e1c4c4bc80c12ffe07fe2ed81fe83f301840fc809f02b107e601f852d0de9035e03082410a5a131c2c989ff0492035c8c495db0bb6190c0ac860926da3e840bc815503f1035e89382db0a5a044433c8713060240ecaf080d68493449c16d852d02223e244b991f704921c1c17c918d21da1a045f64249851208a20fac1a30a5a461425b8111078207d427d900704fa027c7c4822f231211d404187e30fce1fb442a8e31000508be38382b5055646348ab90ed071a146a0fac4a92415056600d885a80ff006c34d8a40803f00fc2a382a90c1a09a200dc7c50032103404e87c7224e455c2059175003e01fc7c4801b0e56117c8c482a102b20aa4124401b803607d400c407f8036006403f81f581a2401a03fc01f00361f1c3e2807f00fa2de45bd85d9297e24d440f951d169d01fe00f801b013a102c3e2807f16f645d400c83e503e901fe16d840d22ae449c14f801f003602741fb8011045e068c19288530fca2ac403f903b009e08a617c90ec82b32cb459580e31651035e17d90ec803f006c00c900701ae008200dc09d081645d420691570f8e1f1400f809d081645d42069157224e0ecc3e387c50032006c1148ca5161a28ec18b88d918760ddc1bd9293229243b43c9815905560fb2114c7c50f8e0ecc2069157013a102c8ba801b01c608a4113839f172508a604e840b22ea1f143e383b3081a455c16e801b994e34cc6c683e90036309200fc229003e0d9c16e8d8c86cf0e7c5cb42dd8ee65d741f48c2283e307c48c742bd84660af42bc807307421d1a15ec241048a0b72128d1af0e5d04a615e812908a20bb435486490f3e108c1718e97025e1ca40ab80af01820f9c26c8251114256e41b3801f02d61c2c04e95cd0382244416182a502362ca215ec45105da1aa43cf8649084604a42ac85570e1e1cc426f412988a20bb435486490f3e108c171870f025211943cc8d0d057a155c2d242bd825211943cc84510e161c3c05795b912fe07041d7412988a20bb4354879f0e061c2c387864908460b8c74b812f015e030436481292b720f9c2d6816b05da04bc3e481a10f7e0bdc1f982bd0af20f8c050897287cf1aa432484ef07ce20e40b046c98ab2155ca31412986ce04a22d2c5a50f9115e611983ae8aef15e42bb46bf917e1dda348ce6506d11036206809c8ce30d0430f82d28ba3389470e850707890a7614e85d08be348a4b1f4595a8da4b7a2bfc2b315bd159e1188061046d11a60cd940904460be44fb4467a1de130c87a440f87260e7469243518c3218440fd835087df15cca6943e785a65adc226924a85770dbc15d83c087c70e6469f433f867e38221b9cc7f07d2306219fc65b0076004471683e508590a0e0e181c71a29084e159859083ff113433e41f1a2560b9c80541e38e8a1d2c08041a9a00a29c489240bf86e604ea038c27500e100863e28020813b006483787c7003201cc1d7864d0da60034134847f2d060fbc09783e301820b1404e870f0c7a3abc03e8b17169e0f9c5bd409d803201cc3c6870f027e03042b34073a14642141738fb480e357e416040238f8e008c205801902b201cc227827d0016136c38180710a821c9404e8e9f09dd027620583d50016135c109407182b2002c03980230e06135c0ff840b07aa00640ac877d089d008e0ac8023003201cc22780470016135c26d833f0f8a1c2c38186c3013a19c4ba4807111f617c405f831080e35d2400e800b0d860d6420782470032128427782a90bde08f4038415390c206a41cf90fd1fe6444c2bf9158813b002c3618359081e002c00c86710da65d2447d922902a61b240f8407382b2002c01181e306ba006419f8251013a01cc0ffc341003a1b4a0f1c5db115901ce00c870f004605641ae800b067e1b4ca3185db00e6102c50b407382b2008c00586d300321c3ca3185db04a200342f580c10d221c0c3e2861f2f220cdc1ac833f0d6e091c20782d5055208f408d846900e224240d4839f03c60a0c8d08b7880e308bc03986e2804700640ac800b067e12a423381ff08fe09f400695bd07821b4c00c890b004601c42ca433f88a21c7c1af879f0eb612a419f41598d7e0bb439586a90f3e002c32485e70e1e20e40ac85db28c6159a364c20f0621056600c86910016176c29e84d31d2e170c3ce872502b11afe00c82ed0d7e128c00e88be8d7f1cac00586bf00323a5c17192290f565e443d846bf80320bb4348c5c10b6a16ec345c5af09dd18e634887128c4b00ac48346238e123542310c2f9027917f656284bd1a46459a2bbc5770a8217f22f8d2290c4517467bf95f11eb913060088c78897701bc6318c710cb634b2037c7c500dd10ee368800a80df31c463680190876002c633806f15fa13045ec85152b96236446d9293118e12ec2f882511d323144b0b85d08be3006451a85d18f8e31ba25dcc6d15fa1454ae588db25de231c46c88a50b9200645c3839f031a571c6b285f118ca30b403684bb1472289a25dd4690cf2162cadb896b1da231a2037c43b18ce31b463887c7003e31bc5c384bb1e4e09440378c16887731b43e38c712a5e305c25b802115fa26ac63785d10b96169c21d83c10e521882010c7c70041165e90a85971bd117461288c6f18e231b42608b9b0782) (q (ReplayFast.packedGroup 6 0x1a3c115834e8007015413940018036428c001802b00fe00048c686fb0076000c0158b090076000c000918d005600140cb87090dfa4614586823300760ecc582850b0a0e2c0429a8383160e171c9e884ba800b00ac0d18236800700048c68709000246348939185023a40ec0928f8921460c248ba801b00561f7c11b823322ae0fe4383918905420c1c05284f7082a0ba2000c0050002000c8c2802d0e561b7c015871308be0aac7c4844f200e5e44090917e800b000c016872b0dbe43b48938005000e009c7c48a37009645d41fc9157056a1c4a025c04b05fa0b6a025d0ed000e000c8c2802d207639bc05a9006804f43b400280010e5600fc22f82b3231201348ab4007a24e000c0039184800b449c0019185000a001e0919006800b1cac000844f22fe000c8c29127005a1b7c389860b08be09a47c4802708e21b1a000c003230a401c0008123224d0006000800721d900060258f89200e0064016872b0056449c16d832110a621443e887ed2c0a029c000800505662d0406c404ba00e000c8c2802d0e5600a400390ed224e1b1c040846508e212dc906917e800f012c8038003230a00b439586df005640ec05a84e9022e19ec87680071f12449c38a8a2d01e5001e120803f055204ca001d12700063e24003811f200d001e00d802d0056109c015807f0e22449c003915707f245d400180b70581012e17c82da800f000c7c49127005a1cac02582b5054e462487685a117da28dc8bf883b107e487401d87ed10061f9c427832105ba12a480384b706860d8c0148a1b01b6419c2328007101215140b6404b805a00ac00d84268007006c16d9127005a1cac025900701aa43b433080cd056603c481d9607022a02d441d87ed000503c6015805901e103563959007007e449c016802b05525a0452e8465091246248bf86332c1e234c42b853305f240ea066c04b200e449c0168661019a197c81d40cd8096029c90e884f224e455c01682fd242e45d2053d157005a0decb06917505fa40ea025c72b007e117c8c4804b05660aa48ab90ed009b1cac3b2918f093a0d7cbdd404b8dbe1cac22f9189007e449c016802b04d2183c3168651231e428c025903b009a43b41e5884107da234c21e84652c1d013600f872a80970be417e84a0800700b4395802b164200ec06c8003006a12dcaf1917e805b449c0268f89005a455c150828723120ac4876402d8e5601347c4803f005a40ec8939007022a09f401580d5003205642bf96cb06860d648339149009600ec34d82352145012e0a2823f0062045406680b5246a1fbc40287cf02d2012c0d180a682b31cac016903b224e401c08a804d1f120354015864723125784876805d01e3181485140d594ae401c893827d00561644266844f062a14c401b8b071966006c06a404d805a40ec8939007022a0b6c13e872b009a0a7c15182890052455c8c490ed0c8e19ac17b91ab01e23ef413440f1a0ce09f4016903b200e02d439582410dbe0064167810101e20d6413840f1a2ea00ac0669149047e05143e687f501e20804259835325c100b60168f89224e09f41518289231228cc876402d8e5605648c29007005609f401f80590156449c16d812305f243b41459189091a45fc270802c82b300ac13e872b007e0164055848f2312449c16d828b045104ce0b38b2681af1f8c3f387ed10aa38c4365402b81ae04cc0ac802a81af035c8bf81331f121c448c48709224e46343a1903b026a428a06bc1330056035c0acc62105b5035e06b852f005d04ce0998137214504ce099885f005504ce01582fb05b500ae06b90ed00563e24099917f2b1e4624893828b0cba0564088872b089e3b2c1174133a1da07d48c4802b1f12449c0fc903b026204cc31c82da83f30a2c319865d00563e24088805507962ae441f884107ee1fe4469868508de461409b9007036e181a0fac72b0e2243b40158f8902b2035c0889127200e00b622f801929f6461420f84bd006a1c1c8c68081050e455c52b802d078a54841e14081a4420c84002972b10a500b652b83630abe463a015c02b0512449a015c15901ae00ac0408465005a45fc017d20d0e5500b608885a108e246243889184805700bc016802b22fe433c833865324365b2c1ae97bc8103013c0ac811101021fa446981f523121684142890722fe433c31880472436463c1b287172f7907d608891270d8e07e20acc72b01ae04440fa82c71f120c948c48159054e0b748764325858e3e2416d9007224e09f406b81110d260aac90690ed22fe1c448c2813d08e20c0450d918d0bf21f820acc2c71f120b6c89380d70cf20b0417c903b027a14bc906862302b10b1e16d9007224e035c08880a305520adc90690ed231245fc1638ab920760c040998712858f00ec8518131026e40ec374918483eb401c89381f51f120aa415b90ed23120b1c117d03b0262428a0fac2550782096436c9007224e09f406b8111064a0c9c42987e5075e455c0fa822f231107d60fa83a901050ebe13e82b5054e462487681f514350c9680382590db2035c088832522ae0ad4153918921da07d434f432584aa0e941e042dd80da462413e826f0cba168447082c122fe210490684a911a611941b286850c62463a0fcc707231907d62328473088245fa0acd17f0e86463206bc72b00c207e406b912703ea05620fcc1f9089e) (ReplayFast.packedGroup 6 0x1d843af8477054e0352074c5870b0a004c1db86fb08ee1efc3c4822b2b4a058412e80d581aa0b22065c70f12fd004e00985850b0e067c0cd86fb08ee1efc3c4822b068256940b0825d01d20b0c26487510c92065c0bf401380161f0411482ab3102004c37d81e91d9217043df85730ebe0d04183800b00e2453c89f83c721fa3b242d7816d137a0dfc5cc82f904ea08e40ad407180160e6416e40138f8208a41559881002601c45b986fb1a160d4c18a94df0cc608ba038c2290f820aacc408013016a06ac37d82d71a16032c12a825d10120c541b7807102b60e8c1078109066e0c940108308864b1b4c3878a31055225fa010c0010042289a038c015002e19c4038431582de270413a83a281970b0c0e0837480270dc42c68179002622243f8808d02b6083c184872901960dba184c00b060e05b434d93dd18f61534068825508d20bb2183c3d70e310aae00582ab157e09b4235872d0022055c0bc89b30e8225ba155c22b0e0e1c2c3df85730e56002c12d82b70556342c189895b1afa03cc11b42e9867217fa16ec39f0c010b1e005898d13050a6ec0b989a850b1a8421084c084530a1401d8229050f1f0463740a78016029c63b42858016318c008842c84f701ec02a426f84be1caa114c00b045210b211fce3311b508a600580110451059e37d81668453318cba9810d007631a4005803b016a1bec11483990ebe15cc2e5850b2bb25f3c4d2971f11b61cbc1bc87290e6a31ac3d9823f076e4db4a9080e90bb6483211fc03b170e059c2d795fc8453002c1f985cb007625543df8c690b5a1dc42e080b92bb2236446d92930f2a25dc3948c6b26da2e1c76485752bf9089eb2386bf04f50436086826e816b02d401d8229044e321a114c7c1045208fc05a427b87e61efc18982a70a9d09be4aa894b0dfe186a114c2290169094618d8054846b0954b2340b5801608d405a8b552a5e38443e08e0f25623742114c00b045200ec6328c8707b658e44a2888704a208d401d8c650efe0f6c1379809171509be01d8c652c72250c96793132342320a114c03b045108fe01d8c88846b002c706803b190908be7d0872a84530eec64242278076321451d88e3110e604463241f9801608da02ac00b03f200ec1148c3b0ada015431a8b8080ab002c02a800b03f200ec2b6822918764b344a192cf2e0a468439f8c35262630e4005822703f108a63e0800b03f200ec61c82278ada0e6434e805483f3002c697800b185e0c1c2b6892f11ae47c49728cae83eb448c7b884712241073e2399004836b3e0c2618f34834f3dc442c8f86832f00fc395416d801617d463e40b5801602d200fd125222620bc147829b21aa007c85d40d580161cac1768e9705c60354345816d09de1e8c3e4416d8e06059e00583f312c61efa06ac00b05da1cac35482e31d2e04bc1698167001a042445f87030e1e1e743e487891a16334c11b823d02d20354348416980160ab41e141678b8216f42d6801d0cf903a6ae080e882b3118439e41538016331c225865b07220ffc43f888525264b3c51d8c8f087232920a2c2f708d104ce19e827a82530bec0c24125801612c428a8fb6822f1cac08b82da816f0b9c38891250e5614bc9069121016e04a401d8125190104a600580b705ce1c44892872b0a5e48348908e07024b11cc7b88121826e01ca05bc72b096e12fc05b95a3003504760058c750022094a08bc14308be18e2079c19902de0762078c00b01e210b400592eb18f503c6005839918f5038e13781ce81b744bc7b984732259033600580cc81b3002c119906e819b08c483740bfa2ca45ac2618ac4816f130c1739120813b113c266859f006d01f6268844d05b5006e00d918480df07144e081b524b5008e173800080431d9400c401b86fa400a00cd00505ce4492005c00b05b6008405b809d081a002c00c8a27003603341bb8fef05ce443a010c019089a1f1c01080b7013a002c19484372e92036c33888bf018a008c03e801b019a1f1450080d90bde01bc35d85c30bb637b41ee8e3e80df006444681f080471f14037800b081a027407180bf07ca008a071c09d016e002c06640db81c60064206800b144e02dc04e801b019a036c17c95f30f8a02fa071c019081a002c51387c7013a02dc03e801b019a1f1450095f305f2036e1bd8c0505ce3f3206cce4f07ca3802066c0190036395c1738ffe804700641138367144d0086395800b80321adc0058343081a008c010843b095211fc06d87c50e1e1c2c01f84ff12fe322464380e31909008632281291cc9002e21d800b0032103405b80cd0f8a1b0c381870f0e16036c01080d905a9008625b802081b3002c35b801901b20aa44308b0d1612038c58540db8e1e1c0c00586c30f8a193405b86b7003201f406d84dd09420034060826914de0aa44b98b79169e2dec5e192cc81b701f4385870f0e06002c36187c5016e027420684b700320b5401080190bd2002c06c827d14020aa4113815281b319342f58591089e13fc373882f12fe2c8a06ac64902520dac3aa40cd8046103400c83690252132205fc63700dd02de205809c816b38340088c72814f00ec0088e1e80ff091c05f4067834e419202acd2f007630b2026c4610b12019c33b404b8e5e1cfc0088db0805b15dc2e1402b83f605843e4402782de0e6a003c6990cc21b0499d86e4800b))))) (q (q (q (ReplayFast.packedGroup 6 0x82c99a838300e24d842168b991e124da43948eb50781018e12381a5050e1f040b683670a5e08941c1807103ba4d841e08b99270a0f1c06186790e0e1a4c343876d02c224743df891f0b061d7c074895b00c646c422989f4818708943e0816d00e24d845cc852f0186025c07d40c3844a1f040b6807126c22e649c2818d016201b404580a3026206c48d8880f123e0cca058c58b0a7a17b429783ef0936126491f80b10b0a05840ad87bf01ee083c06186f3004a155434b4287848e0d9c0d2852f0d1a0a1c1b0839f041608941c18071031a2ebc3e0816c850f162c219849b0922022c04b8585041604c40ad42478a5e004412382e9044a1f041a184b31476236c977946100da4dc2123c247044a01c400884310a5e119414387c107ae5c9464c8b95099a32449c292a71c1513362839170850f01c40088111170e13341948287031a28ec01e874111ae236c39992bb118e4bbc1c3989b0c4a06c2266c011170e1bec08187c119a631bc01e87410b4e1ca40ab83c106de1ddc15382dc848f00442148247048a121c4d544298416025c6c142e9ab06061c105933500220df4259807108520f041df82e888530df43e083430ef247843948eb508510eee64d803b077502fe2fe80be898f0ae416e44c18e260c0416d400b8016174219fc00b067d12fe0058566897b002c2d442f180160bc21a4c00b06910dce00583728977002c8d244b380161802258c00b0d35038600580e08943002c29b426d801609b223fc00b0e5d11ae0058f9288c3002c35e444b801619620e4c00b039110f60058efa8877002c663442d801610b21cac00b072910e60058cf28853002c48944278016180a129c00b04a5108e00595fa87fb002c1fe44218016166a20bc00b19ed10560058eea881f002c70a440d80163b72205c00b19e9101e0058e0887ff002c59243f9801633aa1fbc00b15e90fd6005865687db002c54843c980160f221f4c00b080d07a600581e8870b002c1c243e7801633021f2c00b1d910f8e0059740877b002c1de4233801608ca1eec00b152d08c60058230845b002c11643bf80160efa1e5c00b1c250f1e0058e16878b002c5af43c3801631da1ddc00b1c450ebe0058cee8753002c70f43a1801638a21cfc00b1c490e460058e2a8707002c5fa437f80162fe21bec00b18c50de60058a5286ef002c52743718016374a1b5c00b17b90da60058a5086cf002c63d435d801631d21a9c00b17110d0e0058c7c8683002c63f433d801636c219cc00b18310cd60058cf0864f002c66d43258016333218ac00b17410b7600583c2858f002c6da42bd801638b2124c00b1bb908f60058dda846f179c26442198486090408b41ff80165b2c007826b2f660d640aa83fc822f239c15f805480c3176c90381768057002c01586d100c21f22015c00b00c200ac2e089cf0e5614a42548653008e110c32187c881b3002c1fa4061825e0184227872b025e0184227802b0d8610a4176406180c21bb4361802b0b8216fc35a89790c3e185c3e08fc90016004c15e406180c21b34329872a80c300ac21481a10056170416d82ed09ae1c2c38187bf00c2045c16083f3001603641818416822f16d42dd81170026086419a411781b2027c06640618952135c01585af06c6084c153835906ca4b841d08aad03fe4b64404402b801608f4030864b0d861b44381812f022e08dc01587c90f6e1bbc3db87b3079a128208bc00b00c204bc38186d10d86192c11e82c72a9a00ac08b87c8846f002c0428eab245107fe556923e80c3002c39580610a5208f429684d5010a3aac26785c31012194c25487110e120b6c0058241005607fc3e482dd2626128c13b8a7b05822ab41b192d883ff1ac408bc7b70e990186005872b09523aac0428047048208f411b8061022e0b6c1188417013e030412481ff101108de0058237046601ca11bc9ff0e5612a40238241047a0c549ba93590c860d9422884af10120c8cb838236862b002c11e87c90df625e40094237801608dc038908e847b113c11e830989ae1caa11ec44f047a0b1e74b872b05c648a211ec23d089e02bc00582ed018227fc36887c90f6e0b1c2bc423d825e27fc184800d003a03e411e813f0e06002c227812f13fe1b4432585b30b721f2401587b70f660c4c33a896507861af40b54309889e02ba16ec00b0f361f2216bc1fb02c20aae00587c8810b14f40428808850b002c755411d8016047414280b4830f002c0c34239801631fc0088e2c845f028405a422b92fe08a624d80b4836f185412086270ea601fa0d5c00b18d200ec6ea417f814a02d2074c58b012e521a025c2cf03c500be00581b6802708a405a801300aa2534005801300aa1f0405a816d005e172c341839d134a145c28585110d36029c6a5811c805f002c0098055016a1a0c9c7892524a600bc39c8600805f002c11487c102da31ec2ec8779016a004c02a8683271e247494987970d6e0e742738e2526fa1ca4025936d2a42176c017404b80161f040b6801300aa08a405a804b081e1a0cab18737030231ea009c00b0f8208a4009804b072603a40b6956326d2176463d40e98016004c02587c1045202f406ac03b10e6328a009c3f3001617b400983b701d21bec0f48ec908ee16ec2e087bf0ebe1d8406a8313061a35f412d82c90d161caa06ac00b0df60edc76485c10f7e) (q (ReplayFast.packedGroup 6 0x1ca031c7a3003500be3d185df0bba1caca5690010bba033c3d1801b0a5e018c2ef811d005e0fa2067c0c30f46006c3d187a103e21c443958fe1062e015400482b30041018e0318701018500e61ac83631fba00e47d140638f82171403185f311ae4a7c11e8fb9007617742ef852f016a03c40678ca12c7231aa078c03b192658e463340cfa60e18fc0ab8729019d018e01d8063184600be11e802e80c703c40318ca4847b1e8c0d8c01b02db04dc00440cf8bba177c3d1872b295a00da009c01300760e447498013007605b420592e50479004e1a181b1081609b423580630186328c1618b9500263244637839707ae3af2009c0cf04da11ac0d8840b0026328c03180c3153214a4207850f213d0b0e067826d08d606c420580131946018c0618343033631bc1eb80bd08fe475c02a9715063622147e192cf0e5246848cd8c9f25ae3242136c6f9068506c60d88ca2819f03a423580cf04da0b0c205939b11ae328c11985972342327c16c80b5087e4cdcbe942d9a5be142c6489769081d0b0e074846b019e0d0c11280c3194631bcb8292cd08fe250c96791a123365e4c64f8c91216202d2074c34319463c1465180cf04da0d0c112894707e6030c009840f0a1e17dc471888718de0f5c05e971501d211fa0d8d7130685033e1a18c6f07ae2e540c68397194608c40fc810300c611ac72587ad127e250c97792cf0362033c2fb42bfa2f243241a69144854b0b3c17642378d121a3c11b832c851f0ebc14783c522490a7622d9657077d09fe2c780b484e7098420d81848477206c5bb827e842f0b0c02a81f5853a0a943ea86411ec1073e01d8b7e838700ac68641538b0a15d4227845f0921033689d8473226902de17b83cc80a710bc89c4049892e02d2021c3a90076325a00cc4b30629002e0fd93728013006400480010642033400580b50086482c05b8711039e4002021c00b016a033400480010642006c0fa847105ce4002005c0090e56033411d822b0c8e006416d813d020e1a4c134804306020fc406084a30286014c3df82ab00921e3c08184e100361194118858f092642442cf809d0016167401d873a819b0064066852f019a0024395844f003204f434984c0819b0024395802b2419002606682ed02a609cc7738273016a033438581a90012070c239821684e7054c11dc52f0031087e34380b4842f3cd416c8f6c838710d480041538e1603341768153045652b4906858b089e12a424c85851112006409e8143020608c20a9c02b0455033638580190e1e054a040c11f1f6900660618099019a0b6c17c81c3000202044308711000e0a4400c41b5846601ca066c0c30e1e2182040c86106421c3c000404f8a5202d201acf51214211cc84e40099ee20d84892400780121c3c000870905b61cac06680350186070c00381b5224a44a434c862f009e020447041b5809e047c80290090c5e1a645f6808184e620ec3d388e511620aaa003c0c301323dc47c38f8b0c5e197434c81b5008e001c10f84652c1e0bf447888d31f02234442b9258800f1a6431784b7000e1b0417e89011f02215c3d48080836b3e2c34c865d0c5e3dc411d8f83036a085c209800711f2240446788570ef60206c09831e806b0444296852f241a02d41238287057e3dc479a8f83036a00d404042bf809e580489285a122410336004870f0e5600043848019057e02d41908473019a14b405b920d20010c867b882e71e690336061870f000200642398321023e03348004321819a448215fc001003218bc232852f018603340e1865d0d0a23c4479921d11ca238410bcf711f063cd43328f8a83873d9c86a811f1f990336395844f09520b041db808383f201ca004c22b07ee050c09e80090106054c176920d295a113c254858b05820edc24c835b07ea161406685af07c9054e09e867f0981053e74b85c281070fdc09e84c104560fdc0048055057e4834a56858b247e119412a8047058204f40a1812f02221adc38181492f4a0e041c4814f02a603dc041415388ca04447ad8153010708c40d180830fce0c820a9d3df042e50bc392834702a5053e0e186ad02fa053c21e92e102a7132c0a943f9869e0aaa004c02b001210946a882da87ef2184061435b86ca0d6a190c85507ee0c8489443f7907e2154b0a832121a90e267b88f851f163db41c48f3482273dcc7f18113204d0fbe09f863d01850a6617e82ec827304e414c42ef85de0be414ccf2f01850a560d082aa85270a5414982991ee10a4e14f82931ebd0a567be90c1052a444a1e7c19b02c10f1653290ea851f0a8414790d4875f4554889828b21b90d862399120852f41d414b90a0866745448a9846f22a90ba6891912508de4482065c70b01950a1e7c5918108e6462a123cf6721ce11cc875420b8a5e02d20b0caab080104ae012825b2c8d03ee16e8255077d024604880b481c300ac21240c38186038401d8b0d12422c22061c0c309421f041e240c380762c24061971307ed03a61e78054818712c401d8b0907f21f04258803b2ea62c2a058c3af0076307a031c01307e6091c031803b034a030c1128b93073231b407487c107ae0c1c651889302560efc16e89bd02ae1ca434980a3193a56645da80b081d300ec1cc8c6d0f820f5c6518893025626f40ab87291d4e3272061c1a50851018e12381a506ce1f040b685d900c6) (ReplayFast.packedGroup 6 0x93600e84a484930074127423d803a0b7a106c647235501fe120807e83fb007420c40ab88ca02aa0fdc465088502d624c80b483cb147405a41df8a4602d20e7c4890169072629580b4837b149405a4097812e02d20dac483016906ce34980b48147028c05a41b18d1a02d20d6c485016906a624680b48307123c05a417d891602d2045c08b0169023e04780b48137026c05a41718b1602d20b6c4590169059609d810082a7073c18a414f86e200ec633414986d600ec5c341479b420c9a09ec61306fd04867e0824882370ddc01d89a88233077c1b4411386f200ec4d640b7848602da082ca3b031a0e5c40a40f1854e0ad400340e78e220792071d6430169033e49788db25de231c46b92bb151606542e681ad081a057406180e70f0103361c08712813f027c06140c5a46e0e1c0718054814b54bc1a040a18226028408c811f1f39028679b81151e89013600e81fb0141012e026801d009603ea050c1050f490136906804d01421a4c50440a1808e194c7b180a1003a051a050d20d009a09043c38785049901361208653295a01343a2879f02ca00b402694ad0e9e483402583ff0a5e030c0fc8cf8809b090432980471ec600b4026802f0f4a07ec33982c1051a0152026d4ad008e194c7b1920d00960214016801d02920132041c11b00ef04f4061404dae5209043d285b303f6116427a814b0b1648fc2978709009a07e4041404b805a011c04294ad241a194c7b18077005e5ca42c58241009607643eb85810332009416d879b0af5012e0508047295a48343298f63262614042c5804b0afa284c211404b8482011c3298085295a48347b193130a0201dcb94802f0142275c153804b05b61d1406286af2f060292062c02d0482011c3298085295a48347b193130a0201dcb94802f0142275c153804b037a1c4c2408b750ec6185c16d858b0f3615ec22a8a13096a23dc1198189041e594a025c2db003a012c2f686af0f72029631d81e28097012c22c87610ced02860168047295a483403b802f2c8a501c041c2db015204e203bd4ad2626011c3298f630a0248343498077295a1ab498980470ca63d8c280806f808e194c7b18085048200740a487a50b6601bc0fd4077a95a1ab498980470ca63d8c280920d0b160904016801d010611f4153814702e2162c23e9313053a00743c1807700af0b8417e8057080e0a0c0614083a95a09040168177003a04e4060807782920b6a016c041005a00e432994ad241a3d8c98980a50a0100e6017872a805b00bc016801d05e900be00e8148805b00740a4920d295a01043298f630482007416d802d0146022c504826b2e520b340d9402da41a120c02086531ec6578ca56958f005a295c017874f07fd00be06184c101d900b62c58241003a1e94b9481fb005a05f40a594190cda1c4a016c0c306b60954b59846101d90076004802d0e56117c0a9801d0ca612a41098a27005e52b43a7876503e100be015801d805a0b6c017801d089a139200ec02d0e56002400e8213144e065c142826908be054c13282db00ee00bc041808d0eca07c43cd8451024215ec22e942f0369007601682db0e56002403b802f0ca21e94251801d0ab615bc53d401d805a0b6c017872b0ca21e9425181c90012117c0a980770186007412e80552fde0c5c0d181f1019e3fac3b28039144d007601682db005e1e94251801d00121cac0cb86a509e6060c15d402d81421aa416980c5089a1c2c0978009005e1e74066864d00590336171814e805b0314006826905520a1401640a18e1e1e44176864d001200fc13480770da2030c078817f03f241ba03bc0a10e1601da050c07701420bb474b802f05c608f2063c0cd1ef5028603b864d01420b6400440a184da05b405a80c700ee1e7c32680a11216002410981a90eca0cca0c4c20d031106a603b802b30c102860508076818f01dc0d480a18f3a04bc136802f00121aa432682c314e60a1411882d303de00b632686a9018e1c0c01640778e5601dc32880a1023a14bc26084ff027a028c134411d823a1caa050c72b063e09b405a920d0392028408e815280ef0c7c16d872b076609b401787a50946003419081c900ee02d405081530c8e07ec3448268814311bc0d8407785b600bc3d284a3001a1e143c3872b076601dc32381fd04d101de13682db113a00bc3d287870f0a128c006801d065a0ecc395831f064201dc2c2816d05b6030400e800d076604f405082310e260bfc1cd432d876615d42c78231073614bc12686e086431e143c3802f0ca652b422084a9089e07ec1ad81fd01465e2a18fc02b241509b6136807285b3028c2c8426d850a3a74136906e8587027c2c8426d805e08f63ce84ee84230bbc08b4189841e08440ad412186be127204ec1890795018e1ae851506cd00be3d185dd0bbe018ca56802f0242027405a815308de072680080232241054e89280232009027601780630f460484004809d00e604c416d85030b5e028c050815304621b84111412180c6047622f8008813b1e8c2ee85df00c652b40178503018603c405a80830f42163c04e845f0c8e124c22b85090d261d7401b409d818603c405a8503295a020c2c7849b0922029422b8055024a142404e83ad144d03c628b851304a5018e3d1872a805f1e8c39585dd0bbe52b401787a300c600243d08121019f0e14c2b80370392))) (q (ReplayFast.packedGroup 6 0x34c0098051087200ec1ee81a303f251dc0ee839f0a7e0aac1f986fb1a1607a4014825b02f63c24394854f0d7e1efa08ac1a300aa0454091c1f9006504560d1803b00a210e4069810300aa0ec416e818d205a0aac409810d0df6082c1d4915909d2454a088c23b05250376326859081a71f04069803b00a210e401482390efe132c0d1833f05ba10aa069c01d00a210e4265807584aa00e2028c1a3040208c40288023a10a039c38780231f69014601d805100da377c1cf81a3040208c40c581e100ea034c82295170bae17641e3801305b209b2069c1a3040208c4019803b210a01d418e8853106601540ae815f067a092c12a907480eb068c1008231210a01d484f81231f6901d60d18201046200cc02a9085007601440368ddf073e3ed40698115078e406c2ed805900ea095c12a8111039e05c40f2855d02c6043a03ac03320ea0d2c10a909c80a3068c10082310102068c10082310186068c10082311ea2062c01d80090066014403a9085063a21443f681e10a0600247da813901ca041c10183a9105211244558eff09e2129c06e4051801200ec842831d10a61f947a881e102920f1c0618503037a0ea424f8fb52f8a225c1018051292505260e480c2828f145c021413382da02d2090c4d70fed020684280811ea1046e05180c28227041c09f40ef86ba14141e140e780e641bc33f83ee81c30154019c0ef006641bc38582f2806700cc7a880e120fa0a2484240338066038482d40338066364a02dc16f0332075a019c0ef29f6117c01f827d0c8e0834019811300b606b40c183ef00b21b7406085a301f607fc11785bf0b32043a02dc03f01ce06fc02d80ac8227117c0e880fa81cf0a1432395410d2900ce74a80331ccd038607782b1210a039c13e813905f20384090811281cf03bc07381330562046a099c0ef04fa28ca073c0ef01ce1c340c240e784fa03bc17c866b1d86039c08dc6db028103be8428297017703bc099811b028e193405d906f05f2084c09c40bb84fa0bac05d414782360b6c7da90a1210a0bec17c871320360454341820a8237046c842412186b20484bd3413381de0d6413e8270824318443068132823741f414590a082331c3c31e40ef81de4212089cf51053e423a070c30301c103be84782a1214102ee070830320360384842813905624284150908f00ba0c14121906f05da0b6c01f80bb1f5e0454387813e817702ec85285190f4e03641e782dc81c3121c01440cf809e1c4c0708228807b27fc0e18424805300f41be8029085a00440a381130236068c06740b7834202da075c10304420fcc9ff40d780ba02aa014c42d029200f41be8011064e065425e8029288e039407581ab1aee627c0a740b39442162405581b48063082c1144029805204c4018811901ca051cbef842c806300a4098814704360024216803d032a0df425e80d72a5e24bc4579447116a048446b88db0062055c463807701de1f0400985a70416109c05993910b1a0154079823481df086c0048113023612dc0e482c3035649b429d80ee81af086c01481310716063c01e837d028e065421685e3125e235c46d88c700ee1db406b8f711db22304236820a81af10b401e837d125e235c0988147032a511c2f684bd043600242f181a301ae396472d88c1088e2dd43dc8f8b09da08940d540d7832a24bc457944711b6231c65880d71561063e01e837d028e086c0048121067e03648da8fab223e146c7c04029885a00a40a38011023300f41be4029843610b401481190242165c28185070282041c0d54029843610b47a880090226046c0a7813905c6030c7da80e50356140c0e480290bee112446b853911524824aee818f0326129c97a411984363d4484287c10df6004c852886b058241f406182ef0231086e117809f00aa00f41be842d312624ba043c0870126066c081816082331c3c16d40b381660dc41e4863e81fb193c0fd40c584fe08bc0ea403d807610b41cc803d00261f042109353024100f621680fd07320c2c0628a3b0b4e00f447184270e52221c0bc9665080a152c12840fd862a03140cd813101fa0884009842d067e4abc09040fd818a0c54098842d061604640cd85dd2cda086c0f681ef0506009439480fd010e5bcc0a089250a060b6496795cb029d03160a4842d072e063431a81210f82004c51d8741020a0b7c2d3803d11ae236c0ab806d084e1ca495d88c725de0ff4c4d83290cf2031218ac42d2e26051a185c03b18d60c2c7a3842c8437066c081821a84430fcc0818220861700ec216842124e6004a17ac0770186040c11842e38586041c03b42df801201b4082411182225f8a055c111015508ce08886b8821f0444087422d822208ca0fcc11103f1050e088822c8187050c061413f827e030a0a0c141018507260e480c2837b06f40614097812e030a105c20b0185028e05180c28117022c061422f845e030a16cc52d01850b0e29080c2844b149c0614135826a030a09bc1370185025604a80c2820f041c06141038206030a044c089018503f607e80c281ff03fc06140f781ee030a043c087018504c611280c28127024c06140f981f2030a08fc1310185035e08f80d68373071c0dc42c1851228da15dc0150615002e0fe800a853b007427c4283803a158a136c1fd147909ae3a382ea84cb00741a8425d8b921752127c01d0d9d) (q (ReplayFast.packedGroup 6 0x1a640d5400b801603ba052c00b014903a600580e880c7002c03141ab80160d520d4c00b0691068e0058372832b002c25d419380160b920c7c00b0875063600584148317002c275418780161b2a0c2c00b0dd5060e00583c28303002c64e417b80162e4a0b1c00b06cd0586005835c82bb002c63c414f80160d4a0a3c00b068105160058ca48277002c19c404984661c4402441158d661a9c16d411184b21caa047c6470e9101e6180808280df0444344806f09c10136047804d0d1201e2026c04d03fa023c088c6f70e25023e02681fd011e27fc9ba40fd845a427a047c04d03fa04ec047824f28aa12b40f180fd008e1caa06fc2cf2f35026e2868146811f023c0d98078811f002c1e0804d03fa1cac03c84c10106028c52b817f069203b203cc04d03fa093c037d21b0e550136005804d08fe140c394839300521dac0058925124e4b3c44385f730220d9a02bc27f0b1a07ea026c04f0016013402a847f0d06002c16c851f0e22449418d83c32706478cac4404d809a013a028c1f90101013616c800b08fe07f409d8265011e177c00e805106ae39941a5813b0e22195402682770895014604d801d059a002c09d82650bbe007412c804d26ea16cc04d85b903fa227413b805101be09340fd841f08fe1dc401487c1011e140c28f893b0e222ab496c811106ce0d041e18449022a0e2c159807906a63ab40bb806f00ae06e208ac6c500da11e444d929f067e1eb2088c27d074a001c15982ca81c758e401440d183f2423a04dc1fd05b5023ebe4813b04ca0cea00cc09b003101a62c281bb01690176b6c8069011e02d2022c255076e3c44395403b8146038200cc08f0049003e30686110591002e0058013001e151400c81a5131606da00cc0450782002c009800f0e6a044400c85d3007600cc02a817f076e038c004815704aa284201dc03b008a0f040058013001e1cd408880190a8a08b4117800901a2468446d88c72e9a0172068c03b0016004c0078735022900ee01480190016044413f8045078200ec0c381450262004c00787350a8a1534a0e80d11266231c9cc805d8ece015433c805c828b10240704111828a00cc02a81110016004c0078819003215141e08255076e00a446f815703e61caa0a2c1110016004c0078735103200642a281452342613c46d8157118e06dc3b383c10cf21a0c02e8054828b0444007800b0026206400c85d30a8a00ec1ee833d029e015402e867902b901761db825516e6159410b805d0382027c788822d030a06240a2415d8e6a35a4014414f801e002c00987350d0600a41ce81808223002c009800f0e6a0444068854d00510446007800b0026044400487350032027c02a80330262045621c89ef005104460058013001e5b3401440f5813e0382064c5430b6e16ec064802481a7066c13f80d32e6207540ba8d7d0271034e0cd8b3104fe026c04783b902c2009414c85a300b50116022800e80ff066ca2c400b8f82002a008c22d045d002e014800f0016468446b91f10022174c19f92e501a501462d594a6801700ec15e80290efe079c00783dd00a2007400c85d3067e4b3449e893f10e2474c463802f00fe01549cc9391271e1ca433c803904c203d438996f90dee0ea4005892b078d03d602781df078e24ac1d4407f803a0edc12a8de107a60922028c0f5001e174c01d8011234223648e99389064a54b4163400f801e006601d805107060064a6d8028801f00ec03f839f001e044421c814f022a03d20a7c111087200ec989801324c2045415e411182224c4c155819b111205fc046809f007616343f883b702f20f741f9810d0746056c1d4942f0a1a053c8b8915306f643a417c82a905d9053e0bc93130466176c99987751f420c22088c03b067a132c3e083f30df602e400987bf0e6e1d7c01483470656452c42295b10e55003e01d807f073e053c21c800f00760cf402a838f0052132c19583f30df602e41de8347227d003e02a803300760f740ae813100aa003c00481cb1261003e37d83f30262066c02a800f0396057c088810b013104461d1825f0221057e00b85a30221003e0bc819b0bde163429e81d902be005c007942f2db202ac147830d035255040d882cf0bce15820afd64704be35f46fa83a282bb4c4c155414f807601fc014811518820af208ac0290f82004c2ec877925ca21d441282c52526491416d407f80fe09fc2c682f125be235c8f8803b00220cd40f083e3281901fe2e68011007624bc46b88d910de49d4949814f002600a425e93dd1ea61de49a0951d2ebe1ca40ab86b702ba04542b08eb700fe0f0416d872b058a011c32983d10fee0ca4408836f02aa01541348033059a08b40e58025041603fc041415d8d6e17342f182f1096e130c25c872b10f652b4786414f8052004401d814f066a1f049e783a0829f24bc46b91f10bba4c4c972892f11b6231c46c92750b9a004401d832525921aaca63411587d600a2028c1a300a2004411880e100a224bc46b91f1002200ec08a802926ce053c12a92e50649053e39586b72ebe052601c8012822b01440d18011046200a400e8013125e236493a951d2ebe0b9c84240d3805236043e0841680a3052408a80510872040c06980130bb2068c15583f30df607a40388cd300524da41978f090a7e055c394814f04aa0aa4004414f82061bec1134149822a) (ReplayFast.packedGroup 6 0x11143fb817100220a9412181010a82018413e85810b0e5fd2030c06100ef0044385872a80cf35f405480ff045a0202030c06700c211dc03c80b900220a943898117008200bc21287f7036a0aac0d086770181018603b806700aa034c03c80b900220a9402080610a7a033c01687f7025e0bb40b881b5059a0a541da40cf8a7a01042f780790172004415282ed025e36dc166832301e20ae4067954108c604041da871b0e461a42078c079012310943894061808217bc03c80b900220a9417695db03f6111412282cd0e2615dc0be81b50122136c26981fd064600940f6806081a701e400880d280ef0154008807700f2034e17682fd010501de03c80b90022010439582ed05fa034c3fb807702fe050c08c40d380220346212872a819f15442a9837480cf01e400880a101a6019a050c04105da0be404140678142033c121807901720044152805504ee04040688011054a090c13b81010a8209d403c872b05da0b3417c8083055a019c0a695bf01e20d141e040f1850a06bc2f8406786ea179c03384c480ef028c03b40a1819e004402a80a101a70bdc17640a180f2004407880d300820282069c2750022034a050c2ed05f2028403b40d384860ee40c480d281e30424166831081a7090c1d382f905d9034603c80110e4a1c7415f83c106da0abc156911f22ee3e048b990c922e211d4ac940cf848601e405c8011054a0f5402a8277067e03060d0866e8173192cbc340b7848a02da042c2ef05d901e6008806f8e1e1caa02ec07900220174020806e80f30044176406f8e92084202ec05d00cb0044395405d8c960482025c2fb022d011e02882f48023011c00883c100ba012c90d86530352019490880d3227e0cac0144065878206a413e80f1002617ec1e0404780220174329857f008e578c1ff80d105b1011e32980110afe017402383ff22a5011e008805d07fe194c008857f00ba034432980110afe486c15482b704fa011c05187f7096e109416d87130002437488987fd060240b2030c5890b861ef40dc405f845a17bc0c485c280bb0044025805f00ba133c26a84d70ca6011c90d808504820b6402782db03f60aac00983c10e6e17b405c85c30af601840bb802500520c3ca17877924f20632030c08d010208b4107809880bb004490d805f0ca6011c03c81fb048201bc02e933300c2023402585db00ae02140b282ab0266020c3af806480f3004490d81b30022486c0bf805f00de01e4067406f884a017a02ec05f084a0044329804b0eae283c4228fa10022017c037805d0bb6194c0238057010a03040b28065010505962d884e280bb004490d809f00ba05942f7822c818309044e780c103ad059602f80112436011c0428241013e01744b28dc7032208b2099c06f09c612b40b240d3856a0a9c13e800680d30824014405f80be004490d8653008e1fdc0bf804b00260f0402b827d0e6e034c1d281b300d204cc15380068267456c35681d880d3066c034822d0415034e008804b00260f04066c5a702c5017e008921b0ca6011c3fb817f0096004c1e0827d072603c439b81d30d5a4262025c04d0095017600883c10ca6011c90d841f00da027c0bf857f0fee0134009805d00be5e4c2e588db293a231c98c851f0305017e0b1838d211d017604f817f056e427c04d84252df1016e1d6831b2225004602f80110482016c32980470fee52b40bc80d3009609540cd8171050a01740ec835906b605cc2d7807f0555017602a94ad0ca6011c3fb8171010a563caf181cb00ba0a3a008c25501c2016ca56805f02f2194c02387f702e2012c12a8241002208b40e78679041604cc05a858321220d6c2d681d50de203320e7c01304aa01540dd83ad039e10e468e8028839f08fc51d41bb82c64efc51d405f84aa017c02d8653008e1fdc025825500aa0aac10581c302060fcc37d8cd30c522da40dd87128393070c01483f3060d070e118803280b7016c25f825501c10676b64835f285d017e091805480b7070c02d822f039e0674329804700ae09541428085048217ac01e84e3139e12b425780191be606641af80b326ea0a5202dc19d0ca6011c0fd936d0e52095402b81d102f24c4c0e1806d00520a14042841f00aa004c341805f0392076c02d84af0bd60b6427141db8d0601b44b2844708f6227c491839d0ed10726a5d87670262246c491892523e2227c967847b147615a40b192910871017e02a80470d0602ac02c805f0ece248c492889f259e4e0cbc984ab0085070e0ce8653008e015c12a8285010a09042f581c303b607ec0e881c901e600942bd82da83b7095402385eb009e076c03cc07905b5076e02781c304aa011c2f5819d019e087c4e782850ca6021412085c305b6020c25682fd07f20cc49ba41c3808e194c02b81c303b607ec12a80470bd6013c4ff41db84aa05e40e881d303b2066c11641d79d5a00920ead7b30e4d06762d684d509b6176c2ef819d05b62184aed8713060229ba0cec653008e07ec120822f05b6020c18082ab05fa1efc27e81a081830b6c060808280b7194c023805700b6194c0238057048200940ce81d5003207ec0e88d8e83ab0754b6581da83a35eccb6592da8393011c3298057033a4db40bc836503b1070e16c803c832b0e640ca41c184fe08c20dec2fd281106ee17c82b1010506e63908410835b00047cd903701df)))) (q (q (ReplayFast.packedGroup 6 0x11e09782c8806f002c0048037041606cc10f81b107e21c2c041801b04de0ecc00580f901fe040c012823103820b24395833701e637cc2e081d4807b000c118832302b60f541f980710eda246c492929f259e2cbc1f392df028900de0058009003604bc007803705b61cac12a86950cd219ac333803d059a09bc03380250ae201acb2b83b5046100f633386690036002c004872b04aa0a142a187110006011c0988b75032a02fc1ca81612e26094a01bc00b0195001e0c98287048e001c0d695e105123e1a00dc02900360f0400a802b017a063a015c62b02c500561e087c10026558c00a401b826200a41e0801b00261f04001802b034605840a381eb02c500ae00183a52e0a0f9c0a283d9082d008606c8312803f1b1441780548037558c39b81632e1610e200ac0d502c5002e010800b005e0aaa005c00b032a005451381cb05b900560058195023e008400a86f700360b6c17d82ff0e5604dc015833f003d00ae0e580fa8037000c16d82ff032e1cac097958f0c8e117c34a82cd045e022c01291b1080e131c230911522c245740c28ff4802b000c010811f026e1c4c33c958f067e0ac418980d9026201c426380bf07ce35d4129400b826e002c00d80150e25006e01780210555002e00180a3026e1bf401582b3006e006c00583990e06289a01bc02b05660adc051809f026e004412a83ff066500ae381872a804300a408f81370042027c37d812f04620fcc669807100560aa4156816a80431f040748055004208bc341829b0375008600180550df61f0408f813700da0b740e183f32b3607240b0814f0306058c12e802080571bec1888313059e09dc05b86110da9008628392868037000c00e879117a609ac00d401fa1be40bc88a915f01da5782001c02105561bec01b800301220134001802b006e08a402b803d039605fc02a804f003d015e0268003005600dc114803d02fe038201ec04f007a07e4842404f800600ac01b804d045200f418b805502fe07e4073404d805600dc00182e9009a00f418c81632f3a23649498029009a00f418c81630b9600ac001877927d61e5a026c021002500de027804d05ba013c01b81cb009a038201bc021055600dc1f980030e16002402b802105560ecc383804d00aa00f47c2807b043e06c416b80df0181015e38583b3006e1c1c01082ab007a21b41f9809b043e06c416b80c12f3600241674051829e21ac0a9404f8042004c33c803d009a015402d81630b96013c9df85f2809f058c01b803d0a1e21b40c1404d806e00f40d9804d10da026a026c03d009e07e40148679009a008400980290cf2558cada83c111b6231c028989b0026062c9ee40518b1a300a027c1b3005219e4001803d213e145c026c29b02c500de0108013000600f407e822d006601540d985170319008600e800303fa0182001c003007a008420e8037009e023c088805500f61cac16d826305f2015c0d340378006008420e872b006e000c010825900aa098c323803d009e07e404c80d703960a3a01bc0210006096402a864701750086010803d006e02040268059000600f4387851f05b60b34087404d804200f480d8f6b210900de00180d1025e00840018079007a10947ca82db059a00dc01f8051037a026201bc2e103ed00863888003084a0b6c16684fd025e1cac03c89fd007a08b40109375009a0a74198836504aa0674afa828f00a9008601e822d00420fcc1554021800601e427e812f0e1210944fe83f8802b0adc39540038e1e1cac004819708be000c24e86a5004207c2001c0090a0600f403e804f00561c247ca84e50b8a176c00181f900e5000e395819700020074009802905b60b1409780370dba023400a82d1015609f415482d507aa000c0b1808900fe348411c4003803a004c18c8eed204a435489481812c82000a046c2d3004a183c0468590806f00a4395816f02aa10dc01b818102ba0f5c776403d85b200f2044c0290ef2058c25e95352b69021601f802480ef016408f80f72b060092032c1c30462046c02a403d80ee00f4004806500560214070900f01450216118809f00ca002402a8231045e024c37a86832b9900f603b802b003a004c0428103005200243bc809f01120254270812f007a04fc35b81892ebe059c0b1814507da4b9a042c10300ca01dc00e82ab0df6316c1f98cd30e2647743548267007a0d3a03bc42500c10196385811d00c30194270405780b202aa020c0790022018403b805700820284473405780f201dc030827d0172004415280a90c3202cc33a8673016a0a1402b81f505ba2dd404240578022018403b80a9054a02cc142827904fa01e405c80cf02fa015c05640cf80f201dc05c806104fa02a430c8011054a02cc05a86730cea1624176801108a606640a5815102d2132205ac0110a86114c17640b380f2004447380b30e2602d430e80b9052902d60fe802c816701e438980b90cee05b421287f6815301e403b871300c209f405c8011054a02a473d88e7050202d416e8057038e06fc059853d0aee08f40db40b38b1202cc0da84630fee041cbb340b581720ef416e81c72fda04bc08040a980f202e403b871300c209f4212802f088a1fdc0b880b5015217b415540b58b063b0c05a40a980f201dc3898425015202e422287f702e200441528243020215040308589036a206a054c0790172) (q (ReplayFast.packedGroup 5 0x19e401a401b8002006c84f87112141006e00084711ea1005e001801f000e005c0a282530036039408380431dfe22ac4a080e2803f0004105801f012e030a00fc20b002e007c0d2801b01f203fc01280650006005c1298007000208bc13f8199280e5cc406281810782055c2e79574803f040c00dc017028a005c00d8029259a24fc9778001000e04e40d2806d010e05ec09384948037005c21c8007000200cc02a801b008608940a0806d013e0f840bd401b800200cc02a80230892081200bc0030042005c00f809d07ce000401980550046142c2fb88d7253e006a011c0010416028c0a040218206000c00b80072e260e5200fc107044a000409f40178002005c112801f028200cc84f80550a22028a00fc107002f007c00b80b10ad60eea00fc0170b92040c014802107760fec00f40218002040c112813e803f082c000803b0281005e00b80e5000204e4036813f04164b7c46d92ef11ae4a7c00f8007005258e4a30813c802f141c000800b002d007e000801f01ca002c105822f0185007e00080f50271005e105909e800f000c00383c102c2000400b80c3003e0334009401f80060f040178039005a0e4c05f82b30779005e0018163000e058410592df11ae236c94f88c7002e004c3e0814700374b340144017ac2e0f02003c0010046001c12a8055000200ca003c00100de044c000806f02c6001c84f400b8b2a3bfa003c003000d0006014800100160022000c0010e0e00da000c00b0001001e0b08507030500060008007009e045c3818128800f01bc000c011001600c400b8611003e04d438787090036095402a800111fe008402980c70d3206ac8988f750522435a000c01f00161c3c003870905b60bdc00d825500aa004419f8001007a3cdc7c780ef1f1900f601880db054640348c980ef2321008612a88ff120a0a341b296cb002200840d3818705461fbc23390ef209a223c87b40218512069a00fc00b002208aa003c0170c32004400580310482007c1158135002e1c2416d8611000e187c17b80c0803f004402c40178016006c004804d0432005c378827304c2012a00bc0570016013410c800900360104018806104de0b2416d872b059a095402a801f00261f04341806b002e00f4098802102c6029409d4021875a0082035c0252bea28fc0ac4021850a005c2a1803d02620084339867516ea455200fc01b00160024395825500aa0b6c16686170432003c137804100620a143c7829502b203240128007003e19d40af8b750385019e972813a80c3002402080598e1e08aa02bc00b009a0864004801b026a0b2437b804f808208aa026c7070016002401bc041006d) (ReplayFast.packedGroup 4 0x19a002c005002a00a2002c3f3000204bc37d800b000e16142c3819b033e1efc09181f90f121e2c02a8d0b000a0034ad2800880170fcc37d85c103de07b43df875f0ec20026023812f001202bc15d8084800f000c000812f07e60f9400b82230212042c10e810d0f821bec00780110016002405780071102045401f85910f160e6c0bf805f0bca1fdc2f0401782ea009a005c6fb008200043e0810d07e608741f280110446003c084810b01ca004c09780170396002c12a812b0a920a9411b84688017000c0368001025e015402d8125014e05840b1919b0016235c4718019257622a41d58df3032a06eca1e812d065215a41458386802f000c1f9810d000204bc37d81d9076e005c11980490b0605b4337401780aa0fcc0868001025e1bec00b822907e2087c337401781362a9a008c003039a071413f858d0012026c119804504f63e12007c10907e604bc37d860f001e001e00482d5015e0b4c16d82a901b900060018007002e004403680010f82004c0c6886b0b960e5400d810500a1006e117809f0a2260bc02a4001802e0fcc0088017000204bc00d803f00ee081a00dc0010e561c0c07540118002006c00881b301c10046004801b000200c40088033210a3d448509075249e1a8a00dc0090036000484e805d0185006e000841f0036))) (q (ReplayFast.packedGroup 2 0x1c1ef800106320c6c02a825507825c1401440078006000400283e70a2a466c46c88a52526001c006831b00aa095400483c0801b001419f800300020014201888525a64b3c8cd83e68017001419f97250291002605e8028800f000400e94c1002500163e08013000a063451d88d711c647c444380293022) (q (ReplayFast.packedGroup 1 0x172403440018006001c0318000800f00240098007000a051400e8001005200ac1ed8b2f07822514443971500ea0152004c78f000a0aaa003c3990016) (ReplayFast.packedGroup 0 0x1800702c200140a3800102c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39549 : (runProg 6 (evenMask 217) (s39549,get4 s39549 0) p39549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h44 h60 h64 h70 h78 h87 h88 h91 h93 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s39549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R (R Z7002 u30 30) u70 70) u94 94),(R u1 Z3 1)⟩,⟨Z724,Z4307,Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5035,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z5745 u93 93) u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z164,Z3616,(R (R (R Z7323 u16 16) u30 30) u94 94),Z164⟩,⟨Z991,Z4557,Z991,Z991⟩,⟨Z1864,(R Z5157 u78 78),Z1864,Z1864⟩,⟨(R u60 Z2643 60),Z6174,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z333,Z3817,(R (R Z7598 u30 30) u94 94),Z333⟩,⟨(R u87 Z1190 87),(R Z4759 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R Z5287 u112 112),Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6554,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4079 u93 93),(R (R Z7779 u30 30) u94 94),(R Z508 u78 78)⟩,⟨(R u27 Z1372 27),(R Z4905 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2237 107),Z5479,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3125 45),(R (R Z6848 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7091,(R u65 Z31 65)⟩,⟨Z775,Z4362,Z775,Z775⟩,⟨Z1742,(R Z5067 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z5772,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3663,(R (R (R Z7365 u16 16) u30 30) u94 94),Z185⟩,⟨Z1007,Z4583,Z1007,Z1007⟩,⟨(R u45 Z1898 45),(R Z5182 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2700 49),(R Z6265 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z366,Z3861,(R (R (R Z7653 u30 30) u88 88) u94 94),Z366⟩,⟨(R (R Z1224 u23 23) u56 56),Z4789,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2079,Z5326,Z2079,Z2079⟩,⟨(R u113 Z2930 113),(R (R Z6589 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4137 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,Z4927,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R Z5602 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3196 128),(R Z6897 u70 70),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7154,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5092 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z5837,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R (R Z7444 u30 30) u94 94),(R u65 Z232 65)⟩,⟨(R Z1040 u88 88),Z4648,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1961,Z5214,Z1961,Z1961⟩,⟨(R Z2757 u56 56),(R Z6353 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z404 u88 88),Z3884,Z7693,(R Z404 u88 88)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z4833 u112 112),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5374,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2965,Z6734,Z2965,Z2965⟩⟩,⟨⟨Z602,(R Z4168 u78 78),Z602,Z602⟩,⟨(R (R Z1463 u91 91) u124 124),Z4956,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2327 109),Z5632,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R Z6930 u16 16) u70 70),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3560,Z7253,(R u65 Z125 65)⟩,⟨Z927,(R Z4531 u93 93),Z927,Z927⟩,⟨(R u107 Z1830 107),(R Z5126 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z6012,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,Z3763,Z7525,Z272⟩,⟨Z1105,(R Z4708 u112 112),Z1105,Z1105⟩,⟨(R Z1992 u70 70),(R Z5261 u93 93),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2801,(R Z6464 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z472,Z4016,Z7744,Z472⟩,⟨Z1343,Z4867,Z1343,Z1343⟩,⟨Z2205,Z5441,Z2205,Z2205⟩,⟨(R u107 Z3042 107),Z6788,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4235 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,(R Z5004 u93 93),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5719 u93 93),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3351,(R (R (R (R Z6973 u30 30) u70 70) u88 88) u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R (R (R Z7006 u30 30) u70 70) u94 94),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),(R Z4328 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1658 128),Z5046,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2502 49),Z5754,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z173,Z3620,(R (R Z7337 u16 16) u88 88),Z173⟩,⟨Z995,Z4562,Z995,Z995⟩,⟨Z1876,(R Z5164 u78 78),Z1876,Z1876⟩,⟨(R u120 Z2661 120),(R (R Z6200 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z340 87),Z3823,(R (R Z7602 u30 30) u94 94),(R u87 Z340 87)⟩,⟨(R u87 Z1194 87),(R (R Z4763 u78 78) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2053,(R Z5298 u112 112),Z2053,Z2053⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z6571 u30 30) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u43 Z516 43),Z4092,(R (R Z7787 u30 30) u94 94),(R u43 Z516 43)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z4911 u78 78),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2241 107),Z5487,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),(R (R Z6852 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z7112 u88 88),(R u1 Z36 1)⟩,⟨Z811,(R Z4426 u93 93),Z811,Z811⟩,⟨Z1755,(R Z5073 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z5778,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z189,Z3680,(R Z7377 u16 16),Z189⟩,⟨Z1018,Z4592,Z1018,Z1018⟩,⟨Z1913,Z5193,Z1913,Z1913⟩,⟨(R u113 Z2714 113),(R Z6276 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3866,(R (R (R Z7657 u30 30) u88 88) u94 94),(R Z375 u16 16)⟩,⟨Z1254,(R Z4794 u112 112),Z1254,Z1254⟩,⟨(R u120 Z2087 120),Z5344,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2946,Z6612,Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4145 u78 78) u93 93),Z579,Z579⟩,⟨(R u60 Z1429 60),(R Z4932 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z5608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3226,(R (R (R Z6908 u30 30) u70 70) u94 94),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3522,(R Z7186 u16 16),(R Z87 u70 70)⟩,⟨Z883,Z4466,Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5096 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R Z5855 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3722,(R (R Z7453 u30 30) u94 94),(R Z244 u70 70)⟩,⟨(R Z1065 u23 23),Z4672,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1966,Z5221,Z1966,Z1966⟩,⟨Z2770,(R (R Z6368 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z420 1),Z3934,(R (R Z7701 u30 30) u94 94),(R u1 Z420 1)⟩,⟨Z1311,(R Z4851 u93 93),Z1311,Z1311⟩,⟨Z2175,Z5381,Z2175,Z2175⟩,⟨Z2982,Z6744,Z2982,Z2982⟩⟩,⟨⟨Z607,(R Z4184 u78 78),Z607,Z607⟩,⟨Z1483,Z4965,Z1483,Z1483⟩,⟨(R u45 Z2331 45),Z5642,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z6942 u70 70),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R Z7263 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z932,(R (R Z4535 u93 93) u112 112),Z932,Z932⟩,⟨Z1840,(R (R Z5141 u78 78) u93 93),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6046 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z304,Z3769,(R (R Z7533 u30 30) u94 94),Z304⟩,⟨Z1114,Z4738,Z1114,Z1114⟩,⟨Z2006,(R Z5267 u93 93),Z2006,Z2006⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6476 u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z480,(R Z4032 u112 112),Z7754,Z480⟩,⟨Z1353,Z4876,Z1353,Z1353⟩,⟨(R u43 Z2223 43),(R Z5458 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z6801,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4252,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1591 27),(R Z5010 u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5725 u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R (R Z6977 u70 70) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7023 u70 70),(R u65 Z22 65)⟩,⟨Z753,Z4332,Z753,Z753⟩,⟨Z1678,(R Z5057 u78 78),Z1678,Z1678⟩,⟨(R u113 Z2508 113),Z5760,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3637,(R Z7355 u16 16),Z177⟩,⟨Z999,Z4567,Z999,Z999⟩,⟨Z1884,(R Z5170 u78 78),Z1884,Z1884⟩,⟨Z2670,(R Z6240 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z353,Z3833,(R Z7641 u88 88),Z353⟩,⟨(R (R u87 Z1198 87) u88 88),Z4771,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2060,(R Z5306 u112 112),Z2060,Z2060⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z6576 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4103 u112 112),Z7798,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1416 27),(R Z4915 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2298 45),Z5498,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),Z6865,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7131,(R u1 Z40 1)⟩,⟨(R (R Z826 u78 78) u112 112),Z4431,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1770,(R Z5079 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z5801,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z193,Z3694,(R (R Z7402 u30 30) u94 94),Z193⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨(R u109 Z1930 109),Z5199,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z6301 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z384,Z3875,(R Z7668 u88 88),Z384⟩,⟨(R u27 Z1266 27),Z4803,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R Z2097 u112 112),(R Z5364 u93 93),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2952,(R Z6717 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4149 u78 78),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1433 60),Z4939,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2319 109),(R Z5612 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3237 u59 59),(R (R (R Z6920 u16 16) u70 70) u88 88),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R (R Z7218 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z907,(R Z4514 u93 93),Z907,Z907⟩,⟨(R u43 Z1802 43),(R (R Z5116 u78 78) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z5899,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3739,(R (R Z7459 u30 30) u94 94),Z261⟩,⟨(R u87 Z1084 87),(R Z4676 u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1972,Z5240,Z1972,Z1972⟩,⟨(R u120 Z2774 120),(R Z6401 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),(R (R Z7734 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1321,(R Z4857 u93 93),Z1321,Z1321⟩,⟨Z2195,(R Z5403 u112 112),Z2195,Z2195⟩,⟨Z2992,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z611,(R Z4212 u93 93),Z611,Z611⟩,⟨(R Z1491 u30 30),Z4983,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),(R Z5708 u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3322,(R Z6954 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z150,Z3591,(R (R Z7295 u16 16) u88 88),Z150⟩,⟨(R u27 Z945 27),(R Z4547 u93 93),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1850,(R (R Z5147 u78 78) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R (R Z6066 u30 30) u70 70) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3793,Z7548,(R Z321 u23 23)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4749,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2018,Z5271,Z2018,Z2018⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z6498 u30 30) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z489,(R Z4052 u78 78),(R (R Z7770 u30 30) u94 94),Z489⟩,⟨Z1357,(R Z4884 u112 112),Z1357,Z1357⟩,⟨(R u107 Z2228 107),Z5464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R (R (R Z6820 u30 30) u88 88) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4273,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1608,Z5014,Z1608,Z1608⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5731 u93 93),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3378,(R Z6990 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R (R Z7056 u16 16) u88 88),(R u65 Z26 65)⟩,⟨Z762,(R Z4350 u112 112),Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z5766,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z181,Z3651,(R Z7360 u16 16),Z181⟩,⟨Z1003,(R Z4571 u112 112),Z1003,Z1003⟩,⟨Z1888,(R Z5176 u78 78),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z6253 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3854,(R Z7647 u88 88),Z359⟩,⟨Z1215,Z4782,Z1215,Z1215⟩,⟨(R Z2072 u56 56),Z5318,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2916 u59 59),(R (R Z6584 u30 30) u94 94),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4124 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z4921,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2306 45),(R Z5598 u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6891 u70 70),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R (R Z7139 u30 30) u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R Z5086 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z5823 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R Z7424 u88 88),(R u1 Z201 1)⟩,⟨Z1035,Z4628,Z1035,Z1035⟩,⟨Z1953,Z5206,Z1953,Z1953⟩,⟨Z2742,Z6318,Z2742,Z2742⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3880,(R Z7678 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1301 u91 91) u93 93),Z4812,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5368 u93 93) u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2960 60),(R Z6725 u70 70),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z594,(R Z4156 u78 78),Z594,Z594⟩,⟨Z1456,(R Z4947 u112 112),Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z5624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3242 128),(R (R Z6926 u16 16) u70 70),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z7236 u88 88),(R u65 Z115 65)⟩,⟨Z922,(R Z4524 u93 93),Z922,Z922⟩,⟨(R u107 Z1818 107),(R Z5120 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R Z5993 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3759,(R Z7507 u88 88),Z268⟩,⟨Z1098,(R Z4704 u112 112),Z1098,Z1098⟩,⟨Z1983,Z5246,Z1983,Z1983⟩,⟨Z2779,(R (R (R Z6457 u30 30) u88 88) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z460,(R Z4007 u93 93),(R (R Z7738 u30 30) u94 94),Z460⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨Z2201,Z5417,Z2201,Z2201⟩,⟨(R Z2996 u124 124),Z6779,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z615,Z4224,Z615,Z615⟩,⟨Z1575,Z4989,Z1575,Z1575⟩,⟨(R u45 Z2339 45),(R (R Z5712 u93 93) u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,(R (R (R Z6962 u30 30) u70 70) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3609,(R Z7302 u16 16),Z159⟩,⟨(R u87 Z981 87),(R Z4551 u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1859 u44 44),(R Z5151 u78 78),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2628,Z6110,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),Z3810,(R Z7568 u88 88),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),(R Z4753 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2043,Z5279,Z2043,Z2043⟩,⟨(R u120 Z2821 120),Z6538,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z501,Z4070,(R (R Z7774 u30 30) u94 94),Z501⟩,⟨(R u27 Z1362 27),(R Z4896 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2233 107),(R Z5468 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3115 45),(R Z6825 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4291,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1630,Z5020,Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R Z5737 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z6995 u70 70),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R (R (R Z7003 u30 30) u70 70) u94 94),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4318,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5037 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z5746 u93 93) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z166,Z3617,(R (R Z7333 u16 16) u88 88),Z166⟩,⟨Z992,Z4558,Z992,Z992⟩,⟨Z1867,(R Z5159 u78 78),Z1867,Z1867⟩,⟨(R u60 Z2648 60),Z6178,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u87 Z334 87),Z3818,(R (R Z7599 u30 30) u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1191 87),(R Z4760 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2049,Z5290,Z2049,Z2049⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6558,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4080 u93 93),(R (R Z7782 u30 30) u94 94),(R Z510 u78 78)⟩,⟨(R (R u27 Z1382 27) u59 59),(R Z4906 u78 78),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2238 107),Z5480,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3134 109),(R (R Z6849 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R Z7108 u88 88),(R u65 Z32 65)⟩,⟨Z776,Z4363,Z776,Z776⟩,⟨Z1745,(R (R Z5068 u78 78) u112 112),Z1745,Z1745⟩,⟨(R u113 Z2517 113),Z5773,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3668,(R (R (R Z7366 u16 16) u30 30) u94 94),Z186⟩,⟨Z1008,Z4584,Z1008,Z1008⟩,⟨(R u45 Z1899 45),(R (R Z5185 u78 78) u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R Z6269 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,Z3862,(R (R (R Z7654 u30 30) u88 88) u94 94),Z369⟩,⟨(R (R Z1225 u23 23) u56 56),Z4790,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2081 120),(R Z5341 u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2934 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,(R Z4138 u78 78),Z565,Z565⟩,⟨Z1425,Z4928,Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R (R Z5603 u93 93) u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3198 128),(R (R Z6905 u70 70) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7167,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5093 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R Z5838 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,Z7445,(R u65 Z233 65)⟩,⟨(R Z1041 u88 88),Z4652,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1962,Z5216,Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R Z6356 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3885,Z7695,(R (R Z405 u70 70) u88 88)⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5376,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2971,(R (R Z6739 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z603,(R (R Z4170 u78 78) u112 112),Z603,Z603⟩,⟨(R (R Z1464 u91 91) u124 124),Z4960,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2328 109),Z5637,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3294 128),(R Z6933 u70 70),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z7255,(R u65 Z126 65)⟩,⟨Z928,(R Z4532 u93 93),Z928,Z928⟩,⟨Z1833,(R (R Z5138 u78 78) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6034 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z273,Z3764,Z7526,Z273⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨(R Z1993 u70 70),(R Z5262 u93 93),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2804,(R Z6468 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z475,Z4020,Z7745,Z475⟩,⟨Z1347,Z4868,Z1347,Z1347⟩,⟨Z2206,Z5442,Z2206,Z2206⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z6794 u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4236 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1584 27),(R Z5005 u93 93),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5720 u93 93) u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3352,(R (R Z6974 u70 70) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R (R (R Z7007 u30 30) u70 70) u94 94),(R u65 Z19 65)⟩,⟨Z750,Z4329,Z750,Z750⟩,⟨(R u128 Z1661 128),(R Z5049 u112 112),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2505 49),Z5755,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z174,Z3632,(R (R Z7338 u16 16) u88 88),Z174⟩,⟨Z996,Z4564,Z996,Z996⟩,⟨Z1878,(R Z5165 u78 78),Z1878,Z1878⟩,⟨Z2664,Z6202,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z343 87),Z3824,(R (R Z7603 u30 30) u94 94),(R u87 Z343 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4766 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2054,Z5301,Z2054,Z2054⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z6572 u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4096,(R (R Z7788 u30 30) u94 94),(R u43 Z519 43)⟩,⟨Z1413,(R Z4912 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R Z5489 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),(R (R Z6853 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R Z7114 u88 88),(R u1 Z37 1)⟩,⟨Z820,(R Z4428 u93 93),Z820,Z820⟩,⟨Z1756,(R Z5075 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z5781 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,Z3684,(R Z7383 u16 16),Z190⟩,⟨Z1019,Z4596,Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z5195,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z6284 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3868,(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z377 u16 16)⟩,⟨(R u27 Z1255 27),Z4797,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2088,(R Z5347 u112 112),Z2088,Z2088⟩,⟨(R u60 Z2947 60),Z6629,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4146 u78 78) u93 93),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1430,Z4935,Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z5609,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z6915 u70 70),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R (R Z7193 u30 30) u94 94),Z88⟩,⟨Z904,Z4467,Z904,Z904⟩,⟨(R u43 Z1792 43),(R (R Z5097 u78 78) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R Z5856 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z249,Z3724,(R (R Z7455 u30 30) u94 94),Z249⟩,⟨Z1067,(R Z4673 u112 112),Z1067,Z1067⟩,⟨Z1967,(R Z5236 u93 93),Z1967,Z1967⟩,⟨(R u120 Z2771 120),Z6372,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3946,(R (R Z7703 u30 30) u94 94),(R u65 Z434 65)⟩,⟨Z1315,(R Z4852 u93 93),Z1315,Z1315⟩,⟨(R Z2176 u44 44),Z5391,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z2989,(R Z6764 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z608,(R Z4186 u78 78),Z608,Z608⟩,⟨Z1484,(R Z4980 u93 93),Z1484,Z1484⟩,⟨(R u45 Z2332 45),(R Z5645 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R (R Z6947 u70 70) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z7279,Z139⟩,⟨Z933,(R (R Z4536 u93 93) u112 112),Z933,Z933⟩,⟨Z1841,(R (R Z5142 u78 78) u93 93),Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6058 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3771,(R (R Z7534 u30 30) u94 94),Z309⟩,⟨Z1128,(R Z4740 u93 93),Z1128,Z1128⟩,⟨Z2012,Z5268,Z2012,Z2012⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6481 u88 88),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z483,Z4044,Z7755,Z483⟩,⟨(R Z1354 u94 94),(R Z4878 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u59 59),(R (R Z5459 u93 93) u112 112),(R (R (R u43 Z2225 43) u44 44) u59 59),(R (R (R u43 Z2225 43) u44 44) u59 59)⟩,⟨(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),Z6802,(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4262,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1596 u23 23),(R Z5011 u93 93),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5726 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3372,(R (R Z6978 u70 70) u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R Z7031 u70 70),(R u65 Z23 65)⟩,⟨Z755,Z4340,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z5761,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3639,(R Z7356 u16 16),Z178⟩,⟨Z1000,Z4568,Z1000,Z1000⟩,⟨Z1885,(R Z5171 u78 78),Z1885,Z1885⟩,⟨(R u120 Z2673 120),(R (R Z6245 u16 16) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z354,Z3842,(R (R (R Z7643 u30 30) u88 88) u94 94),Z354⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4773 u93 93),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2062,Z5312,Z2062,Z2062⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6577 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4104 u112 112),Z7809,(R u43 Z530 43)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z4916 u78 78) u112 112),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2299 45),(R Z5501 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6867,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7133,(R u1 Z41 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4432,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1771,(R Z5080 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z5809 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3696,Z7406,Z194⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u109 Z1931 109),Z5200,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6304 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z3876,(R Z7669 u88 88),Z386⟩,⟨(R u27 Z1267 27),Z4807,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2102,(R Z5365 u93 93),Z2102,Z2102⟩,⟨(R u60 Z2957 60),(R (R Z6719 u70 70) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4150 u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1450,(R Z4941 u93 93),Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z5615,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3238 128),(R (R Z6922 u16 16) u70 70),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R Z7227 u88 88),(R u1 Z99 1)⟩,⟨Z908,(R Z4515 u93 93),Z908,Z908⟩,⟨(R u43 Z1804 43),(R Z5117 u78 78),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2558 113),(R Z5968 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3741,(R Z7502 u88 88),Z262⟩,⟨(R Z1093 u93 93),Z4688,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1975,Z5241,Z1975,Z1975⟩,⟨(R u120 Z2775 120),(R (R Z6414 u30 30) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3983,(R (R Z7735 u30 30) u94 94),(R u65 Z449 65)⟩,⟨Z1322,(R Z4858 u93 93),Z1322,Z1322⟩,⟨Z2196,Z5407,Z2196,Z2196⟩,⟨(R Z2993 u124 124),(R Z6771 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z612,Z4214,Z612,Z612⟩,⟨Z1492,Z4984,Z1492,Z1492⟩,⟨(R u45 Z2336 45),(R Z5709 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3323,(R Z6955 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z152,Z3593,(R Z7297 u16 16),Z152⟩,⟨(R Z959 u23 23),(R Z4548 u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,(R Z5148 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R (R Z6068 u30 30) u70 70) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3794,Z7553,(R Z323 u23 23)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4750,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2020,(R Z5272 u112 112),Z2020,Z2020⟩,⟨(R u120 Z2818 120),(R (R Z6533 u30 30) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z495,Z4061,(R (R Z7771 u30 30) u94 94),Z495⟩,⟨(R Z1358 u94 94),(R Z4889 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),Z5465,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3108 45),(R Z6821 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z689,Z4274,Z689,Z689⟩,⟨(R u87 Z1618 87),Z5015,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5732 u93 93),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3382,(R (R (R Z6992 u30 30) u70 70) u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R (R (R Z7059 u16 16) u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z772,(R Z4351 u112 112),Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z5767,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3652,(R (R (R Z7362 u16 16) u30 30) u94 94),Z182⟩,⟨Z1004,(R Z4572 u112 112),Z1004,Z1004⟩,⟨Z1889,(R Z5177 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2687 49),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z360,Z3858,(R Z7648 u88 88),Z360⟩,⟨Z1218,Z4783,Z1218,Z1218⟩,⟨(R Z2073 u56 56),Z5319,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u113 Z2921 113),(R (R Z6585 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4128 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1421 27),Z4922,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2307 45),(R Z5599 u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3185 128),(R (R (R Z6892 u30 30) u70 70) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R Z7141 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z5087 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z5827,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R (R (R Z7425 u30 30) u88 88) u94 94),(R u1 Z206 1)⟩,⟨(R Z1036 u88 88),(R Z4632 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1955,Z5207,Z1955,Z1955⟩,⟨Z2754,Z6320,Z2754,Z2754⟩⟩,⟨⟨(R Z401 u70 70),Z3881,(R Z7679 u88 88),(R Z401 u70 70)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z4827 u93 93),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5371 u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2961 60),(R Z6726 u70 70),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z596,(R Z4160 u78 78),Z596,Z596⟩,⟨(R Z1460 u91 91),Z4951,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2324 109),Z5626,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3246 128),(R (R Z6927 u16 16) u70 70),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R (R Z7239 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z923,(R Z4528 u93 93),Z923,Z923⟩,⟨(R u107 Z1819 107),(R Z5121 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R (R Z5994 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,Z3760,(R Z7508 u88 88),Z269⟩,⟨Z1099,(R Z4705 u112 112),Z1099,Z1099⟩,⟨Z1986,(R Z5258 u93 93),Z1986,Z1986⟩,⟨Z2780,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z466,(R Z4008 u93 93),(R (R Z7739 u30 30) u94 94),Z466⟩,⟨Z1337,Z4862,Z1337,Z1337⟩,⟨Z2202,Z5433,Z2202,Z2202⟩,⟨Z2997,(R Z6781 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z616,Z4228,Z616,Z616⟩,⟨Z1576,Z4990,Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R Z5715 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,(R Z6967 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3613,(R (R Z7308 u16 16) u88 88),Z160⟩,⟨(R Z986 u91 91),(R Z4552 u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1861 u44 44),(R (R Z5152 u78 78) u112 112),(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u60 Z2636 60),(R Z6124 u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z330,Z3811,(R (R (R Z7569 u30 30) u88 88) u94 94),Z330⟩,⟨(R u87 Z1187 87),(R Z4755 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2044,(R Z5280 u112 112),Z2044,Z2044⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6540,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z505,Z4072,(R (R Z7776 u30 30) u94 94),Z505⟩,⟨(R u27 Z1365 27),(R Z4897 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2234 107),Z5471,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3117 45),(R Z6826 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4293 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5028,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2491 49),(R (R Z5738 u93 93) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,(R Z6997 u70 70),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R (R (R Z7004 u30 30) u70 70) u94 94),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R Z4325 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5042 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2498 49),(R Z5752 u93 93),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z167,Z3618,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z167⟩,⟨Z993,Z4559,Z993,Z993⟩,⟨Z1873,(R (R Z5160 u78 78) u112 112),Z1873,Z1873⟩,⟨(R Z2651 u56 56),(R Z6186 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z335,Z3820,(R (R Z7600 u30 30) u94 94),Z335⟩,⟨(R u87 Z1192 87),(R Z4761 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,Z5291,Z2050,Z2050⟩,⟨(R u120 Z2869 120),(R (R Z6569 u30 30) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4082,(R (R Z7783 u30 30) u94 94),(R Z511 u78 78)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z4908 u78 78),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2239 107),(R Z5483 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),(R (R Z6850 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R (R (R Z7109 u30 30) u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z808,Z4364,Z808,Z808⟩,⟨Z1749,(R Z5071 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R Z5774 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3672,(R (R (R Z7367 u16 16) u30 30) u94 94),Z187⟩,⟨Z1009,Z4586,Z1009,Z1009⟩,⟨(R u45 Z1904 45),(R (R Z5186 u78 78) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R Z6273 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z372,Z3863,(R (R (R Z7655 u30 30) u88 88) u94 94),Z372⟩,⟨(R (R Z1226 u23 23) u56 56),Z4791,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2082,Z5342,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z568,(R Z4139 u78 78),Z568,Z568⟩,⟨(R u60 Z1426 60),Z4929,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),(R Z5606 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3209 u94 94),(R Z6906 u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R (R (R Z7179 u16 16) u30 30) u94 94),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z5094 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R Z5845 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7447,(R u65 Z237 65)⟩,⟨Z1042,(R Z4656 u112 112),Z1042,Z1042⟩,⟨Z1964,(R Z5217 u112 112),Z1964,Z1964⟩,⟨(R u120 Z2764 120),Z6362,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R (R Z7697 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1309,(R Z4849 u93 93),Z1309,Z1309⟩,⟨Z2155,(R Z5377 u112 112),Z2155,Z2155⟩,⟨Z2978,Z6740,Z2978,Z2978⟩⟩,⟨⟨Z604,(R (R Z4172 u78 78) u112 112),Z604,Z604⟩,⟨(R Z1465 u124 124),(R Z4961 u112 112),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R Z5638 u112 112),Z2329,Z2329⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R Z6934 u70 70) u88 88),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R Z7257 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z930,(R (R Z4533 u93 93) u112 112),Z930,Z930⟩,⟨Z1837,(R (R Z5139 u78 78) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6037 u16 16) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3765,Z7527,Z300⟩,⟨Z1108,(R Z4733 u78 78),Z1108,Z1108⟩,⟨(R Z1994 u70 70),(R (R Z5263 u93 93) u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6469 u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z477,(R Z4030 u112 112),Z7748,Z477⟩,⟨Z1348,(R Z4871 u112 112),Z1348,Z1348⟩,⟨(R u43 Z2216 43),(R Z5454 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 Z3067 60),Z6796,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4246,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1585 27),(R Z5006 u93 93),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5723 u93 93),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3353,(R (R Z6975 u70 70) u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7011 u70 70),(R u65 Z20 65)⟩,⟨Z751,Z4330,Z751,Z751⟩,⟨(R u128 Z1670 128),(R Z5050 u112 112),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2506 113),(R Z5756 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z175,Z3633,(R (R (R Z7344 u16 16) u30 30) u94 94),Z175⟩,⟨Z997,Z4565,Z997,Z997⟩,⟨Z1879,(R Z5166 u78 78),Z1879,Z1879⟩,⟨(R u120 Z2666 120),Z6218,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z346 87),Z3825,(R Z7633 u88 88),(R u87 Z346 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4767 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2056,Z5302,Z2056,Z2056⟩,⟨(R u120 Z2878 120),(R (R Z6573 u30 30) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4100,(R (R Z7791 u30 30) u94 94),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1414 27),(R Z4913 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2272 107),(R Z5494 u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3153 u93 93),Z6856,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R (R Z7128 u30 30) u94 94),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),Z4429,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1768,(R (R Z5077 u78 78) u93 93),Z1768,Z1768⟩,⟨Z2522,(R Z5782 u112 112),Z2522,Z2522⟩⟩,⟨⟨Z191,Z3688,(R Z7399 u88 88),Z191⟩,⟨Z1023,Z4600,Z1023,Z1023⟩,⟨(R u109 Z1924 109),(R Z5197 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z6294,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3873,(R Z7660 u88 88),(R Z378 u16 16)⟩,⟨(R u27 Z1257 27),Z4798,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u120 Z2091 120),Z5350,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u60 Z2949 60),Z6694,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4147 u78 78) u93 93),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1431 60),Z4936,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),Z5610,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z6917 u16 16) u70 70),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,Z7210,(R u1 Z89 1)⟩,⟨Z905,Z4468,Z905,Z905⟩,⟨(R u43 Z1793 43),(R Z5100 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z5862,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3733,(R (R Z7456 u30 30) u94 94),Z256⟩,⟨(R u87 Z1071 87),(R Z4674 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1969,Z5237,Z1969,Z1969⟩,⟨(R u120 Z2772 120),Z6382,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3954 u112 112),Z7728,(R u65 Z437 65)⟩,⟨Z1316,(R Z4853 u93 93),Z1316,Z1316⟩,⟨(R Z2177 u44 44),(R Z5392 u112 112),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z2990,(R (R Z6767 u16 16) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z609,(R Z4188 u78 78),Z609,Z609⟩,⟨(R Z1489 u30 30),Z4981,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),(R Z5646 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,(R (R (R Z6950 u30 30) u70 70) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7288,Z141⟩,⟨Z934,(R Z4545 u93 93),Z934,Z934⟩,⟨Z1847,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6062 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z315,Z3773,(R (R Z7535 u30 30) u94 94),Z315⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4741,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2015,Z5269,Z2015,Z2015⟩,⟨(R u120 Z2815 120),(R Z6484 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z484,Z4048,Z7756,Z484⟩,⟨(R Z1355 u94 94),Z4881,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2226 107),(R Z5462 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R Z6809 u30 30) u94 94),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4271 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1606 87),Z5012,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5727 u93 93) u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3373,(R Z6982 u70 70),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R Z7032 u70 70),(R u65 Z24 65)⟩,⟨Z756,Z4348,Z756,Z756⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z5762,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3641,(R Z7357 u16 16),Z179⟩,⟨Z1001,(R Z4569 u112 112),Z1001,Z1001⟩,⟨Z1886,(R Z5172 u78 78),Z1886,Z1886⟩,⟨(R Z2678 u124 124),(R (R Z6246 u16 16) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z356,Z3848,(R Z7644 u88 88),Z356⟩,⟨Z1212,Z4774,Z1212,Z1212⟩,⟨Z2064,(R Z5316 u93 93),Z2064,Z2064⟩,⟨(R u49 Z2902 49),(R (R Z6578 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4116,Z7827,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1418 27),(R Z4919 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2300 45),(R Z5502 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6878,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R Z7137 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R Z828 u112 112),Z4440,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1772,(R Z5082 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z5810 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R (R Z7414 u30 30) u94 94),(R u1 Z195 1)⟩,⟨Z1030,Z4624,Z1030,Z1030⟩,⟨Z1939,Z5202,Z1939,Z1939⟩,⟨Z2731,(R (R Z6314 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z388,Z3878,(R Z7670 u88 88),Z388⟩,⟨Z1279,(R Z4808 u112 112),Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5366 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),(R (R (R Z6722 u30 30) u70 70) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z592,(R Z4151 u78 78),Z592,Z592⟩,⟨Z1451,Z4942,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z5616,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3239 128),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R Z7228 u88 88),(R u1 Z100 1)⟩,⟨Z920,(R Z4516 u93 93),Z920,Z920⟩,⟨Z1807,(R Z5118 u78 78),Z1807,Z1807⟩,⟨Z2574,Z5972,Z2574,Z2574⟩⟩,⟨⟨Z263,Z3756,(R (R (R Z7503 u30 30) u88 88) u94 94),Z263⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z1980,(R Z5242 u112 112),Z1980,Z1980⟩,⟨(R u120 Z2776 120),(R (R Z6416 u30 30) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z455,Z3984,(R (R Z7736 u30 30) u94 94),Z455⟩,⟨Z1323,Z4859,Z1323,Z1323⟩,⟨Z2198,(R Z5410 u112 112),Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R Z6773 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z613,Z4216,Z613,Z613⟩,⟨Z1572,Z4985,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z5710 u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,(R (R Z6959 u70 70) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z156,Z3595,(R (R (R Z7298 u16 16) u30 30) u94 94),Z156⟩,⟨(R u87 Z968 87),(R Z4549 u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,(R Z5149 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6094 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3799,Z7557,(R Z324 u23 23)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4751 u78 78),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2038,Z5275,Z2038,Z2038⟩,⟨(R u120 Z2819 120),(R (R Z6534 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z499,Z4062,(R (R Z7772 u30 30) u94 94),Z499⟩,⟨(R Z1359 u94 94),Z4892,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2230 107),Z5466,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3111 45),(R Z6822 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4276,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5016 u112 112),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5733 u93 93) u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3384,(R Z6993 u70 70),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7062 u16 16),(R u65 Z28 65)⟩,⟨Z773,(R Z4352 u112 112),Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z5768,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3654,(R (R (R Z7363 u16 16) u30 30) u94 94),Z183⟩,⟨Z1005,Z4581,Z1005,Z1005⟩,⟨Z1890,(R (R Z5178 u78 78) u112 112),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z363,Z3859,(R Z7650 u88 88),Z363⟩,⟨(R Z1222 u23 23),Z4784,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2076,Z5321,Z2076,Z2076⟩,⟨(R u113 Z2924 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4130 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z4924,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2308 45),(R Z5600 u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3186 128),(R Z6893 u70 70),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R (R Z7143 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z5089 u78 78),Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R Z5830 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3713,(R Z7429 u88 88),(R u1 Z207 1)⟩,⟨(R Z1037 u88 88),Z4644,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1956,(R Z5211 u93 93),Z1956,Z1956⟩,⟨(R Z2755 u56 56),Z6330,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3882,(R Z7682 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1304 u91 91),Z4828,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5372 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2962 60),(R Z6727 u70 70),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z597,(R Z4164 u78 78),Z597,Z597⟩,⟨(R (R Z1461 u91 91) u124 124),Z4953,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2325 109),Z5630,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3250,(R (R Z6928 u16 16) u70 70),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,Z7244,(R u65 Z117 65)⟩,⟨Z924,(R Z4529 u93 93),Z924,Z924⟩,⟨(R u107 Z1827 107),(R (R Z5122 u78 78) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R (R Z5996 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3761,(R (R Z7522 u30 30) u94 94),Z270⟩,⟨Z1101,(R Z4706 u112 112),Z1101,Z1101⟩,⟨Z1990,(R Z5259 u93 93),Z1990,Z1990⟩,⟨Z2785,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z470,Z4010,Z7741,Z470⟩,⟨Z1341,(R Z4863 u112 112),Z1341,Z1341⟩,⟨Z2203,Z5437,Z2203,Z2203⟩,⟨(R Z2998 u124 124),Z6783,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z617,Z4232,Z617,Z617⟩,⟨(R u27 Z1578 27),(R Z5002 u93 93),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2361 109),(R Z5716 u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R (R Z6971 u70 70) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R (R (R Z7311 u16 16) u30 30) u94 94),Z161⟩,⟨Z989,Z4554,Z989,Z989⟩,⟨(R Z1862 u44 44),(R Z5155 u78 78),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u60 Z2637 60),Z6130,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z331,Z3813,(R (R Z7588 u30 30) u94 94),Z331⟩,⟨(R u87 Z1188 87),(R (R Z4757 u78 78) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2046,Z5283,Z2046,Z2046⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6545,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4077 u93 93),(R (R Z7777 u30 30) u94 94),(R Z506 u78 78)⟩,⟨(R u27 Z1366 27),Z4903,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2235 107),Z5472,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3119 45),(R (R Z6839 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4295 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5031 u112 112),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2492 49),(R Z5741 u93 93),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,(R Z6999 u70 70),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R (R (R Z7005 u30 30) u70 70) u94 94),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R Z4327 u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1657,Z5045,Z1657,Z1657⟩,⟨(R u49 Z2499 49),Z5753,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z172,Z3619,(R (R Z7335 u16 16) u88 88),Z172⟩,⟨Z994,Z4560,Z994,Z994⟩,⟨Z1875,(R Z5163 u78 78),Z1875,Z1875⟩,⟨(R u120 Z2660 120),(R (R Z6198 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z336 87),Z3821,(R (R Z7601 u30 30) u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),(R Z4762 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,(R Z5293 u112 112),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z6570 u30 30) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z512,Z4084,(R (R Z7785 u30 30) u94 94),Z512⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z4910 u78 78) u93 93),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2240 107),Z5486,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3139 109),(R (R Z6851 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z7110 u88 88),Z35⟩,⟨Z809,Z4367,Z809,Z809⟩,⟨Z1754,(R Z5072 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z5777,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3675,(R (R (R Z7368 u16 16) u30 30) u94 94),Z188⟩,⟨Z1017,Z4588,Z1017,Z1017⟩,⟨(R u45 Z1905 45),(R Z5192 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2713 113),(R Z6274 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3864,(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z374 u16 16)⟩,⟨(R Z1227 u56 56),Z4792,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2085 120),Z5343,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,(R (R Z6596 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z573,(R Z4140 u78 78),Z573,Z573⟩,⟨(R u60 Z1428 60),Z4931,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),(R Z5607 u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z6907 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7180 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4465,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5095 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z5846 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,Z7448,(R u65 Z239 65)⟩,⟨(R Z1063 u23 23),Z4668,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1965,Z5220,Z1965,Z1965⟩,⟨Z2769,(R (R Z6366 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z417 1),(R Z3930 u93 93),(R (R Z7699 u30 30) u94 94),(R u1 Z417 1)⟩,⟨Z1310,(R Z4850 u93 93),Z1310,Z1310⟩,⟨Z2173,Z5380,Z2173,Z2173⟩,⟨Z2979,Z6743,Z2979,Z2979⟩⟩,⟨⟨Z605,(R Z4182 u78 78),Z605,Z605⟩,⟨Z1477,Z4964,Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z5641,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R (R Z6937 u30 30) u70 70) u94 94),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R (R Z7261 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z931,(R (R Z4534 u93 93) u112 112),Z931,Z931⟩,⟨Z1838,(R (R Z5140 u78 78) u93 93),Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R Z6038 u16 16) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z3767,(R (R Z7532 u30 30) u94 94),Z302⟩,⟨Z1111,Z4734,Z1111,Z1111⟩,⟨(R Z1995 u70 70),(R Z5266 u93 93),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6472 u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z478,(R Z4031 u112 112),Z7750,Z478⟩,⟨Z1349,Z4874,Z1349,Z1349⟩,⟨(R u43 Z2218 43),(R Z5455 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R Z6797 u30 30) u94 94),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4248,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1588,(R (R Z5007 u93 93) u112 112),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5724 u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R (R Z6976 u70 70) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z7022 u70 70),(R u65 Z21 65)⟩,⟨Z752,Z4331,Z752,Z752⟩,⟨(R (R Z1672 u88 88) u94 94),Z5056,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2507 113),Z5759,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3635,(R (R (R Z7353 u16 16) u30 30) u94 94),Z176⟩,⟨Z998,Z4566,Z998,Z998⟩,⟨Z1882,(R (R Z5167 u78 78) u112 112),Z1882,Z1882⟩,⟨(R u120 Z2667 120),(R Z6236 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z348,Z3830,(R (R (R Z7634 u30 30) u88 88) u94 94),Z348⟩,⟨(R (R u87 Z1197 87) u88 88),Z4769,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2058,(R Z5305 u112 112),Z2058,Z2058⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z6574 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4101 u112 112),(R (R Z7792 u30 30) u94 94),(R u43 Z525 43)⟩,⟨(R u27 Z1415 27),(R Z4914 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2277 107),Z5497,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,Z6860,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7129,(R u1 Z39 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4430,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1769,(R Z5078 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z5788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z192,Z3691,Z7401,Z192⟩,⟨Z1024,(R Z4604 u112 112),Z1024,Z1024⟩,⟨(R u109 Z1925 109),Z5198,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),Z6296,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3874,(R Z7662 u88 88),(R Z379 u16 16)⟩,⟨(R u27 Z1258 27),(R Z4802 u93 93),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u120 Z2094 120),(R Z5363 u93 93),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 Z2950 60),(R (R Z6715 u16 16) u70 70),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4148 u78 78) u93 93),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1432 60),Z4937,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z5611,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z6919 u16 16) u70 70),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7211,(R u1 Z91 1)⟩,⟨Z906,(R Z4513 u93 93),Z906,Z906⟩,⟨(R u43 Z1801 43),(R Z5101 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z5868 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,Z3735,(R (R Z7457 u30 30) u94 94),Z258⟩,⟨(R u87 Z1072 87),(R Z4675 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1970,Z5238,Z1970,Z1970⟩,⟨(R u120 Z2773 120),Z6384,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3979 u78 78),(R (R Z7733 u30 30) u94 94),(R u65 Z440 65)⟩,⟨Z1317,(R (R Z4854 u93 93) u112 112),Z1317,Z1317⟩,⟨(R Z2178 u44 44),Z5396,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨Z2991,(R Z6769 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z610,(R Z4211 u93 93),Z610,Z610⟩,⟨(R Z1490 u30 30),Z4982,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),Z5652,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R Z6952 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3589,(R Z7294 u16 16),Z146⟩,⟨Z936,(R Z4546 u93 93),Z936,Z936⟩,⟨Z1849,(R (R Z5146 u78 78) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R (R Z6065 u30 30) u70 70) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z318,Z3774,Z7547,Z318⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4746 u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2017,Z5270,Z2017,Z2017⟩,⟨(R u120 Z2816 120),(R Z6486 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z488,(R Z4050 u78 78),Z7764,Z488⟩,⟨(R Z1356 u94 94),Z4882,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2227 107),(R Z5463 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6819 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4272 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1607 87),Z5013,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5730 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3375,(R (R (R Z6983 u30 30) u70 70) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7049,(R u65 Z25 65)⟩,⟨Z758,(R Z4349 u112 112),Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5062 u78 78) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5763 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3649,(R Z7359 u16 16),Z180⟩,⟨Z1002,(R Z4570 u112 112),Z1002,Z1002⟩,⟨Z1887,(R (R Z5173 u78 78) u112 112),Z1887,Z1887⟩,⟨Z2681,(R (R Z6248 u16 16) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z357,Z3849,(R Z7646 u88 88),Z357⟩,⟨Z1213,(R Z4779 u112 112),Z1213,Z1213⟩,⟨Z2067,Z5317,Z2067,Z2067⟩,⟨(R u49 Z2911 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4120,Z7837,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1419 27),(R Z4920 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2301 45),Z5508,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6885 u16 16) u70 70),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R (R Z7138 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4444,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1773,(R (R Z5083 u78 78) u112 112),Z1773,Z1773⟩,⟨(R u49 Z2527 49),Z5816,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,Z7419,(R u1 Z200 1)⟩,⟨Z1031,Z4626,Z1031,Z1031⟩,⟨Z1943,(R Z5203 u112 112),Z1943,Z1943⟩,⟨Z2734,(R (R Z6316 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z397,Z3879,(R Z7674 u88 88),Z397⟩,⟨Z1290,Z4811,Z1290,Z1290⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5367 u93 93),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2959 60),(R Z6723 u70 70),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z593,(R Z4152 u78 78),Z593,Z593⟩,⟨Z1453,Z4944,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z5619,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3241 128),(R (R Z6924 u16 16) u70 70),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3551,(R (R (R Z7229 u30 30) u88 88) u94 94),(R u1 Z101 1)⟩,⟨Z921,(R Z4520 u93 93),Z921,Z921⟩,⟨(R u107 Z1815 107),(R Z5119 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z5981 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3758,(R Z7505 u88 88),Z267⟩,⟨Z1096,(R Z4701 u112 112),Z1096,Z1096⟩,⟨Z1981,Z5245,Z1981,Z1981⟩,⟨Z2778,(R Z6454 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z459,(R Z4005 u93 93),(R (R Z7737 u30 30) u94 94),Z459⟩,⟨Z1327,Z4860,Z1327,Z1327⟩,⟨Z2200,(R Z5411 u112 112),Z2200,Z2200⟩,⟨(R Z2995 u124 124),(R Z6774 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z614,Z4220,Z614,Z614⟩,⟨(R u27 Z1573 27),(R Z4986 u112 112),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2338 45),(R Z5711 u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z6961 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3596,(R Z7301 u16 16),Z158⟩,⟨(R u87 Z969 87),(R Z4550 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1858 u44 44),(R Z5150 u78 78),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨Z2626,(R Z6108 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3800,Z7559,Z328⟩,⟨(R u87 Z1185 87),(R Z4752 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2041,Z5276,Z2041,Z2041⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z6536 u30 30) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z500,Z4063,(R (R Z7773 u30 30) u94 94),Z500⟩,⟨(R u27 Z1361 27),Z4893,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2232 107),Z5467,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3113 45),(R Z6824 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4284,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1625,Z5019,Z1625,Z1625⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5736 u93 93),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3385,(R Z6994 u70 70),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,Z7090,(R u65 Z30 65)⟩,⟨Z774,Z4361,Z774,Z774⟩,⟨Z1731,(R Z5066 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z5769 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3656,(R (R (R Z7364 u16 16) u30 30) u94 94),Z184⟩,⟨Z1006,Z4582,Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R Z5181 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z365,Z3860,(R (R (R Z7652 u30 30) u88 88) u94 94),Z365⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4788 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2078 120),(R Z5322 u112 112),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2928 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4132 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z4926 u93 93),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2309 45),(R Z5601 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3195 128),(R Z6895 u70 70),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7152,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4450 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R (R Z5091 u78 78) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z5831 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3715,(R (R Z7435 u30 30) u94 94),(R u65 Z231 65)⟩,⟨(R Z1038 u88 88),Z4646,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1959,Z5212,Z1959,Z1959⟩,⟨(R Z2756 u56 56),Z6332,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3883,(R (R Z7688 u30 30) u94 94),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1305 u93 93),Z4832,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5373,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2963,(R Z6732 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z599,(R Z4166 u78 78),Z599,Z599⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z4955 u93 93),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),Z5631,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R (R Z6929 u16 16) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R (R Z7248 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z926,(R Z4530 u93 93),Z926,Z926⟩,⟨(R u107 Z1828 107),(R Z5125 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),Z6000,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z271,Z3762,Z7523,Z271⟩,⟨Z1102,(R Z4707 u112 112),Z1102,Z1102⟩,⟨(R Z1991 u70 70),(R Z5260 u93 93),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,(R Z6461 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4012,Z7743,Z471⟩,⟨Z1342,Z4866,Z1342,Z1342⟩,⟨Z2204,(R Z5438 u112 112),Z2204,Z2204⟩,⟨(R u107 Z3037 107),(R (R Z6784 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,(R Z4233 u112 112),Z618,Z618⟩,⟨(R u27 Z1579 27),(R Z5003 u93 93),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2363 109),(R Z5717 u93 93),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,(R (R Z6972 u70 70) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,Z3615,(R (R Z7320 u16 16) u88 88),Z162⟩,⟨Z990,Z4556,Z990,Z990⟩,⟨(R Z1863 u44 44),(R Z5156 u78 78),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u60 Z2642 60),(R (R Z6134 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u87 Z332 87),Z3816,(R (R Z7597 u30 30) u94 94),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),(R Z4758 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2047,Z5284,Z2047,Z2047⟩,⟨(R u87 Z2833 87),Z6550,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4078 u93 93),(R (R Z7778 u30 30) u94 94),(R Z507 u78 78)⟩,⟨(R u27 Z1371 27),(R Z4904 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2236 107),(R Z5476 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),Z6843,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4296 u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5034,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2493 49),(R Z5742 u93 93),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3399,(R (R (R Z7001 u30 30) u70 70) u94 94),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39549 ok39549)
