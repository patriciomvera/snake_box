import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 91270202916902) (lf 57349)) (node (lf 100616656707719) (lf 6715389545532692463640) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705567) (lf 116559775957036) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 1004400584847409194) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3440993) (lf 6936777503711955402790) (lf 110512261243017)) (node (lf 59926672416781) (lf 927828389891653660) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1117004865827602490) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 1071960072789655608) (lf 12013707411)) (node (lf 1089971177462849698) (lf 7527028273677414498334) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 679955) (lf 116009215262728) (lf 679955) (lf 679955)) (node (lf 1117027414004498612) (lf 738678309214519308) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671579275) (lf 878307492667850806) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 9371756729744811786280) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1099000914155307022) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 882793497424855054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3375425) (lf 855781796473192498) (lf 1597579)) (node (lf 57727112241161) (lf 98966247473176) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260921) (lf 7527172400960118521908) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906709733) (lf 14965735472) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 3260781) (lf 1044928579018031146) (lf 10403045515)) (node (lf 1062952877763674276) (lf 94561892663324) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 7822338327135587500096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860736556) (lf 7010429355525432049672) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 117110136316053) (lf 116561319460892) (lf 9003083068043453907004) (lf 117110136316053)) (node (lf 64325524332597) (lf 7822230222052832739358) (lf 64325524332597) (lf 64325524332597)) (node (lf 9002984002601856041108) (lf 1044957718224109576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 6936723446222775697420) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521357582479) (lf 1008913531800387648) (lf 88521357582479) (lf 88521357582479)) (node (lf 94298575369917379513745432) (lf 7822320299542938452008) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056403) (lf 116009618112550) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 855761998687109134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 6567806592340562624548) (lf 10000343173)) (node (lf 92919873962120) (lf 7822284261949826400280) (lf 92919873962120) (lf 92919873962120)) (node (lf 565315) (lf 1008906378532044854) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1062965522482430002) (lf 6912794663) (lf 6912794663))) (node (node (lf 112159649513604) (lf 3383707) (lf 97860293378096) (lf 112159649513604)) (node (lf 2886000655) (lf 12214255644) (lf 2886000655) (lf 2886000655)) (node (lf 13758931085) (lf 9371873840927309676616) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 765686706665242632) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 918823944785068062) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460773) (lf 1116979577060016158) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728711) (lf 950363984375562252) (lf 1728711) (lf 1728711)) (node (lf 1121531563521933528) (lf 882782497342357516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123158188531870) (lf 13826023502) (lf 123158188531870) (lf 123158188531870)) (node (lf 35738222026797) (lf 9371954888128416448552) (lf 35738222026797) (lf 35738222026797)) (node (lf 123160135106764) (lf 116009483042852) (lf 123160135106764) (lf 123160135106764)) (node (lf 3440925) (lf 9002866869972572291086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 1044925280483213348) (lf 13355786375)) (node (lf 1417261) (lf 113259898847256) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9371873831031705026614) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757233557544) (lf 1098994320172548156) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113260302033034) (lf 878300893584719896) (lf 1062957271447273520) (lf 113260302033034)) (node (lf 532529) (lf 1008916274136809500) (lf 532529) (lf 532529)) (node (lf 131405532684431) (lf 9372062995410194464846) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 8707709954294892953608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954912905) (lf 1008898686447255592) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730988573316399126) (lf 113260301500446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967257) (lf 950357387439915022) (lf 8120967257) (lf 8120967257)) (node (lf 140204578889967) (lf 7231979437793722482700) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 88255274414894044026257412) (lf 1116976278524887064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 11543199788) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 116009617260582) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 801722101290909716) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 855775199403425830) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 7600833261072361553944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341855) (lf 139649520484396) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 950363986388828202) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 1044926379994841126) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 810740295393411100) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101460469257547055112) (lf 13825065018) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040960235) (lf 630578718380752904) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 98960543219740) (lf 1044942872669356088) (lf 29139004497941)) (node (lf 1482805) (lf 9371702681051725103134) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 950352988990685192) (lf 1728659) (lf 1728659)) (node (lf 1117027413064843444) (lf 846764700271607820) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10478164980977407000588) (lf 954870335600754742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136297) (lf 7527091329569755938856) (lf 66524279136297) (lf 66524279136297)) (node (lf 679963) (lf 116008409235476) (lf 679963) (lf 679963)) (node (lf 3285391) (lf 6936714440123032567822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3506497) (lf 127554087092280) (lf 1089541)) (node (lf 31338833158153) (lf 8264961083723387158552) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592305) (lf 112162266251316) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 127558314950704) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 6936777505910978658346) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 954857684640038940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 9150512907644345892928) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 87970057486344) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087250813074) (lf 548892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 819741997492781086) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 1098994316682887176) (lf 974937) (lf 974937)) (node (lf 66528440295481) (lf 765688906225369100) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94300641436780481776779288) (lf 8265060171711282511912) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056347) (lf 14966587440) (lf 2056347) (lf 2056347)) (node (lf 3195157) (lf 6936777490517815869454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 801730896981262372) (lf 11074117765)) (node (lf 127554691580040) (lf 7822320290746845429784) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 122608163455032) (lf 15638257831) (lf 15638257831))) (node (node (lf 112161729912964) (lf 3506559) (lf 104457765847088) (lf 112161729912964)) (node (lf 7449436175) (lf 136347495383068) (lf 7449436175) (lf 7449436175)) (node (lf 130305886822541) (lf 9372062992111659581512) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 74770549178376) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6715326495144419672198) (lf 954852741804097566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574692) (lf 7600923336363444011038) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023647) (lf 1071979316256817164) (lf 2023647) (lf 2023647)) (node (lf 8523833451) (lf 1098955282677366796) (lf 8523833451) (lf 8523833451))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 33539064438813) (lf 7822230229749414133804) (lf 33539064438813) (lf 33539064438813)) (node (lf 778271) (lf 950363985986175012) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 846764700808478740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 8707709969688055742500) (lf 13356032135)) (node (lf 59926672416811) (lf 116558433779736) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 9371954895824997842998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915945) (lf 1071979319612260414) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288457229) (lf 878307490654584856) (lf 1099009158747635760) (lf 3288457229)) (node (lf 1466419) (lf 1117004865827602460) (lf 1466419) (lf 1466419)) (node (lf 1695949) (lf 136353669906516) (lf 1695949) (lf 1695949)) (node (lf 66528305913909) (lf 6124958620587021942796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969714099905612644488) (lf 1116987273641484332) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 9150593953745941037086) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 1004406080526581774) (lf 8120901657) (lf 8120901657)) (node (lf 1148555360443678942) (lf 9003056020057410568204) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517145063557) (lf 711652307900809240) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956091) (lf 9150485875051465343020) (lf 69823350956091) (lf 69823350956091)) (node (lf 942183) (lf 950363986120392742) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 855765297222058004) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 97867272699952) (lf 1335429)) (node (lf 26940786663461) (lf 94568200896536) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833759) (lf 8264961099116549947444) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 1044957720505810986) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3309923) (lf 8707709970787567370278) (lf 1006739467)) (node (lf 103915460059277) (lf 918826688060915740) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 16643981370) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 720654014831771656) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 10939219996) (lf 8707718990081450033212) (lf 46732801187861)) (node (lf 64325255864371) (lf 7600833264370896437278) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 950357387037261832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 6272631652368769122316) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038557708) (lf 13087719478) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524816023605) (lf 9371765736944066543656) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 950362885400789012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7010510423617259749390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1071960076145508412) (lf 4630585349)) (node (lf 57728186064937) (lf 900803493190123544) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 9371873829932193398836) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 130856849883184) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020136461) (lf 3342709) (lf 7010609518202224869418) (lf 3020136461)) (node (lf 7449485355) (lf 819754091852234780) (lf 7449485355) (lf 7449485355)) (node (lf 59928551661581) (lf 116561118134336) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1098966279136378888) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080579607) (lf 774708756708950046) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 9150404802561591132190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 581655) (lf 1004393985764278284) (lf 581655) (lf 581655)) (node (lf 8121032761) (lf 8560054939110678544396) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140077751713934) (lf 13423108168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94902964506261946789871642) (lf 8265069178910537269288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321741) (lf 129757338665068) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 1062927584633225230) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1044925280483147812) (lf 13221798021)) (node (lf 7181131819) (lf 9371846792941266337816) (lf 7181131819) (lf 7181131819)) (node (lf 42336097181701) (lf 9371810780636921724982) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781927) (lf 127558314950712) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3277185) (lf 855787287454646320) (lf 5301723143)) (node (lf 11142112670088564097038) (lf 918839882200645660) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12322920488879339946054) (lf 116561923440716) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941737) (lf 1071931485487235080) (lf 1941737) (lf 1941737))) (node (node (lf 48932092846101) (lf 10940039198) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 950349690858405902) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 1044912086343680012) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368227) (lf 711652306021744664) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 7527091331768779194412) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1826975) (lf 1062965521542905892) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 6936714443421567451156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899151881) (lf 3539287) (lf 9003056033251550101540) (lf 4899151881)) (node (lf 33538124898317) (lf 136349643374616) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198343) (lf 918839882200645690) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 1098994320709419076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 149534520999944) (lf 918841536568459288) (lf 1098976173398360114) (lf 149534520999944)) (node (lf 92484965266054652776169490) (lf 1117009263874179100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101173961) (lf 139653010145376) (lf 15101173961) (lf 15101173961)) (node (lf 136905641320661) (lf 7231763265011608305676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 972865490711117960) (lf 1008913530995081268) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220161174) (lf 94569274638376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 1044951121556996110) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 9002677718788222386190) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 9371657641756916432920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 9150503889449974857772) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1062965521677123622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227955) (lf 8707709960891962720276) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 127554087092272) (lf 1335431)) (node (lf 26940786663433) (lf 7527082313574408159256) (lf 26940786663433) (lf 26940786663433)) (node (lf 139650863194270) (lf 12080070708) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 1098994318964588586) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3342697) (lf 93462246850602) (lf 9597722763)) (node (lf 130304812884133) (lf 11274616860) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 6567680476157833232392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 109964249595932) (lf 8781695117560772362300) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 6715425577628246376478) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 950363984107126792) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 8560027917512914272268) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777399822) (lf 1335354) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953443865) (lf 1144006672785031208) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1062965520469164052) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 6936741461720796839950) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 6936723459416915230756) (lf 2483200005)) (node (lf 92919941079177) (lf 1143997876692008984) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304800) (lf 136351522422836) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449944167) (lf 855781791305809970) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 8781496949281563050026) (lf 81000834017453136196747268)) (node (lf 4228259855) (lf 12080021532) (lf 4228259855) (lf 4228259855)) (node (lf 12249124504285601103884) (lf 139650862661696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523735119) (lf 747672308155727880) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 10671562903) (lf 10671562903)) (node (lf 99517816152213) (lf 900806791725006878) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 122604942131212) (lf 1827033) (lf 1827033)) (node (lf 136905641238745) (lf 801717702841729036) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123708011454617) (lf 13691543628) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178115550791936065562) (lf 9150539916047970631720) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241755165) (lf 1004393987374891044) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 8560136005003482988558) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 7010564478907416199204) (lf 4765048839)) (node (lf 128654404575394) (lf 112160387203096) (lf 128654404575394) (lf 128654404575394)) (node (lf 97926681115943859833552900) (lf 112162400469046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 950367286131720252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301854223) (lf 878288798956634136) (lf 1071960072789655600) (lf 5301854223)) (node (lf 4362477613) (lf 1116998268757737500) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644899552838074382) (lf 139651667968076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 1098953083654176776) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988168) (lf 878301994170105896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 9150503881753393463326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 950352989393338382) (lf 5973385289) (lf 5973385289)) (node (lf 8523800687) (lf 8560136003903971360780) (lf 8523800687) (lf 8523800687))) (node (node (lf 88253503491431971867082756) (lf 83566776254488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12886450356) (lf 100067101294636) (lf 12886450356) (lf 12886450356)) (node (lf 123709890961569) (lf 1004396186532397094) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 801722100888240148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3490139) (lf 846767993437683750) (lf 92919001325703)) (node (lf 26941055082509) (lf 86865311154204) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 1144019866924613690) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 1071986467847127148) (lf 15638012073) (lf 15638012073))) (node (node (lf 3422724115) (lf 1008895936929988632) (lf 855787287454646328) (lf 3422724115)) (node (lf 100617462112403) (lf 16643981340) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159128408264) (lf 1004379691844468744) (lf 123159128408264) (lf 123159128408264)) (node (lf 136905641205941) (lf 6272559594774731063308) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1946378251) (lf 13087703092) (lf 1946378251) (lf 1946378251)) (node (lf 35737953558581) (lf 7822230227550390878248) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885001) (lf 1071934784022405134) (lf 16711885001) (lf 16711885001)) (node (lf 8120967233) (lf 801728704132038670) (lf 8120967233) (lf 8120967233))) (node (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 9150512896649229615148) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 1098994318696153126) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 90170691289124) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 801732003874881574) (lf 90119)) (node (lf 127005875314855) (lf 774702702684110872) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 116009885696042) (lf 1990891) (lf 1990891))) (node (node (lf 756688309476966532) (lf 3473761) (lf 7010564480006927826982) (lf 756688309476966532)) (node (lf 33538124849165) (lf 954849988058529820) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 13690830906) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 720652915320127496) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 89620801110044) (lf 1098981670956531768) (lf 1220629)) (node (lf 8929043885775664726162) (lf 7600815249972386922526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 950349690455752712) (lf 1745107) (lf 1745107)) (node (lf 1117027414004367540) (lf 765699906978791436) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 86871821664394) (lf 900827140072210486) (lf 86871821664394) (lf 86871821664394)) (node (lf 35737953558553) (lf 819747495050919976) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 950349691261059092) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 1044923084010487822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3408193) (lf 103364830920760) (lf 1335443)) (node (lf 31339370061861) (lf 819738698957897752) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260913) (lf 7822320306140008218676) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 116011093688368) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3342701) (lf 1062942977795948586) (lf 11476787339)) (node (lf 1062944631225090188) (lf 900814488306286620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 9150503900445091135552) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194458083372) (lf 765699906710355976) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 117110136283269) (lf 123156241842204) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 9150395795362336374814) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1062965519663857672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8781397853597086302220) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282391) (lf 12885426211) (lf 105014166282391) (lf 105014166282391)) (node (lf 94300641436780481776877608) (lf 9150485872852442087464) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728667) (lf 122606687879206) (lf 1728667) (lf 1728667)) (node (lf 3490065) (lf 1044913185855242254) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 6936741473815424745508) (lf 11074084997)) (node (lf 127554691580068) (lf 8265006119719660945432) (lf 127554691580068) (lf 127554691580068)) (node (lf 581699) (lf 1116992771199549494) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1071972721737187378) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3408255) (lf 846774590507466800) (lf 918828891447050372)) (node (lf 7449436199) (lf 105557411708956) (lf 7449436199) (lf 7449436199)) (node (lf 15906611405) (lf 116561655005256) (lf 15906611405) (lf 15906611405)) (node (lf 17114718415) (lf 6936741458422261956616) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 10603675678) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023635) (lf 1004407179904008204) (lf 2023635) (lf 2023635)) (node (lf 136905708339416) (lf 1044912086343614476) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1008911880453079192) (lf 14228414548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026781) (lf 136350717116456) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 122606552809508) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 9002893891570336563214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 1098968476816965668) (lf 11208351879)) (node (lf 26941055131685) (lf 9371873814539030609944) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377182341) (lf 116560447045686) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 1062965523287736382) (lf 16712016103) (lf 16712016103))) (node (node (lf 113260302033030) (lf 819744752580083736) (lf 1071984262045827120) (lf 113260302033030)) (node (lf 3288703017) (lf 13422362652) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 139651802185806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8781496930589865377800) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394325) (lf 1008913530189774888) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841255) (lf 9371873817837565493278) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 116008006647822) (lf 6510288921) (lf 6510288921)) (node (lf 140204578889919) (lf 8707718963693170966540) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 99517413531813) (lf 10200776728) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244535) (lf 105564659515436) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 122606687027238) (lf 876645) (lf 876645)) (node (lf 3260711) (lf 7010564470111323176980) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3227961) (lf 1044926383753330726) (lf 1106053)) (node (lf 8486322021408760414342) (lf 7822194189957278826520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 7527091336166825705524) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 1004407181917274154) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812294652502150) (lf 3162467) (lf 7010609516003201613862) (lf 900812294652502150)) (node (lf 103915460059301) (lf 819747494782369820) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532535098123534344) (lf 14227767354) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846266603) (lf 6936606350433440595976) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 107214463729692) (lf 1098986069003108408) (lf 46731190542357)) (node (lf 33538930286643) (lf 6715389548831227346974) (lf 33538930286643) (lf 33538930286643)) (node (lf 1744981) (lf 1004396184519131144) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 882793497290637324) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 1008906383028650038) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524279136281) (lf 7822239234749645635624) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 122605479002132) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 747675606690611214) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3522881) (lf 130852622024760) (lf 872488965)) (node (lf 57728185999397) (lf 100065759117336) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738222010417) (lf 9371864822732938641460) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 129756532932656) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3195253) (lf 8707664936990316838954) (lf 1155085)) (node (lf 3288686631) (lf 1116987273641295900) (lf 3288686631) (lf 3288686631)) (node (lf 15772278987) (lf 113262583201856) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 846764700003172360) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 1597468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299813) (lf 7527091324072197799966) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1004380791624548364) (lf 729111) (lf 729111)) (node (lf 8121131113) (lf 6936741460621285212172) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191210140627843104918) (lf 918844288233209928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94300641436780481642561560) (lf 112161460944936) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9224371956932425629850) (lf 14966587448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227925) (lf 8781451897892126474254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 90163711967268) (lf 13221601413)) (node (lf 127554691563656) (lf 8265042148516679974936) (lf 127554691563656) (lf 127554691563656)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 122608297689144) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3539327) (lf 127550328602672) (lf 1171471)) (node (lf 7449600039) (lf 475164) (lf 7449600039) (lf 7449600039)) (node (lf 8707854107422429315212) (lf 139651399532616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 846751500763267080) (lf 16040960233) (lf 16040960233))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574676) (lf 7822284265248361283614) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826967) (lf 950340894765252622) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 846753699786588172) (lf 8523833403) (lf 8523833403))) (node (node (lf 352291) (lf 16644333688) (lf 352291) (lf 352291)) (node (lf 35738221977629) (lf 98967589650476) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 1004407181514620964) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 855771900063236116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8781496945983028166692) (lf 1122313)) (node (lf 33538124898341) (lf 9371900836136794882072) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 136351656640566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 1044951125180874820) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288457225) (lf 900809545872900120) (lf 846774590507515954) (lf 3288457225)) (node (lf 32439284441139) (lf 13690830876) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101190345) (lf 139652204838996) (lf 15101190345) (lf 15101190345)) (node (lf 13724918087124272316468) (lf 639588116121894924) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 972865490711134356) (lf 11544059948) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135802505322663) (lf 123155906297886) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 950363984509779982) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443547838) (lf 9003074034455920082956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 7084261376612771282968) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1004407181648838694) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 1044916484390191124) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 10737877040) (lf 1597573)) (node (lf 31338833174565) (lf 9371720692151699734552) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565935550622) (lf 100067638165556) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 1062965521945559082) (lf 7047258181) (lf 7047258181))) (node (node (lf 1812045835) (lf 3178857) (lf 8781496947082539794470) (lf 1812045835)) (node (lf 130304812884139) (lf 954855485616750620) (lf 130304812884139) (lf 130304812884139)) (node (lf 13490512009) (lf 17046683706) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 6124958618387998687240) (lf 16040943787) (lf 16040943787))) (node (node (lf 83417800140907063963435012) (lf 105564055535644) (lf 8781505966376422457404) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 9150359766565317345310) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 116007603994632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 738667307924226060) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 864783491727310888) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 950363984912433172) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 8781397854696597929998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1099005863165591656) (lf 1409392645)) (node (lf 57727649128457) (lf 918817891968040984) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 9150539922645040398388) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 134155384815664) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167620109) (lf 3252619) (lf 7231970447087142141994) (lf 5167620109)) (node (lf 4228259879) (lf 864790088797028380) (lf 4228259879) (lf 4228259879)) (node (lf 12249124504285601153092) (lf 9150593972437638709312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 878296495940796446) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995749) (lf 100066161770526) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 950352989259120652) (lf 974871) (lf 974871)) (node (lf 8120901689) (lf 8707628891700623392780) (lf 8120901689) (lf 8120901689))) (node (node (lf 106113677910169) (lf 13423370312) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665770) (lf 9150512894450206359592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 130856044986478) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 1071934784022183950) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3408207) (lf 1062939679261065252) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 7822338305145354944536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734412128261) (lf 7822320307239519846454) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 129756532932664) (lf 15503777959) (lf 15503777959))) (node (node (lf 253967) (lf 89620398440472) (lf 882808885621522480) (lf 253967)) (node (lf 11142328850567661961230) (lf 927847081589604380) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12322848423038629232654) (lf 123158993305676) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15973843176) (lf 846751500763332616) (lf 15973843176) (lf 15973843176))) (node (node (lf 10330428896601853558792) (lf 13087522846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930803) (lf 9150485867354883948574) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 1004392886386851854) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139654823035114) (lf 1098955282677432332) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1400995) (lf 774702701744455704) (lf 1400995) (lf 1400995)) (node (lf 11658630518499183001628) (lf 7600878308063751618604) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1843297) (lf 1071972720797663268) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 9002749779680795328532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3359067) (lf 765703199339659302) (lf 4899282953)) (node (lf 59927477723179) (lf 139648178307096) (lf 59927477723179) (lf 59927477723179)) (node (lf 4899528711) (lf 954868679756480570) (lf 4899528711) (lf 4899528711)) (node (lf 136904835899561) (lf 1062977069569114216) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 149536802717708) (lf 927831143637172248) (lf 7010609522600271380530) (lf 149536802717708)) (node (lf 92487031319406406334308386) (lf 14227767324) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1679561) (lf 139654620758136) (lf 1679561) (lf 1679561)) (node (lf 136905641320629) (lf 8559928838321111941132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 7379508369780556333096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 1044957718626762766) (lf 15101272265) (lf 15101272265)) (node (lf 8523817057) (lf 747685508603494414) (lf 8523817057) (lf 8523817057))) (node (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523358271) (lf 112161729380396) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1062972118746890278) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 9002857866071852417044) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3195197) (lf 129753110380592) (lf 1597575)) (node (lf 57727649128487) (lf 7600869289869380583448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019871287656606) (lf 9150449850652492824628) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 116010422517808) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3178861) (lf 846770192460939306) (lf 10403029131)) (node (lf 130303739076749) (lf 1144006672784883740) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 9150485886046581620800) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 639585917635510280) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 112163272884252) (lf 9003056046445689634876) (lf 117110136283283)) (node (lf 64324987412501) (lf 7379508364282998194206) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1004407179635572744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 8707601870102859120652) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777367054) (lf 1597498) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023593) (lf 7379562412976084877352) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810587) (lf 1071972719723921428) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 8560054940210190172174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7010510435711887654948) (lf 4630683653)) (node (lf 128104447402149) (lf 7379562404179991855128) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304800) (lf 139650057355316) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 1004407182454145074) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3219847) (lf 9002857878166480322602) (lf 112711552835723)) (node (lf 7449600049) (lf 918834384642424860) (lf 7449600049) (lf 7449600049)) (node (lf 15906480331) (lf 9150503904843137646664) (lf 15906480331) (lf 15906480331)) (node (lf 17114718443) (lf 747672308692598792) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 134702322573477) (lf 918821190502924318) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 76971384438796) (lf 1777863) (lf 1777863)) (node (lf 1121531563521933528) (lf 76969572433932) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105563922088088) (lf 13691805772) (lf 105563922088088) (lf 105563922088088)) (node (lf 94905178124557991190806554) (lf 116559507521576) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305045) (lf 950352990869733412) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 8707709957593427836942) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 8707664933691781955620) (lf 9597689991)) (node (lf 1053936882281627786) (lf 9371864807339775852568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004648) (lf 1062965523153518652) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 86871016292486) (lf 756694357796782104) (lf 1098981670956531760) (lf 86871016292486)) (node (lf 401453) (lf 12885426204) (lf 401453) (lf 401453)) (node (lf 16040714443) (lf 116562057658446) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 7010609499510527197192) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560971784) (lf 92369915953192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1004396184921784334) (lf 8120901717) (lf 8120901717)) (node (lf 8523800639) (lf 8707709956493916209164) (lf 8523800639) (lf 8523800639))) (node (node (lf 88255274414894044227608610) (lf 864774695634042904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12886450348) (lf 918828887084318764) (lf 12886450348) (lf 12886450348)) (node (lf 15101304993) (lf 116009617195046) (lf 15101304993) (lf 15101304993)) (node (lf 3260709) (lf 81367618945044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 855775192826642470) (lf 110511187370119)) (node (lf 59926672416805) (lf 864777994168942620) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 1117002666804314170) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 1071986468652433516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422773267) (lf 1008913529116033048) (lf 882808885621522488) (lf 3422773267)) (node (lf 133602945179827) (lf 1144050653250650140) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 950337595827666952) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 666609713886167052) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959660571) (lf 1144021519816441908) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 8264952085320225423400) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 1071972719321268238) (lf 14564270233) (lf 14564270233)) (node (lf 211114689232960) (lf 87970460139534) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 113261241024556) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 116009885630506) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 90170691354660) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 91270202982438) (lf 155655)) (node (lf 819747502366670982) (lf 7379472332187444281368) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 122606955462698) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 3490145) (lf 846767993437749286) (lf 900803497552822404)) (node (lf 59927477723173) (lf 10603446300) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 1144026463994478650) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 6272523563778688778248) (lf 7449960523) (lf 7449960523))) (node (node (lf 46730922074131) (lf 107212987154460) (lf 1044939574134423608) (lf 46730922074131)) (node (lf 1089970077883973778) (lf 8264898036627138740254) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707)) (node (lf 9150688575524852891828) (lf 87970325856268) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537050976269) (lf 918841538581725238) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023607) (lf 7084369471799921393704) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 950350790772703252) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 1071944681774759950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3440961) (lf 104464342564920) (lf 1597587)) (node (lf 26940786647049) (lf 7600878297068635340824) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 109963242962996) (lf 4362592317) (lf 4362592317)) (node (lf 15638241477) (lf 122608163455024) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3285391) (lf 1071950177184907306) (lf 11476885643)) (node (lf 1062952877763674252) (lf 918828887084204060) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181295691) (lf 112163071557696) (lf 7181295691) (lf 7181295691)) (node (lf 15906726093) (lf 87970057420808) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 286748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 1071972718918615048) (lf 729171) (lf 729171)) (node (lf 2039929) (lf 765688905688498188) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 12886237248) (lf 105014166282383) (lf 105014166282383)) (node (lf 94300641436780481776877592) (lf 109962437656616) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2056395) (lf 116009886548010) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 1071934784022118414) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 7010528450110397169700) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9150449835259330035736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1614019) (lf 12214288438) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1098994319501459506) (lf 16577798375) (lf 16577798375))) (node (node (lf 112161729912970) (lf 3441023) (lf 1062947375842476080) (lf 112161729912970)) (node (lf 4228210703) (lf 112155286781980) (lf 4228210703) (lf 4228210703)) (node (lf 14832738445) (lf 123158724870216) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485263) (lf 7010528434717234380808) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 927831144039825438) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 1144001175226892318) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1044957718492545036) (lf 1728663) (lf 1728663)) (node (lf 136905574121688) (lf 1062926485121531916) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 123158188531864) (lf 14228676692) (lf 123158188531864) (lf 123158188531864)) (node (lf 33539064504365) (lf 139649252048936) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 950362886474530852) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 87970862727188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 7010609514903689986084) (lf 13355835527)) (node (lf 33538393350187) (lf 8265096191712208519192) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 1062972120357503038) (lf 15638257833) (lf 15638257833))) (node (node (lf 927828394254614662) (lf 878301993096364056) (lf 1099005860212703280) (lf 927828394254614662)) (node (lf 4362477613) (lf 927853678659469340) (lf 4362477613) (lf 4362477613)) (node (lf 13893214409) (lf 9150593983432754987092) (lf 13893214409) (lf 13893214409)) (node (lf 66528306159701) (lf 8781505937789120135176) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119307817394313) (lf 11275624488) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642841239) (lf 9150539910550412492830) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 122605076414478) (lf 8120901705) (lf 8120901705)) (node (lf 140204578824383) (lf 9002866868873060663308) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 95119098552453) (lf 6346391613663047041048) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 7527172396562072010796) (lf 4362592315) (lf 4362592315)) (node (lf 942181) (lf 950362886608748582) (lf 942181) (lf 942181)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 93469226172458) (lf 1138821)) (node (lf 1035927981061849222) (lf 8264916047727113371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117047) (lf 7600878312461798129716) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 950367284923760682) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502148) (lf 3195235) (lf 7231970444888118886438) (lf 900812294652502148)) (node (lf 95119232770189) (lf 92362869375004) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123517960) (lf 1117015860944044090) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 7010393326728413020168) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 100066497314844) (lf 1062977062656868408) (lf 46732801155093)) (node (lf 31339638579237) (lf 774706001218994206) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 116007603929096) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523817079) (lf 1062937482385784844) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020038606860) (lf 1008913531129298998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953542185) (lf 8264961092519480180776) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 950357387842568212) (lf 614427) (lf 614427)) (node (lf 3318163) (lf 747675607227482126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 134151156957240) (lf 1409359877)) (node (lf 57727112224777) (lf 9371765728147973521432) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575929) (lf 7822347327737772490804) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 129757338239024) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946263563) (lf 3228021) (lf 846770192461004842) (lf 1946263563)) (node (lf 4228259883) (lf 11543085084) (lf 4228259883) (lf 4228259883)) (node (lf 8634004080183119200394) (lf 8265096213702441074752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 882793497022201864) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087250813060) (lf 139651063988252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299797) (lf 7600878300367170224158) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 87970326142988) (lf 680007) (lf 680007)) (node (lf 8121131065) (lf 7010528436916257636364) (lf 8121131065) (lf 8121131065))) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064487979) (lf 9371864816135868874792) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 122608164274236) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 846754799298215950) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 846766893926055972) (lf 11074183301)) (node (lf 1400875) (lf 9150485864056349065240) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 116011630624824) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3211649) (lf 129749620293680) (lf 5301723147)) (node (lf 7449403407) (lf 139646432919580) (lf 7449403407) (lf 7449403407)) (node (lf 1695823) (lf 9150512914241415659596) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 855758700152225800) (lf 1958125) (lf 1958125))) (node (node (lf 31337759301653) (lf 1008895937332641822) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098977826827436180) (lf 8265006123018195828766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 1004384090293698574) (lf 2023623) (lf 2023623)) (node (lf 8255332411) (lf 855760899175546892) (lf 8255332411) (lf 8255332411))) (node (node (lf 417827) (lf 16644595832) (lf 417827) (lf 417827)) (node (lf 35738221912093) (lf 819749694074175532) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 1044951123033391140) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 6567779561946705330196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134925950983) (lf 3473751) (lf 9002857874867945439268) (lf 40134925950983)) (node (lf 24741897609229) (lf 9150593950447406153752) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 139650191573046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1062965523690389572) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288440841) (lf 900827138058944536) (lf 855781789896474674) (lf 3288440841)) (node (lf 63225610002451) (lf 1144026463994478620) (lf 63225610002451) (lf 63225610002451)) (node (lf 1695945) (lf 136354475212896) (lf 1695945) (lf 1695945)) (node (lf 112434528969722038816768052) (lf 639588116658765836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 972861642219094152) (lf 13087637548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 136350046027806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 1004407180038225934) (lf 14564368585) (lf 14564368585)) (node (lf 1148555359906676926) (lf 720657313769357326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413499013) (lf 7600770210677578252312) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 7600977387255553949740) (lf 35738356211743) (lf 35738356211743)) (node (lf 876611) (lf 950367284655325222) (lf 876611) (lf 876611)) (node (lf 3457327) (lf 1098959680723943444) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 103364830920752) (lf 1138823)) (node (lf 57727112241189) (lf 6715425574329711493144) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650863194294) (lf 9371765743541136310324) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047258149) (lf 1071972721200316458) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3211625) (lf 9002857875967457067046) (lf 2885787659)) (node (lf 130303739125901) (lf 1008898681950502940) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 7527172407557188288576) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 6272532570977943535624) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840614172431630340) (lf 107215269134364) (lf 8707746011679214305340) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 94568603549726) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 122604673761288) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114800375) (lf 6936714439023520940044) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960965571011592206) (lf 1144021519950659638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524279119913) (lf 1008898681950650408) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 950367283447365652) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 765690005200125966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 747687701318516772) (lf 2483134469)) (node (lf 57728185999369) (lf 1008889885857628184) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691421857) (lf 116560312827956) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041038983332) (lf 116010422566962) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167751181) (lf 3424633) (lf 8560136020396645777450) (lf 5167751181)) (node (lf 3288653839) (lf 927840484519739420) (lf 3288653839) (lf 3288653839)) (node (lf 12249052438445024641036) (lf 123158187999296) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826438324303) (lf 738665108900970504) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691241495) (lf 878300893987373086) (lf 3691241495) (lf 3691241495)) (node (lf 103915996995733) (lf 9371765731446508404766) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038938879508502) (lf 1004396184787566604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643491687329514818043960) (lf 8781415867995595816972) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954585) (lf 954875282128011340) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550665754) (lf 113260972589096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 130856850292846) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 7010609502809062080526) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 1071946878650023972) (lf 2617319431)) (node (lf 129204227498123) (lf 8265060162915189489688) (lf 129204227498123) (lf 129204227498123)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 130856044576824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301854223) (lf 107212584484888) (lf 1044938474622779440) (lf 5301854223)) (node (lf 11142328850567661928462) (lf 954868679756480540) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12322920488879339945998) (lf 136353133035596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 855758700152291336) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 1144021518340046878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 950350790370050062) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7010609501709550452748) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 810731499300290584) (lf 1466531) (lf 1466531)) (node (lf 106115557138605) (lf 7822239236948668891180) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457348696) (lf 1071979317867429924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 6936723450620822208532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 6936741474914936373286) (lf 40134926082057)) (node (lf 59926403964941) (lf 774706000279355420) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912860231) (lf 1116998268757737530) (lf 6912860231) (lf 6912860231)) (node (lf 16712016073) (lf 1071984268823871592) (lf 16712016073) (lf 16712016073))) (node (node (lf 149536802717704) (lf 954852741401444376) (lf 8781496953679609561138) (lf 149536802717704)) (node (lf 92487031301390908245950482) (lf 1117015860944044060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843405) (lf 116009886015530) (lf 1843405) (lf 1843405)) (node (lf 134706483601589) (lf 8781289767206029213708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080612379) (lf 12080021539) (lf 2080612379) (lf 2080612379)) (node (lf 1107989974220062870) (lf 7527082322370501181480) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 1062965520066510862) (lf 16711950553) (lf 16711950553)) (node (lf 8523817025) (lf 765699907113009166) (lf 8523817025) (lf 8523817025))) (node (node (lf 8412490009117514285188) (lf 7084306412609045069848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956063) (lf 9371864818334892130348) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1071972720931880998) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 747687708834709540) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3277117) (lf 97867272749106) (lf 1204363)) (node (lf 31338833174537) (lf 7822230218754297856024) (lf 31338833174537) (lf 31338833174537)) (node (lf 139650796011678) (lf 105565196386356) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564549) (lf 122607492284464) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3195245) (lf 855777391849898026) (lf 11476770955)) (node (lf 130304812884109) (lf 810742494416699420) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270217) (lf 109964048269376) (lf 14564270217) (lf 14564270217)) (node (lf 1639370194860933164) (lf 6936615357632695353352) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 99516071190661) (lf 113260637044764) (lf 8781713131959281877052) (lf 99516071190661)) (node (lf 33538930286629) (lf 7527082316872943042590) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 950367282642059272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 6272640659568023879692) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524816023577) (lf 105564391079976) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 1098994317488193556) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 78069084061710) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 128104447402121) (lf 7527136356769936703512) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953567392) (lf 864791188308705334) (lf 12953567392) (lf 12953567392)) (node (lf 7449927719) (lf 950367285460631602) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3416479) (lf 8560145027595900534826) (lf 112711552835717)) (node (lf 7449485327) (lf 954863182198259740) (lf 7449485327) (lf 7449485327)) (node (lf 13758980237) (lf 112163608428616) (lf 13758980237) (lf 13758980237)) (node (lf 16040943823) (lf 6936723444023752441864) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 900809546275553310) (lf 12282175639) (lf 12282175639)) (node (lf 134702322573461) (lf 954849988058759198) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 122604942196748) (lf 2023641) (lf 2023641)) (node (lf 136905708437736) (lf 846753699786522636) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 123156108132504) (lf 954876381639639118) (lf 123156108132504) (lf 123156108132504)) (node (lf 1548349) (lf 9371900844932887904296) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1004396186398179364) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8781496933888400261134) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 1053936882281627786) (lf 7822347312344609701912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377215173) (lf 7822347328837284118582) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 1062972120223285308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394254614662) (lf 756688304778575896) (lf 882809985133166640) (lf 927828394254614662)) (node (lf 4362477609) (lf 918844280247222300) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 123159127523406) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 878307491728326696) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104703966975552176150) (lf 9371864810638310735902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 116008006582286) (lf 5973385241) (lf 5973385241)) (node (lf 8523735103) (lf 8781496932788888633356) (lf 8523735103) (lf 8523735103))) (node (node (lf 88255274378863047984037892) (lf 918817891967795224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685050028) (lf 927836086473277484) (lf 12685050028) (lf 12685050028)) (node (lf 15101272225) (lf 122606686961702) (lf 15101272225) (lf 15101272225)) (node (lf 3309861) (lf 846758097833033748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 1044926379994775590) (lf 110512261111943)) (node (lf 33538393350157) (lf 900806791724777500) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503843527) (lf 13422362682) (lf 15503843527) (lf 15503843527)) (node (lf 9150634525732254580904) (lf 1099008065611399276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 10939990040) (lf 1044938474622779448) (lf 10134659219)) (node (lf 133602945163411) (lf 17046683676) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 1004380791356112904) (lf 696403) (lf 696403)) (node (lf 134705544077493) (lf 6936642381429482881036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959676955) (lf 100066497347638) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813337) (lf 9150395800859894513704) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711884953) (lf 1071979316391034894) (lf 16711884953) (lf 16711884953)) (node (lf 211114286383168) (lf 846764700405825550) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 3691323431) (lf 92369177608216) (lf 3691323431) (lf 3691323431)) (node (lf 4228341791) (lf 8265096202707324796972) (lf 4228341791) (lf 4228341791)) (node (lf 1925351) (lf 122606955397162) (lf 1925351) (lf 1925351)) (node (lf 3506485) (lf 1044925284241702948) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3178809) (lf 846768000148668454) (lf 155659)) (node (lf 1035927981128999074) (lf 7527046284777389129752) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672799) (lf 136350985551916) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 950362886877184042) (lf 1990851) (lf 1990851))) (node (node (lf 900812293645844612) (lf 3514795) (lf 855775192826708006) (lf 900812293645844612)) (node (lf 59926403915789) (lf 1144001175226662940) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123534404) (lf 1117005965339246650) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449960491) (lf 630578717843881992) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509587) (lf 92369915805724) (lf 1098982770468175928) (lf 46731190509587)) (node (lf 1089971177395601554) (lf 92369580261406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 950350789967396872) (lf 1990867) (lf 1990867)) (node (lf 1103514964915290292) (lf 87970325921804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478020865789331144716) (lf 954863187500105782) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339772715033) (lf 7379517376979811090472) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 950352989795991572) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 738668407435853838) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 107762877497400) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 7822239225953552613400) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592313) (lf 7600977391653600460852) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 122608297689136) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3482023) (lf 1098971775351783466) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 927836086473162780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 8265069192104676802624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 801728703729385480) (lf 15906726061) (lf 15906726061))) (node (node (lf 954846693886673028) (lf 1335324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864341) (lf 9371756724247253647390) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 1071979315988381704) (lf 729159) (lf 729159)) (node (lf 8121147449) (lf 6567806579146423091212) (lf 8121147449) (lf 8121147449))) (node (node (lf 105014032031887) (lf 12885450816) (lf 105014032031887) (lf 105014032031887)) (node (lf 94300641405253634983526424) (lf 7822338313941447966760) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1663131) (lf 122606956314666) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 801718802756026382) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 8707628904894762926116) (lf 10000375941)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 1144014369366425654) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 116011093688376) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3473791) (lf 103358120001584) (lf 918828891447050372)) (node (lf 7449600043) (lf 123151745237020) (lf 7449600043) (lf 7449600043)) (node (lf 15906480269) (lf 136352864600136) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452495) (lf 8781415865796572561416) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159239) (lf 927828389891956766) (lf 12282159239) (lf 12282159239)) (node (lf 846776247694688404) (lf 7527136360068471586846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827015) (lf 1062965519932293132) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 1071933684510490636) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 33539064504349) (lf 7600869300864496861228) (lf 33539064504349) (lf 33539064504349)) (node (lf 1040479) (lf 1004406082002976804) (lf 1040479) (lf 1040479)) (node (lf 3522845) (lf 87970862792724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 8560136017098110894116) (lf 11208417415)) (node (lf 26941055131661) (lf 9150539907251877609496) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 123157516910646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915977) (lf 1071972722542493758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739465) (lf 864780748853870616) (lf 1099008059235991600) (lf 1006739465)) (node (lf 4362477609) (lf 1008918473160097820) (lf 4362477609) (lf 4362477609)) (node (lf 15101190349) (lf 123159530176596) (lf 15101190349) (lf 15101190349)) (node (lf 66528306045013) (lf 720654015100207116) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 720660063086346376) (lf 13087604776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505322675) (lf 116558836432926) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 950362884998135822) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388927) (lf 8707745985290935238668) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125905692598437) (lf 6641539518842936737816) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 7600959372857044434988) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 1004406082137194534) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 846758097833099284) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 846770199171924010) (lf 1204357)) (node (lf 1384489) (lf 9150359763266782461976) (lf 1384489) (lf 1384489)) (node (lf 140200686117023) (lf 7822239241346715402292) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 1044951123436044330) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3228003) (lf 8560136018197622521894) (lf 1138699)) (node (lf 130303739125925) (lf 864783491727163420) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 15033172026) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 8781280757807751200776) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190509573) (lf 107214597963804) (lf 8560145037491505184828) (lf 46731190509573)) (node (lf 31339638579221) (lf 7527046288075924013086) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 122604673695752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 1098966279404814348) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542169) (lf 100066832859176) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 116008409301012) (lf 1007643) (lf 1007643)) (node (lf 3326211) (lf 6936723447322287325198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 855787294031331388) (lf 2483101701)) (node (lf 31339370061833) (lf 864774695634288664) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575921) (lf 113261777895476) (lf 4362575921) (lf 4362575921)) (node (lf 16443547845) (lf 130856044576816) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946263557) (lf 3277173) (lf 855777391849963562) (lf 1946263557)) (node (lf 3288686607) (lf 1144008871808172060) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1044923083607834632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 7822239229252087496734) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 122606285062156) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 1008916280780783688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576115755) (lf 7822347321140702724136) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 122608298491966) (lf 6510321749) (lf 6510321749)) (node (lf 3293461) (lf 855761998687174670) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 855774093315014692) (lf 13221666949)) (node (lf 3959791659) (lf 109961363914776) (lf 3959791659) (lf 3959791659)) (node (lf 55530505183301) (lf 105565330604086) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 127557509644344) (lf 16040911015) (lf 16040911015))) (node (node (lf 122887) (lf 3244417) (lf 134148203675696) (lf 122887)) (node (lf 7449600015) (lf 900825483422728220) (lf 7449600015) (lf 7449600015)) (node (lf 61028197556239) (lf 113263388508236) (lf 61028197556239) (lf 61028197556239)) (node (lf 1958121) (lf 1044909887320358920) (lf 1958121) (lf 1958121))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675319459988) (lf 105563719991326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1630359) (lf 122606285078542) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 882782497342423052) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 33538661785629) (lf 7379517379178834346028) (lf 33538661785629) (lf 33538661785629)) (node (lf 2089183) (lf 1044957720103157796) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 738671706507608084) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 8707718976887310499876) (lf 2751668233)) (node (lf 59926403964965) (lf 123155503644696) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 900825483422728250) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1071972722945146948) (lf 15638241449) (lf 15638241449))) (node (node (lf 1225005487863463944) (lf 918823944382414872) (lf 1071954575231483954) (lf 1225005487863463944)) (node (lf 63225878437907) (lf 13825064988) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843407) (lf 9372063005305799114848) (lf 1843407) (lf 1843407)) (node (lf 13724918087123332661300) (lf 6936615359831718608908) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 972865490711134344) (lf 954870335466537012) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220161190) (lf 139648580960286) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 950367283044712462) (lf 16711885013) (lf 16711885013)) (node (lf 1148553160883421374) (lf 6936642382528994508814) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 7822338316140471222316) (lf 69823350956087) (lf 69823350956087)) (node (lf 942147) (lf 1044951123167608870) (lf 942147) (lf 942147)) (node (lf 3162419) (lf 7010609506107596963860) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 104464342564912) (lf 1204359)) (node (lf 31339370061863) (lf 7379508360984463310872) (lf 31339370061863) (lf 31339370061863)) (node (lf 1144019871287656606) (lf 1116991671687921716) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852630117) (lf 1071979318270083114) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033287691) (lf 3260777) (lf 801734195516145706) (lf 5033287691)) (node (lf 103915460010125) (lf 1116985074618007580) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 7822320312737077985344) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 639585917098639368) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371454885892) (lf 109962102112284) (lf 8781532987974186729532) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 9371720695450234617886) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 950362884595482632) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399830) (lf 113260637044794) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279119897) (lf 11274764328) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810635) (lf 1044951121959649300) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 765690005736996878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 747687701855387684) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 10201022488) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953567420) (lf 123157382692916) (lf 12953567420) (lf 12953567420)) (node (lf 1892455) (lf 122607492333618) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3449251) (lf 8707709972986590625834) (lf 42334217805837)) (node (lf 7449485351) (lf 1116991671687872540) (lf 7449485351) (lf 7449485351)) (node (lf 12249124504285601153036) (lf 136352327729216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735147) (lf 6936714436824497684488) (lf 8523735147) (lf 8523735147))) (node (node (lf 10268893331) (lf 819744752982736926) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460787) (lf 864777994169171998) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777875) (lf 116007872364556) (lf 1777875) (lf 1777875)) (node (lf 136905775554793) (lf 9002776796880513089548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123708011454623) (lf 954875284275494988) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550600218) (lf 9371873823335123632168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 950350791846445092) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 7231970431693979353102) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 801730897383931940) (lf 2617368583)) (node (lf 94569476931722) (lf 9150503878454858579992) (lf 94569476931722) (lf 94569476931722)) (node (lf 97926681115941660810297348) (lf 9371846809433940754486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 134154579509304) (lf 1908841) (lf 1908841))) (node (node (lf 647183) (lf 734173610880778264) (lf 1062952873400696880) (lf 647183)) (node (lf 3288703017) (lf 1008911876090232860) (lf 3288703017) (lf 3288703017)) (node (lf 12322920488879339913230) (lf 9372062994310682837068) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 1044909887320424456) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 810740296400142376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 9371846796239801221150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 1004393985898496014) (lf 6510288981) (lf 6510288981)) (node (lf 8523833455) (lf 7231970430594467725324) (lf 8523833455) (lf 8523833455))) (node (node (lf 1351717) (lf 819738698689249304) (lf 1351717) (lf 1351717)) (node (lf 105565801316524) (lf 9150404810258172526636) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305049) (lf 950352991003951142) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 765693303735009300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3440987) (lf 91263223595046) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 819741997224149020) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 12885426234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016041) (lf 1099005866588143720) (lf 16712016041) (lf 16712016041))) (node (node (lf 149536802701320) (lf 954870333587488792) (lf 9002866889763781591090) (lf 149536802701320)) (node (lf 92487031319405306755432466) (lf 15033171996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843401) (lf 950336496316022792) (lf 1843401) (lf 1843401)) (node (lf 136905641205973) (lf 720657313635139596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946378259) (lf 12080930868) (lf 1946378259) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 7600869298665473605672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1062972117136277518) (lf 15101272217) (lf 15101272217)) (node (lf 8523620417) (lf 87970460073998) (lf 8523620417) (lf 8523620417))) (node (node (lf 8412526037914533249156) (lf 7822176175558769311768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341815) (lf 7822347323339725979692) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 1071979318001647654) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 765702107344224292) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 846774597218435122) (lf 1335435)) (node (lf 57728185999399) (lf 9150395792063801491480) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 14160429104) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3244397) (lf 882798990016774186) (lf 13624254603)) (node (lf 846771849111306380) (lf 819749693805658140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012041) (lf 7600977398250670227520) (lf 15638012041) (lf 15638012041)) (node (lf 13429720636300764741676) (lf 666607515399782408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 116559171977244) (lf 9003074060844199149628) (lf 117108257235077)) (node (lf 33538930286613) (lf 7600869293167915466782) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406036) (lf 1044951121154342920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 747674507178983436) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 1008911880586788928) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279021593) (lf 7527172394363048755240) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728715) (lf 116009483894820) (lf 1728715) (lf 1728715)) (node (lf 3440913) (lf 846754799298150414) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 765702099828031524) (lf 9463472261)) (node (lf 128104447385737) (lf 7600923333064909127704) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953551008) (lf 954863182198292534) (lf 12953551008) (lf 12953551008)) (node (lf 7986798631) (lf 1044951123972915250) (lf 7986798631) (lf 7986798631))) (node (node (lf 94567463469188) (lf 3359103) (lf 8707718980185845383210) (lf 94567463469188)) (node (lf 4228210727) (lf 1116992771199516700) (lf 4228210727) (lf 4228210727)) (node (lf 15906480325) (lf 113263120072776) (lf 15906480325) (lf 15906480325)) (node (lf 17114718439) (lf 8560036922513145774088) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 1008893184392511518) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777815) (lf 950362884863918092) (lf 1777815) (lf 1777815)) (node (lf 136905708437720) (lf 855760899175481356) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1008911880453079192) (lf 13825761358) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026805) (lf 123156577386536) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832804045) (lf 122606552743972) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 8560145012202737745934) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 846766893926121508) (lf 11208302727)) (node (lf 128654337392778) (lf 9150512885654113337368) (lf 128654337392778) (lf 128654337392778)) (node (lf 125908377247941) (lf 113261912113206) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757367775272) (lf 1071972722408276028) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113259295359110) (lf 878294296514854936) (lf 1062953972912341040) (lf 113259295359110)) (node (lf 401449) (lf 927851479636181020) (lf 401449) (lf 401449)) (node (lf 16040714383) (lf 136353267253326) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 8560136001704948105224) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954929289) (lf 900827139132686376) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407757334) (lf 9150512888952648220702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 122605076348942) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 9002857861673805905932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 954846689523630104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565801316524) (lf 954857684640153644) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976714764448) (lf 950357389050527782) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326245) (lf 1062930883168043028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 801731996895559718) (lf 92919001325701)) (node (lf 59927477755949) (lf 918821190502694940) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 1144024264971190330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1099009165123027054) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 13087473688) (lf 1062952873400696888) (lf 10403094675)) (node (lf 819754100241744018) (lf 6641584558137745408030) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 942163) (lf 950340894362599432) (lf 942163) (lf 942163)) (node (lf 1117027414004498644) (lf 8707529812508821061644) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671579283) (lf 107214597996598) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136309) (lf 98967321215016) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 1098994317085540366) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 855771899660582926) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 9371702677753190219800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 1990887) (lf 950357389318963242) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1062939682751217700) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c543b5528f85ba431a92ec55d24b9451683e8235228941ee0fe82df20f54a360fe835ea517231c3f6c8a70fd94a26085818a8a3f140c28f5155a45e055a3dac5b901661ed48aa8188a50f05ec1e3810903154a162a7854d06e14a0e0598188a5031ef40c6436f822216dc37491ec86db0db42a8836ea4ff04f493ec57102d549ee2e59266a4f3137c070520f8b36164c907418182de05ac0208180a4ef05f493952758af605aa939c35b24e30ed4937c80124db22f440a526b89fa113428747ff91821ffa934c2eb21d9499e2bb85de90d323044348534a4cb1c6c38f860aa4c70ba41ad482b905a20aa930c8c710af229c42b525f80e2056292ec10b02ad44ce387837f2265496e17581708a3f048428f52598e321cfa92bc53102a94956038815483031744205818100b606ba0c0c5d1081648440c0817f004d494e2af85d4a34f140c8d347d3905a1f4a928c7cd06b6200e45b8802a49f2204926c8b70f69492e38b87130c15492629a87b1118221a2456c8b31159491e2e7840f035616a43b552138b8605f42ea887d118204c41fe9212a42b48543e452458ea21d3c30552438a0e1d3c37052418b86175291fc2c921b148f628185bf0a3d146e281851e88b7116c28d523ba04a10ac80b52398156063291bc5030a3522164438884a46b040417f523382f60f0c0c55231831648be3df87b2a45b05d409891d9032d48ae89f8156811b04c48ff408b8116002c04651e78cd6479a914c6570e85489e2088370a44b1bcc37c860aa447042c8f6c4fd23d948863a186230e0d487e17590f2a43b1aec90dc6bf0c1548662be816aa42f0df41ad5215918221f2909c7c9032d48462e8840b241f05140d5520d8afa47928f9c55d09fa47ca905c8852413221c41452078e3248162bc86750e8522fe46088bea407039c0c4520182b20c7c0aa51ff8b920f9c0be8196a3fb02cc0388e82a3f7123442fc85f23f322f441f51e98afa47a2430c8b710c147de19b8370a3eb22f446151f38a26055c8f8c85f117a1eca8f7c85f117a1f2a8f6c51323d7218445b87c1031547a60d9813902d5479e38a85cf0cc6182c3a886bb0ed1479609e816aa3c7140c37b915f0c15478644387d08f7f22f43df51df8f92230441051dd827a1c841b851db82ea44d48ecc18b23af1f2446087bca3ab1c548e9c6fb23a315bc39f51cf8ac617520c0c1810355077601e81dca39b16fc22d851ca3970e742b481589db3027476c51c98ca619442a951c78e421daa8e2c6110e56196a8e1c61b0d3d1ee644387b8a3831fbc3ea51bf8c5e146438451bd8af21cfa12ec68d013a0a5412e51978c92465a8ddc6290d6146e6398865aa36f02942d5519d866e1cf2064c1d523390316062800d019146d6093814b075546ce2be816ca36312c434f51ad83aa46b28d7c62f0e012076452881ca35b040419e9178a357071c30a873103b60e8c3eb88bb101146a60d28412a34f16ec28f51a5888212c422c51a38016036a41bc87b106d4686220850d08ad467e0ea85fd0c06083400b8306a33b005400e820d0bfe0c1a8cdc6810d3946662b68552a2c7013c28c812a91631a9c3054791809e458a3a2c79111611cf639e853d0e89465e031820c8eff1dfc004519580c6096c2fe820ca32707241aa82f2a3231a3412d518f8d2a16aa264c8b3113d11b622284c908d94636220861d0a1a11628c5c1cf009a0cfc0fc518984c21104358861d0a1a12bc37684588fdf22e43f747bb82b21e563ca87ba915f1114236483580d2154a417c72d0dd51e2641a88a5115d1e0634686b08ddb03e436b81cd105e20d43c087890fde1eb445782f50dda0e2c08a518780c60822447c1cf111d228e3c888a28fc322e43f05185839e014431981f680cb111c03284e10c9a11fa8c1c14706e946060e786310db607e40078302a2ff03e417847f38f121fca8bec44500a218cc23447af888a0144319846a8f1b1e343d747e791721f9a8b2c1cd043e0d548b2800505e91e6643d8798a2f722cc41951798db60c128bbc1cf00a218cc0fa51758a1a282a885c89f0fb322cc3ec4ee58c3600e40f0488f8c621b6c182800f03f11e163c2888f0be13b66349825a9da318e432d4ecd8962328a763c79b01c723043e440e181c200540714ec59db21214398910a858f3b147638ecd058e3b42763c2b1055a3b92762cec11d8e0aec76251738db6188c37f4ed98e621cac76c517181461a3412f516f8c9e1a243644843914e210a8b6c5cb0a0615ac2a9516b8b9615d42ef4d419a82350c2a95169a26e06c40c08026a2cf10ac18583a0a2cb18ec0ff5163888a1464317846ca2c3034c4f6515f8d221a3c2d5515d8af605b24f6c0d713d9456e2bd816e8cc322f442f465f8cc2178432f51598b6e14440c4915790c2455645b87c0a2a716cc0c485d522a31efc45e887ea29f0f2c1c88432a29b128c25a48598b9e154c3b185aa8f271e4c42c514b824205b28a4cecb1d7a0acc76d51478dbe0c128a2ceb91d92087c76751438d26097a8a0c159227f1f2446087b0a27b1c8420c513b8afa05ba89cc7d1110e23220b8c17b078e0ed20b3c1710a7e059a89bc13f02fe06c289ac5c902ea44aa899c2eb06b544c62a6853d225f0204250512d85d60efc198512b87da44a609a8196813f026c04f85aaa24f04041815125838e0772891c0470181) (ReplayFast.packedGroup 6 0x4cf6098817503294cee1a0824a89a349842685339909a218a975c5b5089a4bac28853378cae1d0299ac1db26671f7c43b865aa66318bc23452138cc22104926851302aa1b8c29892128e131bac1d1874510211c0e38485f70e054cbe25184d2a65b1634269532b90d22172994c64f04194c9e291917d069d488e2dc810b24ba113491153258f1621ca991c7210ed54c863128468a63f47c40aa51838402460a98ac72d0a254c46028863303f14c3e25184d0a5ff0ce411d8372a5a716cc98c4123a46e146c0918468a57f15343a152a9809e11a2929c6fb0e7948b638c820ca44747c42885213a62a122a25dc4bb0b55478e38c8740a35716ec2ef51a5870e4c3a8cdd24d11024c628cac041008a14728c4c14722ff01842a9516988be48da8acc3112311454e37891e2a2971714988512d8afa4bba772c5b7257d23462e4922c918316dc91146ed86221bb245ec22b235522ee2e89168917313f48ac48b78b86454a45ac55925a522ce38892a89157158c90948a786f244b2196c32d25fd22962e1925283bb187c0ee489d83a6465244cc60f2335224630c91a4911b07348bf488b838e3b92443c571229506662e4819885eb073417a42f3839a0bca17bc1cd05ed0bc60e682f084a7072c12944558882115222bc44108ad1166220845883b7071c0ed41e1838e0782269c5c509a5144e27e85128a1f13f4287419d8b9206720cac5c90329066e2e4819a8ebf171c3af44d98b8a136226bc5c509ad13462e284d089ab171426a41df838e077a0ecc1c703b121be443886e8f1f221c3c747a3910e1e8a3e2c8870f891e0e45987828f5722cc3d5480b9166202a438c8bb10e121ee45d88aa906322ec418481b9176206a3d4c8bb0f511f5e45d87d690f322ec44e484d914e21323d0c8a70f4120ee45b883a8fcb22dc3f2486d916e22d23fdc8b70ff521ae45e886a909722f442547f9917a1fe240fc8c110d9204e4608812894f207c2534477903e11da43bc81f113120e640f88388f2f21ec3cb4875914a2342406c8a510191eb645287ac8be322e42f8477f91721dfa2f8c88b0be121ce44885f090e322342f8459190ee1642437c8790b2121b6439859090d721d42c8453590da14d2423c8710a6920ee43585348f1f21bc29a44a7908e129a23bc83b08ed00263c780088f0f1e1c00447838f06002298ec63b03ff07240ff531b826a065e2e48196a633158c920445b8ada16fc22d5317827206aa895c5c922554b662be92d8a46b075491a518d807646328cbc1d1232d461e0e891869db3074c76c517183a645c28bcc1d522f1223e19d888ea3030cec8c0514783aa451a8a1c1d3228507e60e781f883ef073c0fb4465888a1192235c44508d51b8628386e083e7073c0f941f5839e07d20f8c1cf03e1082e0e8820a841b0744106425783a6095a2efc5cb0bbd08260e88208840f0744103420583a20812291c5030a451476281851c8a43140c29044ad889212b2233c44508cd11a6222846888ff111c23f425f83a6097a12cc1d304b1096e0e9825a89c7173427147718b9e1dc23b4c5cf0ed11db62e7876c860b0754182430783aa0c1a181c1d506050bfe0ea82fe86030754180512783aa449a89dc13d227506be2e881ae835317440d441ab8ba206aa0d6c5d103591dae2e7876a8edf173c3b752438e36490a12ec1d304b944de2e89136a62b195c39e53138ea21d3c35f91e7244a1cf20d8c5d1036111ee23d8552a62306542c684d2a61f04cc8e7c5630b86056492791cea61b19d439d530b807e020a984c411241d4c1e099835ea60b191433e53038b9a11e42a953018cae123297fc327065e417a97ec71525f71cfc3a192f98de2479a97bd26d0f954bd60a2837090671c543a144c98d3e1324419484f910e213a979c6e30e7947e6238914d091247e442552f1827a05b2977c7150e7e1d0c37991e6a5db1b8c39f52eb90be121a974d23102a54b9e0da816aa4ff048493f52e58b9204c40cb52e38b6e042c91952e18ace01d48a052df820605aa420c8b710814b7603a839925b9482621992a502b11f463e89209086520b696384328f8f20b43e352dd8b6e042c0a9922f24651f263e488c105ce4b6e4108432a5370e0494d47f191661fc28fac7c1249a054a40ad1f510294b6638c8742a5af1d2c1fd925aa5ab0b7c0fe9000a5a71964039844d0919471e2e88411238d4b46428883c8a2313f428852cf816606328f9c1090b6e1ba48f952cd8b9606ec2ef52cb8b6e4b2608591f2a58f1efc41152c590a21e6a941c5b9250547b62db91eca58715f439f52c1839e0d2295fc11123d94af638a873ea57704440c552af86924abc1a552b98f9a200c1af478b801221ec3c552b78c42182a95ac13102ad4ace0378158a25317242039128a56313f40818512a55f01340fa52ad8b92100c894479d8f7e1e72432c88710c91e9641687a48f3f49343cf52ab8f6221464608850a32300fc05f415b83a646420a9c15b0a56054a954c4052519499e2e581b524cd4a9e2c7858303154a9692688248bab16cc2e184a325421e6c3d088c1114e214444184d30a4e1752951c4fd0ab6044437485b70a25116e281845aa54302cc07951cd8a06473294fc6590aca01cc94ec47109154a6e16e929987d610ca94bc53f0aa21cfa94ac7170cc61cea949c5530e7619d423f52918b9e)) (q (ReplayFast.packedGroup 6 0x21043958486a6ab17142389354a8c7210c29a52c98b6e04cc964546182ea4b92a2fc56900e24d0aa2cc13528b151768f08804a8b70364a10d421033912e62da844d097151661fc9132a45704d4915931aa8af11c432347fd8ffa0cc2a2ac70f0e1a31b2a27cc930ee6323a135d44f28aa09ac84d82831e495156131827904ee3caa135c26b04da3cf2a27d44f209a3c4c138903ea89f513c788827d2085514e131827b04ee42daa28c26b04de435aa27c26704ca3c52a26c0fd0291429e86d8f4904e2429aa25c04d289318c40fc544788120ffc594544588060fdc2028b448937158424d5383826248ac9724a6580e2473a323c0712705126e2ad856914c9124624d84910aa5191632386450aa5510e2d78512a883155c2ae855914953396533856319c9400e1559002a87f17442e7841ca87b04cc0ab5439889a14427e0c0d31f81219606a94388ffb21943fe543b8dd229a2937c13305d60fec38892d724de0d6aa1ccee71d2203b47bb460d8c1a3002a0fc3dd086d4e16084941e8c1b18345084b0d8f7e0632306cbe30c1a06dc5868aaca4431d7c35986d2961b2f8c5868b15026205d42ae810b0b6e102497287cb0f9a1efc926818902aa02cc0389384961b2c34a1c8c0728521b8c9018b17126224cc9105439962a2c349018c090e4210345f0876f0d86038406983fd0e5a3eba586d439180e15d45868c08a8732c545ec8131271a1ec407193faa86f062ca1ac7c5103150ce90a9408a8630e7c096c06f02a504a6096800f0251504e03a817b25d1484e05988b696170e2c5854a0d81c644a2306caad0c1a28445068c0528622f64a098c05021616dc38c920517d601c490988a4a8633014a098133021616dc3bd925d070e2dc433b873d0dc64e7a306c60d14214c4e38a876b26261dba306ca0d155a16dc5f1810b0c1a30144b5896d1812170c390840d0ed61dbc5f085990e8e16943a786c3243a05ec5fd92410b6e13f443e887f103e1efc33084a3031214445f980ab08961aa4265460d955a28342db860d180a301c5ec938d0ef7493444092408c1b30145f18aad141a1c9408585b7037a25ac4b6877b1812233c38a840f22f62f843b7876b02f61acc35f86c3248a2fec30680d7281222dc43e887f016602bc428866109ae14442388454a85f479c39e542d8c920832a15c00d01094886390840d0ed61d3c2ba9220a85315d492c5203826205d42ae810b0b6e4c7c289885d10ce038c3e392030329509e0cb91ef0a254e165f984f117d52c362ae810b0b6e1c5458693850e7d2c3642e80e3161a2c549cc8bd8961b2c345e6813127f5509602480be913b028c44e5423877a10daa10d36309ad48060aa920102b20c3c1da521390fe484c440541f86fa055a959c39f256550763ff87b0a83748743b45419889216aaa0ad4151809505e31886fea82b3024a09c773180d50461f08436a81f01cc07a540d88e2035c26b540b8e2a4812a04c5af2481501e2d788a4a4431c84a019221257950160719398a8071c6495e840d0e861dac3b786f92803190c92253ff8ed61dbc95e87430ea21d3c9fec6430c46182a9fdc40301a6066a9fcd2450ed14fde0be93f587fa06629f9c62927e31a24305487390e620dc22a539781aa4e5c26a53ef8cf61d0a9f6c0d501e14fae06a8194a70f1034922876a97fb05f49c34a0d941a282c2b18bfc941b15742ab8a0c907301bc8d246c790721f7a362c6c70d8a182a9f4c44d022222e29eec7690ed61acc1f093dd09ad44a60ba9128a7cf05d40cb53e588fe154a9f1c0d5268112e6287933909714f862da914d2672143a9efc81f10914f7642d87d303314f6e41d88c4a7b31ef4071885127374e6c0ca53d781c606629eac5ff0e014f4e3178464a7a304ec04353cf813202fa9e6c13d02dd4f2e0ba818aa79301e409d91b2a78f1b0c3b453c58946207a9e1c04b08cd4f062be93b7277f15440b553bd8c5e11aa9ddc0d503314ee6238930ea76f15f49dac6770e854ece031820ca6d711c49b553b18aa21d0a9d7d21524814eb638a8768a75714ec2a7816c894f129c00453a98ce6182a319c633115d4e9e040915ca2e70d1c8b9834ea74b15440b753a390ae220a9d0c13902dd4e7e2898661273b21fc920539b8a62134a9ccc3f902fa4c6a9cbc58d032946ae2b591aaa72b017c12153938f7e06229c8d24f25a54e3e2a684e2a6bb02cc9ae538d82660e2c92e538b882206aa9c4c44b096947ee22685b523f614429c3c40125c94e163718512a70704c406a8155270349349a4537f8aa206aa9bec6770e794dee23880d526f64d2298fd31f0a254dee420848aa4af2104244448d891a122c28692568ae715cc2ef5227828a1c849134d3b82660e2c38793431a7649229bcc44b26ef040c28e53758ada1bdc22e9236a6e71c842088770a6e3032c0d8536f909a1f0a98ad31502a54db602d8084a6d703548a55369810a4d9e00b8124a6cb1bec39f536390ae1f3a9b0c4c701854ac637192b0a6bf4afc250535d8b721efc425818926b7163425a5359a3e2054a9abc71d05f61b829aac5351086122a9a9c6810c1e197434f887911294d460208084a69f0074092534d8bfe1bfa9a5c48d10bf217c28753498f9a21548a55347807e030c00a8084a68b11bc26b534382660e2c0ac534188e2134a438c65b10e2225299fc04508cd) (q (ReplayFast.packedGroup 6 0x35dc6ad82ab1aad35de15795069a57385c1578d7c99f3017c581c23d093e021a14acbb12a222c0c14a8d4919f217342e785d122de34c415a8d2b01465412581cbb12a2214bc154809d1aee349c6a28d7d056a37dc2e685d101a6035c581823d0da535de04e91429a8b17342e89504976309845d895111a8a547414a8309057a547c6bb861b0d02076ca90c7df11461a72a8fc5cd0ba203828e1c68123855476a88951d1a89522e30a86392916076aa8ec5cd0ba20ac415b82bd2a3737646ad951980c602640724d459a8a5442a8bc2b7057a34c47288d2a9a8b17342e882bd1a8954562e785d10831544629785cd0ba234e4a8882a11bfa1b3471882c91abe0264072806305863772a88cd39176214bc13082952a21544e02f8026aa230c24716861b03b61f7c45194e52a1f19fc34e4dbdaa1a090a5d8c52f176236f42e685d101c2354c1578dbe976314bc5d85365857a354a5d8cdbf176239446a993652a1b17342e78e00976317342e88bb11b720ad46df4e018d2638029b2c2bd1ba92f062e685cf0d26190c3644bb181c2354a297c1e32a1a078c297828d1762073c2e68773176a259c5e186b926ca1a4c6a44bb18ba2172c58285cd1762173c5e086b901b235246958da38146450a6a2c0e11a5534f60ba85b3031114be0f1852f1b460a9469e85cd0a92172c35686d109f248146a287311785542e2e585d10381368e6d185cb0ba20f540e04e1182da06fa297c1e30b9a17442978e059c222c1a297c52f0b9a17440708d5e9a17053c4fe475990fa5022297ce051a16078ca8587592a1a14bc5d953658a9214e45d7cbaf0e852ece2e58bbe975f1cfc33192248a5f05f4200819901c621f43e788570b9a543c386852f176617342a4853928124d945d7550f82fa10040cc87d311961d2c158875ea9c71beca71550d8b9e2f12a04c55728111d660f18b968a5f14bc3ac84d6aa17078ca855503aa06542e2e88b06aa071734708c0d5176938161578d0a9c03193c3644d0b9b46078c6da95031c22342c70080eb1ab538062e685490a96174429c809901ba018c6ec8e0502da0ce470083732a130d545c74e1183c607b42e685d11c2202eca8495051ab55426279808700be541e15a8dd89c230304a5a80151ab6021c2a4849f240a384406b8e050b9a1cc45d9550580b60372a81c5cb0ba206f26dacdfd051a34e26d1c1e31a5e0a346d38da9056236d46d482af0556353c6d195018c9e461aa7fc03503b139462e685d10146018c0724dcf9b9e394471082271b8553f62be8742a0db0c7c191906c9b9f373c714822b1b7d373e11182311b9d0d663958e2886af0d642998356a9f715e42be8088a9f3028c12d54f7805e4492a78c61b29e253d6885869ea9e718e430a948b29e300d48925057892e45f22f0c5e10bce1a7a189c3131fc20ca482b4313862a0c4c7e754ef86fa49ba4dac9b7136a009aa76c577037205aaa75c5510ed21dac3278369041952d601f94b489331264312804508d5538e2be8121247a538c29044b98ab212e2050c0ff0142009aa74c5270a62490490a8196a9cf3cf4826828721ad539612c825f013a0aa28c9c6d72325538e38c813d29c31d040b694df808a189424c8468818f0a3402480c6a9bb07f42029086a0b7004400f80be9d67416c113821b04663aca82dd05b045a085475c505ba0b63ad28d1d1a301813c6678c90671eb209e486a4f19a9ba3d0c13b8f18a9bb0a0c13e9050a9b71b0c27c54d9869e535e0808306a5971b8c96554d5801a007409354d38016005c09354d18042004c06354cf82c2020aa66c62d03e94e7e2ab939ea9971cc47a554c98e6242b2a63c7a5111153160d981aaa867155ca1954c3878e3b92a3fc0b301ed07ce31881f2961b2c343e5539da75e0652878c7b30f7e061a862d151031942ae3df939ca01340241aa9024a0bb1a4c12c505b844240d2824c37b03fa4012820c1331fcb158ca3f4fcd9f9a3f94862826320b53f96134826f20913f36855909704f64102197c32f1fca41741938fcc9fcb0c941918fe4865f43c47f0832f20ad53062ad836ea97f18b40f953b38b7202dc0c741918c9e4eca0c3c1870b0a0642a5ec4d52977160492054b98eda1dbc38f92448b0f161c41d54b7809652d604c80c0a967027406054b189be1b4aa57c04d00a21472a56c5fb0022182409287010a350d760e481cd06b952ae04f80c0a9531f3c42b87cd0b920354238883b294f161c26953938f9602cc2dc9392a94b15a40ab54a38ad616eca4e86db224e527aa50c6290e01526e91b949b0a351b7e18086df0dba1daaa4fc7010c5e1472a4ec51b246e0404a4dc04f0249526600580c0a92f47241065495816603c22d3c5a7036147362b691cc89a310142685493808e012c28e44d18d7211c425184d10ebd5246127909aa91f49943b7548d8132037aa45c65d10ee1f7aa44c62f0c15521e29f854f094105fe13d9044827f05fc09f81aaa90b1b1c22a5483900a47840ce47fda54604441e382eb0ff9520651582eb146d51fe08485b322ab4554943547d807e0302a3dc4a309a95166a2c9479a8ba4e62a3bc5a50ed951d6085855d02ea48aaa39c0b327c151c617583f924e25162a37c55b0aca2922a36c133026229da9bfd37f0bbe51ae29e853f248d4dfe2cd8599081e4dfca34c40f0ed5519e1e38c44a8cb) (ReplayFast.packedGroup 6 0xcbc7f6830d1fa5385e22284470af61282708c6770491382e3e3818e9bfb53941504df78af611142238679225d36c62db8db09be7173c28284471b871c846e14deb88024eea6f1d0d31f6e0abc8594ddd8b5e4314a044dd982fa36d26eac17b1181373e2b7851c9b9715f428284470e32370e09e85529b7f04e490c4dbd878e05ec0c54db9a5a645449434db5a866065a6d8c11102ea509a6c0c3cb1b0136be0868fe09b5b05141ba4da9881a47726d3c1e30495362e2bc93ee9b0304442db91da9afb20b49714d778afa4af22c7c5bb0a39146605880b3161d0ece28c846a87630ecc2c783b09ae7513407e800b024935b633493a8918315744604d698c861a3c3054d658aea1c549ff446d809618ac2364d2faa1602445d98be31b5236b4697826504fe369c12e8db09a5f36a46d6827d1a5d357e03580f69a83095c12c800d1a81354e06b8b6086a70d4c5e24d4f8d32182a6a6d1c105ed352602f80829a8b074c12d8605004d350e02494cc9a8317d40fa4d39813a095a698c627009207d2695c649040d348636b82f69a3730143bb8c0897672ecc20f950a9a2b0d0c39f4d0f82fa4b92682c627047e2f0602181f485df08f41774bb39b5210c46d54aed8ee62bb25a8d44f192122661c394748a971924105454981aa353a1acc36306990bbe324805f0415024604885cf0ba20d641ea8419113215242a586b705de0ccc1b84a95a42a4b4a1acc09105be0d62450caf915fa1dcc57b435986b254541ac8e271133173c2e88d2b16a22eca40ec64f040d0d66712951f083e024413083091abe1adc6828e31178238a41648dfd1b6a0a3c71688990c1e227c45088ad103a0f4c0c28d8b06720d1470e8e3306b22a525e0cd051c62024435b951f1abe2f0410786490412017c68782c901ce36d2682d51f1abe2f04048820f0b9a1744a86864f1bfa081c21b83631c3a0eb464480d916852f06a8f80911abe38846ee821f1c520b341608e31178237f25dbc06304092ece69585cf0ba22cdc2048c7897631a0434f42ef841e389c7258217045e08c41778dea928f010404346b79b9e2ec44a386b71c412ec66e7820f1b7e370c10b822f1b720a446824947841e084411182251bc60a4468a46b7842608a41078dcf1bba0a4468743d180be0822177c207040a192402f8d20852b017c102429180be033e324820881230a4414a809105de033a1a9cbc30ee62efa177c5cd0ba2540c0708d6905de0d1467e8d4c85df35942a485391b021cfc68d40cf8b9a17440708295052202ac154809104c20c2406782ef0d9a03a471842ef84c202ac15480cf05de173435c8bb485df17342e785d1161203645db40cf9aa653fc3ef88770da235cc3668d7d019e3592048cbb306a60a5414880ab04c20c240f182a9053e2ec469c8d4129fe1f7c43b80911afa359406786d11ae5033e30a8639237102460748d4129fe1f6c40e87d51c6238941668ddd1a6238c40488035038e107c2e685cf0ba208f47148d430c2a18e41e880d301ae033ca1f8b63128e0d8c35b877f1c3a0bbc2f84d438b9617440c28da91b1605840de4d419b7e4d946ea4d399ca2028c6a282409a631b441254d27a2721d7a5d9cbb306a5346e3968bc299fb061454c4c9786aa2a2a5d9c295086d0d4e1a98295052202ac154829f2a1636a42e785d1083245c46d782b91a9d2ec63658dbc9653157c64b4a9b8df632c254ac6d70dd514be1fa83ef07d22ca21a9c1e3173a0a540f183530a5e0f0c72484311c49151e3bb8bbe8a5f173c2e58a950eee2a6a1a9c1e30b9e172c5ca877717310a56a8f82950a5e354c1ea83528a5f0f540f1834117662e7429c85490ef21cfc5e143539b7e173c2e882b90832372a14accfd0a5e098414881d707aa02ac15182950a8e2ec214ac06b061253fc3ea87ef0b96152c2e885391bfa0a541a98e111b5133f6297830904c20a44a7f87d50fc20f5467e85cd0b9e174420c8e27288a346c71886930d92543431b8d5b1bb9346e16782cb1abe39446ee4cfd8a5e03b4148452f8522075c1ea80ab0a5e1a6c69882a31a7233f4a8a8d1b0576450c6934cfd8b9e17440518cfd08320ae468d4d39852202ac0eb852f0d360f541518d311a72028c2e585d101d207046a74d398b9a172c2e880e9038254146a74b5187fa0ffc5a84d3580be193c104452f8a5e34c61ea85cb0ba234c21a9c30906860cd47108e331c3a0ebc1a986d705e534c60e08da88a5f0a440eb83d50156151c5d882a30a5e39ec2e785d10832543473282b31be514be2e785d1057614ba5d8c5cf0ba20a4c5d88e17057610647054bb18b9a173c2e8841922de382c1598dd88a8f0a442a382ad0156075c12682a3056217342e78e69055645bc6f5454787aa5452297c4191cc90a56a8a8e26852314bc69c852f052a0f542e685d1052237f4a8a8e27058a0afc6af95191bb914be14a83d50a5e151c2e685cf0ba210645d882ad05720acca8d4d2b8b9e17441f983f107ca2d125d8c5cd0ba2382c15782ab1ada54646f545478a8e15242e7854b0ba214e469a82ad08323502297c2910a5e545c6a4452f8b9e1744a8684191a620acc6a142958a5e2ec414a82a90d9a352214ac52f2a222ec414a8d2b0b9a174404e80eb01c2450c6be4d5b80aa07fa6abc77919e10a565d895110a5e0a54695c2a12a3e17342e78d2b22de)))) (q (q (ReplayFast.packedGroup 6 0x34c16d824f07fa066416987ed0f9d585e2d8924110fa038c428939aac2b16c492045858b0a4902b09cc452c231c84206876ea737128c06a939aac1f01c4078560d8f9e038c42b887d29794fd606993f4ac1711c40be945aac1311f42a95243a4864872b03c2e906c14e9629e93a4ac0b0f245f156038216144a8f9c131072e47cab00c01100460492affc3c92ba557f628d85230ada45f2afdd0b30ed557e6026812a8767013c1d9501b850e406aafbc24925fe0902afac10324654cc628e93310a3557ce09a83ed03350dde0ea81d106ed311e1fa8c46abe309dca2355ef82ea04249c151ff81c647faaf6c6c50ee157ae2388488a51b04d4201928cabd318ac3149236a57304d420192ad03fa4ae2af3c047024d579642d87d30329578e91792b4abc3104c3b5538989464e22aefc40d08794506098914103294bde97b83b6abbb016c01355db8f961f3c93687ed07620b4417481fb06e54b1e963818cabb304c409a8a2aabaf2bcc571844d15d5567663e959d19054f0e26093c2abab17c445455d38b7202dc0c655d1a3ba1d1c17483b4ab3356640cc55cf85c203d2ae6c6fd08be148a370c6f50dc1179617b85e503c137ae0be8deaab9702c40c655c980c6036aac9c44d2b264ee2ae3d49301814dbe251936f0969571622f8e30a4af495c44055c387962b2a9ebd3d7104112b62d5915f09591e4e3c984d6a35f14748d7851aab43112cad053d981aa128c9ec818cab831f1c42d47938f2620a250ac38507220e7450a55bf87360e445bf55b9826a11c4ad65593ab2656e2adec44d2b7156ee3d28866ab73156c2da850eab6f19e412555afab5e30daadac495049111ee391847aab5b035425195acab670a34a9e448f8b9e04f43908fe1091e4572ad8c13d274d56be3748ce6ab5b54440cd55ab8d2e12b2ad4c2e101e54f8e25193e2ab4f150c3b451a78ad6469aad2c79b01e9568e225858eab43040c2c7559f8ad6524cab3559d889a322aacdc8610a1d566676380f2ab2b1724aca55978e421da2acac4a301aa54540ca852d10d61f2a634c3f507da31a2928c34f0c5239a2915c13124564c6c18a9250ab27215c431530f8946214440f852d261d56462fd86090e01563e2fa86ab04be0a8aac6c0492a754f562f993d48653440c194906286270c4c82f90eb062e3f9aac5c5f90c0e1c02ac4c20d08fa193c2714e218c0e18142248e20a21b09048cb824aa21344347a884b12211561e1c48c10ab0b0264ac1c05b01b5560603989f68c67125c24a824b00a30144319557f8d1a097aabec46708ca45f40228625049555ee36687689d2f0b7c74b5579872e0e2c609479f8f3e03d2abbc04d03ed55d63ff835eaae7034c0ca557183c60d3aa6cd4d9069155be04c80daaadb0404182407da72a01f4125556ba2fa38c2ab4c205040e019c8e455678ad6469c998858eaacb125c8ca8468aac7029c12f5561839e074c14f555fa18e0c54860555d83c60aa2990c4952641556e31681f6aab314f429f8370aaaf17d43018700aaab016c041555394d611345285323881a4c8aaa8c5f50c061bfaaa7c363060d55361b6837502820c12457c62f009622baaa5c13127d555261b383650aa5551e390876e8a7314e42d555458db65492aa1c6b901ae51eaaa0c68d04b154fe31681f8aa7b0274061553b8c6207daa9cc7cd249a4aca23cc5cd08f23f82a9bc4712a2908061008026a72b4e54125553599962ff463e553387fa343aa98c07118a950eea1d8a20aa5f103421b552d9b4e078c9cad395010954aea6d86d2aa53065406584e2aa4f017c04355258c621c02993d3270a35548e1c592b4a64f15b4993551f839e0d1aa8ec0d30331546e3748512aa33093c1db4c4787da0f9c623452f8a5e512ea258b44aa2f002c00680daaa2b128c06a81952a234d8c26951cb87ce04c4687913f23955436332866f2489542e82993bb2145541e60e86e9196154160f18240aa07096c2fa81f8a9e3111c28285529e933d242868efaa9d717d42fe867ca99f14dc2a2816aa77f14f49df54cd83aa07441b954c58a86141c1828372a917434c86d850d1fb9512e1f3944aa8e3016c01f8086a8df13f42da886a921f247c490802690bf243c4868026890f217c2435451869e0d1c36d8306926f24dc49c8026a89b25444a98026a87316d4a1c544b87c60fa459a5447844e522aa22c28729e1509e0be9470a59f16e4967538582664e12959c569256547ee2ac91faa5d7156497547358ad21cd29fdc041299d4f2e1ea8436a3270c448c9539f8b5e4e7a836c32720d94eee131945099cb126c67253a9826a4fea9c5d44726ff1d54a2253438ad24d0a23bc5b32795110e22184768847173c21143b38c5e0eca9b2c139298948ee03394ea818f027406351c18ad251ba8dcc575257946660a2938a83bb071c0ee4891806e22422c7c56b0b1d45be0db937ea2730d14a25512fa2da13dc03243b985d20ee412682a506660a8a87fc1b9235542ce38f871b248a48743b64fe18a06466273dc13d0102221a734c34f068e1b6c37f47358e1e0e2c39a4e6589464d02728c9a90ef22732211c505088e15f438a8552884348ec21084232025392e87f8f4b096243ea719c9790dd22712718c56b0b7648da716c3d5087d38a638a94fc9c4f111430385f90ae2147491b81210e0138863a985aa9c3b) (q (ReplayFast.packedGroup 6 0x5caea7e86231aed47fe29591ff0f794aee2db92ba89c3138407057298afa1c5409c85d1036a49ec2ca85990b36154c9d6806503515c9e367970eae4b1594420924d253a1ca492f572388e215a49aa88470e621e5492f57218e320dc2b8fc5f30c921c1c3a0571d86f64a32b65c40f036604e49b296cb035d5b26b6481aeae3704ac0b657198e3204f496194fd276e0dd41b886630412005c8bc571782f60f24a8c53a3a7464902b40c5c910aa216c41d87d32d015c56899941d270959ee152833f054502860da8577014259eab89c0690411066e1f5843323be066ab88c57510655c3e8f3874f2759028605081aaae1b1ffc1ab570b82660e2c0ab515582120e3c8aa57098aea1c5439d531b86f21f4498d57078a8a14dc0b657058d52182a92bc55f08e2495c9205703a32a4cc2b80c5bb232a559ab7fc6210e7921ce2208872ac0b0f0cb024d4d8e2a1dba0f0c5e30bd635340f0502b85560ac41579005205654047bd55818c92461a6a7c5050a0e167c2d08d4e8f1318743c44ba1ab0201bc5d05581ab022922b7ec62508d51fc624a84648f1314348d087890ddd17963f487d90fe21792b7dc13d0af611eab7cc68304a5394672889c8a57305d495c56f7adee0af41669000adef3ddc15b8f72adeb02fc04d81a8ade700540068086ac4b589453856f1802a0034041411581f20452b77c6d705e95bb630a81dead9b0d54b6656eb8426077ab74c1452d0a5b9e2d481b0a87b0e0ca1e419b81b204d40cd56e58d8649949fc525f8ace497ab71c5b12631063ea1a818eadc3016ca4656df9f8e48d480e56dd837249ea9acd35928715b6e42880e302ea4e6a9b7c5b9234e38c4081844b26de061a9e8c16b27a2059ab6cc2971a61044e07c8112a24f0cf489344ab8956138ab6bc017003a037a705ce0b10cd03fe07f8182adab16e4669539d82ea15842d9939cada715842d990ab08ed5b46a6380f2ad9f092c121969980be083280cd0192d315b363f087ef1ab617a417a41f1aab60a940f85247836604e438a9246ad97491c29e80a092e7108c4b956c98afa02860b7816b00b6010405056c780865b1631381f6ad8706cc21e56c18146095ab5fc5090a0604aab5ec77318755aee727872d1ced5ae60d996b4ad6f1b6c18056b5881610f2b59c17d026a0fe40ce5577868a55dab58c0a304bd5abe0768eaaad5b4a8c08888670f8e061ab55c05b010a592e00680dea9cf539cb2556a98a5614c4245451f8ae2147ab53c1351bb15a96175837b20fd5a8e1bd81fd05d641fa21cc40b0871527e2b885bf293e48f29ffc40d0e4215bc9ff56a189da2faa16ac1fd05a95a7e3b98c36ad3b005410456798e0e373c380550386660a2cb3c8305003a540ab4dc05f04720222825d04b20c2086c81b56999ff23fec1188ffc9f9f3f3c18d9062a9cf5a64a73827704f23d6aa73d6991e8a0a0ca735699850a0a1c13d8f3cac975a64b258f130512539ab25c27f2c955a668298f1b04fa41a280cd019044e088c8145019a03208ac8095697a3924f92b4ac71106bd5a4e34a8258ad230424468568f8946035c26a968da58a4a82aa9d55314b55a2e28185070e0d5a2620a967aad0f1c3c1c4928cad0b1c843b856838e42097c34a8768ad0316240ce567fac7a149cb3ec87d0b0959ee09c81b5035d59e6007800d0516096c3018304acef00ac30784b12ceb121422a567385fe0c0400b85ff04190cae7f38fed06563f3aa61c17b298559c638a93b6acdf1a5c12d566d82164e0aa0bd417069559ae6bb8e290ed61dbc36d96698c4635a2b33d1470ed559960a38370acc7042c468552982fa0f9c0cc454f825e153ca94562d827a1c64a66467186f210ca333c6710cce4912b10ccb10eee33aa2c2c19b033214ac2c2560d90a2038cb10539785ce503a293c7cf2c1a215c29384d6a2d3035407188512c7a0f843b786b3272d311e37b856f22d114be623852ea887155ca2155638aae58b2a1cc5592871467e34b956281930d8c064919f04bd4a4e94a9292891b159c2464d3b8ad234ea8acc03722b152b601194ac89a31c44268534b8ab24d2a911c55d24454fa62ac93e8a70f1c849c3531f8aba4c7a9c7d38f0edd598625f86d2a977157c06a94ba895312a434c565f8676597636d8706a57f14ec95f565bac7a1d62af2c0d52bca1352a5dc471297559663358740acaf04349cf5655993a1ddc6655653871e0df46275651996e593e3bb8cf2ac9b4734663514b81aa157c452847110fa52ec428914aac970a0478a4ba180e22e82b24c5090a0e0c0aaead5d50dd5591e35c94bc91670e1c45956459ada092ab20c06f2c81590e2b7923ca34b01d48d25641870e0562b1fc66b0e7958f642880e301aa4cb60cd81990a624cb2a8dc5612a35521e0409486ab53034cad454878af6521c0b6561d8ac258725d6cbf503c62eb2adbc1e3010256daa0cc5052831494692882a6ac7705841245417a82e0d1ab1cd11f217609a486d563780f24bc2b1ad29f2c6713a46555631a312021aa8fc1d52a3d01ee03d915caa3716bca8d562f98c61ba4609562d8b5e143ab15c5090a0e0c1ab14c4892c4f01ac0b6446188c21472b12c77314e5588e4188894ac4303549cbd3970a62135a9fac17d27e9587e03880f4ac3b0e5c95a561b80d64bc2a5dc7cf01c6215c43e94bb09a5586632c848a85a7) (ReplayFast.packedGroup 6 0x48145f08beb220a2f64b5b83f7220e1c1c2ff86030db25b94a3493ad17f62c5435981352c15441e5f082eb0e2a107cb958a110c1a4072882c41f081a5c6454ac60d0879118e4b6896b18024bec5f18a952ffe118c37e83dd2a5d118e54a92fb17c61034a0f92fb17c62a5420687210ede25b4600896b2ffe1dac2d4859917c2301455685b30a3e284423190b391562c52231c40d0e4205141b88375036254042318436952b4bec5f18c05155a30044b5896d17b22a5458a840f2d964bf450891050e3e42ccc0897cd16e207acb67510592d625b4b658a1123aa301c1c5840f28d21dbc5f0874f243a0fdc37e91070e564414c08d7cd0cde2dc297dcc0112d625b4bd687150ade4bea97ecbcb17b22ab42d9896b12da5b2c50885630ef71decbef4a9598022f6454a857112d625b497e8aad180a301cc07c56125592a565f08c0514222ab454a9398a03b0df480e52ad8b6605d49d792acb01b0e0cc055465a8ca2152c05c13330134b8c917925cb00f067c42c40318e360c02003c031000d60160599598b00743241559086b003432421a9012afff1034aa386bf270d5ff628e97fb8df60492bfcc01b004a0524a7857f7881a0dd2bfac56f0e855fce038847101ae03d496284d6afe34a9492f57ef8e2a15e43338742afdb42241139076afd70d440fe907f86f60bacbbb907eafd3065443e97e78a564902a00c7151a9a50043b557e58e2a5c3ca7e51df8866477c89a57e3a0f23e7c160909aafc3154c03281b0af4311348fc57778b9e2074bbb9568a10707f48414467809e119a3d1c7a3086559b60ba855d2cd948ae203871102661d2c175922a97932f24bd08a9cafbf158c9c257dd8ac659060999640a8bb4a34a2e93a8a4e349c41ab57dba3c24e62becc1af035a15442d49468a1070fdc84157d7804200940c19418a5731c3c95c57d5878e0dbabe9ca01026a2792be8d2d702f60f1c40c87c525755f3e039934aaf9b04cc2b193912c815f2e9f68bf0a69716d49a557c980de4ba25e4c10917914f5e9eb8432af8f01bcbe2c17d228152f62b1806f05be035c07a879b0f42214444194bcaf8730243ba8c06acc716dcb31545b95562fa45fc817528b55f062dc93d89793042c5e457bf87c6487a99bc13300e24cdabdec4ef17f549de1759276af7701c49f657b9a45e50f226cc13509b24e62915c17d24555ede0ba9382af6b06ec8d557b38aca52a2bd8c2e12635482e219920b28115ebe95d87bd0f7e1ffc409882306ae0ec41558432af5b30143bc8c06af5714a493957a985c25e9e06b97a588e2161a3cfc07124be0b8406b879eaf471bc490e57a1821a0424554579f85c25e7635c968eaf3713bc5f6522ba45649cabccc3112ddd5e5e2609320af2b1cc432f5793801e0c1243dc87b105d5e36376978d08b149d609e9274a34300ec8d056cd81f25b32bc8c015017d5e3e1a88306af1b12bc0624d2181f23482448c50d006e1bb4448578b816a02c44ee4a53896214345295789816202d45745033af1240b43989032af131cb439590289fef3fdc78182631e013fde13c82671fed588eb11865eaf0f0984062578586825122bc1c121234d4a969528432aa330f04a8c532d90a61f2c996535f8af24d7a9f7c5790e324fba363c61f08ae1b1c0ee5781a40a251abbfd1990b52471aa3ac3ed070651d2bbec5b702160f9c1e188d0aef71c841ba419d826a1c44203819caef311c426b57778b424eb2bbad4c7272d376e70f8e1b06aa376aba7c2db2e9d5dce1e682d908655dc60858510aedf0ffcb8b576d90a24ee2bb5c5b72c0551de08491f5a3ea061a9c7d477271d5da605985bb0ad64b3c3e0924d02aa040cb80959f1d154fb605996db0f364fb2b21c6fb2c855d9e01f80852ecb005406057638b6e042c0c457618d721d7abafc5b901664532baec0e327cd5d6e39e92c30cae47eabacc07f02d95d5e06995a8aeab1bec28f55a988120662763d51d1d8e56a29ecc17501664f62ba9d6db0f795d469d793f4ae9f02c407b551d87e254723d1c7a310515a361ff86b90e961d7aa5bc4c1296d028609c80a0aaef18c4abb567583aa07441b640078c2659d2001c00700060d5417a85e903fd161e251968d09a5118e19b8333066a148c22e862508c64e5226cc7cf10ae1f342e4847101b2161c26c565d8e3215f496c873f0c4659728adc08122b50b5616f82d4a3f74efc9d2810300d647eaba6c399021601d49ac574b81ce0552ba4cfaf215e0b04843409b81360302ba3c3ed07ce310aba2c019003e037aba1d73f16492c6e58d844d16415d06387813507f2159406a817d033b52a40ce4e339c662732b9fcb6d0dd22d9ab9ecf0501ce3a92af6d2452bd9370e2e78dc2a2ff04ec8bf5739ae723fe2b9dc275207d5ce6806826d1e09541ea838cb68927124c030847e81df02cc94180ef2e6f040cb0d57358d864eb2b99c719276d5cc638c91d2a66f11c42e2856709fa042c2db931f02aa1b8c3d887b710d2210c3859337253958c605991f8a77744ec09e921900821c642bb85cb22d64edc27b85952c614e8eb49905d0ed141a69dc855f0b624e8a821d04328a64eec84d5043a09a41a41349042ae5f02c4586572d801e0c1a88dc08b1d510cb6205830686571cc488d432986560cb4194511b8e5a446ab33c40d0e42599c8ee534b889a4d2aa2dc47128b5))) (q (ReplayFast.packedGroup 6 0x1cc415c9611087245bc26c872703725b7487f84f509ee13bc2cc85ad0ed21c7c9d28079179e2f545e8848717a501e6070838916e201e410696f68e4f1ccc3939611087245bc3aa896b09ee2c2c28c8933126204d41c580d9140a280ca5496b2926710e427b87330e626054500451989de10e226cc7330e5a1c9c39882b92c2210e48b78519235610f427b84f507c213642778be717da2fdc49896dd0b3247ec3b4493197a60e2c50445198e661cb439387310572584421c916f0eaa25ac0dc84f709de13d407080c50a322c2c06998171af23bd45048a052fa603b49aa451981c2438c8748fa50c46034c49889332ffe2c2a15cc43922de1acc15c86c31f061cc407086cf09ea3e8c06280d31e86146453a44d99f7e2f945878bd109b22f6a7dfcfbf162a036409a8beb08e25a049dc4fbf979e564c5ea4f838eaa25ac7c18bf89f3704d4a104f8388722aacb4784f517e13bce0598ee685731acc21c916f0eaa25ac36186bb01c20ae40dc84f5087a13dc36780c507c2103412c8ef30e623e0c06982af14ea14647984f838e623e0a779cb1317ae04d4a2d42b9887245bc36180e10eaa25ac15c89e5141e034c39886cf09ea03144e98ef30166281a15cc43909ee1b0c8b7875512d60ae45898be917f201c427a97cb15550ae621c84f722de1b0c070875512d61cc4399838b302a1c8420693a30d9e3e6c15782b921793e6e7df82ad1f356056c0a8b0a9ef703840698f7ab027159cc095817871660560988bcf17a6604e038937a96172c4c58589e4aeaf1c3cbab95f28f3f04cc3cf581183a2073c12157cd87224f5abd6c5b725112c362dc80b302ea2c348955757826a52a2b52d66d085a598ab50c0d71f3930260d280e092db13d45f9496b981210e42ba896d12d61c54b938742ad2f48ecb3ec8352d2d4a3e1c6928e890f15642268471090d56ee1c192c8a977042c03894392b7651faa4ac715275a50de3678742a83f05d4460541580225804ab3533b804a004c0929566a643469c718804f09ea4c828fbc3c702f650dc96b512782722c5a805c111273d3fd60ba847723ae065a69ed151259d0c560ba80b30e2244a409a84070f961f343df88031a7a4b3c18a831f06b52056388874b25ae20543af4c05847a0a4221cc4391809346e09e8be1a35a0dca506c6db224d22ce805822b1fe9118e09e83d102dd10e62318d1b17c610e4a0a8c09116628345f0857d20562dc4103820907a204f438c92d924b2002c034816d0cd61b8c0fa81030d6e4e7c2a9850318012f865f58be103662ab458a85b322bb05d4898c8a510fa3756071975697c32dc45f580730afa40ac2af896b12da3754961873d0a9a1c2c38993bf274a195c33586cf0c16251c02d84ab17f64a7441e88bf2d1a2f826eac43d07c210fc5b88beb00e637548988b15216640645fd865709d22fcc2d888a510fa22040718841155a5aa49f351318272102c5f0921917b20d0c8d681fd2d4a2f2a859c0d5297658f4b3e502b8e2e198c3a14dd5868207ca54ac8890f4a5252506c463282a19d439e8439240a154468d8be31812481c5ec84812d422fec2798bf3141a486489c88b320322dc2506c5b103662ab458a8175026a101ca7495149167118ca0a8439276e4df433b88b30f2313cc3c848b38872118ca0a8d1b17c64edc38c8bd918122fac50688b30b662ab2506d3b70aa21c644009218916706cc4528aad162a283443e47918aa244c4040879122b920069db937d0cee1c5c89c96ce8873118c6028a111a362f8ca0a941f18122f2c21c8bd9152a20049be843f0dc61bec55683bd180237545f04801880a04cc5b8838711662004936843f077a2f84556874b02f6404c81583b6952b04cc30686fb155a1cf49be85b30cea2dc45f5838714c910e62b18be30e32481c8e98beb1802183421c8a95162a42ccbd64a9580d601d45b8937d0cee4cec21f44398e32474c3068be30816051421c91f715295eb609881550f62038c5fe8be0ae3348bc0aa541f88c6301450894151a365c645b8941f0cea2fac03a8393155a16cc0848153249a2204452541f94225c64a0f8b70acff04cc459541f87260c245568109283e15bc3a187192cfe2f62a0fc60d283d5c66508856326fa19dc3718aad2cfe2f6438c87430ade3004a618be0acff4e44bef522b86fa48aa54acbe30e32102c8e88a94ac17102c21b504186fa4102a0fc1291f8d4da6754829520094bee0209368a20b1004b4847fd8dd20dfc3fe4dd9a2160772231cc0508c637645f197ad220a4bea97ec6b30d8650345fd52fb92d625b4b93873ca20b30142318dd917c65eb44b5896d2e4e30142318dd917c65eb438a94fd14221b8c9cf90b382162ab26ecc41f0b5e142c8828bd921664bec508860d1bb22c54207946b17c24af41fb8c07071640926ecc50b0b5e44146ec8bd8a5f7142c2d7910517b225ac4b696cb162a37666ec8be0a20b25ac4b68721081a2f843b7876b0d661b0c2d48bfb01ae4414b658b1507fa59fa882c41f142218344559211162942ce5ec850b220a1b8c4b5896d17c242cc37c8c071bb22c54b658a11155a0e2c9644dd9826a0fe46ec50b38a1616bc882896b12da42cc37f95510bfe1b6438d96e528d21dac3b48bfb162a0f84359910781b259fa859cbe112d625b4989912d081e42cc508510592d625b45e587030e2a) (q (ReplayFast.packedGroup 6 0x41c413c8f68979743945e3c731219d22c635588b0962f18c4b2f4b15886e10fc0d29582857f600c15f82ad20ed2c4e891829e96230264a4c948c961f3a8c75383ad1d552c2e095800b2c952abe02d96f301bd2ab62ac8471089a128caf592d109a52aa623894632bd522e60bd8567089a02cc08588b89547048493e4a13a5824aba508c241285a092a504c857277112e605984b8940b46248ca80829407084c86549e5aed65dc430e95d493a71c64323496b881a1c84bf7876a907f04cc175921690770484290475b8242590a399d62728fd191e2ba93b48913212425b407980f21cca21cc0c51e1501e621c80792f790f7e038856502624dec398893280f311c41ef856500f210e43ad864700e2122441e885109ea035c26b84d30d72128c5fa464790761d6c1ef856500f210e43238103107e15dc4b58aaf0b7202ccbaf91f9109201ac428816d27c6449a4b5c75b07be159421c877517c65b740dc85ad02ce2ab40359630907f20ec25780c509461d6c23883df0aca01e421c8a1313a61dd42dc80b32ebe2f8c8fc884900d621449f184d3140a03acb9e464787be01e421c8647107e46ac4b58a1313ca1dd40db8be292d710e48d583df00f243fc0da8be30eea2c5a41fc83b0eb611c41ef856500f225ac5018aaf107e300a501c3df08721dd45f196dd0b5a2ab4600851126725d7a4b5c83b0eb611c41ef85651416274c41fd2eb01661cac9f0483b907e10e2323c75b0872191c41d883f92d620fa41dd3e310a6212c330975f28722aa2323c0790c8e2abc5098175141225aa323c439235616ec3ad83df0eea191c5f193e32dba214c9ae89d28eb70f7c21c844b0eb646ac2dd858f0206280c41d877517c65b745028a1114ea274a508c4390eb646ac1ef883b0eea2f8c502844b0b1e040c2b29456940b06dc58a483b940610e43ad91ab0b7601e4557883b17c606dcb6e8b172f76284a501c43908961d6c2c78103235601e432384f517e9191e4b5847107be159421c877517c606dc27a8a070c8e2c3a3adc43914061d6c554844d09ea2a92501c96b089a30024b5c43907be01e44b581b917c61dd44b6c4f519b125ae21c927b0b7a2fca3adc4390eb6282c226883f89ea281a3adcc0100e21d6a41dc3df0e4a01e4be1475b87be14b608585b70aca14b494e87310e56054c8f896028a5b20fc42286610f2a4c521efc52d180e0f7c3ad8439235613d427b8bf3155a2fac6008a0514225d6c059883a8eb710e41ef81b514210f7e1ef814b087215d427a84f712d62f8c3ad860d0b3613bc908896d155a10e42ba84f509ee280cbcd8be517de4cdc5e84a03887213dc5f5814b087213d427b896b0c1a01c406280b31d0525b604596ab0cee4ec40d4496b97e62ab45f58c0100e2042ca5d843126b10f7e21c84f509ee46ac0db84ef17c603145f98aad17d62fec2dc80b30ace01c48fc844b1c621bec5e583df07960e3c7a5483b8dc611342ac93e08a5b301c2968b148eb72f8c21c85df2dba1832296c4390a5a25b20cec0d503391626a54883b0b124faa3abc6fb0e3f4c8439e452d92d6171c21c871f026214b43ab80d509ee2a8c2b384712b5a54549a4875b0b1220ea3abc43909de2a9a296c96b0e3e04c429680b302ea12bc3ab87cb0f662ff40ca81311406040c15c843909ee13bc5f34a03818a052c21c857516163bdc2ed8a030b1e469c31795651d0203ac77d4b0b8872042458591a70df613bc5e34b0b82162f7a3abc0b3095e1efc96792832ec60ef40818109087230045e585bb0df64c9a296c5b902ea171c251951527d6579429687cb0eae21aa38fc43909ee1c7a53ac17514135d4c9414a038376107c306471f97d612bc38f80c5155a05d40598a031d8e2f8a502d7bd0871280e2578439140606e487f84d91e1613bc2268bf6940710e42778a088e3f4f8c42d87d30f4a1c7c5f188530f7e03544b58deb154205d49678199077a5042498c711026a20ea38fc0d512d610e42ba83f52be64e5c0cc8b7102ea2a7c28cc71927690ae62b3925480f310e403c8be3057213bc5fd80d705c213dc5f592fd10b61e9455692a112d90ae621c807917c613dc2778bfb0b8a13d45f982b90a322fac238871f142201c41ce8933162a031455680b31a762f64393c4112a8d1c7e03c8be3087213bc5fd81b5155a2c542dc93d901aa10bc2c342b98eaa25ac21c84f50e3e13dc93d8a11180e10e48d58bf300f22f8c1ce82b88e3f10e42cc959717b213dc2ed84390b7a16ec3aa896b180e2fcc03c8be3070a0ae615c8c01089a2faa28cc75512d6301a03cc71f00f210e48b7872709ee146439985651262038450280d314062824038914102ea2a9a501c7270a3224c421c916f00f213dc399871f0aca03845018a058d6610e458889e508e2035c03884d71d36215427a86cd268e21045878fb11dda12c4af54931887245bc58a96110e4e146439980791262280e393873300f22844499c0d508e204c49c0925e926328245e98bdd02624e6489f925e8e6710e427b8bea8e4f01e421c916f037213bc7bd8b148e3f10e48b7875512d62c4c38f81b921fe13d427b8bff09de2fc426c8be9089a034c0708f808e3f1d544b5843922de2c4c03c84f7141e2fa4098925f0f62038c428936b0a322fe226cc467267e059a15cd02727a61194312903280f31d544b58c070e5a) (ReplayFast.packedGroup 6 0x21ac4378e2911f6082c1ee83430afa59c433a93d08417004c43588fb2f0a008405f886f08462004714801b01ba152421a815f1a9a1b2c302802104b600943038351060e006c50883f7041523ee43784230e2a2004435857d088a181c2fc83d50e0e23ec21a815d0ed624d62cc851c91f7200400d802101ba152426889c107aa00943038351060e255447d893492ab006c3008351041a4e644aa897101aa5bdc2934955804a181c1a8830711f70bac06b8f7890df21ac2688ea7100215241a889c110de107421e486f8c0e18143a988fb126e0ef4010802503063a0c1a883070b8a17e421a895507aa1c1c4bc82eb1c760ed471c9419103221bc2df91e109464e644a1495580261814010825b017e5e1403c893b97d2413c82282671e2d21ae40092970e7a24ec21a886a927720046bb88fb0a9224dc1de8e8309a23a9c012860706a20c1c49d83d512f20bac1da90ed21ee206419387c523c2062c9cc8904927735dc01080250e7a152449b801b01ba181c1a883070026181412d80bf0cee1b44105c3510c02006c10580130bf207d4ba480791f9a004c2fc81f506a2180400d820b06aa01e45f4903a926f0fe41fd895490d715f4009801b0cee19d4043816e900302344d445498afa134404689c10042006c40089811b962fdc49d80dd03821522400c4d110d62614b99898d13820f840098605004a0084300801b0cee59c46fb8983216624dc0d98dbf087e5b3c364880105321b4a4c2c86b09a2270400980250042006cb99898d2ce237dc0d78995130624dc20090b290d715f40098607004a006c43581af130a04f438c920724b20dc40438305067a05b24c2c601003625641058984835f008400d81b30272037c0d749859382004c01280210036037449b83fd01aa3ebc7c8963d043a085cad2486b89a2270400980250042006c1f08d1b131a21ac2a88139240a24dc859898290d7346c4ac84d1131a0f844e08013004a008400d8e17010e13cc4c280d705be175442f45258b62128c2e2817d01aa4cb4b0b852510d5385e2be8013004a008400d816f036624dc85989830cea385a68dc57d0026180400d813d0e32481c92c80870412346c0b64f2da75e4f9a779c013004a008400d944c9ddb13444e444638afa1c6490684631a364962753c9c90b6624aa741c17d02f62412268c08d13521344b6e85bd1376270426881b92dba166c45385bd00260094010801b01820374a26892d9256035477948a78042006c09c80df035113466ab89c5114e004c0128021003651344e0808d114e26a42ba8ea31d06004c0128021003645bc5fb88fb1d4e217c49684f709a22462753d16f11f616d427e84a30b8a05ec085859110c250e427b89b29d07128c6ab85750b8a23dc46a88d902f645bc5fb88fb12022394a37871111865a32453c08d1382229c7514d2d8b721fea453c9a911fe009401081930306128c0be85cb0a0a229c47d8e210b5a1fea453c13102fa064c2ba85cb0e2a5fe4b0886b32bc91fee0989594811b023447f87fb1a5a172c6e589908ff7270445387fb1a5a3a0c751c4f513753a0e0be912b09ee1f3c4d9885727c534b674189c892e70b9c21948a79d0602344e088a7139224ac4da81b511f605ec1e18013004225cc4dd85bd24f525ce2e284af094616e496780b301821ef4696881e929f02cc78548fb8e96273a453c8fb09ea13dc6ab88d511e223b447b83c302f64b3c22687c3109a5d7a3fdc9c11d06253c04688d9004a004c00d80210b96372c49b8725088a141427a84f7128624fc0c189050b7202cc1e1817b031a1f043e187fb109a5d7c226894b0b1e38c48d585bb02060484371815d1c42229c4b94e839d06254c7418ea307ce05f43bb8eed1d4e273a776cdb5025e108c4e74ea7884604bc22385050afa370c38a83e7083e1114af089c50b32373c495810307863fd2751c08d11fd3a0e3bb89cf011a23fc4dac139084502364e0808d136a27240468e83125604bc3bb8ea325c61efc43f94089d4717444e7871529e215bc4e24e8392563a0c4e0808d136a27242b187770b66273c8aa89c50e2a474c4bc4e83938202344da892b078605ec46092e330121b8c3df839910fe1cf433b940912c526d60a58d570aea2fdc27a84f71d0626d44d6980d130526d64c48133070626d24c4c989117226124dac17b0786004c0128021003660244da92cf245e497a741c013004a008400d885f121e246c48c81330706157492f8071089a1edc740c8432bd538762228013004a15bc2df97fd246d02360a58953011a355c495977d1389023604680e310fa0f9c09889c90ac658544dd892b07865df42d98ff5138a5a44081964312f135e637191b89aaf111400980250b1e5fec7184d3b8df620ea677c5bb1c4d301e1ea955c907715c441d4c03865e3874187831720c5300611f96c697f706e421f4bf980ea3a7a5fbc7190ba20514a784bf382ea4e4c9f3459d8b4216742a945938b2616543224bed8abe4a725f5c6810c361a7488594f697d32fa413c826d21392fa679f82631e592f9e34694f897cb5b449204bdf8792572a5eed4c72c3d05ce0c680f102e64dc25edc3d500f12f662d98db897a72f4cb288cee97ab578c0c34bd39aae32e25e8c13130252f3e865872d21c92f2e5e5872b0e5a432c83082791ea12f2e5e58bcf0e62418c13c8f52979f))))) (q (q (q (ReplayFast.packedGroup 6 0x5312708c5bb2b3d37de93097789b73475c9674d79a87e083403388349a4f1c5c32494fc9a3717cc2ff87170cd233bebfa8706910716cc79645858f361e8407188830b09303ebba88a498070f34ae54be9807e4f3a501c24f05ae4032384c6170e5a1c224e7d4e713830aa403c49b7807e027405f49b3829e01da4d7c61f290a07724d6c61b224926ae13d82811e0111862df8460844308844d59145046208bc75f49ab84423aec83b8233211108864d582210432086c76b422193563b2411090ca9357085c10f821d1d9d26564d589952096085c10f9050935726acbf68223045641f24d5d037206a08c481e499584220854501498d8d1a46ea4c4c61b29ed261626584f89307260c15b82b51de9260e79182bd1dd1260681a9055059a3e1a4b7c3551825257e1de843e92872af45138c0f025204241e58fe6925b15f40d993a092430f1c17583f902fa04d41be96912f6e160cbd5491b840e420a0c4caf7032607040de8c8f0312038c9fa418982ea323c1e38309138e27243de810f19ce15c49678cd3031233b46bb93ff2ce25adc63382fdafd62efa0c4cc8f06121c94a2c8c67081a4774b3382fd2ada527a087c7bd25760f1c64740af8b6e02bc0878188923303641f88198921f078c8b9490b8e1e04cc4344901a46e0d1428e48fb888a004c01281252b16148247bc55d0b6e1f2c3308d792c0523c60ba819891cb101c3888d272251238644487a501e1236633b92f2811b02344cd48d58aa24eda453c3e127cd21b606c95a890cb16fc6e7485f821650f242cc9a90eee273a39ac13102ea4faa303c5b302ea0354293960d2fd106be3df8318811b02340d789cc863316cc94441af8632272449581af11f627043b985b30ac2490443e80e311fe24d46dc886f139e254c4bc80790bb3103c9e5432d881e10f20d7c319139227040d7832d0bb20ff448245d9865a15842d9924110fa17644a983f922d21c844c845d98ee6273a196c561125616cc920887d2c7a254a0d7c8fb03660cb40d788fb0366270430280210c02006c20580d7041a097c06f86c91ee63dd41618f84835f06bc47d432d8042006c196452d881e4d92196c40f01be5f6218cc01300420c6427a80c1137623ecb6e859b03722704010801b114e0374496895286330c6447d89c10b8a13dc27a852d11aa236447888ed02f616e48b781b7094624048d5874b11ee13f4226832c8a5b13dc00984f50042030418c88fb138214b42ec81b7120a24fc45c885912951766009801b010a111401280212356049c2ec8919121e11340388eac8bb317648fe89ac8bb3042c0598ef68a5b246c4a189ab036e01c48d5852d136d0c6647d85cb011a27040c9831909ee13d442c85d90c0e5f5c2d688ff137604c40be87352a6e246239ad42327b1181e47f8747137605f42e284a30c0e51bc3e595328c0f2484bdd89ac8bb310d41f084f7032613d442c91c1002600940938021030605f42e586070a0a111c00d87352a5e38842d685d92a92505c719885f25ca1f2c3df866110ca246448d95bd121d2196bb5928712dd1cd630385f90dfe47040098025024e006c0428445060e2394a0b87cd1c6621b442f87351d8a26b4901891890bf235447b94c311c11cd600980250042006c39a885f1312260a42cc021004a060c2e5844508921414223801b0ad6163c71885bb26760d0c7108437081a052442c43198632004c27b81931382008400d80dd010a219218cc013004a23ec8d5812709ea023430385f929a21bfc4af83bd052e0f54182843d06320f8448588e12cc625ba4afc43f11f523969cc886f11c923ee4af88fb13521de427b89c892e315ec6e1495f811a273247dc9a9011a270447d89b3125627342228ea312be163c67781030b7205ec1e1895911fd257e0bd83c3259e1f0c42689c5089a5d7a4acc39d00e24ba24aac5bf1c4d24de28284470ae2370a47dc08d1ca1237e2b4839f2f8d20062c791391c61134620896e8865b4f7cbaf420b8822471c0a296e6811b02344d489c10416004c010801b09a2021447d88ed065a237c03980df01ae3a5a196c8010416004c00d84d1010a24dc19648fb84160cb477684d1100223ec009801b010a24de3008937041a384249bc7150c0e00942068371060a10dc19b937c91f71c54009801b010a270401088fb01be180400d82090c0a008412f8607004a5fdc18380d71d2a3a6c7498e9906aa0b0ca5e89589003082c19687150a7e50dc40048fb80e201bc4af486b90fa2144bbc4801804a006cb08876f081e0522268d40b065b082c26889cf11f63bb4400893700f20f544e086050c0e0094300801b087e10dc0de81a5065a102c364820d01ae1ae44358990926f23fc495893582f616cc96980b10792431247dc4d113921344105897911fe3a9c6dc892a90df05f4aa5432fa2a24b4a18ccc03065e0c4418c8fce8a9314cc3af420b9002082c0d99247004a181c2a48351060e270430280210c02006c12f820d01be1b2406b886b1eea0b0c7b9486b9f563ecc1aa8f928417152410584d113823a9c49b8ef3026a3a0c4e4914b29d254544d984f31375082e268820b1d06006c01080dd1d4e20042be89c1002600947148715084604bcb388675086e10fc1f0815d289a004c00d808710d6258c4d780d500e63a5a435c44501aa452c6da94e927ba24d44d6420b8026) (ReplayFast.packedGroup 6 0x21dc3ee87990faa1fbc00283bd0006375c67a84fb021604140748d5900aa0114706850d1c320cdc6ff82ef1c2a18e4a23865b090611341c5872901720bc417a878f01261d3415d8819076d0bbe2a1854503220dc40e3c1a52a2d015601a82a7044609e40ec87dd0f3203a46ac80031bae017c0e885050a12009c9b6808f090202e4a238e15092e1b3470684b11c25001615380031bae140c2a18537064a361c02a8d09000a37ec11182ef1c1e071c70c87410e5e30cc0858ab6838f0c946c38039000a37ec11182a703ae000c6eb80551a120bbc70796ed0fba20dc3ea86150a6a052c02f81d1038e141428185091f26384c13d8a1d007e3f4401393951ab22f2404784810176242445784571c192426085810509da2ad406889090efd28767c9833c85df140c11e8b7902162a22002c0551a120c946c38039054e000c6eb85070a0637ec1118a1d047a12641778b791c1a0d4430f850d03be38643ed8623101a00143824a1d864a37ec1118d8700720a9c70796ed0fb620346fd89f39c1e255e3988431075514d61928d87007237ec11182a71c1e5bb43ea80031bae0154684805f03a2075c0e385050a0614244ab8b790f5a3e4c709827b16e20a8c01f8fd1004e021c6ac8a89011e13b4083853516ed1eb670785430a6e38643a0872f16f914d6068877e80ab0c946c382a70a06151429b806b029e05b450e80551c32143470685351bf61a640768d328d33012cbcb45359c32150c29b8e0f0e821cbc50f4055854e14dc192854500d605b46c3814f045227cc0018dd703ae3e4c29a8d330d3201546ac469980d607442d0859f1d9e1a6428385050a06092cb228f488a6b3e4c70981d701560a1c19ec2a300f10c96281850902560104684863f00ef01dc69942a786120c8c192830d1b0e38646ff82a71c1e08ac31f8d330a12458c19e8e0d0a6a342231fc0472d7d14d67c98e13054e383c24282871e010a9e311968a800707ec00183091a423f4a001c5030006187c30d86151c1a384c707846d0932045e3cb8d328007000c1aa8dff0a0e0d44284830680ab03ac6fd4003800634cc81987d50fc2382410982a71a12356c31e8e15022e01546ac4117822e49e2153cdfb056a3564ac28117834a369202ac2b51bf5000e81980551c1a00f43ee87db101a1eb43ea87ef0fc2382410981c70f2e000c1538e19022e0d44216872d0745045e6d28797038e084c70490330fba1f543f087ef0fb61eb402a8e0d007a000c1de81d7054e142428381171bfe0c0c1a780410a063f32153c1d70426382481987d50fc21fbc3ee80551c1a00f43cb81c70fb61eb400181171bfe141c284978f03ae084c70490330faa1f843f787dd00aa383401e8797038e1f6c3d6880d00060a0c08b8dff0156140c19e8d87030a0a9c6d2842d077a075c1d183a10e4a052c928860c854f0ef42838595153a0a9c3149678867b140c2848041067a04aa08bc1fb0a0614242a1854505d20d541b981171b0e01041d3c12702c2369208cc0412d7d045e1de850902060614a288ab08007381c0018da4800b1c941d3400380d6110441b8cf50a0e13ec28484351366361c0019035060e38641a8918d0a1a02cc08c8117029a054400281ff263a190431f85351086122c749400383f6150c2a283731bfe000c07c878b00ae46a46ac50358a0e142419b83049367140c28480411f99015602a8d3313661f7c43b82130a0601dc6848499092e383c9de863b238a38624d9c0450f2f342403bc0ed1bf501563ef88770fba1e5c1098503009640d470784992dfa3424240802f00aa01dc4d9814b1b26361a81ac503009618ec32e865b09021cbc9de8e18a06740cc10985030c3e186c7068e1308da34cca7f82791bf540ceb758029005e00e46848d87204f3f3c6d24ff7893234227e9c309061a59246ff4e099c120acc6fd4fd1807e141428480992bb93f3e28185091f9b05840934d938a061424af34d199b26053c68c4fbf9b22053c68b4fb39a0e053c6c24f5b9b12053c68645398a6e14e278dc2651eb509d678d82751e4a09cc79e4275851209d484d4f1b9e8a428c13890d69e233c4413c828104ce411a788cf111e36098c7994f1184d209ec7884fb18e063ec4b1c827d04fe3daa7d8c2e52a0d3eae13c82811ba13e968be9577246d3e4e314968a9f235aec3988e569f0b006c01080da97a71c945e983290ee632d27c1c55924d53e0608194389ef70ca465b4f79a42a4fd27bac0712f893bde77b874286532f4c3bb877519d90c76194831d20da3f441928ff29ee732742268cb08f471e8cae74f698eea2bf27a9c017003a036a7a4c6230e090c76194906d063a0c847e94f2d8826565c20c4f23a27a104a4d6c1dd135a4452780c4b1135d3bde38c871508353bd61b196729ddb04040934ee99e923d0276bcff72e713b3e04c84df00c6037a3c4c03b0f113b162b49522935f00f44d74ebf8ad25c2a243c5b5090d3aee2b39456902b0fec40a4ead8b6220e2753c40f2fb11b1e01e86c69d4704f4bbd4e9b8aba5dc274cc56b2e013a5e39093a29c2f1c54b954d218a12385a18dc31b1a413a562ae976a9d2718748d04e8380865a6a71dc5b32da9350e14d8d42814f029cad54e39814e59ba623c5bf188d38ce04692929c4f035cb234e218b8a4c3a03ec00b00f918ce319957c891f04842474e178a8a)) (q (ReplayFast.packedGroup 6 0x151429b8d0902da053c523402d9c0e37ec701842b022e140c2368e0d000636ec6a180011b0e151429b8e1903e21434520816d022e37ec0018dbb039e00b2000cd87000636ec08280010676386420f8e0303e209dc706850d022e073c28185450a6e29a40b694cf03663f445b380d31ab109de0018dbb020a0cec70c81170612381c6fd85070a061424028846d095e384c13f86170d46227c405830706a20e84118822f1fee383a0f8ce03000636ec281814f1a1207c470681ff892e1eba0f8c117029e34240a58e19000636ec02481051c0e37ec281850d03e2384c13f807903c6020c5dd805f042e375a0f8c0031b76045c0a78d0902960414184829b098e34149a38e0f09021cbc3c440019b0e07c40008e03022e37ec0018dbb039e053c684802d9fa208e413b8d58800307c410782a71b0e37fc07c8e03083e0414184802d1bae0d541d0880710121f843f787a905ea044c2f4800103fd00b60f8820f054e37fc6c38e03020a0c246fd80031b7608e411d8d091c1e00b4089878d101e255a153c1f1000636ec08281e31b0e381c6ff8e03022e151429b807907920a9c1aa8dd7047208ec684816d1c1e0a740a7803d14610a9e0018dbb020a078c1078e03083e0c247038dfb111a1fbc40383a322ce1cc40a78e0f1a0a34220f8cd871c0604146fd85070a06150c2a28537282e1d0c0a88c051a1205b41178d0a82a337fc7018dfb0a8615146eb8373042e542208cc10b146d045e0a880031b76045c6fd8e071a6609f40e785070a0a380c0ed82a503e20a9c10b8118854f045c28181f10932383470181511a66041470380031b76150c2a282ef1b0e0614549850d1c320cec1538dfe85df000c6dd81170086409a153cc051bae0dcc64b41f1800636ec08b80430a0614241d38dfb1c06383c11881511a66381c2a185371b0e06143a18731152d076e6fd80031b7634145b882311c1d054608b8dfb1c0e34cc13e8105000636ec2a1853703c608e411f8e031c1e05446c3818503b60cec70c87410e5e2aaa0edcdd71c06150c2a28dff06e60d5454f41519c1e375c70180031b76150c2a28537068a0ce470c87411bfe0dcc397835517ad05360f180788233375c32488b0820b141c2848305020a04647018d331bfe381c0018dbb0a861514185837302a23424021823903e104666ff8e07000636ec2a185450092076c701837306160a9c11d96c4820b141c28483051bfe381c08285070a120c146ff81191a66380c0ed8d09000636ec0248dfb045e0bbcb62814c85df076c0018dbb054e08ec4b78dd6854f34240018dbb1c1e00f4612829d8a06150429b84a1098201420edcdfb1c0e000c6dd8049039e30047e88d59020a380c0ed823904ef0ad46eb41db9bf6383c11880031b7654ec3d641198a0e14241828dff1c0e000c6dd80ab03b6342402181f10472375c70183550616381c08c8d87030a2ac20edc5070a120c146ff8e07020a05460358e07000636ec2a285371c0605446c3816d030a053c4ea41518a061424afc414d9c1e01ac0018dbb0a8214dc8c28e0d094212145b941058616380a049c0031b76013470c8d090a82150c29b917703ea383470186271c1e1d04250872f046a024a022c64302a100f6281814c807314342588bee800b2f4c7bd40039c06075c0018dd703a20a9c0028e071bf609dc11180390c9200f43ed880d020a356415e8e15008a054628385050c424fc2082c6491c0e37ec2158503232e461c1a8823d074234240a5814f1b0e36946c9829f0c1902e607480eb1a66342402ac03f19f100f66fd8223000a381c13b82a703b2076c01e861b1c2500e66fd80051c0e09dc0eb8039008b0a8403c40398072369201ec503007a00d4706846d1a6500e601c8d091bf6088c15380051c0e09dc707861503b61f7c43b88a300aa125c0224055807234246fd80051c0e09dc70781d71c1a015414f807880ab000c6eb805f1bf6088c15380051c0e09dc30a81db0fb6203401f8fcf1b0e015424080850296255a02acdfb04460a9c0028e0704ee18540ed87dd106e000c6eb81d10a0e1414af88e931c2a386432793f28073383c6fd8223000a381c13b81d70a0601ac1258b71020a0a7c242846d1c1900166d28dfb000a015401c826104f603142638e12807326cc6c380390006375c01f805f04460a9c0ec87df10ee02e40a88b031c1d05461119794817326cc6c38039054e088c0ec87db101a000c6eb805f007e12040438085047a052c4f94055800a37ec02a80b8829b120424293c31c19041615380031bae511c0758e152a02356202ac27b00aa384a05ccd090446000c6eb80eb1ab23b3c70a805517d6384a02ac29d098e0312002cdfb0446000c6eb8d33000a01540768d0880ab19246fd8d3304f207440eb85070a0a08f45b8804f91620a8a002cd33006a0a9c6fd822304f207643ed880d1c1e00144ab4045808a140c9de933f08d63864257862b0e5e384c2f0865a800b383c6fd8223000a075c28185090a82150c29b814b00aa3424125814f1b0e0d0c0938e190e82013c3978e0d0942024e2428ba280ab052c69980031bae07442d1859f0a0a142402f80550126383402280270152125c9b640938c2a34cc01a82a7044609e40ec87dd106e140c3638459090212bc05995d680ab26cc6c3814d02a2052c30a8035054e088c13c81d90fbe) (q (ReplayFast.packedGroup 6 0xbda036c267012a141c28281cf068239fc18d87f70fe621dc3f596f904a639e433f85e30bce0aac316860b1bea192473a804d84621cbc32d403d806a088c0ec402d9bca37e41a08db68007189c00085430a8a00f4001802d0476078c026918b25fe0ce47118e1b1bb609c41d68bcc809b387c28185430a8a14dc0b681511b123d6c199850d1bb60dcc513402d800600f400080950c4e072c016826103ea013429b854502da187401b84410612140c6868e1f02a236240a783330a1a27dc70d80f90dda045474987a700da1dfa016c003007a0004313802d00ee07d402685370a8a05b42818e1f1b123d6c8ba4077839e011430e8441012a072c28385050532388c717868702a20ce470d83ad0dae01dc12941519c3e388c28185450a6e05b46c48f5b0a1a06144ef402d807a000c05585950896167c26585030a8a14dc016816d1b12387c7158f5b14a500b601e8003005a02acb3d402d8c4e151429b81f5009a05b40168d89007302ac2ca844b0b3e132c281850d14162fbc0a784b11ca500b605585950896167c26585031a4600e467f4003807a112c05586270002167c281859504ce00b4265815101da348c258800303ea2fbc026850d19fd000e69184b101561654225859f099600dc152967b06660f5467f8d110a1a000a0a8c00103c6045e1338078805b0004133803d039e140c2a28537008a045c11d81e302a200b4081850d02da282c1558fb2805b08ec000802d067e366c1618d84805b000413382b103c608ec00085430a8a366c72f8df525fe0ce472183ad0059054672a82c31bc1045e0e780450002076c01e8001039e011408b8151067207c61588d9a82a300f40e780450002045c133815103e2187422080950c4e073c28385050a8615141588e5f1c860eb436b81ff0cfe182c32483731bea0d545c141ff8562072c12982af0fd20aac6bd87851bea18dc8c341f1839e189c2838505045e085c67f8d07009a192445881f482a30cfc14c8d8f19fe08bc5b8411784ce1b8c28185450a6e040c286816d022e0a645058b7103b608bc1cc860d1a01045e29b8545020605b4281834b022e06141568a9313be05440edc2b11ca90546281822f1a32085c1c38d0706c62af208bc5370a8a05b42818e471a2e3efc11789f68173052caaa403d8da200f2049c0e9010e016c6a540778fd21e1431b88b0807b00f468280ab054900f611f8d05089602ac2cf85030b2a0cfc199829907aa132c01d803d1c6a39046c68ddf1c3612c42868217174d00f62a1854500760dcc05585950896167c265823f007a14346c78d891b3212c46c2821706aa2e2201ec0ab0b2a112c2cf84cb047e00dc281803d174e328400182dd1b1100f611f85030a8615142588e2b1ca600ec1b98df1042e0d545c5403b847e0a42001c61d0a062e9c8c68ca10dda0b7470f40018a06000c6dd8001007a00ec6828c0109320a5c14c8341067e0ccc7068d331c2638647018d871bfe1874448403b800636ec28385030a8614dc01d80771c3218c43a1870480ef01dc706803d1b4a26cc6c3850d0dc600ec70785030a8614dc7018741012500ee01e80011bf600ec6998da51366361c03b8e0d006e383c30980031b76140c2a1853706820ccc70c8e030e8237fc28682310e5e1bb45dc918d03c602d45ff403b9c1e01dc7068613000636ec01e804300020a5cbc28e1901720cfc1998e031b0e37fc286803b2f1902e60018dbb007a010c00082972f0a386403b8e0d1c1e140c2a185370c7e361c70187410a1a024e193872f186501de0018dbb007a140c0ff403d9c06342400080031b76151429b80b91b0e05b40a780771c1e024c3cb8d3300920a5c14e803d2f0a285c1938e1880a3014427987ae812701dc7078d09000636ec00080b91b0e053c29b854502da37ec11785030a860d0470c87410e5e299c4fd850d03c6383450780510f5e0a7469984bf0502384a03bcd09012601da082c4950f5d02e62818509009a0cfc0954093800636ec3138d091bf608bc00085430a8a14dc02482972db207e48c5823b06120ccc6c3816d1bae0dcc6ff814f2d9a0d544038a0105ca0e82000cdfb000636ec0e78e07020a0c2408b8001068a0ce470c8dff1c061b5c21580930536078c0f78e1302a202e468481f1045e383c3248d4f103a0d4438440b9822e000c6dd80010092409a049c0031b76041400083451c32380c39681db012602e4703807907922be20edc093000636ec0828001068a386408b850303b611b4706861d08820ce46ff86d7039a0c240e785070a0a150c29b87250e8235b4375823b008a19fc4548dd71c2a18f42f841db9c0e37ec709827f00f1024e0018dbb020a00047018345022e381c6fd8d430126384c13f81da8173000c6dd810500020ce46ff8e030a86151405c823b25fe375c1aa8c448173083c7038dfb000636ec08280011c0610ac1a28e19067237fc36b811700920c2428185091c1e184439786eb0e8a20448da402d86aa2f32000c001022e04147038dfb000636ec0168e1304fe380c2158be303c637ec0018dbb039e2e741188217045e383c6eb8d091fa202e46ac4277895e01420f8cd091bf6000c6dd8657046600f414e8ba4805b045c0018dbb1a8600040828e071bf6150c2a28e03085600b419d8dff03e208e46eb837306aa313a0f8cd870002381c6fd8e030856) (ReplayFast.packedGroup 6 0x227c8bd87ab231a00b46fc8185067603a45528ddf1aaa03b40f681130172341a0f4c117000600041478078822f00e46db82231bc1025634091b08073083c01e8003000207a404a80392b0219240e58fab022e088c1128d131ca6089c0748d7a844f140c24c83090c36222c34087df11461a7c2588e4c822f083cac081168397074c2838505039500e604a822700723732113c223044e393a13bc0c9068d07fe6e282231c8d0256001800103fe083c01e809503a65a7413b8d25230e0af467d42778a0a14240219512812b083c11782331c9e560404a41058a0604120ffc64903fe08bc1198e4e84a7143473541ff8c9207fc68f82311a2507fe00180010086141428481d300be009c051864903fe35c41188d6283ff192401e81ff057a39d20ffc03d04620af472a41e983d219246cb82311b1d07a60f4815119fe08bc6c741e9841e360c1138d972b0203a46a541cb8d1a4ada01ec0030002368c01e809581d2358a01ec003000200f4036c26120b900f601e8003000201b4145807880db00f400180010d26074c283850500da193c30581ef20b901b601e800300021a4c0e985070a0a025430581eb03de189c0368b70812b190c036803d000600042a185451b4641740f1809503fe08040c282b51ae207a419d83730395080615a8d6683ff0ad46a541cb95160d5415a8d60812b03a46aa406d842e08c46f7404581d235aa01ec0030002074c349803d069e011403680ab0552072c3278261061214246d1945106a208040748d671ae210ac45e403d807a083c10b822f044636dc69a8d02807b000c000806d07aa07fc283869303a6141401e82430c86094a01ec06d0006000414983d5007a0d340ff869303a6141c282864f012a182c13b86350b42140c2a1876b0d9213a431942778d26074c28285070c9e094e337860a840b00548a141ff88622e7201ec003000201b41ea869303a60cdc022803d048626540ff42019aa20ad46db41ff8002368c07485430a8a0dcc6b08d5506aa10c45c2403d800600040e98693066e01b46d1829304c20c2428385050c9e182c8a1862f002a0824106820f06a2045c01e87d50fde03a46b08d4b1aea35bc07c84b105ea17aca2241e19b3212c46ca411781d23542036c00320ba0002022c5070a0a4ff2001c0ab00060114126806d022d000e00181e1008907c6121899516e107861998267049a07820f4c5370a861d041188a970e5e3e42036c6cd054900d601a80331b0500e61188dc0800700e46c680450006099c12680ab0d9a01b2001c24d04ce000c0f0c0ab0d9a0cf2001c5030a8614dc1a08e351c8a078471e80030a1a1d0471f82310e5e2ee40f18bfe83c3140c3d780ed092e34420edce570a1a3932022c04505620aac6fa40958a0e1424aa7404d8c720132022c039055a141c28482b11c86553c733403980720eb402281f100720eb405583bd049a0ba4022951f0696099c04a864f0556361204ac1cb00db0a9403c4045877a099c12680ab030a2a8414f81e305be2a3201cc06d075e00e40eb82e9068e011415885430a8a0abc04a83710409025603683af0072075c1748347069a099c02281d105620934055809503b636ca04ac2af00da0ebc01c81d705d20d1c1a68267008a0744158824d015602546bd81db8c9e0cf40e5c5070a0a4fca04ac03903ae0ba41a384350b42069479681a524f1011617485430a8a0dcc15582af03c100e601c8045055636da022c03905d201141588dd2808b0744133824d0156011404a805f067a1a6c34481da812b092ca8082af1aa10116022833c807300e4158809503fd054611c83d0812b073c03683af04ce025412681cb0156168c2cf85050a120abc0a8835104a60d0413b80a91a9635ec6bf803301f2193cbcc87f3052207a410042919a96151429b820907a2014c0b68cfb0f0e08bc0a788dc84ef0ba42a1854506e2168413b8db3086a0694796427784ce0534a8042539cbe359ca80823904a303b468b4151840a054472f81911acd08166b581911ccd0546102819102a236ca102cd7b029a20720ffc06d075e0ba42a1854506e60aac1578de503c337a46aa8da102a310d48d4403982a237040e8806d04ce0c2428385050a060ac412882af1b1e391c72a8d6301f20d0432795010322395c0f5823b03c608e41a8860b1c9e5c1c68996ef0d1218443fb8e530072228c34f82771c9901de2d095a680db01b403b81518556378203bc06d04ce025418480771b1e370401980f903c21794129407780da363c0eb806d05d2099c04a803301f201dc15881ff1ca901de07c803304ce02540e5830906360bdc44685ef0bd6094c3f4878300ee078c0f48e472f0a395a03bc35100a60812036c2e904ce02540e5830900da01dc3ea803d02a200cc07c81ff06360bdc44685ef0bd60d441aa82530fd21e0c0299329005907fe0e587f50fe61facb7c82530cfe17b4155878b00a6076c6f28db71be20a6403c41db8a0e14140e8864f0412182c0f5834d0c5237420a8c30904ce025403680770faa00f428385051b22360c0e7834102a21fcc3f596f904a6366433f82ab0c5a3614327860a82a3367436b830923260bcc6c2835103220abc6a540778fce1fbc12982af0bd60aac17982f706a203e46a581911b0901b61588267012a0c246cd8e5f01f201b46e9803d0faa1f9c3f782530bd6)))) (q (q (ReplayFast.packedGroup 6 0xddc3a7874705d2451cab681712dae3fbc93681111046339c8a7857108f233b42ce80652fc9024e04a803d0072107c1ec874f060202e41f087650ec603e408283790126323c0da8a37026604241708671104620943df924d030e497c0598c7d09e2320a082c03d0ba600e404a80b907c21d943b180f9083e04140e2409385d6024c87a41058ef21d1c17086711042204c92d899b13325f9464840f98e9e1d44622898f132203e451581b518ce1de4635857d020a0e343a18d6d171d041617085b302f610cc41188290f7e221496788a518b213cc62a40f9988a05ec1c7810901f2319c1708433104620943df924d259e054c62c84f12a6103e65ec8c44817300e420f83d901720f9417090d0817331141bc8039083e0f6487c8429218d025601c841f07b216a48cc8095188a0de481140958e9e16a48cc8301007a00e420f83d90ea2025480f82eb017206a40d5876520625ac480782b1202902e6097813914560e3c7f24095807a05ec3a785a923320c0401c841f07b2166480f82eb18ce45ac635839118d649ec8d58a2b128658bc460404d859a0b0c7d496b1215100f601c841f07b21d3c565803d06022b041f182eb21e61d9487a804d150a407c049c3e305d643cc0d28fa9057a0b2433883b100a3204c410404d95960bac1f180390e8e05f41da8045afb6206201ec9271256107c1ec8599007a2be4022804d22d601443b297e503750146493892b1ac901365658a8502fa0f9401c841f0e8e013406581990f9649b41da82e900a21d9481791dd037d01463a38acb07ca2a140be8039009a032c0cc87cb24da0edc493892b083e5f944f181bf071e40c415893d6809b2a1401c8acb07ca249c495841f009a1d94bf289e3037e0e3ca998f7d2062038c15e92da809b2b2c1f2841f038240ba022cacb00720f94208841f07b216a40a281b1233200f457c8721124e24ac3a79547008a479c96c81c4808b06d489789e302522bcc0868fee807b2b2c1f28039083e0f642d483910ef22bdc27b84ef15c62bbc01e80e1082246640da89e32d5601c476d403d95960f942d4803d08222a1406c8fac807b3ed406c8a85028a06c201cc3bf2b8500d62be9258805b0bac8754003834a0702000c02d009a02ac01a89c1006a000c000917101d200b401e8003000235ec15d804504ee014201ac04d0006000405c8095007a0c2401c802d006a013404981d90fbe228c001800103a6141c28280f90c361b4c33786652a1e182a07cc095061200e40168035009a024c0ec87df10ee00f473c807907aa03e473986150c72196c3988e5281f300b401e8e790576398c73c85a10a861da42838503056e10546f883590c4619dc37f4095807a01340498309007200b401a81d90fbe228c001800116e20a4c36980951cf20adc6f89581057a35d204ac61b012a1a8c28184af096203e473740958c362dc41ea85030d020254a2284af01f2393421880b3151d03e631287f08127013401e80030002024c03c80f905261b4a07cc04d005a01e401e8dd30006000405582a9057a45c46a84093805a0134049803d01f200e46cf8dd30b42150c3b4807907aa0aec6e481050cee001407484ef18123542082cb9d0862370207cc0ab1381024e016803d000600040e586491b6e0adc6e9404d805a000c0008fab00670984aa0402d807a000c000802d0066078c049827d009a397c5f382bd1acd024e0a68033807a00e4019802d000600040498b71051e1b4a049c26104fa013431681f500860942028c2b7057a3552026c27d006f0a0472d402d8066000c000828b068200b40269541006e39ca026c53700660d042a1874100722f0c01683410a0e000c0009503051600cc01e830900a239cc6cc8e791c8239f472980f90dae184402688930fc21fbcb77916506a237c444e82391aea039c6914051800600041459540806f39f43978e52805b140c02882810d3614dc01983410a861d0428380030002540c14583bd007200f4055859f0b2a132c01b802d096239bc7358e3d1ce2393434086390c1e073436b872f12d221c2016cb710a6e150c3a081d70a062fbc5f881db012639fc73b8e710c724d4c2428d2904720adc01640938e5e094a01bc0ab0b2a167c26585370a861d046cb81e11b3a363c3978bf0806700e4001800101560c242cf85070a8a165429b86d1020a132c01b828b2a060d04682816d00660a045b8823b012603b467f40938a8615141b980931a3a38f472681131bd9024e28184b117de281c28681db029e34a2019c5370a8a05b408285031b32348c7368e411cfa394c019850d029e04544fb87a704765b346f8403781561654368859f020a132c01c81e9047e00dc72d8e5909622eaa01bc1e9047e1b440828039006e33f40f040379a0a098411f804301561654368859f020a132c01c803d022e06146cd8d991b2a186404a8037113e45ec22a8481012507a605585950da2167c08284cb0072094413e80ed19fe347469181850962045e54881e31549044e0a78355140102e61498078807300e410b803d056e395201cc039041e000c00085071b0a045c0eb80b904c209f414091771bca00b46f88ded2a061a343168ddf22b2378205cc1170072140c05c87af020a37bc24b82331a0d02e601c81e91be2045c0eb8d85006600f46fa820f01560c242cf85951bda132c30c84b1012a) (q (ReplayFast.packedGroup 6 0x46e437b81cb007a1d3c4d2921c85e3052c09480a9078e042401e859905ea45ac2ef81a128d60bc217ac0a90eca052c09483c7021200f417a89a5135235940d042f58bba05ec1e387610eca45bc17882f5138a270c6b242f5a2de052c2e7855d257623043e086e310824934a149709270a5fe44c786570cce3154a98848c85e305ec1e381090d661d1c17882f509e213ac1888cdb16ce29d466843118b6e15741b792bb19be335471087bc85eb05ec1e38cc3198e15741b742f182f60f1c2b382f116ce0dbc5b642f1821204c415c87b101c654ca0d0c70303410bbe1cb94a4857f15740bd97d483430f64a838ff282871d94054803d0b52050c0d0812f026206c45ec8b42834300f40548bd90d861acc64480d7011a158c08492d317b221f4440899918ee3224428924d09ae5f7c0ab8471188a0e5c63e896b1921050e06586c30d6602342b1810925a62f6443e8881133231dc6448851249a5de426b97df18fa14c4622896b02ae0e5c64840a9807a16a43a385cf183225d455c8c1d12f225dc0bd82f105ea2c949b2916f144230dc2d980a90e4205140d880cb02861acc0d08c2512d630e415f8c2f25a621f443f88511c421efc33084d709aa11bc23a84a51fc230d40578e951d361b943738872857f2ae401e8c1d05e20bd459280a90b5245bc61b81450362050c0d081af89da30920d0c6b301960bcc43e88512ef2137c6174143ac2202a62d49365144245bc61b85b30e9e166460980a91a9a466c61c945f1d7e4e341888c248153304c60c83f70b524d94510916f186e16cc60c817b12ee25e42d28747034206c489b853f02864b4c43e887f10261efc21b83bd076e062c0c692cf0632093408180ab185230d40548461004d06b65ee82f2834310dc0c88da322de30dc2d49365144206b40d08761183205ec4bb8979077a0afc61c97ef05de30942ce82f30ade21fc0d78c34857f55e415f90ae835b16a4609874f060206b4810819120110bd617a8c25007a307455c8c190b320c6cb6e8c37074f3de41794359801e021a18dc19305e200f460e831b064b06f421e431b85ea3094510856700e204c4178897712f230642778c2f08e20354437934929525c946b28c3885eb306455c817b007a30743a3859905ea13c4b6e8c29144216e43fd84eb185d0c460818c350ada46ba17acc1907fa00f460e8c3705ea0bc421b42f595720ef417a430d94420c16098856311050bd660c817b0b420bd4687939911e2065c5108c1301aa04bc2bd8721260630ba17ac7cb01c61efc43e92cf08ee30a408191cd281230d2178cab9007a30742078b25081a304c09a83e1183216649fa80d30f9a1f3c071924d0f4221f417a8c2505e630dcb6e8a210572583c0c282f085eb30643a384f709da30dc617852509e630a2179c5b311490bc627a84ef18525f04617403d807a2ae460c83c3083e0f641f282e121a200f455c82f1186e16cc60c897712f20bcc59293f50ef2038c61c887d2fde229461242f38eca00f41788c37157230641e1897712f2107c1ec841118261de461c82f320460e0cbf28a2085e700f44bc897705e230dc3bc8c390eca107cbf281c485e300f41708ab909de13dc6178c2501ae11c42c384f518510bbe6a697ef00c90ab6130869e854f47246bc429984be03e2148c74f23cd0a2e311874284ef1c543a787510b4216642e781292c0215bc0e591d10dee182c3a186452802068c6b94253a436523a128c3e12a8d089e2b591ae83d31c8409e83770b9e372c6b281c083c304f4ab6837083b71d3c90681d9aada47720e6c571235d072e0128013088a04946e741ab827206d40d541138aea4b32049d7c118bd00f604987650079024e04981cb083e0f6401c8113086243420e5c3f107ca2d0a01ec41f07b200e40498113086200f43a787510ec6072cb5890d921360b0c83c8ef521860c44187830d21b63f7482691392a4a079c11d8cee8397104c1ec874f0ea243647cf82c9059a426c83c81d32d0609641b182030042430c305830d03ce4132089c751218e075c8808765085243e201ec093007a00e420f83d902264a3c583411382ea072c1f38751039a0b7408990f90eca44040ebc2b1057a42b4b588fac822725944b3874f071e044c4fe857d23ce20ca0e6c1cb0e9e07341c6838f0226259c4b289fd0e2a15f43a192c32cd25f920e6c3e70e8e43e49eb84330eca2084880881305920eda0e5d28f172d02e683c8095859a4362049c41f012a02e42e9809303890456a80954681f30a7c135807881271d4404984110b5205140d896b10e420ddc01c841f07b21d3c2cc81cb06ea0dc410191472ada007400780252b62182c08a80f92366054408b40f981f215c4a4f933081f31c0c18e81e701f201e20e5c7210e9e16842e7837506e2018c10491472ada17cc8e4800f03ee15f49ea831c829b157c66341178542410c03c41158c5a18a418e4113871a56fc5e1410583ce0a7c15086af018103e613080bf04d618b47d88274817302e40498411028a1c8404a803d0072107c1ec874f07ca323c0da8a37071e04241b8956d1fcd02e604984110b5205140d8872106ee025401e8039083e0f643a787510b3202e407c91472ada00947f78109022229bc534856b22da147428d96d708fa522207cd227012502e620885a9028a06c439081b505c20dc44e48c8f0e42) (ReplayFast.packedGroup 6 0x323c5b589212c22319a087c02d0152050c08480fd0e8e58440c483c7168631140ba813106fa043c1f08d4d039607a4762410f8262043a0c4c18901fa584401680a9028604242e781d70e2a35342ba84352ff209dc3a18fe706fa263cb8741d7ac2204243a381cb0ad20e5c0eb876f066205d409892b503d31ec4071819501964e3c9f581e886630e5c2b481090ea225444a98b43166649940bd82eb270a1ff43d98b670f7e1fe4967833116b61b8cae241d78ea210d488081d7218d072e0848c9116da2484635418981fa58440168143015216648b591ab0bbe04a4381853d0aaa1dbc1f08189072e0df4635418982125edcb9f8fec822700b4054814301fa00f465a8b4f0b3206240898cb6831331dc0848921189e15a41cb82512f6d00b60a180fd015200f40c483d918ee0f1c3938c770e9e0c046279653005906260a1916f007a02a407e8189081e072a15fd2cf19a5072e6478d4d19da0afc67383c7138e272408487510b4a1664b08876f291e319c29e95e91d7e1ecc3df9287030e38ec055845f099506262d981890f7e4a1c63b92d311024934bef9612831321fc969414381fa02a401e8a47028627bc8b78a6f0b66062451581cb10fe45bc537840f1a9a29c4188c5612481072e51b814313de103c6a68a710ffa29a48b78a6f0b6605ec1e3874f0b321efc0c58103235e14f43b74189807a291c07e9610828728dc3a39611145601161fc804524b503f635980fd0286062451b8a6f02f6072c4f786c314c203641fe85270331072e07e8143031229bc0e58a710ac228dc0bd80a9078e1d94359874f0b320c448a3956d226e032c1b78a69235e15b452782f310fa2144bbc84df14c10c460c480fd0ec21d9405492f5145652040c480fd039629c451b80a90eca0bc61bf83108397062407e88fd11fe1d842e781cb03b716a42cc856f23a21d0c32191528397062407e80a90396050c53781db290228ac3a78301146e1d940948a6902220fdc7f141db946e05ec1e388fd11fe1d843b2874f0ea24ffcaa68a690c9e0444305855723da1b8cb1f41898396050c3b280a90e9e16a42cc85cf26ca06246bb8e291c2e190c38381db05e2454c4cc89c712a2073c1d7842bac5a263a1d7c3c706a20c0417583f9026a43b47fa832320b10bc6222842302ba373a0edc7650879062605481430eca072c0c4843c83b3323c5b58ced03b6319a0c4c7650b524d940ec818916d507663b285a926ca1acc17881d902222d9c1d6c6070635076635981d9075a0ebc6458b67078e11da1d7c6b303b20eb417a83af29861b0c64443afae7e1ba423b83c719210eb63e088610636546c3618cde86371b0c66d42f58ac2155c67442f18ec21d943a78599039a040c0f086b30e8e076436181e99912337c62f8b6103b70f1ca1341d98b66181c5a18b6d078e05ec2b090ab0315072e0a180fd0ec21d9435980a9007a1d3c2d485a10b32173c63b8cb5148e0f1c0bd85b303962d3c09c81b10196076465b856106de32c42b881cd05e2154c0818cab08de062cae084d683b326a44d287610e9e1d442d085990b9e15f42a9864d00ca182c33393750e7632c4371900a839702a401e8c77078e03f45238143196a0f643b2874f0326072c0ec81e903b507663a7876518ee0f1c0e5817b0b3232dc2b0836f196207640e6414381fa1d843b280a9007a1d3c2cc814307b231dc52383c724ce49ec5a781cb03d207840d0c1cd196204440d041cb98ee0c0462782eb0395050e07e87650b325b7447f88fd1aca050a0e5c3f921e5050e2cc80fd2dba45bc4f78a3702f602a41e3874f02864fd43e587bf25764b3c0c38a6914b202ac2b584e705e9050e0818111044e29a207ec0fd0286323c01e8c7722de2d0c4cc899b0eca02a40e58d651921072e098817502120bbc3d880e32ae5043e5f997b71906159c2788c7c81fb050c0e589c7139200f465a80a90eca1d3c07e810f19ce4ffc1808c6706fa0bac188c3f721d9043e4e389c902f60f1c3b087650e9e16a42ae92bb021e23043e080e30dc64934a99938516d6319c0a281b10e7a55346b486732a010bd63b0874f0b4a16642e791af05ea57a418891bf099503f60e5814301fa1b0c66e42f18b52168423c97e081fb072c0a1817b19da15a405483c706de339c1cb810902961d9435985a90e8e0eb418d8cd316d603f429f856d0362331406580712ef24aac0a940fd8ec21d94359874f0b4a16842cc85cf235e0bd4af4845f099602aca498187024a1ef407e913710a2154c06593448397052c3b080a9007a1d3c2cc85cf05e215ac0e5822705ea17ccaf483af08aa139c22f842a88ab04243b084550b724a1c3e0924d08ae337c2b4839719564ad48b78b6088af13ac26e859d025e0bbc15c8cc688ab13bc66743af8b320bc42b5814b03961d3c11382f52bd217cc3b086b3015200f43a385cf099a0c448df83ad085632948b783ae885715ac2d285a10b3213c42659493024a005c07e93e4875f0c6c5ad43ad82f616e471087bd250d0c6e098817b2c1a57943de8581250d0c462f985a10b32526c91b801701fa11749f242f58b3252b447d87610e9e1c04922949b0c9a03f42ce41cb85e205ec054814b0e9e1d1c2cc81cb23721bdc17a916f06360c4427a921d137234b44a8431b89d61b142739414862304245b089bf12424ffc62f42f58b32))) (q (ReplayFast.packedGroup 6 0x199eae991512c2918be3178f3e8ccb437c137909c8c7f058402081248c6b04f4b90426382fa4bdc9cc417f82fe41bc13190be82ff09a40bf4633872e04242b48bd48c5f3d8c13d8f168c5717cc9a64623881a3a8a310c39f18d5085610a88b32009085610a902904263ff210ac215043e3fea2f7c06f070e4da22f3c36d0c9e179a2f6d1c907a117aeabb8c010e7917a658384091789179e10382090e4259922f2c37f24d1149e2938b7e8b0f1c54016876a80f704ec03d457f8b4a1d9427145459b7244a22a0c1352a6d14d60d981392d924c5a293ca99172e2c1c5df8b8f078e410409a804507f227f43a58ff5178a04445dd896712ca142671492f91aed0c0618096b70dba4b0a282d6d7161513ee08587b524b9139e09a888289bf2384a04426d9e22414c851826d1e89135e05987c5109e4d6c96744d581a6354a25fd67d06e512969638432894320b460143bf89420f2c1df8ac889432adc1e18c1689375d1c59883e31681120e0948eed069111e62bc8715261911d671892a9234d11b60da8dbe88d70f2c08892bb08b3455ca1c445780b6137c22ac0a301bd111630a822d22490ebe2b7855286df1bf428d433199ca126c2ab855d14d90bc617582f084a71d3c3a8825285fb4f3c005948c854f1ef4295975c83b70dec17581da85170fe4b31427780164d9a128c0d311bd078608483932f91076e1fb81fd24e107660bd91d927e90686b16898a8287080c1ba41418aea40aa07ec00d269d02a6a92956a807b15bc01e4089888e02347c286c309c5013621a8d64807b062437b873a805b050c39080fd0e9e5534054802d009a278c0448af9072e249c495803d15b616942cc96110c9e4e1c0d087032a4a18bc31186290282451cab68017001e46bc2b693950411050657c8371250a14fc0a091af024a524c8ca84cb09422bac57191090cb2092c54c41a1805a022457c81430e4203f402689e3015216640d083710a7e0504a4d812902ba2bca0d0c02d124e050c495803d15b61c8407e874f2a9a58443279387015201344f1808915f21664ab6815d15e6089ca4e85230ada117ca6d415d872e04343748fec8113050c39080fd005a01344f18927125600f456d80a90e9e35349ff896b1aca55340948af315c62bdc327810d270e0574b909147002e003c0d086e30e7a19cc54c808907262fe20d0c5af021a510c330887f1149057629f828b252d050e07e802d009a278c56580a90e9e0c04560837d05d6050c0ae8d4d0e2a249c49585cf03b5050e054802d009a1d3c1808acb15820bac0d089e315f2050c57b85c30e1e0df409980fd03b214f42b6876f15c62994038857f2e461b0c57741d9805a2b2c3a78301158202a4175804d13c62be40d0870f026616648d7810305de1ec43ff83f7107d06864f18ac106fa05760948daf15e5050e0168ac1159600f456d80a9021f45bca2c8a8481fb00b43a380a9159601344f183e10eca1d3c01e8adb081a0c04560840f150a05f4175837d25ca1f2c3e6926d10060eec1ab82c321dd0136016892712562b2c01e8adb01521d3c3a885a90a5a2a14026840d06022b04a2c8af91c5215f46b697eb1531013601e802d15b624ac49380fd0b5214b454280a9009a2be45659459158103f63a78d4d1c52385c6b4404d805a00f456d85990b5214b4493892b159602a43a787212cce07848ee966b15f207343818af30dd22a147a983fd1f8100b62d4802d021e14b4054803d18ee0f1c1ec802d021e04e407e874f0ea21d1c2d085cf0e4e0c0462782eb21ea050c1f0876302e2013440b908110060a9c1ab857d06fe32da0a1c0a9007a31dc07e810f0e4e313c175874f06020f1c1ec8d4d196e0dfc875410f805a03f4054803d0e9e166408781d902ba0684ab6814282bb26a44d297e48287043c01e80a901fa00b40a181d9196a166493d857718ee0f1c0ba874f0e8e16842e78cb70342509c0ae8c4f0e420dcc9fa87cb0f7e4b3c65284f109ce59f20d0cc77078e06820ecc74f0ea21d1c2cc96112dba0c040ec8c67191e27244e38e290afa35b417e41438b322d3cb6e8b6a821f00b407e80a9007a1d3c0878b4f028610341808b430e8e0f842068b3324b6205c40182eb12a62544bf28b6d06fe0d5c87781e9856e43020a1c0a9021e2d0c4a98951005a03f43a885991a9a2db40a18b330ffa2d9c2b8948f03af57a436981898c4a188c91b41439a9a2db42b08b4302f60f1c3a785990e4204f41b8956d039a0dbc5b3410f805a03f4054810f2c22050c6a685b303121ef43df80e310fe4904295856127ce072e64883f918d506266a6874f0e8e16640c483c7188a100c2cc87470e9e35340c483c7188a04d464885611105050e3a787470b320f8420681430396075c4c789912fc9075e3a3804513362664bf241cb83120f1c648980f188906260ba84772576040c0e68ce91916509c63141438b661ef43df80e310fe5f9c9f3410f82ea00b407e80a9007a1d3c2cc8c77134a26a41e397e5196e15841b78cb1039a040cb69402d81fa02a401e8143005a043c2d9818918ee2d3c1e390412d2209446274189821e00b40a180fd0152072cb0881888397072c2d981d7078e0ff4b4841d79a9a042464893912c39072e2b185b302120f8420681892f6e23441be946683132d0c089d0411665043e01680a90286042407e8113021e) (q (ReplayFast.packedGroup 6 0xcc40dc84ef0aee177c2cc84f7027e33449918b671986336c631880f2b710bd609f8cd105ea23845b38ceb19ce10042928cdb0636318c09a88830abe13b4661431b9012481c4a542f58bb204fc66885b9066227144e18ce705ea15f446f9671225a318cbbb852711f630d217acb6705ea585c920831b10fa5844071894291f70c04b51433186622bca439c00b2ec9122605985b909465b6c24447fb878e4412198c13f19a20cc43fd8c8b09de336c8b788e102f633ac0db85b910e61ef44af92ce90e71ae471047fb827e33442dc83310bb229a46458b6710e623ec09884a30ff657943a388e10d664eb2439c87311f713bc66d4873899a13dc439489188e203647cd45d982ea05ec59e433195e6322c5348ce7066222444b4856302f604fc66888fb0bb2318c09992d310fa21fc3ff87bf12ca01e41ea93cb07c2484c7568ceb02062eec388867703c6090c1a381fb2c0d176609f8cd10bb201e419789649123339c448896997b230d2448c13f19a22d9c969830510fe0f843df93cb12ca01e2198caf319160cc4673889119ce0cc409f8cd10b7233a45348c6302660e2c41c8a65126a473c5dd8cc300f201ac33c8da68ccf5904a0e967e86630cc409f8cd119ce199c4048967805a4c8a333c80902f610349e580790792199a4b2c17b2bfd21ce4398cc292931ef4409976e90e721cc66d48b381aa11c49ee489dad1a1ae406b8df6827f13d409f487387be33a209fc4af027e339a438c1090571098e127826284a7094cafd46ed830e1e7407b44bfad264eb209fc0bd15e501460289518817b1bb405e813f2c4212fc3fa486f90de005c104486b90d60bca376cc8b027e02f43768c632c421fd44e2967119620f8c4e18bbb225a0e0494d81fd186a2084175970c897f1c8409e85cf0afa58b46e592d92fca4af490292ef0cd61b0cb45965d097d0eb6006825e827f02f4645813f19a10a1e49091d727e904fe09f8287138613a404696ca850f0a1c09f8b6710e21034aa386b3075921c65b38c63301e33a2143c13f248e0a1c439889d10e121ce2be962d1be621ca44ec715240a22741d38c52913b4e64071887d11650a1e09f92470e2a59c470b8d770afa174c01685870e0e4eb49e3840d0db61acc29382870c0e2274bf58b2e850f3174bf58c2c827f20244a481b3027247a449684630082318c0958e2d00f20a1c36e80b1049e3c0a095c8e1020616cc61a812b1b7a04fc3de83e112af204c92d4949901225249038b6712970e9c6614463a5b219dc2be902b08c5252620e88e118c62d9c0229399186a1f2c9e5926d11ba01e24a1cc6327322d9a490c17b17bd24260de843e83d74f2c2c340bd817a322c0f58cd09203104412991c68d4b06f471641eb83d61fd438c81eb2c421a9490289c519860e9c5b381450822533498946ed878632c2352ca690ba604a40168c35238e0f1c08481bf07b23f220f5ca6912021c84206954713861dac36186bf0d7616a43a7802d011a4e1c352890916ce0514bfb81b1230e5ac403193cb03d6523437649098b6622aa480c809240e330c5ec8c35074e2d9c47dc40b279624d403c48e18e9633aa46fc40d0fe52276016889c817b322c05e8c6314d20fdc2b185b319620e0c1e182e1086620a4442924091bb0fdcb8b40bd991602f4448880914d216cc49a88ab00f217645b348af881e10da05eccd1191605ec2d985d3112202f438a9205115e01e41e480b1031a1efc43f88b385e6330a457d3cb1c5a229e20781bc817b318c0bd85b3017a01e41e480b1031a1ef44098ceb0e960fecb8b40bd94d216cc27980bd198646945dd40bd8d5a13cc33b8c07017a54b244ed4691641224661a8c63208229a2446c02d2759222e2088721230604e40d888bb0b4601fc08e93ab1b8521ce206857d2806161a352c6a52e0921be2be902b276e21ba438c949129644b2437c20907a2002cb8d484f879630d241bc4e30119203e2018c62901333ac3b98ce88ff304c41f893e68fef492c90247f599d21de465845ef83fa17ba3f9d3130b0d1fc60848eba8fd744cca0e82ee8fd315d497747dd836a4c2493344d381ae134a3d5c7ad0f551ed61b4836b2cf91eb68be89008f5752bc7d2953b2bf91ea62fd959108e91e9e2bb81b5027205a23ccc999124e0f0c4d247978f1630723c7c21121091e3602496c48f172ae41e18c188a8f2e742a38bc48f131ddc61d4787ac4232b23c2c2ab055e3e323c1c67700091d8e29d853d0ca91d8685c82bd1f311d3677d8e87029e3cea3a2d0d31e8209c484f4285856e41d2139c07920860a14139826504fe411a139d05304e640fa142d04328a60a14a85427584ea01e239dc2eb20391cbe04e825a8e5304c474a885d086e038c45347098b6a3e0a382c6e329851c0685387011ebe099c85d470184fa099479b431f8e020c7c7ed4701aabe0c7e380831f061e430a380cfdd06163f6213ac2750e021c141338f1a8e0b1c0485b827d1e651c0613f828104d23caa37fc2b520e91bb613680788dcf04244904665822216dc70592a282ff05fc33246e59a7209e637289ab1ffe09e478646e59ff2406c78246dd807e2fa4b7a426d9e2209b2143c2572d8202940d4426fa25205d4b97426d84da09bc143973a84df3c4c1378f248ccb199482746c7810219ec12546af8f7e48e2343c6450cf919ce00e800f017d) (ReplayFast.packedGroup 6 0x49c6768079079a049c4f94a1d816237724f9cc91016205ec6ee497d8be619bcb67496987ca0fac621411d823a5d624adc12714e2049c4b4897d12b613bc0938411028a471c39385a90d6613dc0d880cb13e64b8c3de885119be5de466349f398f6321c1709779258a587a4bec12712fa29c24b4cb6d2efa32424adc12714e227cc093895b07c25a945b6495b883e06fc4b4895a94170fc4b3149f3824e29c420f894b12fb049c4be897f870631aa4bec12718d6602c64849698862109c80b495ba02610a4812494b838a5dfa49cc5b724ba47c474d492f80b61152304c721082236b22fdc3db218d15fe2bf8768867b3e7c91f909a817302e47cf417f8dc6566c3e041278a16049c0bf892f127217ec304833d0e0e5c2219ec4f5067924e6093817f0e2a24e4a7e494195fe2dd42448b76927f00fcb7980c0927313bc0469726925f13bc04684f50e2a44b4a7e833d803e00440e781d3067905fe0bf812685ab035c16a417f82fe23be01693ad0e2a1b3ca7e48ed802e04dc9f248db943a408a415c2a12b1a0a920bfc41f11b620ac0c98a31225a1e6446d882b032628c4896898f026a05fa357c1c127a105fe20f871529fa236c41581932bc228c489681d3039e16dc0bf876f07c24f9c071887d2812271a0bfc1750eca1b2c1f8817f27ce01e43e586af054509ce150827291b7173cb168dcb225920aeb388715240a12e4583882b12a244b2415c41f0036004c49c893f0382021c03983811d5112e62be902b0e2a4814a7e89b5225a006400f8011039e074c25c847f09d20cf606086d1067912e609c871529fa15f42ce86cf27590cf6136833c824f049c25c876b805a17be9d685750d9e20ca25cc5750e2a107c25c8193259a16643b583e10bde23dca3044b9897217be277808d09ea15d427b91b910664bbc371865711e623bc24388ea897317bc4b484b88bdf13bc04685750e2a107c32391b925de1b8c3cc8e951182219c0bd882b12b64a6c4be44b989de023427a85750e2a13dc32392ef127a24bcba68940824f107c28581c5024e04a40168587275a0f8436184b903265a940708a21022245847b644b9883e071425c977f152512e620f81c5151a2a2a093c7150a1612e40c981271462481452986e3240629bc51b8291874e293a093c41f0972064c38a95e10e9e049c14886f9129623b446d85ee91db1c54902808b1286107c0e28ea913fa29b403988ec92971be420f8677302217be518841304a50a4628588ff14cd049e0c98715083e142cbbe947524061b8c093873d2bc225fc14844b9883e07144a585ef1286107c0e2894b0bde12e44f98a2b070227f246dc8e30702236a4f9c2e1202512e620f81c512961c5490285ef26fa19dc371874313e614fc5058a1d07b60d0403e82f514221afc03593ad0da616a434d86ad0352032c25c84df0166296225cca4b0972295250ec4312029282e33b820f0612408c81483db068209847fd82f50c2a18dc99a494b8a165dfc50e45ef883e07144a58a0b26fa0f0c62285ef172d282e1e186e3188a10b4964494b8e2a48142ae8a0b0dc64df44a54a0b9182282c0bd838318892a4e20f81bf13de2a36285812902163f1c2188fc4951726cc20f83d9151628841bc8a2a9517142c0948fe7022228820eac1d5145129b63799023068227f447e91e72031299e093942e943b28c452986e313e727cc50e4a53824e287a518c4490111287e39e86630cd6479c9229356943b27bc460817b1685283e38a814508220ddc39387f30d860232505d2c9118205ec62249f982164e7a4a5c94b171e311496e8c549297042c1c1943d02664934c04882525362e5a1a6c94b14dd07561c089f8824f07540088023039e049c1a64491892259f2153c175054d281ea728116854f4aec1538ee4940315f438a85cf02725ca493385950aa6124495f49fb8a0a1e9a4fbd245275927ce1e18b4280d304e42e78068938b040c0c28d5f236501a60348374938700b48e345a387020de45bd406980d24dcc26885a12392461a034c4110272193ca808209036201a42d18dc293830d5c15583b09367107c1e587969357166c0d4497582ea16dc0c591ff23d925be1e18c8e92d7042c2ae8383287a4934412929892d315d44afc715028a10445fb83771ac9252e647980d18cd250e1e18a3692170f2c61b41aba4ce166c0d54809901233a2407c0b309492026534880f10121eec64582e109de0e740bd83e50866208c41387bf0f424b3c66884f119b6330c06b961e91f7035c470c5c50ad2517c23887b110a2529c48548df871e57ba45bc13307060fbc904484587860e74a2f83e32549203e0958cb0901304ac3fa8ce68f770f0c645453582f60f0c0c64525879a01e2198c7a128fd0c6e3dd8844825704ac57942f58cee078cb67416f83c6301c09fd4b3054104ae645817b06620bd40d9813f19a20c6c292816f0a6a47a44968103008202cc45b855f18c6330c21f812b0cea0d0c39e453582de0cc417a831b101105be19882f5036604e4673927b0b3606a42778577027e334405994ed02de1414a5a805b1c5a115403c852d849e0b6c792452586620bd418d85d1081659d429288091b9614d2292c1b30816483c93d8ce6863714b420785a90eda1b0c04689c32d950bd6645813f19a20bd427b84ef06362d9c6758cc319b64f8c9b18dea8637)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15123cacc59137226ec54688e50c1601e435986a70da514be2db8c4518fa320c89a91ef1f0505fe27a84f702fe274c01a92d90dc6195c5838b5b2f9e2d520bfc4f50b6e14bc0bf820f16862d6c550817b07860b9c407417f89ea13dc2db8b43160e2d6c5aa817b07864df49678559089a05fa210c0090a220d6c21087950eee1fba416d65b19111fbe20f896f191e235401a479586b618742884381a26a1f34401871109ea2eac1c0928c88431444093835b00121e5420f81c1083e106c21047958c3a16dc3bb841f18ce44d48ed80e3020620843ce929b177d1446004812706b615f442387ef09ea13dc2888795027a274c01a92d90dc6195c4168975020605b40358ccb26963362416cb9918fe5f3c642479589ea211c6368b0d19b1144627a84f7168a2d745ab817b01664b3c3ca87c316121e8428847ef824e0d6c0048847083e1fbc41680351926235637189750206070490648478786324a416c41f0b6e2c0c89a91db01c6040c410879d25362f123f7c12706b62dba229cc1517020fc422947b38da2273a1aec1751722316c62b835d259d1e7646a81c124311e5627a8b5d09ee2d5c226855926fa1b8c9f084ef16c51e4638b8713116119069e9963f08c918763bb8b6a8b4702cc22c43e98cee1e421dac5a3171a0e34608435b8012142c1ad83b5027206d4933859b035213bc27b85050f4e4f0455743b5827206d4933859b03524eec27b857d08da40ac9d0805b128e4df41a188db05ea14921adc009024e0d6c1da87770aae30ec64994c307ca27cc371803518d90ed62db8cf1191e30dc1f481112fa2319c38c82e100b20e349db8bbe86b70d6c3bb835b001204e42be81270b6e142c4b783f3191e27244e3817b0e96187403c86410e3240ac01a8baf240a4edc37186a7198a15648f6810323660f441b982e9066e2c5c1da88190f8a14d405582a88c83107c633841520560bd45df82070702537230ec17b124250d4a8c435b8012049c2db835b0e3233c4649817b0786299c66c93b7240a2f146658c0f01ae13a4671451185ce05da1aec2e70f3a05da1adc0090afa049c20f835b192631b41e183e3082a40ac1ae8bc5040e114e1c081fd210d0d762be902b192605ec17a8a1d00f10d6e0938cf0869b33742748cd282f333643bb8cd281f715642268111229a4ce42884009869a049c00480fb09ee05e44e984f50aea1c6439f87430dc6195c52c8a4f2f9e27f20bcc4f709ea114c52c89430b6e28ac4fe8a3701660fbc1c082e702f6129207dc94309ea28e452d87ef0f861e8407d8a2d13a627fc173835d02ef01cca3f40fb89ea1fbc3e0886109ee13d452d85b714a20d6c46c8f82801313d42ba800913a613dc38c92ed1d2a219c3e392e3190631f4ba68b96801313dc09381770c3a1b8c27a8009136605e2004c0fb26fa0f0c004461dab763a5443387c725c631120bbc4f509ee05da22cc459030d114e27a937d0dc6296452780b30ab211349f0844389de29821aec4f714a10d6e4ff8a5b0b6e142caa984d710524a6a096cc2917560e3c0964179a6fa002207dc30926fa03ec62c8c552e9a2e3a07dc5c70aba13f4add813310be0e0c38883ef12721ec43d9924d10d2110430e87ff117e1984b4a835d01f60d6a004c10b0012316405981870f8249344309439170e0e64096400990be0e0c1f78009249a2eac412897282ef2a746364059878620b46de40098aba042c2e385b709fa56ec099885f07061c441f7895b12721ec43d98795108e110430e84530ffe22fc3df835b2d2a0d740c592a70dae0164320817902ee1d7c00493250d6a110a1a6c12716161ddc0938b0b12de0d345378c8f0e32042c2ae817b23da1b8c8de8cc525ba4df45df4b0b9616107c6498a7319e231b40bd83c30e32230490286e32caa4df496e8bc496170d44585834d8eee0d32585cc93301a29ca581cc6d15ff1ddc6334abd8eee29ba55bc1fd156b387cab4907695570fc4a254aa5802a08324f2c2f706e503ee32080fa91530fbc33847ef82f64b8c9678a5a8e932ce42268b3a8dd72c6c58e468590825aa2246c65709191646958834685ef154c8e4971281f71b5c2ae85c70b6e13f44f286eb0e9222a43af87ef0d0a0bdc07d859095432c1c1c08b32953f47aca1c4a9d99b229cc4ad8cca90bf157442f495b82660e0c91143bf9a4e0f42093ca9d024e256c1df8a9f16da05d495d87bd01c6547254fc95b005a471c0938a9d192225a44f98c6a953b049c4ad8c3893e70bac4f94a9388e2214499749f382f60de41e597ae938336f43de87ff102627024adc95b13e62a4c3ee812714da13d42778a9796da034c0ba8a972a521f2c3df92cf19a92a5e64397c119012a4e4ad89f3024e16dc5368c9102f60f946768557248221f4071881327ea2db420895d1238d2a360ba913523ae300a4f9c12714da049c63589f3024e2a345b684f5161a3352546c95b024e04e40da92670b3616f40d480cb19aa13bc27b82e119be5e946634a6d87863242525c44d16a527ce525812713e631ac5368b6c951713b466f4a6d82ea04d41f68db494cf02cc6ee49f3824e256c4f98a4b12d2155c09c85b718d632440bd83c305c249046ee920b10fa21fc05580b30702204c42887bf19aa2f0c91986ad03c6040c15184e9274e093466f8cc714ab0edc06b858b2681292e0938cec93e7) (ReplayFast.packedGroup 6 0x1f2648583ed226a1f2c3e680e30f7e49344108a6f070630dc2198109030e03b40a947958ade173c38a888d257a5fe430e474187e62dac2b7877716de3bcc4a88715111a4af430ec6f72f450fce42788d516cd075601e841f038200240ea874107e62d9a0eac1d5145a22dcaec83f323aa29cc6368cf10ac60fb444143f382ea14bc3ca41d587e6187446a87770df60fd43aa8b0326fa44d40ea87c9177d187630e83f3916e235449c85b307e631b48ed8b0d0206590c66c43f38df615bc2818bb3083e1c54bfc86f7252a0fcc00c8023029238cc36193ad1a9a16641f0851b020623448ed88e29273475467848d599ce02f45868c62916f2d9c5b786fb0ade2ecc20f87152ff21bdc94a895107e51d062be86fb02421d6c69d8167277e1d02454c3ed23bd1bde2b786f72cb11e4e1fa890b186e5a4446f8e3b0ace11862798cc482471bec09141d5927207521f9d2452bc10e3e08f8460857f0f2cb48412d8eee2dba091d29711a902860f782a280b348949be403d857e00f420f8a01036a4eec27784152d120234ba280a0807b0afc45b803d024613d44e9973109de26cc3c983f312b622a4170805914b25e74530405982120e3c2198059104a16e4926812c9153320cbcf8c888f27324c5398cd9178a30ec0bd85b903c1048e2dd857509ea13dc27789b111521bec3c98122936313dc27a841f108e324c5398c6d19b2332c0bd813300e2159c3ab83d92ed123be2818a04807b16ec27b84f51aae15d438a91d5007a00b495e94150de2506a45bc009057e1eec5348c8b02f60b841f284f519a216e405984a507060e6463189d3177522a645b895b11de0f2c1f78711070604cc08482e1115220944ff924d0d72497c65f495b98525e7c617495798263164a9883cb02120e3c05991f491df2964bcf8a60916f3164bcf8c5e901f5b5c89b479383121cf2237ccd91996338c2dc80b300e2159c8fc42bf88de1ddc004846f13e615bc3aa841f12de0afc3c983d91606146461b928f177d1e4e15f973115fd0afe4b78755083e0d4415f84150f260f646478c3706025efa3c9c793057f25bc1a883ef101e1bec5378383191e4df40bd8bbf00de0b9c45b84330ace208c66287bf08b60afa407ca1d14dd0b5635c82d48f2704e446a44b986f20f8c33880591042160c4ab446f883e12e42b7846f108e1e4c40788ef12b60f6458187890a324a3c5e2495ba9c62c0a477c80f027212e42378847083e0d4446a8c9318760f641758379060243aa46ac6fb1519203e3c985b3097211bc423856f101e2c0c53985192e62324c61d8bc510df05ec0f0480f8f2612e42378a731926410461d88d50df64df466c8ead17891e4e25c8cf108df15bc28185d10e2a203c43781390aa623bc23789b3005a256c5079671275a161c35986c307c2304c5c78c5f05c20e3406b87930865256e38a886f027223bc01689b3083e0f642b785030ba2154c23785b306a259c49d685872eee1acc36183e112b605ec54e82eb06f20b843388059094a2084414810301661ffc4428357114a26c40fe91cd17492a765bf8c2f03fa035c80381a51f1d256e5cb8c892536035c3c9486f883e252c8ea802d275a1b0c046886e901f4754407802d2e6a0232477c56f0df604844778d3a8e83537c3a048ef8eb6538225cc00919d600244ad8a9d153e12e44774a9f817a02cc2d987bb191629a40bd83e307060b842524a9d941e318a546c75b024234ec8d994df0e79175606b85d494a31bec091818923c528b63bb896e943b1d545818c8f186e0e0c93749ff9042208c45f87bf254e1d7a4f9c755083e26eeb108ce6936331640fe8baa90df15bc95e86f710dd203e2b792bd0dee203a4bac9b120d226fa4b9c829110a4b4a4adc00919cd24e61c183991719117622e852091ab211c20f96430df61d6c9be97310206116c5398b03070633c42d996551926504c5e2486f805a4eb42b792bd0de248744bb899911fa41044c7480f805a4eb42b792bd0de2271c90e47ef879630ea3cac0bd19cd14be0598ec6854f5c5ca1a8964824f16dc54f4009854e0024297812719aa19ae277979f19bd16462758cc68a5f13d41534511882e1ef2235c0b327d1049e004812719e510867c087a6882f17149e2435b8b220d22198c17502f62d02194c43121f10a9e093800902ff107c194400986b60024288817f084213d420b83f506620f2c15386e3006a0f2c0ba92bb0f7a21440718d8118b24e6c2358c5f09d63152198c4170a1614bc1988c128a5f1c4489a813509ee30942ac94a908cb13bc6174417882e2c92198c9d32cba0cc220bc3cb022213d45ad80b308b20e0627b8b54866315f4815813d0e3221bc1b9417f8a2200241ad8127084213d427b817f07ea0cc44e9803525b21b8c32b8381082e0f0c01a8719027a107c173841906e20cdc868441798fa5f3c64143818b6e2e5c5d58ba501663e0c8ab85348663049c1ad80090a22108420f817f02ea13d427b85b7082e14bc107833107860e04232873d0dc6203a232c3f50a1619ac23287ef18aa0b9c22690dc870313d41c08c588663311463e8c83226a0b9c03983310f9d14be093835b00121444210817f02ea13d42978b8f172e2eac1e185448a5f05d42be902b09ea13dc2db86770c8e4df438986e30df214bc1e1874b0f2a203e3f78c55259e455c7c147ef82ea)) (q (ReplayFast.packedGroup 6 0x64412140ff8b7615ac20f84f509ee03fc18981b502425c0c1b792f108250c4e27b84ef09ea002420f97b5076a0c4c25985b9097215a41f68103092231f4bd48c8887db107c07f856b09ea5ed41da85bb09ee1eb48d3933107da1bd400783bd060e0d1a25cca612f52293a1f6c0090ad613d427784f7083e03fcbda83b5062612cc1c285bb06de0f841f644b394b2333c47d8cbc8627316462f97a918a903fe27b84ef09ea00b418981b501fe12b41f880d3096623c41e587cf184a30bc61488571cc912ce00480930e1e2c3489a8135199e5ecc65e44ad96c22d54bd48b5a81272ccc0498c5881ff13dc277856b09ea16ec2e585031b86565c35f847f00160054ab380ff09590c4e27b856b09ea16ec0048725083e5ed41da89b307b2528c50a84b3062603f497d95c71da63d2c05980ed14b232f44228c828627163c708917d1e960c4c0598c288967255c515436f89de023427b856b09ea16ec1b793310022094a24dc775001100c698888008013002401e803119d1039638d95e0806300f401884ef235603940da84f514da2a5a072c03109de13dc27a803d14da0394635849b070610c452b8a5f2f4e293224dc03d01ca25a401885bb0ad60fb46668cbb0f3e295a1f6c2e107d91246bdc923287db02cc2dc83ed0865114e069844981ae2d7a223c335066e469a07bc07101ed0fb641188290f7e135c9bc818686f3053466a40e5801200f467480e509ea00c2072c03d14da0de40728031007a0ed41f68cd6876b05141da43ed828a00c427b84ef076a0b8401e8ce12f4e33221dac7210822471c39385a9225e06c21bcc03d19aa00f45b6803106bb13bc0a6d7c119bd04b623880d91232128ca8840e5807a3354018803d0cd501a635c940c806300f4676803d0012107c3fa835d02f60f0c0968031027215c401e80e505c201a466a92cf0f861e843994069807a01a44b480e5025a00c409c8c6b05c2053461c85710b6616fc8e6851d198e112c44384e900d6495c66f414d82f60f0c2d9803d06f219c42528829016622140a640e5807a01a42d9812d0206048461c80e518d50dde1b7860a80d3107c01e812d00d200c20a6ccd5114a5932034c0692ca100c601e8c9106ee04b40188121007a0ddc24d8a6d16da31ac09a8b0d19aa220c8e6814c8063107c01e81c12ca229b41ec802d083e59441f695e10062407a1bbc03d14da107c0e0812d0ae2140c93f83d906ee1c846e1802d16da1da427083b487db30e41758c6a86ef00f4b27435d807a324215fc5cd0e465822096c12d007a05fa028c17b00a25dca096c03d14e204b401e82bf0b662db44558c90857f0afc20f894a857f04b401e896905c229b453882bf12e610ca15fc97f14e10756353819ba4ca55ea050c6ab014104b601e8cec823f111c224883681cb0bac1bc83e50786270425c40698e4e270c390813d08220ddc28185711b8637cc090816d00d20204032888a81131c5437b86fb0de204b201ec009007a047c2e5857501120394281812309ee13bc38f819b0e3204f496c849106e640ac4769178833713bc27b812309ea066c0ea83f5057e05d41ae83cb1852304c617854118490d761fa817506ba1514049435d98b22eac61482e726350afe2778575083e19dc77b80e101a63ebc2188fa083ab13d40cd8b5b09de5e7c5b0419b824626cc2e58575057e140c0ea956909ee048c27a8175083e066c170841b06ba114c1f6931a87331a6c25942bf83aa05d4277812309ea59c43f78aab057e2c34be08c60857f316cbd88c2a83ab13bc27b812309ea15d40cd8b5d16ae5ea45b1419b805a5252096c715005a506a072c4f50bb23342044c575083e5ed404480e50a321352072c089083e5ed45b38c630f7605d427a854519a1022620f85752f6a1d043dd80890a3203945358bbd07e21fe416e83990fa103962ba841f259a16642f74089883e5ed467587890e82107c2ba92cd0b32165cbda81d509ea3344277812d01124eb435986bb0d7e039427b8175057e289c524889114b90396912801903a2007c0e9898711ea26f4072838301b2066c3c28f968f1315d420f97b5257a33aa3a0c41f2f6a2d9a26acb6707ea13dc5348bbb198604c4a30839925c10afe0ba92e52d221f3c6118a09185907562d692cc825b0f9c1f68c3e823f00f4004841f0382075438c82bf0e821e4c281856f09aa04b43ca920d2276047c3bb87890a3248145e28087071a36ac8c4479582ea15bc2d987770f1229cc28c87ef03c22f12096c009007a075415f8741025a135620f81c1111a1b0c1ec89b309a91e4e3a080bd0bb302cc2ec8ec716cd1d0615f8719083e070467385030ade2dac3a08c3719e21e4c537920d227614645df838d1b5645fcbc047419216107c0e0888d0d860f6426ac0e109aa3df21dac0d31ef90afe15f83b52e6205d429780bc876b5cc45b342bfae62339a0eac03d001207543a083b50b660afc1e5884f12f225dc609913501c621f44528c250f12187638a888d0c3a11e215fc3b50b661d040ba82bf083e1e543bb878916060fb48ed931b02060b9c3ce8bc48f2b107c38a802d2bc10ed63a08175057e242c1da8c6916065ec461b43b5ace2161c1da83e105c20fce06993d6857f0fcc3a087c90b661ddc15f8c6d0fde1e2453983ed2d210afe2c3879507c225dc15f88fc8f931f24581898b0f29) (q (ReplayFast.packedGroup 6 0x187c5d847bba0f2424c3d3c2bd1f1d1e7e324820900161e76a5981168f2b045cac0907921260aec84590070f2702740d291a28f0b01ac12087850f131e24826906b0f170af47c447898f12098407590d717d643623c4c2611f7a2fac7dd42cfa1b20b3c86847858cee045c04e8063232e523406d968309de582c002477180b6021a264c4c9000d1d26574839b15a1125624a917c8e832b9406c8a7e8e67035c57280b5154d15fe361857e879704e41e546958d2a5ac2391ca3b00e627d2370c0d301ae2d2235bcb5914962d92339c749167919668db825e8bf72d542268b668a6b14d466c45bd854237f48cf918e8a6b320c2008b5a8a5f0d0419f95fc8a3700242dc8ca489ab19ccaf344a18aee04e4973449b807e4e5221dc26107b910ce35b82f6830306cc09c8180884f476499e41cd8ae2073428d43ed8a060fb21e6d6af1e110f0e1c58b1885b301c40378b9a82ff042c2d140ffa49a4e12049c1b7087501960dc846280a3035c732403d882a307c6288c7907ee487a004c17f0012019401e8079079a014403c8779083e001464782d901fd01460bf807900121de4049839d00a1050e391814282ff1354213809300120e740a58065007a107c29783c3093605fc3908e511296271c1f281bf16d6282c3fc91cb1012038c035882108660b745df81e32a0a409412583632a1a19bc37084b92b2d126e049852f0936109c004856900ca128401691c7186e0f9446f8b6a8a5f0194647442780ca00243bc842718ce024c1f183c3073a16f4032809300121de42138c670a6a30dc1f181330e1e0e7441088250ffe49341af934303f607f4035852f0a1e19e4a2f8cc48b7b0b84219453587c6024c09980090ad25c52297c065177d143e0f18244884f00240328779191d0fc60f3897c8127135404942e5aa1a19bc25c8770812700243ba809281ff0f6c03c8e972921024e032896f084e143c0498065083e070417280ff027a49fc004806502ea33c464783f119ce0b84a8e80d30e4216dc3e593d72bb61efc1cd824d049e4b3c29a8bbf00f2334c05581e30d5a0a8a07fc06501fe319a287c00900ca109c0ba890b186e0fc417080d32f99109e032809316d503fe17080fe812700243ba809287d73b2c0738f9e812713540bf83eb04c2107c04983db08220b641e6850f084e4342292d4cb1eb1024e028806501260022287c2d9079a098420f85fa870b2fa404c94250481024e1c28c6680a30f340328c67191e0f8c0bd80510b06024a256c6cf0ed10fae26a83ea846f19640398236894b078c12143eb87d612940bf82e50822477417d96750c1204e4032803d083e01e47288727238e240435f86c30b5207bc0d88da300c612b21bbc7510b3224dc2b8812106ed12b6046948d009d12961f589c30943019467843f3ab2651949dc43eb80ca319c004838500ca25bc64783eb02f60b8421988230f7e4b3c6699013219213a40d296a119b90e462748cdc82ff019401e817e85cb0194004877914dd06a62db85b919a103fe0048385115103ce99f84670f4d03be085812681270b94250406580121dd403280ff01e60b8400483f10b6e024c39081750326156c1c8841f09de28c407080d303321f2c3e787bf0cc21e8460180790352083c7bb81bb0aee04f407784f5299a3e746148ccf0e621cb40f18fa30a1e3e1ca8688b3135d06a6069817507e206643e787a10f961efc27a81a907861d020d4c175001206a4967839b1755024e0c984ef01c2034c27a8093085a3e72049c3f1032600240d48385012506a60ba83f281e701940ba84f50a5e3362032c0ff0e66019427784f509ee12b2032c2e10b6e01942bb87dd027206d4933859b0b7a4c5c0d483e1019603cc25283c319061d0427784f70f3632245498c7c894b00242ad8433070a1cb40b58c45020605ec8f640f39046209c3df87a101e603d4059806b190657d43d34065883e01941de83c30a4a1e644d989431336129462284112a8e240435d859d8d5607bc6fe44a590be1edc3d0874080cb12943c281450e421044aa391c72efe16a427b81b100ca17742ce47858012311451583e5073a35f2252c5b700120e144b58a3707ca05ec25280b30f091d0627784f519121d04641478589ea29623a0c0d725411cce5b78847001203fc2db855b0e8229cc27a84f709de33646658ce30166168c22681030e6647e23a0c00901fe16dc0858c9302f6256427b8cca8e6701ac3d340ff81fe13d439943cb9356499a1c8c4f500120e441e5830901fe00f420f870307b21d0437491028e8303fc399ccd101fe13bc27b8cdb2f52330a38fd3890b1d1bde97d8e988ce315ac2dd9493018203f4708466b82ea54522ecc5b12ea100e601c878a88b70c3c22d4541866a48d2222c02f08890a4e149898c86770cecaa244e18b6e3a6a26bc12b15a90e3e2b8838e89ab1de4004403d8e4a00f225cc6bf0d761b0c046860a89670fe493b44918bfe5c7a237c0a31629116e10e96cc884b1c94ba140ff81fe46aa1b7c5bb0ad60aa4150809d2b8d03fe004877501fe0dbc0da8b6f02ea13d422d84ef19b210942178ce301660354acc445b81fe0dbc0da8b6f09ea13bc66c97c119c5073636d81cc87db027cae3436f80121dd407f8c9302f6211c53985bb0ad6002427a84f709de3364665846f0b72112c9bb8958862747341a1845a8323) (ReplayFast.packedGroup 6 0x87c76590790737010c6a442a5896212548694029854a436401481cf0da60e6c3c284f509d20234b8788870cc63cf433a86771c46389421f843718123e7c0738ecb00863004045808702ca058400b917f0e6e22a2331c6630cee34c4146909b05923e7c8c3849320f11e1601482a521ae1b4c24a90d30f0a23523a4c021018105e60bc8ca487371d2427984e909ea00a43698627054a43641cd843f086e22dc33e864920f230243ce44939a620a3424948b7847641e4450840f01c21e721cdc2a5218e1d2427a80290da643641cd84f50c4e073c11d88b720f11d263a482a500521b4c24a90d311be435c863843f0f0a3cf42588a9115d20e7c1c489dd157606e4a978aed15cd1e16152802921b2012406380c1213602641648f9e8e93237c01486d30c4e0a9486c90d7218e1d243c284f722fa19f48698649096241e44688f3c8f0b237c152839b218d1d263a48a9087372b6c3c2839b15f1237e15280290da619e48be90d3047641e486c90d711a2235679e84b115d523460638492916f221c56d8e5104a6236c001879d859a3e7a3b8c7851739124e161909a854b0a9427a86d30052073c274808d0ee25c3c33188870cee13cc21f84370f3a302421480431a0a300404582e7010e124c0b081650122005c45487371116154a454d2c3006a0d2c38983068f3b1b4c01481cf054a13a404687712e1e13d43138663110e10dc21f867709e601243c68d31012202ec1468d4f114606f42be879d0e6e55dc4768027027645fc8d9479d80521b4c15284f509d21dc40e7808d2e1e221c21b843f0cee34c414688a3037a00d420e477180521b4c31382a509e613a427a8655086e1e7433e86490ee1228e0d282ba8f3b08ec3b8c8a1081e03843ee465585c22b6a2efc751248a523c10184128aff2db43b98b6e854b0a9436944b3826a12ca255c53b0a7a19549fc443181465722173c05d0106057c21f42a580520a946828c01012208fc0218627039e0b9c24f8771023e021c045843f00c201740b281b909f212ac271859f22fe492c34342e780521e74152823f00863004682862704ea073c24f8771023e0244a6f806b010e022c030805d0afe5c3c091888709de0b9c21883cb836a0f2a173cad105ce2a42218ce4b0862135c53d8acf15a60354556457f893e022c33e93050afe15dc34385931a7e177c0b080008aff047c27c857f00092246b2a8c989117000469f488795b61fe657b877715f91f763fc87dd21250a96152879d08525604422c8451dc60adc75e485fa12a42342868fd48aff094c3b486950afd0a9633b82a4908f10c472542a580521e741528274908b03b47ae82b71e4110a64238e8b01d23a72152c2a5047610a442f81e32d82211242fd5572d622112214c4290e5a2be2427c0ed1ead0a967a580ed1da509d61528274908f03ac0768eee908b260c3fc883781da3b8a214d121056e4252194c429065120a6043808b0afa45fa413c2171da508be1179084838706940e147858f0a2f0a412ce611cb214346c848239d860aac75e47df81d63aaa119c2331dbe08bc87e4233846608c4769479d80520124ad980c101320aea3c2c779177d1d8676182af1d3917b67d682af21590aee3b082b1055e3ef2112d0b5055e3ee2014c029044a413415d90790426431a15dc78500be0aec4e7803f044a388c7128029041e045c04e81d30106021c2bd84e5011a009c09b85ec8577273c15d87848f27435411590c68f0b089482680291d9608a486342258052273c11288230f0a40e43c7c21720bd1e16111878e844b00a41128eb7045e417a112c029044a088c76940298f0a00a4765879304c2273c4db81168f27273c3c280291d9600fc86b90d90d02413408b809d0182178630d84af09821a7c6ec90d2857700fc3ce41a78576422a014c785139e00a425784c1034e447483587931dc6445c30d81dd0fbe228c43b85e10fea3ef402591190cb61cc488047f5822e13a449741a7939e1e1408b81a704c21fd44db8eb68feb09844e7811704f626dc77041a7939e00a42628785022e027403c87f51b8e371475b82bb20ca069c7c482cd2072208e02a86d2834f069cac147f580521e143c547d9a386227c3ec81dd056e42323c5c4af139e130441181170da613a402a892f0f4e1fd430d878b03ba0b347db48239dc23b746ec91c280531e1408b89cf013a00a4a3e8ee28097015415a909280531e1408b89cf013a208c13080c1005200fc0258eb71dc226b4340861b2a41208e03c953d007e208675b827b1dc11fe615b87a68feb0b347dd47ef80aa0af474e478b8d0254823c2c117139e1e143c584af209a435c86c86810f92098469c47c98c3653d44c4478b8fde01e43c987f50f1601e415e87c88feb5b0408b47ef8f0a273c26284c1095e045c04e82610b7a4474835861b13121f7c451869f0cfe097a30fc0eb1f7916f608b89cf013a187c6e38dc5056e0af415d90391f1216f4832461f84c2045c4e7809d005e26b43ef88a3056e0af415d861f2386396c72e9091222216f6ae481a7834e16f23c2c6d30f0a273a3c9d11d04f641aa3c2c785022e1f4486c82cd1f3e0b2c868879320291f463e882b70fbb0ad47de47d1822e0adc15991130f2640c23cfc79f20711e163c280c48f933e7c13d8fba8f3f41e413d90908f0b1e143ca879f0f75187e7db8fbd1f76)))) (q (q (ReplayFast.packedGroup 6 0x91a2eec49f2de5175e3a18579011517060318454845718ec16042298452419c75b823520bd08a62e0822904563b7a2e0d0fd045a3b4a2d5c6952759136eb498768888b5a4c3b643afa056083218fd589041a16943288768858318541169333088909167618ee305923a720a0c503075d027e03b85cf2a8e1dbc29e956880bb51c427696e080b3012406380c1213602641608f9e805301644a181412e2200a40a0805909de13d427b805d21ae0a744ab874122fa434c04f8f3d04ea12c46d18ae501ae3e7a04fc4f709ea1afc277808d248a388c7128049018e030404c809f0bae2354bf1414180ba01644a184f709ea00a4277831f048a136c13a86930281136e2ba8049018e030484d801501323e7c2ee902b04120b0483c4245848a435218fc059128613d427784f700ba435c86a8029048a45f48698aeb09623cf404d8adb009223b442c80c0848b045c4e782451c022a6449f8eb2814f15ac3d540a5814e2a6204dcf6915f10166052802900b2026c4ab84db12860c7a26dc43f0dfe10da04dc05d0052256404d8a9912864354863821f046a41e44688eca8137256402c80a500ba435c14e8029087e4df421b863101363cf413a8693104a136c8be878515d5136e27484da81372564052805926fa18c421b843f00ba388c712829d0052012426d86c10d7a13a43a4809a89b730247cf80d715dd026e92586c90c1613a426d86d903ca170404d85aa80b3221c4a1895900b20c7e02e90d5014a00a435f86bb053a1b0c0468715218e1cf4a7e8089244a55dc58b8663063e2a2202cc95900ba221c05280290d7e1aec14e86c3011a59c402c88db141e59c4863937d01122c5c094831f156227541c18ab291b706fc80a48a7912213b436448259b1613b4046924a8ecb595466243eb91c64fbc45442c587d63cf2052c959014a252c02e829d00522284361808d15321d04bff881d05891d06313863121aa436c3958af88e671b0c04686bf0d76499492297ff28d2207407097e28a2b435410f90c6858b41e4053c1fd1581029601488a10d8625644a5805d1c46435c712829d058a3cf413a8da31f3e1b3c86a80a7014a18c441290da814b1b0c04686bf0d764914bff825f233e417400e80a503c60bfc2d592430b7e1c0a053c6c31b463e7c05381e70e65029e361808d0d7e1aec7118e2524ca4914bff9469014e097c82e87410b8200740f184b105fe434c28a9242858b23b484d86c3011a1afc45384c509e612f446d8f9f2fc60b14868952f081e1d944b748db80921b0c0469279279e103c0f38252914f012406280c103ce005404c97ff041a5f8a42cd09b002a02647cf97e3058a034c06b864f041a43442058a8090571cac5e148258e56035c66f4317862e3f72122c117139e380404e947d04890eb6a9d83ad10551bc611287310bd919660b2815f0aa50a760e781d3022d08066d188ed0851079637891d0814f029c32c405d8402017401489570bba017414e8437087e079437fd671114d079602e8677053a10fc3b38029086e255c9be82db00f207940f1892f104a09d434986c909d213b4a588aeb22fa10a448582390dfd209631883e1087e19dc35988ed104a13cc27484c1098a1b246048603055e378cb3c8239041a08943b08277090a06cc56f8a7d220e2b82412c0c1154a19323b3d60b0cab4b640de429d92b2017401485dd0539193602488ed0182192e04c82ae8bbb19dc277808d09ea191c9be88590a861c4c31886930d1e09d402480c512d2078c8d58706853b25640e7805d0052221c35d86c30d7e023402c9671038a4df446d86e301122b5c4ed8ab32cae135a02ec05d04030b7c54c405d8ece00a414e82750d2619544ac81cf086e10fc02e8765233e41740f384b90a0e25aa02ec7670caa10fc0db81b9053a09d44ac80290b961a4c36784ef09ee177493c8e010d920924325864d0086021402e82010aa51d9e01488a10d8602344ac829d04ea1a4c2e78655039e54bc21b843f04be467c82e8765081e06f400e80a503c6079c17f84b92486141c38185ab0b7e145c28a86cf290e13e214ec9590caa2094450843f086e103c0de80290ece54bc35f86cf12e602042bd8249053a35e24b9c0290d9e10fc21b840f0d8630243b2952f11da54ac26284bd055e25be35f88ed0092073c1068015002e509408281830a722352412c02912b2195421b843f0372172c02486cf09de13dc27a80c50bba54b48be80c12ece19c400a80fd049204ac3819329104a1ed24b5c5db0b9619624b4c5cb0bb613d4a55495792ae045a4adc2e105be2a3a4acc1170052255e3498a0692972b6c57c877915ed250e367802892732c5412448358b9e0904508923b106909661308258925f346c39e46ff8dfe3eec2588eee92331a4cb4e825e912315e48154859839e1cf432388478c62492a3c3c9cf22fa09d4349817909f252c436081cf10b21cf4318860b0de2211c4488787089a242e7ab80e91f6d23d63708f7c90b321644e448ed851a3b620a0c6c9028213e2471c49b25b222a246fc7311d992356361808d0d7e1aec2e784b924ca4914283969691a3193c0a842af855e3e641558f8e8dff03a415a8f20855f0abc37f46438c86189c33e48b79f123ea418b8f6e9153090c32796ce8fbf1f7c7be42018402379224dc49b04951e7616f87708f0b12c48694663846a) (q (ReplayFast.packedGroup 6 0x9ec274808d24964edc0e29015056a0c5e0748f7c84f7273c165937d0c621b4c13a84570d2600a4004829d20ae0c5c15a827b249602cc4ce427ba40a09ea18bc0290012435c79e90d3096226749259015276e0712165c6d304ea115c359802900120b2c27984e9062e0ad40748fb91f5a1cc46598c9b10d632a218bd0c721aa3e7c39880d719510b2e4e780290012415c16582b501d202cc7dc8fad0e62328a15ac2b51ddd0b2e86b90c721aa3cf446f90d2856708ac167427b8da654ac3c3422b844600bc4e7823f0d9e211486c82cb059a0c8a111c223055e08ac130828d04f60ab610094b12dc109ee024827b04020264a5b80c1095e0bf415982ab05590bf686b909b21aa434c3078683099108ae11182af009202fc9e7822a859f092401742af848600ba111c29d005e19bc33b8223045f0124117828d055e02640608e51000a543436782c18ed212a493242af805e0124117828d040109ee76582ab1d8508be1c280bf045702741004223822e0274108803f28fa02fc36787f5043a3eec15a90d6843b00bc33b8e51053a0014a8682610cde083c3fa876924ca19fc3ee85e11301086e861831720990846120802e838f1f7c80a4007890a588c003402f838e088c0178695038e1b4c111802f053a0844021821b0d26229c045808729fa006c423873c843709d402e820084231b4c4e78117013a51f434984f309d2022c364871729f9071e36781c684030abcbf141c7844600bc108829d0052002416786750bba022c21f81b32b0602e63ee80b88277010ca9d40599c4a388c10e402f89320844017813b045e1c9414e81c70d86255c046821b00b208048488ebd211e4234242865f112a20c40039677095e1934790421ba30a185497741c789320844017813b045e1c9402c81c71d7a423c07680eb1e423e3ca58831c838f0aac159822b04f603b415688ed038e086c7aa42ad855e403c10b90b084f70ad415591491d863a7410b81c684570acc16d811704561a4c0e394b1042e1b248a49065221e18dc16040598e4a435c83c8ecb21aa18ec307865b112a21e413d805911da3cf407390151f3e085c21b4059a1ae4354307907904ea426cbf180590d0652c417e84af055909ee4e78117209a3b6413082c0845714540758f891f723eec13d822a8a2b0ad474e4499842200a4249c0091739116e807800321610c8e80a8f9f00064342117c13b04220d4c361802f0ee208bc83c8ebd211e03ac0768f8f1e420c76a5b948d211a21cc24284f3174908be4ab822f04030aac15982012162452447680ed1ea90806207927904020aba117c29d21aa08bc318882b21b508be361808d04a61ccc2078da31c0a3e7a10dc429042f52c460441c79b461f7a09dc6d3005f1b3c108802f20f2085c09d81c70422086a10bd093212241e44e7879f20721a643dd87d9095e1e520e3c211053a00a400482cf04221dc2017c6cf005e088c10881c7027708440148009053a0b3c422843707c210fc05580491a621e34117828d01d6228c0de8123025604ec08181870f7a1efc071887f11e25024582413ba36604ec09b864b004e03040efc4e90119071e0148009053a0b3c33a8ecb21b20b2c86881df05964344014843f0926071c79e41dfae4e103c51841c781ce02cc0588f9f034a3024a8b84e92d8a38ec5d48b01175a45745cf402f8422088c0148009053a0b3c017843f086e071c10b80eb03bd085e4e787d109d230220efc2b71f79071e4e78117013a208410b81c7018100be76590d7209a186c08b89cf0052002486381df008e00bc1a7831d16fd0b3e4ae970f0a8d088e1088222845f34c41468822838f0ad40e38e9c84471dc410dc437043600a210fc4af087e10dc4e78699098a13a42de8c090c3d086e5e18bbf0ac216cc3b99241178a21f4a97840f01c62e3c9d48b06842f3adc3c58ee283bf027406080bf095e09843e4868122864362017c02f001e011c7ee814f0646077c3ea87db08b6203486183a10db65e3a109c77319b108461088213042e3af40218de71bca41e4848829d210a08c484786271a0a3004130830904361c9433a808b010e20a4091801b0e6e492c24c90950cfe185c34e889f115a20bc37786d710be0ce4840421b8422084c10b8ebd210a41e4118908f043637946f3862700860b9c21f849f01160594343421b8f3a41e210bc213045e41e2109c211059e088c109821f0436085c021843f1c8e392487e8c010cea022c414812302c21cdc09584991fce440c28690fa843f388c7128213008610fc863821f21aa300433a808b1052048c0b0873702561264a454223859e084410986d90446085c13a846f056a3eb2167c2110cb2084c36c82cf0436085c87e80430cea021c02d8f4b01d23eb2167c27504260a7428a8e231c4a010c3138675010e20a400d805b0e321c549258f9f0d26105416746d98cb2084410986d90436085c87e8d310cea0a34a3882ae8db314546988675051a51c4bf146c180e6327232cc21104261b0410d821721fa010c3138d051802127c048808b010e4c140308e470cb2408a360c213044714547118e250086189c24f808b010e4c14030821d8cb24052109c2130432209a109cecb043a431a108c21120f240e41119084842308443c7904c8423084c10890c68d2b1c5471485d68cc718c439e46158ade15e43d74247810a) (ReplayFast.packedGroup 6 0xf402a8095086e001c11c8067087e085c029400780ce00f400e8055012a10dc21f82170472083c18e803b2c161d9c01484af0982028c6f182250de2001c3b04029807a007402a8095087e00ecb0581bd029610dc033876706a2012418e80ab042e08e41078029001203140608261011e38ec05185ed044a1bc43b083a9066203ac4038811031a3eec7cc87e710ee1ef43df96f90cbe038c43f93f505e62da2051cf9f21aa431c069873116d900ee02a831d00ce00f400e8095086e00ec21f82170472083c327820d005e21cc13084af0982378c05682fd044a1bc40034095803a00ec3278095123209d204ac067003a00ec327820910e61314274802f002e0054103805502a2012401e843f2a5e582c3b386c9030617d40fb809106a6457c1198e2280cf015400e803b0c9e08ec48c827500aa007411d8d310f1a024401d803d087e10dc40e8c05081a102c1b5836906c606f403391b32aee4b0a033c64306a615ec16f8e2313c901564ab803b803a1b4c02a803b0476560201dc01d0da6015401d820100aa1b4c00e823b04ea34c43c680910c4e07443248d4f007a10fc21b80cf1a56019c439960b06d60d8c4f284f3037a15f433e4055822e00f400e8055087e10dc04a809d834a10c204ac9cf022e34e41078095139e1b4c13080a2812b1b4c10789cf013a031202ac6d3003a56044e7803d019e34ac033802f10e609842798055087e1c64b0581bd0afa0254051c0bb043e0b2a04ac43303fe388a02ac11729d6539201ec055007a1b0c00e864f0052002404a8da3034e082c102820c812b015401e86c3011a025400e864f005200240e8811704ea08e40248ecf034e082c1068015005e21cc08284f3097a1314922825311aa14e40cf81c6807b02540518055003a00f46d18005039208e4100c31d00a507261f589ce807b025405180550052002400e811704ea08e40558ecf000a4df40e381c525b200fca7e93c910e60fa40818345141a13a43b281870f7a1efc428887f007a0bcc0348ca6812b007402a864f00520024a8080950d86081c10581a7838223d204ac01d00aa5404327809507a2014a04ac01d00aa193c04a8e01041213a443940c7a1a6121486a4095803a0154a80864f07a2082443980950159028e36780558da6015400e89cf0476560401d8052813b1e2405d40558146027400e86d300aa0c7406381a703925a0c88641c9803a1b4c0d380a3063a015433780c700ee074408f950d04a6565c91d87690a7a15349328a110d2e21cc79184c5300e071a0d3c0c7003a1b4c02a9581038e07041058d2a818f1b4c3c186d3003a031c04a8873019d025627980950a8d031eac080bb80aa3b2c3f78ee2815b1d8476540a38da6007408b823b0092189c05180ad011a13a43a440ad8c92074492282c12b2e21cc2a540a38da6045c00e823b00aa1924067918710e613cc2a3876500e6091204ac0730ec9015e021805f07365bec043404ba9f61d0a01fd2d91a4e0832017c00b2f210076017801d20f2012c01f824900ae09d404a8f2080af015c121404b803a41e402582751e4203a47c780ed1d7a401c22b8003034e424a025c04b007e028c157404b859e00fe01f8677005d00fe00e9079007e012c13a8f21015a02562378094815b0074017804b049241e479089cf047e03b475e4057863a080404c8938809700fc01780570096090c051c31d0559012e00e9079005e08fc08b846f1f1e1b3c3d3804a80af00bc124802f0482007483c831d20ea1b3c1589092807f007483c802f00ae00fc13a89cf1e4208fc3698457012b03a47c7403f803a424483c8029001200bc01f908f055e0c7484290750e6209a403c81e3200e306c0e2963b1faa0c9c18790950676420201fc01d005e015c11f879f00f2045c04e803f21220304367821c80af00bc124801d1d7a41e402b80ed1e41015e017866f053a08bc120402b8d42178c351401d844600bc00e80bb139e09d414e80c7008608fc39e8631087e1d9c21b86ff0da61a4c412841d03660814042401d805602ec13a802f0da602b401580a3095e02ec3698223005200bc107801d012a0ad200ec275041e435c86390d51f3e18ec398860f00ae196c44987e1263a0d441aa90c32286007482e8c0705fd031e01582ce814702ec13a802b0da600bc05180ad88ae0922051c02b0176273c014802f041e092482b80a3056a02cc04ac0e901623ee47dd8fad0c761cc430780948147083c86b90c721aa3cf4869863b0e62183c2589789012b196c44a88790d45014e21482c48057088c21b843f012a302427480bb04ea02540518223139e00bc21f8437034a036c0298f53047e00a401586cf108900ae33c89cf22fa08fc0e4820f21ae3b2c79e90d3054a00ac22086190d9e436431e8681015a02c403c869f180e226c3f0877f0be2356c36a82ed06a20c0c8614095812a02ec01789cf047e10a204acf9f0d9e025205dc211005e0c8c12180bb051a26da05dc223005e08441918243018e0e1405d893904010e165f48200864700fc111802f041e08fc08b809d08de51f405f82610d9e1f74165d0d7209a436434085e0842300bc124821105960c7604e828d28490b2e367827b056e0ace15590b884f7426c16190d88457157c44140c7818e52d410042238446273c13a829d005e08ac36986930566115c165937d0c62))) (q (ReplayFast.packedGroup 6 0xfc134c4ef15dd090627a825d023e107c1de8a5909ee32f4038824102f6320a12ec4f515d509260b0970283ef02cc3de8849030e5684baf411f813607dc27a83bd023e46ac0da8adb0492329208fc4f7013607dc27a83bd15b6329408f8249969e5f042778caa823f13d41e5801d09de032c035811e83ef026c0fb8c75148a13d46518ad9016613dc64d88b900e2001c522856709ea328c56c85b9077a0f642778ca926de47e41a195a2848b105c424975e8483001c0d4810b11821cb497441f7813632e463b84f709de07dc0b28222847f13bc111423580d24d8c436423388e215942e481350e1e16249a4422f8aca0354bab42298012291a112caf9001232da111caef001232aa10fcb4f00122a1210ec80915e5086e61283df185d085e63e8c9107be3222108c5df095508169148bd083ef32746658775198d0776b06875d2c79027e3818a212876027c0888fec838f293c53089ef146e01e4ba0892114561ef43909168813329cc51b8a6100f227bc04c817b016258f494041c3964a55e402e41a782ea04c4056419b836e04ac0cd870302520574612419b8216107c1de83d50c1a02c40c387bd01c654d45aa40958e0604a404a4183870604cc1f197f082cb1c3444e415f995632744708c4e82ab00245658ae313c62bbc038839d07ca0b8406b87a2817704cc05d409b8012026a08fccb1193a32ac5568ca4822f1d2c1db40c996ce2d545ad8b610ab602d401f40c7816631c205dc55d02165c640c340b98aba042c0aa40ad8aba5eb4085971881472d2c0048a82813f55e4510837f1455027655c8af906fe2b0204cca37080227ba04acab902ba278a047cc9d0626329203bc3bd0206076202fc14b01623c1c26a8fc680bb04c40ba85b7021648c492e4059821643c492e40578e1e4c1a02ac2fb06e1012e19a8370803b06d400e403f8b6a5e8201dc07115c500a60bd8c76803b15dc9d040079012135a001c099003a001c01f8003005200ec02e80b88077461c3288063019e2edca8080430096556c697800500ee015a014d187176e018c21f93fb00aa194432985f31a86010c5e0839b2ab6549c173816500b20244445847a8007026400e803f2a02018c0e8803b230e2edc06785f30c02000c11487710a8e16ac480956f01f1000e04c801d007e540403180cf230e18042f98bb70076074400380ad00be027c48083e100521dc496c800311b6028c22d405f8132007401f8063019e07dc01dc099003a10fc21b803b0132007401f843f2a02018c067809d181200a407c84e909da45f402f8095174901262d891a4807f026400e8007007e08e48b880f92dc213a4a5a403f807e026400e806303a2001c024808f22e203e4ab7948d000a39443618727041a17cca5c803b201e4054051c2b12061023e0248099003a018c051808f2add028e024801d0172001a04ac095018e03b47ac4095818e1214427408fac164432024c01d000e0124003862d007e026400e806303a202540028e51011e094c36681a50336177c2fe80a2812b001c04c801d015a08ec01f843f086e302436684ed09d245f402f809521aa431c0638731198d028eacb820c807f026400e80630cee028c11c803f019215e424d8007013200740518239017345c407c40a3814619dc04c801d00c6001c12580ad019218540e380b9009202ea064c519075d02ee33b8099003a018c01f80a30386023a05cd35f01320074031803f1a9a1d9416380c7065201c452340ad851e2f9a051c67701320074031843f007e10dc0d281bc812b02b407682b11e55017e7658ec305623b8a02ac43708de10fc01d80f8803b084404c805507a20a543278653003a017c002806700ee5a0cb7889712de5017e04c821100aa020200ec099042201541e8864f00be033c14a80072c2202041a9806705be045c00e408187a2194402f80cf007e175a02ac2110132001c0e3811f00aa02040028067012a3a5c2688216812b001c12e868d00ee173c11e811f0472083c02f81d12d9e0c7c4be86370ca61944129819b09b6098435684f90902127424b85530172068c0c18f3c8103071c00382050422026421b823901f20324003843f083e015411e81c72a82098404083512c16028c10d81bd02c202ec15e80951f1222f47d640bb9f7a03a47ae40818d5a08e411e820f2d9e18dc32980bb0102057c0b284f90b9a138c2cf91c881771a3413081a70902125c05c90d921aa4134a798f3c8173086c48586130cba22543eb80b903ba087202ac1c7023e084404c8007047208f402f80bb01f20154916803c8177017c11e803f03a21a3405d81a7834e097a0ffc5f303fd0846003821100a508760748f8884373d640748fb8842f1aac353819b83a2177c0cd40bb81761fda01ed3b7007908460e3820584ba019a100c493153107fe2fe86b083ef00a42a341c980121fe204cc099038f1b3400340b99e2a07747ab40998132001c8b880b8822f0a3c3168116834f0054a154183862e405208bc1f5001a056a082d4fd010b362c042404b8086012a056c8371eb9026605680990566424a075cefd1eae14347af409985620a12024c049053602649b040bb8c525bfa056c27b20f1025610d82bd116d023e1e6901480cf0aec19e40558c921944693803d9b16126a01dc063034a55ba014c23321aa431c11a8eca803b1e4c8264007803a) (q (ReplayFast.packedGroup 6 0x1c414940ff80b22a1207dc4f7012a2b8c02c8a8501f615d407f8ab904d20814499871906fa2b0207fc09500022b8c2b384f515d60f543ab8079025602d413d40fb800206e44f140bb82ea109a02cc4ef000206dc07d8059017646ac539818f033503ee05d8afc80b3000404a83bd017603ec0db916b0b3648442d691ab02562bf463681330216157405985a3030e016466587c1070e21845e285130cf64bca07dc96d017702ec1de82af09ee00040db809522d6166c90891ab025616b427a84ef0336055c05980ff14c2293c07d8a2081ff02cc085855d0b46061c6128c5501fe1f020abc5c709fa333c62c8c29197a29642388711026604441be85592492055a0c0c0b103010abe0c780ba851f20643e28920831f00041ea8079016213d406281b7030102ee00080bb012a06dc8d584ef033613dc8b5859b242204ac27a85c709fa278caeb8ae315822bbc2ae813300e21c4455440bb89ea00040db80bb07aa031403c80b503030b6c78240bb89ee025400081b722d6166c90884f515ba2aec5628711031e02ec09989dc817706dc8d5812b0ab2171c27e84ef15ca11c49ed968c80030a3c0048cb907b20a3c00080bb030213d41de82ad055e05d40048545189d0abe0048b4e830302540c0818e818f2e741c38c4e8177000427a828f0a36002404a875709ee02ec51d8a41147a11342ac80b3055e4df437193e1018d0abe51d8a3d1482156422689f500e647e4063c4ef147d02ee3ab8009196213d405d86e31d2a219c3e3810b00120ef4460818702f6031a05dc4f5077a4df400482d902160ab42d18009189202cc05d42ad80123292000c0950aea1c643a1873f066e0d0c000813d25e20a961b9823d077d000604a828f000213d438c85750e7e0cdc37187430cae5cc400485cb259a481c4e985950b2e0a9447388e913d6290451e8a3b175e05d4384848710ba28fc07186bd0a9e2792152d7310aea1c641de873f0dc600246588009283e2d3a000c0950e3215d439f8343066e0a3c00484f50e3205141b985750e7e1b8c3a186572e62172c90389d301162794067887309de000416c8ba1147628f42438a3e800333dc0008d0c82b30e1c03a967f283a056214ec7ff107d0a3e57e828f04ba025456d89e3053a2a1413483f50aea03540ee879b09ee2b8c23893972b5a2a6409a851915810a761e5926709ee13bc06585bb031e2b8c5778af3155a01ac4fd4181803a0604236429b8dc6121a14ac567063657aa149c1dd107a57aa147c25d012a0f643ab8af309ee09a4571807101ae2ab2146c4f715c509163a58aca831f0f2c250801d00b60d0c9be894683030d0c24f873c82bb21248a6411f82521c0c0ae4099889a042c27091572765025627a83bd023e025487f91ab036e06040c78099048329c45b68cf319aa30e464885b92209063e0c0811f012a46ac0db90ff09ea0ef404c818e842f13bc618418f842e02cc0c78b2513de0e5ca3b80710701085e52c8c2916b614d42b48109072e5eda0c7d7c109de30bc3198a60813313d408f809523560f5406285bb0a5e060421a81b70ad643fc1de80790162063c29a85b909ee13bc04c82412f82085c2008ce2848316e45b08b4316de07dc0bd874b0eba38820c7c93b0c5e57a43c0418195f2047c04a8181235606dc87f89e3150a2bf455c839702622b2c5fe87cd249a13dc92f8ae28303047c04a91ab086a06dc2dd84f507aa14bc27a8aeb018a2a1457e8acb00f2100405a8f4d0c5e24ec39682931ec9025604a811f09ea0ef457c81a9025609042bb8cf3139633544e680b3048a30e4088828d16da06046488c6b02f6063c96b428d81665f040ba93e90b22337a122c4f519aa02cc1de83d51922031403c824506ba2db2122c3cb2d8214b2120c11f012a2be409584f503520ef4122812b14e2335461c810b0aba02cc0c385a30f82331c9268861270a3a5463582412e8606dc205920f0ae5090608585a3198e5f04120424589fa047c27a83d514e233cc66a8c9100f225943a5817b11721ef46638417048313ac66f419b879604e428294ec812b066c1de8245023e02540958241050a0f2c09c94ed09de1412142c0b30ab613dc27782852f825ab46174285ae8617ec9f08b60848b047c04a819b048209141ea807909ea03141de84ef050a338cbe08b6e848b047c04a819b048213dc27a81b909b20f5403c80c5016604acb6e85ad09de0912142c3d507961284b608343067e09b43688bca848b13f4785844d2b3a32fc3a5817b0a222592120c4f519b213d464184f709de32f40b28cce8337047c04a812b2dba16b427a8aeb03362ae437484f709de2b8caeb8aef2b7a128c243959310c6195c359884d07321b4a0cdc4f515d606e4095855b07aa031403c80b509ee13bcaeb84d915de3d3c39693e0812b090404a80b310120ef40cd8129048a2024b568a20848b02cc1de810b030e5ab42d187c1184a493443094311d2a2dfc395872d0cf23faa0cdc245033629ca122c4f5012a202427e82410352066c51b874b02f613dc527844d048a110a0cdc11f07aa01e427a8095018a09040598809077a042c0c387c110c23a54396805f077a025440482410166042c0c387c110c23a54396805d0e564934a1885a3023e06dc0cd8b070cf23d4204ac11f0256090408f80950ab60f544f18079016a13dc13dcae300e2) (ReplayFast.packedGroup 6 0xef400e817f00c1007601f8009009a2f8c027801d043d013e03084ef007e00241de804f000e13dcbda80bb147e28ec0fb885100a102ee000803f09de13dc22392270012088c06b815e809f00fc0048a4700c2087c01f8009009a2f8c027803f001231dc0bd810f189d007602784f7003902660e5966280cb0a14095404d809a10ea02cc14b0a16047a026c00109de01940c780c90256026402685752e2201640ab92bd0cae19d40dc88eb053623ca026c03f0176013403284ef077a053205dc0990002063c8b780bb00b2055c0dc88d6817701340c7800122de2db204cc04d031e00fc064812b00ca00041de8099283e03bc37191b909ee331a04cc18f019204ac000916f00ca13bc04c85752e22055c95e86570cea24f414d8944813301340c7803f019204ac000916f00ca0ef419884f701322d4a026c18f007e03240958065016e098400084f5077a13dc02680bb032606e4062800109de45bc07080d31dcd064e8b784ef0b7209840e340bb825601348b780b704c227bc0dc84d9018a17ec785404d8b7213bc085804d01de02ec06c8cbe819303240c7404da2de13bc285814b0e4a01320c7c26107b505fe27797c10445043e099838b09f503ee0ba84ef283e1b8cbd687bd2372038c39a8ccc8193000413084f5235615ac2dd852f018a10d407d4065800213bc046803f09ea0ef4030916f16b626e4641815719aa03240878a5900ca46ac37e843504a5055e00084ef011a1fa2087c06109ea320c000916f16b6098401f83bd0192296403285bb0a5e13dc71880c508ea18945e5406580ca04aa064c4ef199e45bc5ad81b909ee577c65e80d304663162032c3fd2cc5018601f800909ea329201fc00100c200fc01685ef15f1018601f800100c2019455c810f1595019601693231581018601f83d880b711342ac847107e501364f78b5516da01c4064403f80ca46ac01f819304ba13d427784f7009a135c56d83d5018a016c26c80d301c22b8c2268ef1016a01e2026c06500b213dc277803f083e016c93d80610099016e032805909ee13bc02d803e80b3016400041558bce584207fd05d0889025616e8a9880cb0004277808d007e097427b80d300ca15d4b8891d525de19dc48b891f123a241c0398aac80cb00fc27784f700ca025207dc0fb0eda11140eb87510d6209b207dc6cd20ba09b204ac03f09de13dc12e8acb15de2b8c56d817d025901862cc85950aee000427785cb0e4204f4acb8dc32cfa1afc23f837300c20cd49d540658372016e57c8aef15c60f7c4f1404d95b62be45778ae3045e2b0201fc03f0002013402cc71522d65c442cc84ac809b00fc542800122de0f6cbbf84f7003a013456d401d800213bc04684f50796499c00e974500b61664a5a845501be5bcc0f1897d03aa0a8a026c4f709de0ef40aa8af8807f000402c803f00ca29ec482890300990196000857522de245448992ee807f000402c8575007e06d4032841f00025c442ba83bd09de19dc33a808d12b64bbc4698917121a060c48840658aea257c000406381ae0e2c9a187b10f6e1ffc42887a100ae51ec15b80f4809f0004277808d0c12471c393820b03a2193c03185c1230e1d3ca4681e3009d01665428af9036a00041de916f15b613bc27b8154807f241448192ee800303ec27a8001007e05fc07f806519b246ac095805902ea11ac61d405980b200fc5b7406581f605fc00091ab025603fc032844d090202cc149406580020f5407f84f501f605fc8d581a9012a04ac01f805916ba055c6428bf514b6248403287bd280a316a0bfc0fb007e016404a800109ea0ef407f817f037233640c797c1033613bc531419b816616e40ba818d0f824934be081310572042410b418f816606e42ba89f1164e01c4a3b837d07262cd428c8b0882ff03fc2408001086a06e407d803f00b2025420f84f5077a0f543ab80c50c1a04ac32080b102fe113422c8f61021627c451c97c102ea0fe413d417f81fe00040dc818f01f503fe07d803f00b20ef407f84f716ae5f042778cc081f700fc57e40ef82ea03ba01fc0fb09ee025400083bd033602cc0ce8205235613bc095844d02fe00fc0ba97c10a8a4fa41498c0d2776286a01fc3bd01f6066c0ce8001040a46ac095817f089a156427780b309ee01642d1810302220a4c4f38b1f02ce01ac01f4293a356025400084f507aa190421c427ba59e1f0443085750e121b8c92c84ef1449081607d827b02ea066c1de820484f700040dc805913de000421a81b9033a03ec0cd80b309ee016404a857509ea0ef4038817f02561d5c37b867109de3a34744875d1d1e1b3c3a1871904f62c7c1be8b2c84f75db40fb419d833603ec1de819d02ea08169678dd50f79067627b805916a9066e07d80ff000202540cd91ab0256055c2ac84f5040a05d42778ccf14b206749dd8c58840b13d402c8b5a8337000427a81b914b2000404a80ff033604ac277875701f6016427a8ccf16b61fc4614419b800206e407d818f89ea29640abc05909ea0ef403881a716b503fe27b84f5197903ee07f8001012a03ec8d5812b09ee016427a815709de13f42e38ae313c62a145778559277611c49f18ac1126221520abc4ef13ba2b7453f8ae52776156406a847115761c4409a8407033a5a042c6934081ff03fc27a800109ee03ec8d5812b0aba13bc57195d715de))))) (q (q (q (ReplayFast.packedGroup 6 0x12e3928051013200043928051009632d203bc6090e4e082c4808ecf1b460282032c1fb0a1d012e3bc872500a22b6c2d98c770002012c10f8065301e313c0e083a700ee49d464e40658e4a014463b804b043e2b6c2d988ab148d012e392805115b6019403c8c7702f616cc4d289a9077a032409c808f189e1044304872123ba012c19b8333018a32c45338ca500f632744528ddd10fa02ac393820b0d5a204ca8084110e42460c8ee82fb02720b9412582a3077201fc3a388bb1b464dca03dc7210272173c2bd95b100f60bdc10485a10c9e4dca047c0c902721c94028806518ee0ef40478cb1281201e456d817b14ce32941fb870f027216cc2b0887d10fe22043ff881310a21efc420818b031a040c05580b7173a0e240fe835f0a6213cc64e86c12c3102de3568adb02f6078c9d38c9d09d20a8c111824d14a9023e56d85b30ac202dc4529615011d02de0908adb18ee05ec1de887f11021efc42092cf194a158405b963281931c940288adb18ee05ec2d98001077a291c0e2977f189e04cc1c58a650152327410e8313194a4b3c8a896e2818b1044b3a87210272173c281857110760bdc24782030822477417d87210272173c281857106ee370cb3e84dd26e502f604f8cb48177000465a40b78ae216fc8e6851d193a112c2389628815349749178318813f002457b40998012017a032c051031d017e000894a809f0484027405187aa01e402680511396273402f96cb16d9017e028805f18d62be4648800119da16cc04c405f80a200046768af900ca0132028c04d00a22b2c493892b2d962a1402f8ac107f20ef49cc87cb0f9e49b43f6824f05b6034c16883b106aa600202fc17d2c221acc1694051809a014403285b3077a018402f8c45168602c409a8175031a1ef43df80e310fe4fac4528c8909da31f202fc5610b66017a04cd3990f961efc490406587aa0ef42068da92cea4c8cb088e97066e0ccc17d80610b321acc36184b90a3e04ac0328b430c0e3222032c17b013209b403286a914ce2d6a04cc0ab1bb901961fe893a80a301341ea8001138e2724b658b6b0002323c0288c6727321f2c3df926d1242160c46e40518002323c20680ff049e0b6c0284061881e5b0a026c3d500f2013403289e315f224ac542840f124e094c2fb8acb07aa03fc12782db00c242645608731073e1c8485082e51531019602689e3009a00041de8af7159605f4127953307fa1f2c071926d10fa0edc2c1931880c30e2c1fb90ae80a30ff484e404d87aa01e40288a7100a201342dc800114de28dc2b090ab12c90146000805119da24d46484051809a02dc1de80612dc624d443f8889133626643df87a5259e061c0ba810302162d0c095840f04a61bf402882db01ee31f2030c0b707aa12bc0628001138e272403280612ffe319c1c58f0680c3018409586fd1e1e1cb478340618002323c0bd806080cb00041ea8435191e03fc296406180020ef4085812711823314396872b0cda3d42026c3d5009a01e2028c56d08b901360268a7100a216cc2b08a3700bf42ac4904051800229ba027c5bf2b990136026804f00c2014403285b301620ef418980bd0216061c3df887f263101462d980b1077a017c02882f300e224d443f88890f7e1e940c680f102ea032c7538b4280bf02c41ea83bd062602f408581870f82218474a872d00bd018600083bd086a06f4279806100cb0194179807111121e94ba74065926a31ea030c5b3016201441798071126a21fc44088890f7e49343d2817328be05146224051926a31f2027c04d126a320a026c001009a33b40278001191e271c4e4817b00c23314038806501325ffc633838b00a102662df84e90dfa117c66e923707be51ac5b5406580020ef409581a7015a2dac099977f18cd01860008c8f02f60ef4189812b0b6e042cbd681d90f822dac926977f271a319a028c2db2025013e000843501620ef464789c71392094c2798cc500e2013c2d685b702561bf422f852305b6040c376404f80e224843e187a12e9d01360008cd2807f293c1458c54803b16644594001807e000427a83bd09de0074027916f0176013487f812b09ee01441bc80e10e065d0c05486b70892119c7e14051809a013c27b803f21fe04ac00080bb003a00b4991916f09de13d41de805100ca05d42ad94c102ea309c6058c21026a1c3c06c94a903290146027803f009a43fc09584f5000213bc00e916f09ee156c212805100c24a8c431884d03520ef405986650b1a05ec33984b480c32c7c375947280a3013c01f804d21fe04ac000801d005a4c8c8b784f5163a2cac3fe8b3a809b02ec000801d005a013c991804d09de023427a85cb00a200fc00e8129009e04ac03080bb000200b4991916f09de0ef404f80a901325f0452f40a99646044405440bb803a1dac00040a981c21c0cba184491ee1027e027803f025613d40d48061000200748b783bd16b603ec50c811103b228ca030c001007e0074016804f26460134277808d09ea172c1de872500c201468d5856b0b760142030c02d264645bc277812b0e4a04a4030809f23e6070a030c0e10e4a1c0c094842500c227b44f381111ee10186392810b00b20f0c7f6405189ee0fb437b87a9086a094c2f985f70312089c054824b01fa081cac781f0809f0f6400ec04d17b600fc004801d134a055a00ec225007e) (ReplayFast.packedGroup 6 0x2bf42d98286807f00a4017803f00ef32e4025c00915f900fe017802907aa324c03c8afd0b6624843df887f007e0c44679403f805200bc57e85b319260f5403c89210f7e21fc4528ccb0cea15e490289350e7a15445398343036605aa017c77700ee00bc014800100962b6c5a78419000a048c01f8cb1189e155c956404b80520f5403c804b017616cc3b98c91050e2db2025c3d500f200bc1de804b02464e2c09585af00f609145658a8504c62b0203dc07b168609bc622407780ee023c04c802f027206cc551812b0b5e0f5403c80290e9602b405d408f8ee6089203bc02f011e01dc63b408f811e00bc2be8029013e01e41ea8c4f082a0ffc81582f5040e41ec5ce409f805e09841ed81b3013d023e047802f8eee00ba055c77318d502663b98c90805f00bc04c8a4715b616cc2b18029000200145238c4f0266033c33b937d0dc61bec1a080ab1961033e6278133173a031cb3f8159100a32743dc867524ba2a6c39e409987aa01e4014800101322d443a580bb0b6602b205dc001114102661ea80790152158c04c8acb188a199c5cb937d0dc61bec05bc9f9025502661ea80790152158c05b8ac107f6093c16d866715324df433b8099068210d4454909d2a821b4a05bc3d500f20ef42d9817b065e572a054ca371456278c3a588dd0b660a3a03fc77314e100be0178773044a2be41ea85b3192201e403dc74b015900be017807907aa291c03d9731196101ee63b8adb077a0cbc03f402f877a00bc05b8a4715b62d3c0ba807b081202a205bc0bb2e6204ac017871900520ef406783e1016e0dc419b937d05ae17a2067c0cf0e96093c0778a8513de252403f40ef8e9605f408b881924da478446193f7032e0af42a440bbae6204ac01783bd01760f8421a8099049e033e5658b432cc628da04cc261201a02641a0937d1a81032608c8aca817700bc0008324816f14fc0a392970a3240ac19b820906d900be1308719028a0f6c205972106ea0cdc199937d0e7a033c00a802f04ae1b44136408f8272023a056c28f2edd02a68eb92e48097012c23140a188e6129a04fc261013e028433b86751a0a5bcc8c882611dae056c13c40558e3a0152050d4fd0e7a0d0c9df409f8afa4e9468a81668133098480695410dc9023e01a92d90e320d0c19b82a5236501de496813903660f5403c8acb0dba0602025c435007f00d419b8634805300fc000809f005100fe02587150052107c000803f00ee15f4b388099258648141a186ae80ef00a4004804b007e278c5658a8502fa04c41f391d500bf36d457940518cee02ea01fc04b00a21c5401f807680a300a40048acb000200a420f81c50012278c028977f158101460258715005200241de82e103064814571404b8052002420f805e8053023c02880291aee0d041a1924707aa0264518912d01421c5490293b71c5215f49e8905b086a01e40258d4c811f023c0149671000215f438a920525860d0c03b86af01330044009912c80ef1c5490296710afa04e44da816d225a0064008808680bb3f7c870850d21cd01362ab8b2880971b2c136403f86864b0a014c099005201340568a31007e028c206833702a900fe014804d015a475409580010e2a4814a208099007e02a402589d913d24ab4511404ba3aa04ac1de805c807f00a402680ad07aa02640008079009629bc025804d0e2a48148ea812b00020ef45df8af7007e2daa025c04b009a28c41ea80a111fa27f498984351405012e02683d501421c5490291d502560ef40258077007e2b041c3824f05ae4262056c3d50142475438a9469081e16a46a686c3011a4c4c0e7974520b63a9c0d8860d0a7e09b4365883280bb2e5c5658c4500ba2d0a054c001077a2e5451a8c41158e017459f403f82fa04c401f8075015901de54c828b171d012e1de8b33160e2a14099838702f602a2014c099009600041de802900ee32cc4cf89a11486287cb9880b70dc6032465640a38e42287c94b94cc80ef00a4390809900960ef403b8c75240a5cc405b8ac3145e2e4c59b8c7301de31ba03bc0290132012c1de83db01ee32dc4d489a515b601dcb9880a281ef000452288e911ce27d407b92ef00ee0d0439c81bf2031028e05192d281ef5cc452940a390fa21fc07187bf00fe54cc05140f18d66181a077c075034d02de05b8608818b140c2b782f6816f1c9ca80820a805300040148cb48143417425f4029948e023c04c83bd018e313c56d813323aa32c401480a880bb0e1c02e40998132028402680b7081a1c8439e8743066e556205bc0ef0143028404780b701774df4c0888330de61be451884b9017502de04780a10132467491340a18cee023a04cc001077a0264050804d23aa04ac077873d0dc60d0405b80c5129a248ca0f88f8818b0134077873d06821be437983d500f212e4b6786d31a9a12fc06240ef8cee0132064cb4d283e2b5a05dc2112759028605d809981320f5402680790e2a362c33b937d30221bcc37c8341014212e4b679313097e1b4c062c5fd086a1ac42638ed6816f1c543a1853f28d2103c2d48d4d032206c204cc099011e47546398a2f187a04cc33b937d0dc60d042d78ac30157092c085806b263d028600d8601002608341234099811e291c8ea937d0dc62b6c1de817b118232c2047c04b196d01fe0bd831880f705d423b83192ba6040c65896431949)) (q (ReplayFast.packedGroup 6 0x5cc02581b30ba604941e3843d07c202ac02c85b30afa47a449683012056040cb4c8dbd0f7a1efc409887f05e602dc17583b12006404205bc92d23d206cc2e989911326315c05b86750bd640645c84173824a016402581b3027216cc0b9808f23ee5f44081927d025505ce2e9804b036602ac09280590b6615f48f4892d2056040cb4c8dbd23ee1efc4c8842b10fe02dc17985eb171e315433a8214824b012c0d985d3015605ec02c85b3017625dc2be91e9125a40ac081843f2d3210f41de83e103161ef440988bf024a25ec60a80b725aa2dfa092c74b022e304c388875f05860ac480040ab9c5a02aa082c677302202da06fc5d316a102de09c81b322b647a421f81870cee4edc9be81272d9e1c4c1d986310f220a5c30587070da61a4428b86bd130902062ff862b03050166b5c804b8ba6016402580c880b3012c040840f0b0e00b40828563264651a43b6871b024a1b0c05b80590256037c5ec8c4519064e1492796e2824b1acc01693230ba61b0c60c8977185e00bc25c94bd00f20fc45bf40df901e1c6c2a8853d0b7e05cca4d827701fa04948df94a101be524c2d384ca82e714f438d91ae815701e4017c173005d023e0558c6c810304142b185b3010206740478bd90ef631120cec5d3016e2f64a2740b797b23242047c1090b660314903812b17b2067463e4081820a158c02580bb183230ec4bc89770e960ffc0408c130cce1c445bf867726fa023c05b815b25a624d443e8079117e22c491040b78dc602da040c04b020a102c0a280c5240e1c640958129184a0dd408580711d424e7c46c8080833703140954105946e066c025802d081e4c8c36f8587020a29c41788a2a833728dc08281a7033629cc1e3817b0b6628ac96b8819110a1f141798dbd259e293c08191cd14b1069e0cd9625018b051420585d10ade1c6428c80c506e9066e51b8105025605e60bd81110aae16cc9098dbd14b21efc43f84f305e6293a082c04b14410326004811f00061e5c063c3c718ed02eeb5e8c3881531c44202976080cb55a410385030175012e02580a90ba607140bc977f018e00242d98105044a08a42b0838b026631dc532819307ee13cc65296151d5a21f48e787710ffe01ac33c806500ad031e0bc80c723aa066a063c22902f2042c0648229021600242d98479018e064a0bcc5d3000a174c00481c5148e069c0d881792dc602cc43f866103863a54b1086fb26fa3c3c2a38873261601bc75841c38ba61b8c9be8c4f1d5a151a0d8c5d30012291c0d385b30362588437d937d0a8e20e462741b1834e174c2d980090216031c2798764818f01c4452939f11021b8c926937d018e054a0d3c5b30ba65cc490389bb0eca042c0cec071114a4e7c44086e310824934246873c83370024658419380123272082c009189d0326371939e815300240258be30052174c001807f80120f2463b404b809602a401488af0b6600fc03f8a7318da04cc01e8cf30716299466586791b4e01ac8e7407f807e02a402585b301920f8401e807f0ee63244635874b0e22064cb46875f020a337c15e84e909da335466396e300e22a520c9c563118e232442b88852dc622947138cd5198e139466f4105ad1a337c27484ed19aa331c038819a80ff012c054803f00fe00f60f180290cee0bd46d3807d0bfa1c5c082803d001a0a62064d3cb015300a445785d300f2071c03c804b005206c49be86e30df6064c09580c9273d012e02580a90b6606440ce93cb0816103c5e28c6d034e04cc7568a6519b213cc665419d94e623f447f840f04a5064601485f50b3901a63558dfc809702a40e5840b03a2158c0ce87730386158c0bd8191171e1c440348bab2dc6484c43e81030216012c45f812b03da07bcb46856f0df614845da84ed08d101a62798ba505e621f4428806909d22ed20c8c563032201bc33382df0336317c2748c5883a3072c20580a90b6627f403f8a2b05be07f40e88a590baa29840ea88a52812293c09581d78cea494a0eac8890f4a05dc2768a4e83a327f435684f3149e022c0398eb9103a34ac36941cba79602a20e3c02f192506c63b985d30361070e63586671785069e6368387178902a603c815f0152069c014840b081e31b45e28c93070e0b5c1e490c6834f103c53940a980f202a40af840b0052069a054c07902be102c05441b1805e32420d3c563032606766228667172d066eb7194c728fd064e2e9802e83231ae4a5e418fa6a2284208ac40f0c120454105418d8c164914b4286930d120a820c4c5710491061e334892e819f150c0674183805253620c0c02928a105fe0148a1280af0e2c02b40a78b76029a0b9c029087505be014957082cf00a4a974165800210fa0afc029086d056e38981e482af00a41a5415580520d3a0a6c0290691051e0148346824f00a41ee411f80520f6208cc02907ad043e014951e81ff00a40b740fb841e246a07bc029121d03be014835a819f14dc3a140bb8e2e1242056c0291cd1027e20282d4813315bc528408f9a364f5203dc02903da0d3c023829e809700a4081810b069e1bec095403f8052582a017c3c9000500a6000802f017a0004014802f19e2323c3a58af707aa01e41de83ff2ede20643e280b1054e24840c38cd30b6e040c0959643062633b46628165072100be014802f009600a4017803f16de32e41ea8c9300f2) (q (ReplayFast.packedGroup 6 0x15840878023034d043e09f804f0102174c025811901a6324451b81312739013e09f85d30096020408c85bf0a0600bc03c80910d5a05e42b08773022615c4027851f024214749e586f5239a043c1f08185032212e4b3084c11106301c09786868323139c636418582260204090810f239a174c0258119027e008c0bfc3a7030505e62798148827f174c0258081023200a42d9813f0afe2db45a186ad02ce15840bd8b3309e649041fb8b5510fa220440988510fca49340ce945f160e27bc27481e302422d840a382a108e2134c174824d0b160eea0a4c3a7198d04662df81192eaa1a920a0c5cf021e10343908dc30c464bc48c486532bda11fa08dc13d0e32496428c8463086a18d4aa691ad2a4e05b200cce1d005a1c5499193c7003102a609380a90309046662397310df6590c9be817f02b6046c18340238c4615c42818dc30ca6255402793868033223435f8715188e173c2df81190032008cb008149239a11fc0a04119911a15bc044949d2485044600b8358815302a400140818256020408883090aae012c2d98179032200b499181c3036204620e1c3092e86530c5a14191825602040bc8111009616cc06f81b10afd05e6095808102220c242d9819102f200b438a8587278e0f840d8882c82f306440ba812b010204442ab804b0b6605e40d88c9302c631149bf8675026a4bcc6d841b1878e07620bcc179032205d4040812b0aae16cc90380350e0a058a0bcc081061204a42e9804b037a04ac0888179083a3f2c9c58c93035f2f645394179832205d4040812b0b66481c0b18bd902f1064609580810222155c02585b3168605ec6de92130f7e2d6c43f88a509e62d52040c12b0096020460c8b2507fa596c1d381af185d05de1098cd4810305dc040812b0aae06440d3d2ad188906460408191025505de04085d302ee1034b0886b30c0e4f2c3618079005e32220bbc081025605dc06f8191a8664fd20c1ccc70ee6332a0bbc08102ea04ac2ab85b30ba6481c0b1802f00f24f2c1f0965b074e176465e84e9197d058e649913118f902060bb812b0aae012c2d9813f12a625440b18b330192060c5b68e2d0322502443f88810cc21f940c68b55010206761c482df03fa08da0c6c0910af656dc0c5cb070712061e16f8ab68307012c4a889532259058e0b1813d0ba600a4001812b009616cc2bf857d006a481c28c86e316aa2c1c45282df11124e7c3d289c482c710349e54081960e078c04080ef015a4914b1594d702c6058438d883482ef04ac2ab817702ae28840c192d2830b01e40178c1883072204926887f0f7e21f40718175021604c499e974b2ec505de0258157164904965b689ef024a2ccc09987b10e1e07f4aba41578052174c0258908827f012c2e98079005e2d0a092cb6d286227ba08cc5571832324462286e9026a100c6d841138096174c0de80aa810f28840438c3a820f00bc03c80c9883a4f2a05bc22b149d02be1158c5481530f3c03c409794564a1c609408f80962c9408989ee810f1004182404b80b200240258c76809b40ac17a404b809601642e980c900521e64001404b8ba60164064804d0ba6016402581390b6600240908123044a15840438193239a4e9c65287710166025a043c04d0096048c2e980590012021c0548e51005208942b88503027217442d982f310fe2204444884b10821e940578ca5016602dc0ab877103c6047404740b78d361a9c35584b724ca128c2a98cab08fa5b92057c123024200a42b8804f0b7e1ab491e96350a3a1bd43b884b903c61b4c34c82a88153012c02685d300b20324050c123000901362e98059009a032204fcd3d2c29021e08c96050005013602685610e4a01642e9817b009604e42d98009010e064c2798ca50166484c08193a70ee2025e2768cab01ae0b7c5f24087809a1c942e980590052000cb028009196215840bd804b05e621fc44086611082021c65288b524261c243b88103016d021e39280051ca200a435696350ee2078c04395511bf9021e35680290272078c09f81830c0637f2026c059009604e40048225009a19d49039205024a1cf462783e919722e743a584ed1956027c94580a8809b002402c8cb102f6012c09c85d103260bcc43f88810f7e19844208097055a0134941870902061b8c043409780b2174c014800303260bcc43e85b302f6170c27e8009009604e40928cb90e96207c43f87bf015e22044208661117e12bc04b8c4f0e220fec3af80a1020e040ca2186e326fa1cf45ce865709d201cc5f68caa820f174c0148003009604e42e891b3010e01ac37184df030a4e7a050c4cf2c65021e9be8086812f0bcc44088410aae012c2be80590012269c4d189a90e3200d496c8519175e1b8c32b8b9d0cfe4e7c0398107030a137c2458bed012e02820b9c1210df634ec3ad917d02a9055e16f8176809b0164004804d02f6012c09c857d02ae484c7b98c9d0206558c8d986e300d64c048f1415780b20ab209fc41100aa00a40f1814303220632092c423225902de371816e811f04fc15440878afa46cc0aa81570086021c00b83070a0e1c4c8bf4059809606cc196804b011e01642e980df0afa24b48159699016e30640d9899b188a41240828b96816f06cc014843e811f174c02581b30156016409c80b70e4a5af404782eb06fe1ff4095857125be5b7a05bc17319e6) (ReplayFast.packedGroup 6 0x2ac55a85710e0656bc8164183a89e103c59f406182ae22840308a8482af055c0bfc16502f32efc00c8a9882af05940ab4177803233b20abc157009f05dc00c804f18c905de0278abe82af055c00c8e2d02c605b616f901282c70e54ac341579c5a027616f809d202505466768151191d01a62fa81e700d102ee05d97dc82a35164633414982624acc89f8196828328a409a968701a6520a09fd4792d0d046e3738b6a822f1d2c08b411998824ae459f41178e2212ca088c56315822bf49158a84821f029c1b7410783fa015a049c0010125030600f8011039e074cab080c10d5a0a8207dc6d106dd03c65fe81312a71024e205809281bf323c6788c67186e53bc53740bb8f620fec388829c816f006445040afa89e3232054c40d1141027e450802d0dbe1db435f8ac1159603ec56582eb1571025e001808f991e0f1c61b4087991e0fdc633405585be034c75280551eed020606a823280ab5bc4ac1404f81a64b5416f8bb71eed01265608afd0cce278a017ca73149e08d45304019805e012c011804f00922c941e38b6d0ac200645ad817b013d01260ab8081024215c4025802f00922ccc0118b6d0ac2254c4a8801916b6013c281877316de173cb0a887f0f7e259403c818d0316078c0b781810dea005c0078137292e03fc99884a50b2622c2024c02f0096008c0b3857e805f013c00c802f009201542b085d91852516462c4049805e013c0bd801912ce01242b08773187633641e3809e809300bc4b3804f02f6008c00c8cd5187233cc1e38401259e1ef43df80e310fe4f9c2959614805f013c00c8049005e15842ec92ad18b100be2e9804f005e01e49e583e1009205ec01180190b6633546358135045653a4663866b151501260438081024215c402780230032174c02492f100d64fd41d387cf03061e8473d835305be51fc0bb4087809e008c00c85b3010e023c4b38097062229c461c904118d5025e2d9887d10fe038c3df9399012d023e02580bb2c4a0f1c0988fe5072e0902043c0a92bb2021c2b08029011d02a604387730ac200a40b38a730262023e21b83e11105021e027802314e2158c098808718d60fe44414087804629c40988563009e059c0878cf280ab013c0bd80230032335463580871871013e011804b168632442b081a7009e008c4b380de809f008c648856100962d0c0d3802302ce037a024c1210ae24bc409e85030b9e24dc390840d0c46462402a91c90412054473d81550dfa0502011c0810096008c8ea802d264601244a889531686142404740498102008c8ea802d275a1acc38a8019009628c49e380490a1248144ba89b8809316cc011808123aa00b499180490b0e0f84aec93e70f961efc04b80e310fa1f3440187150096174c1829241016e28842948d8b2e3a149a024c081004647542c383e1005a4c8c4cd8999188a04d4115861d18f9008e00c80810096008c5a18c93190601246228135080e08ac63e81d7062a3062024c04b00462d0c0ba80810ade16cc38c87430cea058a022d1ad22f204440b64023810200642e9817b0046012402781230152011466c8c3b18da021e1e38db927310116040856f2056056c200874b010e0f1c0228991131e22c4057867509da1b4c0788c5e815f1d2c200817b0b66045c057408792ee25e460988b1026a239411586b3184a19d4369404f8092008c0278087187629cc3738c6c810f57642d9840127ce1f2c3df926d012e4b5c186404f8046012c2e981068093008c0bd80810ade006402585d316b62dbc4a8895316661d2c1fd87110092048c180815b205602a459288b1078e4b5c1758815102e1acc42088030da6195c33a867716aa2c1c1bd927306ae430410c96a88093012c599808113de023c37d937d0e7a2c1c33a804916a9008e040856f0ba65cc40ad80870232008c61d83c70006481c02740238ba60204b988087023215bc38c87430cae056c20092070a32118c08d83c70046000a08dc5b3184a2dfc2af88a500e6220c342888082330204b989207023206bc61d41198b66100408c81310ff608ac61241198b661d2c200817b144202dc1e381178a5614cc920887d01c6204c45f8199022e0b243af40878102056cb98856f0096174c5929207078e000c5ec89ef009f118c011c43502365e4c31a40198046013c0438019023200b464885612646069a00cc087009e008c040804b023200b49d686b30c0e16fc2e7802d2fae1c5400c93c7132e142208cc087009e05d42d984f302c5044e0988870810f013c0118087022600b499181191872603c6094119810216cc0d88103239a0524a2c81188227021c02784f302fd021e0278023010216fc02580870b9e00b400c888d0e2a35dcbeb93c70d66022430389be810f174c01184f3010215bc0278087071e056c08983c70006046c08c85b327320114071874b10fa22946654119874e3152089c3a71849021e04383c70ba6012c0de85b3087a0f84b488290821f1004441404f80962d0c01180810b7e012c2d98b25078e013c2bf8b6d005a4c8c2b0808f16660fdc175837f248221f443f87ff10261efc1ab83b11b7a0aac08181cd2181013e011804b164a254c4a880810b6615bc2798b55114a21f443f8bd910261efc4f78dbd0a12040c5b7886509d24b5c2258b611666586c92b40238102012c2e98119027e013c4cc80df1922)))) (q (q (ReplayFast.packedGroup 6 0x30dc63389c9191e33c496b881923c244a40828b6a817702bc053802b12562b0457e8acb048a04141fd87111256249c54293990fa64edc33b88cb0f224882057c0a71142006461b8c6719da323c04b8cf101561ff41bf82eb25ae0fec40a81b3027204ac40b8571100605ac1ab854103d1029e01596710152029c19680ab815605445b540ab80320292054cab9003230da053c1b3014a00645b58151186d02965608af915722a14a2c8aca80f7535412f8b12808b078c0aa804529aa120caf3807b2afe301a020c155029a120c1b3836506c60104afb408583c6000427a84f706de1b44a9640179c5a06dc0dc8001086e078c0c0841d001e005c38a80851421027601587150c8d018605694d3031d01660008bfa80930514205837127de19dc062804926f9015696c8055086a18d41ba91ad047a4bc202ac13d279a479411e8be0809f103c0f54049a2f22c5c0079394808b0554080814c8057013c0158055153201240dc81b713fa2c1c098817501a6065403287d3178a232c5cb8059178613d427b804517562e9445c812a80b31c34b4684ef17690156015804f15322e3c0248001037206dc21b89fd160e0f8409993e70f9a493402a8bc309ea01145d5812b02162fca02ad45f09ee2e92024c02b02f1011627b84f500020304030810e8057013c024802b000206e40db8045086e0f8402a812b09ea016404e8b4316b622e41c0409d821600040ba94610e5259b43e586e30e5a1efca14928319a901664f78a5902ea034c16f980480ab000421b85cb0a0615ac2dd84f509ee13bc3d587b501f62652022c02b000210dc02781b7083a00ac000843707c2013c0db81b90b96012402280550256042c02c8b33070e061c2ba812480b35184b36889911ee188202ac0010b96140c2b584f709ea55a404580a701f60882022c04f0056000421b84ef181206dc0dc85cb146e28ac4f780d305be04fc0fe8d5d14e23e2c2ba956880570124027802b037a01640228055081610dc9e583bd018a04ac2db8a6f191e21bc61b4055808a0124027802b037a01642e88a6f18ce01bc1c3805519e20b7c0fe80a50ccd01564e489c7009e06f420792912fde022c0438ed4808b0124027802b037a0164022840b14de33b4647817b022a33c49e5969f011e04240f094311c761edc42184e919ba4a7c23040458092013c01581bd00b229bc6338ced00de1c3c9a187b10ffe01149e583e1020d01166478c67186e021c41f402b8092013c130841f029602741a8801900aa0684392857d006a4b64903902b0dc6195c02283090122538c3798dcb025622c43be8cc505be233c46680732696202c43c83a500564332022c019012e10d402240558092006402a804f036602bc6788b6b19da1c3416f80d327ea1f3c3e987a111965a3466e84ed281e331204ec055009e06cc0248019191e319c6788b6b27321f2c93692d7019230da02ac04f036601240328019146201542be80ab00060304977808e80ab00646338c8f19da04fc5b54049809e098420f80550e4a01242e98001037213dc04589e30efa01bc46682df10363b24765839307a501862ba902b1aae056c458404980c201540278049077a00a421a8ab9013a011490381bd13c6022c062806f072604ac094810d1d3d027655c809d0366278c5658afd15ee02ec560409d95722bf45428acb01522b02024c055086e0f84024960b240e2a1457b8ae301a60b7c039858501e90126030809d00922bda052c5551569027602a80610afa40ac02781b3040e2bf45428af71582029438880d327520b7ca2e8f8b01c60dec070887d157213b40918ae3280e04aa030c06500aa1c5404e85750e8646e402781b7037202ac2e797f90182479c36892ef0c06018204ec04f00aa0274055c029086a161a04ec04f013a027e45781bc813b015402781b31aee38a40608a3123ce5c3c89686030d9601861d68dfc80ab013c03088a1037206dc4f18af915962a14078805480c30194030804f036e06e404e83e1013e13bc60480ab022e2afc229838705be3e7208bd46d25661ec407187ff1a1e041c53b40ab959229e41cf82df01a63e7204fc9d913c2275c09f89d0813b0184000843680c3013c0328061005210d404f406180ca22bc5428af9159604fc56040458afa04f431a8035240e011202aca8715f60944566404993c6158c024404f82fe013c030809d003210fc000843d081629bc02a8b6a813b02740278061087e000401488a113c62ae40378393240e446a04ed5df009d01960b38966809f05940bc8065009e018404e8e2d14de0e1c0378ea9011619d480c813b0e790276030801913c60e1c0b6405580de0152027c04f00cb319c00c8ac0809f018402780b7114229bc0578e2d19e253bc61b404f865a0184716843d07c2027400c804f02c604640bd8b6b02920502027c04f16d101860b2817902ca0184231806100ca10fc00c8c8f02f6319c0148c37191e0ef42be81fd03b61d2c678830120fd019656080610afa10fc0148ab915960dec17583012d4638dc03240a986f6045a030c0a900c210f4206816506a502a60b28061015210f42068177114102a6030843d081a02a400c8c8f19e20b7c0559013072a5a7a030c16502ae01845838a990032258c4b096cb06a50186030801918ce018400c8ced00c2055c1c48019087a50fc0c182df03fa) (q (ReplayFast.packedGroup 6 0xa247744061a91603ac1408ff1222a143488f40138026028a02cc01313ed015e009808880ab004c3f9404f8026094a026c0131161012600986c4808f004c896404180264bba012c0132449008e00991e68043003c093843e803f007c4d24011803e00444d2401f8012249a008c03d001e01e40e981cf0022007c05f826a803730740048ab8802701040118e51001e17e40098605004a008400d81df01861ac46a2800f00f2004c2fc827504da00a40fc40238082011c49580231391011e4d48009125501162178002808313bc046403b803200ec54285d3001e01e401f840d15fa22840938acb240e000c1e2817d15c62ae4b98812b0b5e44c201fc437007b003c093403b8ba6102cb5a81b313c600ec9038ae300e200fc54c808b007a3b241c9815f157100fe2e996b5007606cc4f1840b086e14649be80290ade1b8c55c9657025500f600782d700f100ee03288a0806b006455c402f82660562015c073142d009e5e7872b178d005e863873121a9003e015800f002e274c00b800f0056013c0174017802e003c015803d005d005e01a800f805e0244015800f004e005c9e5803b0a0615ac2dd808509ee13bc8ca87b52a0900ee014806903c6010427a80ad2aa201ea013c017001e00ac01781e307e213dc030856b0b76021400591951421005e0178049001f00bc0078047001e005c015802f03c600a409e8019191e271c4e48ced1c5a00fc9e58b6b081a33c49fa870d0f961f4c33088cb2d1a56dc0348cdd198a159401d85030ae2048415f811d02de051cb1b86f505f2009c30588b104aa0a8201dc1e3025602b42db80ef02c20d8ca82400f802e00ac01781e30122003c71693cb037a06941f08019191e103c0d18ced18ce29bc678945502660e2c3a5803b008a3314a2f87b10ffe22fc02b875f056e0b347ce40458a0619e42b6824300fa525a01dc02902564b2c022400f802e00ac01781e3012238b49e581b307c2006464789c7139233b46338b6b0e1e04d49cc87cb0f9a1984401803b0a0615c4090816f028e060437a82e9001e04dc1b093a703f6331425285652952191466e88b109d203fa01dc70f03c604ac2db855b01de0ba41b081fb094a54140b080f6802f00bc015803b009a015408189d3002d015602681650372278c0db8a85159600bc9e583e11a1e1f34926813105720a32026c03b005e00ac026804fae66011a026caf7007600bc0158ac1007a2b2c0f186c702e604ac71693cb03660f84b538a8480772b2c0178af9007601340498a8500b2278c9e583e1081a343c57e87d30e1a232cb468268809b00ec57c8acb005600bc0f18ac10e1e01344f18569071604cc71693cb036e0f84542817d1a1e4e0c3e681031006498c0a3404d80b200ea024c1b91c59011e716803f037900ee01780290076228404f8e2c80772be457b8561159600bc0158e2d279606cc1f08a850bb22bacadb84e915c642cc5774035805e00ac2be804c805f00ac01a8001005e05940db84370076274c20e403b806a0274017c049006a000401d8047012600bc5108c3918322c9421b896707c230eca30870d0fa6232cb468464805f00d4023809300760124000802f13de2db45a18109072e0f1c7f380fd04ee036c2778d531f5900be01a8049000200bc0848131086e0f84a308bf30f9a493427a82ef19a900be0248175006a011c01d8967005d011e01d8049006a00ac0238a21182630e460c804f164a06dc0b2404f82f615a41c5939907f259b43e6938302564934401810328be4d0c02b858f184a01ac0fd95b4808f011c0008437087e0f840db89ef16662db45a1810902661faa023c0012bb210dc1f093e70f9a4934027810902262fcc1778046809f28ac5389459146d012601a800100562ae4565805913c601240b281b7086e2a141f081311a1e1f349268803009e274c560404f86fa20fc92f870b1b162b8a024c035159601644f18ab915f215a41cb804901262a1406997c500e20a32024c165036e0292023ccd509e2331a017c4f709de00ba01dc059006b00ac0278035010e00ec57b8c37011e323c6788a6f02f61d2c023871927de33140248b6b028a102c1b882e907fe05c440c87c52576066a024cbfd227e044a023c08700762bdc0478c37006a29bc6788c8f009e00ac676839700aa102c21e8145028630dc57b8a6f021227244e383ff21923fa407e8277008e0404407913706e20db438e88b1296219e411e8cc500e23b52023c0270c7e011c76a80ed1e9900ee0438035009e00ac00c8afd15722b2c4f18245012e1c6401d8049150900ee2b1840102fa2ff409887cb0f9a49b492692070076480204bc019010e228202aca6f072e15a457b81bd16d6404c31980ed01d25f1201ac04f005604f404380a715ee025c0548719006a15f402a40a995ee023cb5c8b6b191e33c4676870d02f64fd43e587d30f7e232c967968d0699029e00c97331141021e4b3804f8056029c0278087003202dc5608afd15722b2c4f182eb0e2209141fd837d022220fc9be88032d6e231439d90ed21821d7c0d282bd1f4d021e06f8af6809f029c01580870e2a013c6c580a9003230dc6338c8f023629ba054cac115ee2ae456589e3150a2b8c2b1837d01a63dd2043c0a90156103c36f80af0032319c6768c8f010e1792057cac115f20bc456540a78056029c05780bb0032) (ReplayFast.packedGroup 6 0x16042d88aeb09d22bbc06c934109e62b8a02bcaf700762b042078a85026a0f84493937d00ae017a030c57702d101763a780e480ab327c6518b47192a0f7c51e405385c25fca00cc00f0032030a01ec085001d00e63cb80390079013e0608002809b291c55e8a7280872c0c627403d818e2b6a00bc01704e900de04d800e806707245a74031818200c400d80030f320152018c03325221d3c0078011009e008c0628663006100d60258ada80674a443a78d4d018200cc00d80c10006003c3cc86bf009900ce2c3801b0006057c03f4031a5223534347827300f2273a015caf1001232ba014c68b0ea5009e2dc80b314ea5b6c08188490e3d006e3b585750022010200bc6930da5002e0058d3f1a8e09fc69b400b801600dc711400b84fa0a2471540078256290400489de80030004019800e8003003c02980010d120222000c03d0016083c01a80270036003c00b805d000e00ec0148677014a08ec0188067000218f4034806100fa1cb404e87008053019c003803b001e009c00d8021002e00acb0580010caa0182003c00f0036009c02e8021006a002c00b820f083e10dc03380010da2001c014863900de019402190570472029c03680310612184c32d8897101a0b341d5814b037a069415b8eea80df003c00b841f00d601bc03e830b01061c0404f807b0756204443b865f090212148be806c81070c2c30891c50dae21ec44a406f801e107c04b8701238a0c8444b800d101a0ce403d83aa80d3003c032841f06160d546ad87e3101a0e841d1807b0e5a027c380403180d23c72000c0010ba6019c00d8027001e0174005820f006a107c36884f7005245f431c806d0c2600c2036c74504ca3cba02ec05d1e6900c6018865a80cf006c013800f0016083c01a841f1eba000c2e980010da213dc014917d1eae184c7688031912e21d43be40299e6200c47ac400b80a6003c01a8091014600a405f80270036003c005820900ce017416180699e3e0994790405d80ba3d1a033cf351e4a0adc78e405d84ca3d72029c62d006b009c00d80c101f100ce05a80b115d5009e019800e80375e1c00740018002059200bcf291e7609947a54007800e00d413e827100d21cc484c4007802e149413394c9216900063928007000210dc27a800f2f0e06e427b84ef0da21b34604803301f2006c04f80672f0e00d4029978b1d0601ea00dc01b004e09f401a4053af0e00d413e827120e63e5416690a4806b00ac79d82651e5100ae0158731006309947a14007800213d4007978704ea001c03686d2800f06e420f84f5001e5e1c00089cf092a02ec0038275012a554402e94d5011900ae3988f3080370cac87e872b2205005605580ad236e0232006c01b0042024c01a84f500de006c00780c1037206dcbc38031139e03e434d84ef1812003402984f70f66092c047802b15110036043800d002a1a3427a800f010625f40444031806a006c00781b7018202a4053800b001a00c427780dc8063006c06080350152003c053800d010e010c34d81b9006204a427a9787036e014c277807b1436279c50c848913a9021e3468086815306e40078031025204ac05b84f52f0e09d402e86310152003404385db0c0659e2015c03509ea006c00780b100562502057c0c104e9023e0478f18806b030401a801a812700fc00d408f85c6023c789822d1d0d023e1418f8701ce3ad2037c01b00de00ec0498c3680df006c06080af17f602bc04784f709de0332015c01b001e0b8c743806f005502be057801a811f030400d808f015f00ec61b408f8e32003c27a89d30aea50a4bc38743015e1eca01ac003006a023a066ca21164a086c61c409b89ea5e1a04cc42d000500be2b3802e812b09640074087810e003a039c4f70eaa026c27a800900e62b8c277856b0b76171c20f80df124a24a4577847101aa087c93389e30ace01c404a8ac107de1c440998383052a497c22784510f621edc3ff885110d2210c1af93b91cca13fc280929d0c761ad406880cd2649025627a800900e62b8c2dd841f0ad6037c2778aef01aa087c93389e300e2172c28c8719013202544778a9915720e3476440d588e200241fa81dd01aa56b43cd8135272e2b0428c8a9880e7002457184f501be1d5404d800915e6107c11f8559089a01cc371870910c603c47404073899a002420f937d153201cc0778aac81e3218c426885d10a211342da914d01ce399206dc12101b616ec2bb87ad0312559c0a392f12e5903be06b822281db064c57140eb811603843708e9105b21c8a074c0250e79037e0048aea812b002404a40db8dea5e0a064c4c3097503160148586818300f408f408f811e2bda03fc07f01822b6a061c3c9191d03061e08aca80f30984397400f801e01e205fc26103fd00c6130803081770984400404d809a01e205bc261262102be13081f2815b0984b4940ab84c238e2054c2612891029e130953e814b098468240a384c252fa04fc26122710276130888e812f09848c0409184c207d2046c26104ad022613086b0810f098412d408580c2006457c407d80fa3ce41328f2680fb09f4138909680f701ec032c06504fa0994742407b80fa09f4138807a80fb1d341328f29029e3be203dd099029e3f5a034cf4304e24282032ce8704e23b02030cc8d07922bd202ec06100ba09f413f8f671ed6143477f405d80ba))) (q (ReplayFast.packedGroup 5 0x3aa033c00101410146000805080cb0004111406380023dca030c0011295017e000888680b700044dd404d8002013202bc0010381015600081be80a70004561404f8002106a01fc001082500d60008ca4805b000410f402b800200244a540058002001200dc0010449001e0008015169e000400a80072f6a46ac27a8039003600a40ba803f004e328c0408c4b0e4222cc06d802c800f00042778039002a00a400381bb003a088c000857709ea06a400d80350056334404093ed14ea5cdc6264035800213d401a8ca4807f000411f401d80022d3a003c001002a2d3c00084ef0446000401c84f50352006c0148007195e00d46514007805211c401c817509ea06a400a808107be00749f6866b14ea00d4035812f02060184003401d800213bc27a801b00520154625927b0e42007201ac0b32db611340ae4015800200fc01a84ef09ea005400d8029196e329411185650b8a11c40278cb11ee6016c3598727189e1c3c0298a47036a0f2c0798b11129d014e27e813326561382027c00109de088c00d8cb70b760ed49338c4f11f6291a01fc00115b6005601a8029001200540278ac0802b00040048015005200d402989e309de088c27a8aeb007e0f8c038806280a70004277822309ea2bac0da83cb2356032c5798aad00d603c4210404f8002104400484ef0e4e06ac11186b300a6278a01ac001006a002400a87251295011e00080bc808b000404581c51d5d00fe00f8009159500d60008035196900f60008a46803f000463b40158012007c00a8af8803f002457c8009003e283c560401f800200f400f803a807b002c8ea800913c604cc1c1802915e616bc532403b808e002a01cc00115b500de00082008053000407640218002151a00ac00900362bda007c0011969002e00d8003800200e40274001800600dc00084f5000500060008003001e02bc00585cb002a176c01040258182026200cc0c10089005e0608b0e8017030400540038182000c00b80191595005e06080290006003c1e483c515722bdc54c803b1582005c01f840f150a4e643e680e3100621f4b43803d23aa502457940178182000c00783c507922ae44508afd00522a64493843f00ae19d444884f30e7a0004bc380170049015e00783c915ee00ec56083fb078a2ae45718057036605cc54296a715e5015e57b803b158200bc4f140298182000c00783c9078a2ae457b803b158200fc010805711424df433b86fb0de6033c579875915fa1c443a583e101c622fc9cc875f150a1acc2e8819f0da6000401480c880af0304001800f079200fc57b803b1582103c542817d27321f3c071885710fa015c01e85612482) (q (ReplayFast.packedGroup 4 0xc0048005001e13d401a84ef00ca00b4b6d802710925d7c27b8062800f0004001800909ee001a001c00b005a000c035801509ee0002001c0030071002e565817d0072000427784f500ca2bac27b812d005100162e98000800701cc000c0470002000c00d80610ac2012c2d9801d2ea2007a001c02b000300140018715240a000400c8025002a015480940018006001438a92050052002c01880470022005402a803d0082014429d803700ea000439e86f30df2003425c85fd0ec64eb42d2803f06c601a4045804500925ac47548017019608c40d68052801b002c39e86f901d21aec02c400180161ce401180130001001600180110075000e02380030052001402f81c9009600cc01780d3240e013c27680e080070034026802100ce000a010c0210066012c02f4021801a013402d80430042502444487a505be034ca074043800a4df4371939f02064f04017c05f0096015a006c55f000a0034010805f0392012c969801d10fe4ab433080430a324df42b786e31d2a016a006c1c9000a00bc021807500ba4c64440806d001a5cc402d924d00be012c05c8131003901b692680750726054c084805e80bb16cc02f402f805e01aa027c01d0086013c2018f7e80930124271400180020172021c001008500ce000803280d7000403b40698002) (ReplayFast.packedGroup 1 0x30002001c002806b09de019400484f5006a02cc06b954310a6216c42587a52ebe13dc01480630b76499cb07803c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38904 : (runProg 6 (evenMask 217) (s38904,get4 s38904 0) p38904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h62 h64 h72 h78 h87 h88 h92 h93 h104 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R (R Z7308 u16 16) u88 88),(R u1 Z3 1)⟩,⟨Z970,Z4954,Z970,Z970⟩,⟨Z1588,(R (R Z5497 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z6408,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3760,Z7513,Z187⟩,⟨Z1111,(R Z5066 u78 78),Z1111,Z1111⟩,⟨Z1837,(R Z5729 u93 93),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6714,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,(R Z7738 u92 92),(R u65 Z440 65)⟩,⟨(R Z1302 u93 93),Z5200,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5966 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2994 u126 126),(R Z6917 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4476,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,Z5351,Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z7061 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7345 u16 16),(R u65 Z30 65)⟩,⟨Z999,(R (R Z4989 u62 62) u126 126),Z999,Z999⟩,⟨Z1626,Z5617,Z1626,Z1626⟩,⟨(R u113 Z2549 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3814,(R Z7573 u88 88),(R u65 Z231 65)⟩,⟨(R Z1143 u88 88),(R (R Z5091 u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1887,Z5762,Z1887,Z1887⟩,⟨(R (R Z2758 u56 56) u62 62),Z6756,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z501,(R Z4168 u78 78),Z7794,Z501⟩,⟨Z1320,Z5241,Z1320,Z1320⟩,⟨Z2205,Z6012,Z2205,Z2205⟩,⟨(R u107 Z3044 107),Z6950,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z755,Z4572,Z755,Z755⟩,⟨Z1434,Z5384,Z1434,Z1434⟩,⟨(R u109 Z2323 109),(R Z6238 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R Z7110 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,Z7412,(R u65 Z63 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5015,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5658 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3881,(R (R Z7633 u88 88) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1160 23),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z1982 104),Z5801,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2819 120),(R Z6806 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4222,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1351,(R Z5265 u93 93),Z1351,Z1351⟩,⟨(R u107 Z2232 107),Z6070,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3102 u92 92),(R Z6975 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4668 u62 62) u126 126),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1521,Z5411,Z1521,Z1521⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6310 u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3454,Z7150,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z7448 u92 92),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5040 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1775,Z5692,Z1775,Z1775⟩,⟨(R Z2654 u56 56),Z6594,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4072,(R Z7669 u88 88),(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5160 u78 78),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2041,Z5851,Z2041,Z2041⟩,⟨Z2942,Z6852,Z2942,Z2942⟩⟩,⟨⟨Z602,Z4294,Z602,Z602⟩,⟨Z1386,(R (R Z5296 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u43 Z2248 43),Z6126,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3248,Z7009,Z3248,Z3248⟩⟩,⟨⟨Z908,(R Z4918 u78 78),Z908,Z908⟩,⟨Z1572,(R (R (R Z5462 u62 62) u93 93) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6362 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R Z7238 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R Z7312 u16 16),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),Z4959,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1592 23),(R (R Z5508 u62 62) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2519 113),Z6418,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z191,Z3764,(R Z7526 u92 92),Z191⟩,⟨Z1115,(R Z5075 u78 78),Z1115,Z1115⟩,⟨(R Z1859 u40 40),(R (R (R Z5736 u62 62) u93 93) u126 126),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2708 113),(R Z6721 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,(R Z4139 u78 78),(R Z7749 u92 92),Z471⟩,⟨Z1307,Z5207,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5978,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2998 u126 126),(R Z6923 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4492,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1422,Z5355,Z1422,Z1422⟩,⟨(R u45 Z2308 45),(R Z6186 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3324,Z7073,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R Z7357 u16 16) u92 92),Z35⟩,⟨Z1003,Z4997,Z1003,Z1003⟩,⟨(R u64 Z1634 64),(R (R Z5630 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2553 113),(R Z6476 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3842,Z7579,Z244⟩,⟨(R Z1147 u88 88),(R Z5096 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1924 109),Z5771,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),(R (R Z6769 u16 16) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,(R Z5247 u93 93),Z1324,Z1324⟩,⟨(R u43 Z2213 43),Z6022,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3061,(R Z6961 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z772,(R (R Z4584 u62 62) u126 126),Z772,Z772⟩,⟨Z1438,Z5392,Z1438,Z1438⟩,⟨(R u109 Z2327 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R Z7423 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5023,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6536 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3885,(R (R Z7644 u88 88) u92 92),(R (R Z299 u72 72) u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z5145 u78 78) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1988,Z5815,Z1988,Z1988⟩,⟨(R Z2839 u87 87),(R (R Z6819 u88 88) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z559,Z4230,Z559,Z559⟩,⟨(R Z1355 u92 92),Z5270,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2236 107),Z6092,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3119 45),(R Z6980 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4704 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1527,Z5437,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6318,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,(R Z7179 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7457,(R u65 Z130 65)⟩,⟨Z1099,(R (R Z5045 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1780,Z5701,Z1780,Z1780⟩,⟨Z2663,Z6620,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z356 8),Z4084,(R Z7685 u88 88),(R u8 Z356 8)⟩,⟨Z1254,(R Z5169 u78 78),Z1254,Z1254⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z5860 u62 62) u126 126),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2962,Z6887,Z2962,Z2962⟩⟩,⟨⟨Z613,Z4359,Z613,Z613⟩,⟨Z1403,Z5304,Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z6136,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3258 u128 128),Z7029,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z923,(R Z4926 u93 93),Z923,Z923⟩,⟨Z1576,Z5478,Z1576,Z1576⟩,⟨(R u49 Z2496 49),Z6370,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3521,(R Z7249 u92 92),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,(R (R Z7332 u16 16) u88 88),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4964 u62 62) u126 126),Z990,Z990⟩,⟨Z1617,Z5593,Z1617,Z1617⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,Z7535,(R u1 Z195 1)⟩,⟨Z1129,(R Z5080 u78 78),Z1129,Z1129⟩,⟨(R u104 Z1869 104),(R (R (R Z5750 u62 62) u93 93) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2719 113),(R Z6732 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,(R (R Z4146 u78 78) u93 93),Z7772,Z478⟩,⟨Z1311,Z5215,Z1311,Z1311⟩,⟨Z2177,Z5986,Z2177,Z2177⟩,⟨(R u43 Z3018 43),Z6933,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4508 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1426,Z5362,Z1426,Z1426⟩,⟨(R u45 Z2312 45),Z6198,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7367 u16 16),(R u1 Z39 1)⟩,⟨Z1007,(R Z5003 u93 93),Z1007,Z1007⟩,⟨(R u64 Z1643 64),Z5637,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2557 113),(R Z6484 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3849,Z7597,(R u8 Z261 8)⟩,⟨(R u23 Z1152 23),(R Z5115 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1962,(R (R Z5777 u62 62) u126 126),Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z6777 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4194,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1330,Z5255,Z1330,Z1330⟩,⟨(R u43 Z2223 43),Z6048,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3070 64),Z6966,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z776,(R (R Z4614 u62 62) u126 126),Z776,Z776⟩,⟨Z1487,Z5398,Z1487,Z1487⟩,⟨(R u45 Z2331 45),(R Z6280 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,(R Z7133 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7429 u88 88),(R u65 Z71 65)⟩,⟨(R u23 Z1057 23),Z5028,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨(R u113 Z2616 113),(R Z6552 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3890,(R Z7652 u88 88),(R u8 Z307 8)⟩,⟨(R u23 Z1169 23),(R Z5149 u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R Z2017 u40 40),(R (R Z5826 u62 62) u126 126),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6826 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z581,(R (R Z4246 u62 62) u126 126),Z581,Z581⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6110,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R Z6996 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1540,Z5446,Z1540,Z1540⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6334,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,Z7193,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3724,Z7481,(R u8 Z159 8)⟩,⟨Z1103,(R (R Z5054 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u43 Z1789 43),(R Z5709 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2668,Z6646,Z2668,Z2668⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4092,(R Z7695 u92 92),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1275,(R Z5180 u78 78),Z1275,Z1275⟩,⟨(R u104 Z2086 104),(R (R Z5868 u62 62) u126 126),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2975,Z6894,Z2975,Z2975⟩⟩,⟨⟨(R Z617 u92 92),Z4452,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5325 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),Z6150,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3263,Z7051,Z3263,Z3263⟩⟩,⟨⟨Z930,Z4936,Z930,Z930⟩,⟨(R u23 Z1580 23),Z5485,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3557,Z7261,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7338 u16 16) u88 88),(R u65 Z26 65)⟩,⟨Z995,Z4983,Z995,Z995⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z5606 u62 62) u93 93) u126 126),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),Z6442,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R (R Z7568 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1139,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨Z2731,Z6737,Z2731,Z2731⟩⟩,⟨⟨Z485,(R Z4156 u78 78),Z7788,Z485⟩,⟨Z1316,Z5235,Z1316,Z1316⟩,⟨Z2201,Z5998,Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z6941,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4546 u62 62) u93 93) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1430,(R Z5372 u93 93),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,Z7098,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7402,(R u1 Z43 1)⟩,⟨Z1018,(R Z5011 u93 93),Z1018,Z1018⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5650 u62 62) u126 126),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6501,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,Z3866,Z7602,Z272⟩,⟨(R u23 Z1156 23),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z1969 u40 40),(R (R Z5788 u62 62) u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u23 Z2807 23),(R Z6794 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 Z545 107),Z4208,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1341,(R Z5259 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2227 107),(R Z6056 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3092,(R Z6971 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z822,(R (R Z4642 u62 62) u126 126),Z822,Z822⟩,⟨Z1491,Z5405,Z1491,Z1491⟩,⟨(R u45 Z2338 45),Z6296,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3437,Z7140,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7436,(R u1 Z104 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5034 u62 62) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1756,(R (R Z5685 u62 62) u126 126),Z1756,Z1756⟩,⟨Z2648,Z6574,Z2648,Z2648⟩⟩,⟨⟨(R u23 Z320 23),Z4056,(R Z7657 u88 88),(R u23 Z320 23)⟩,⟨(R u23 Z1203 23),(R Z5154 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2022,(R (R Z5837 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2924 113),(R Z6846 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4268,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,Z5289,Z1382,Z1382⟩,⟨(R u43 Z2244 43),Z6118,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3216 64),Z7004,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z904,(R (R Z4910 u78 78) u93 93),Z904,Z904⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R Z5452 u62 62) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨Z2474,Z6352,Z2474,Z2474⟩,⟨Z3491,(R Z7227 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3739,(R Z7503 u88 88),Z175⟩,⟨Z1107,(R (R Z5062 u78 78) u93 93),Z1107,Z1107⟩,⟨(R u107 Z1815 107),(R Z5716 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2673 120),Z6690,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4102,(R Z7733 u92 92),(R u1 Z414 1)⟩,⟨Z1283,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1283,Z1283⟩,⟨(R u104 (R Z2097 u72 72) 104),Z5956,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨Z2987,Z6904,Z2987,Z2987⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4464 u62 62) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1414,Z5346,Z1414,Z1414⟩,⟨(R u107 Z2276 107),Z6157,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3283 64),(R Z7057 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z934,Z4947,Z934,Z934⟩,⟨Z1584,Z5491,Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z6394,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,(R (R Z7295 u16 16) u88 88),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7309 u16 16),(R u1 Z8 1)⟩,⟨Z971,(R Z4955 u93 93),Z971,Z971⟩,⟨(R u23 Z1589 23),Z5498,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2515 113),(R Z6410 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3761,Z7514,(R Z188 u72 72)⟩,⟨Z1112,(R Z5067 u78 78),Z1112,Z1112⟩,⟨Z1840,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1840,Z1840⟩,⟨(R u49 Z2688 49),(R Z6715 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,(R Z4122 u78 78),(R Z7739 u92 92),Z459⟩,⟨Z1304,Z5201,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5970,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2995 u126 126),(R Z6919 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4480,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1419,(R Z5352 u93 93),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z6174,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R Z7063 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7353 u16 16) u92 92),(R u65 Z31 65)⟩,⟨Z1000,(R Z4991 u93 93),Z1000,Z1000⟩,⟨Z1627,Z5619,Z1627,Z1627⟩,⟨(R u113 Z2550 113),(R Z6458 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R Z7574 u88 88),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),(R Z5093 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1892 45),Z5765,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6766 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z505,(R Z4170 u78 78),Z505,Z505⟩,⟨Z1321,Z5244,Z1321,Z1321⟩,⟨Z2206,Z6014,Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z6956,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z756,(R (R Z4581 u62 62) u126 126),Z756,Z756⟩,⟨Z1435,Z5387,Z1435,Z1435⟩,⟨(R u109 Z2324 109),(R Z6240 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3397,(R Z7113 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z7414,(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5016,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5660 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z6522,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R Z7634 u88 88),(R Z296 u72 72)⟩,⟨(R u23 Z1161 23),(R (R Z5138 u78 78) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z1983 104),(R (R Z5805 u62 62) u126 126),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u120 Z2821 120),Z6809,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1352,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z6072,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6977 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4686 u62 62) u126 126),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1522,(R (R Z5415 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3455,Z7156,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7451 u92 92),(R u65 Z126 65)⟩,⟨Z1096,Z5041,Z1096,Z1096⟩,⟨Z1777,(R (R Z5696 u62 62) u126 126),Z1777,Z1777⟩,⟨(R u120 Z2659 120),Z6614,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4074,(R Z7679 u88 88),(R (R Z351 u72 72) u87 87)⟩,⟨(R u8 Z1213 8),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2048,(R (R Z5852 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2946,Z6853,Z2946,Z2946⟩⟩,⟨⟨Z604,Z4296,Z604,Z604⟩,⟨Z1397,Z5297,Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R Z6130 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3250,Z7012,Z3250,Z3250⟩⟩,⟨⟨Z920,(R (R (R Z4919 u62 62) u78 78) u126 126),Z920,Z920⟩,⟨Z1573,(R (R Z5471 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u49 Z2491 49),(R Z6364 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3503,Z7240,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3583,(R Z7315 u16 16),(R u65 Z19 65)⟩,⟨Z986,Z4960,Z986,Z986⟩,⟨Z1604,Z5590,Z1604,Z1604⟩,⟨(R u113 Z2521 113),Z6420,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3765,Z7531,(R Z192 u72 72)⟩,⟨Z1126,(R Z5076 u78 78),Z1126,Z1126⟩,⟨(R Z1862 u40 40),(R (R (R Z5741 u62 62) u93 93) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2712 113),Z6722,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,(R Z4140 u78 78),(R Z7752 u92 92),Z472⟩,⟨Z1308,Z5210,Z1308,Z1308⟩,⟨Z2155,Z5980,Z2155,Z2155⟩,⟨Z2999,(R Z6925 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z694 u16 16),Z4494,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1423,Z5357,Z1423,Z1423⟩,⟨(R u45 Z2309 45),(R Z6188 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R Z7083 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7359 u16 16) u92 92),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5000 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1636,Z5631,Z1636,Z1636⟩,⟨(R u113 Z2554 113),(R Z6478 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3843,Z7584,Z247⟩,⟨(R u23 Z1149 23),(R Z5099 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1930 109),(R (R Z5772 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2773 120),(R Z6770 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1325,Z5250,Z1325,Z1325⟩,⟨(R u43 Z2214 43),Z6032,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3063 64),Z6962,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨Z1439,(R (R Z5395 u62 62) u126 126),Z1439,Z1439⟩,⟨(R u109 Z2328 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3415,Z7125,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R Z7424 u88 88) u92 92),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5024,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R Z6540 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7647 u88 88) u92 92),Z300⟩,⟨(R u23 Z1166 23),(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1994,(R (R Z5816 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2867 120),(R Z6820 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R Z1356 u92 92),Z5271,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2237 107),Z6102,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),(R Z6992 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4722 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1531,(R (R Z5441 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6320,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R Z7180 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7458,Z141⟩,⟨Z1100,Z5046,Z1100,Z1100⟩,⟨Z1781,(R (R Z5705 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u120 Z2665 120),Z6634,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u8 Z359 8),Z4086,(R Z7688 u92 92),(R u8 Z359 8)⟩,⟨Z1255,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1255,Z1255⟩,⟨(R u104 Z2080 104),(R (R Z5862 u62 62) u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2968 u62 62),(R Z6889 u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4362 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1404,(R (R Z5305 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z6138,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3260 u128 128),Z7032,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,Z4927,Z924,Z924⟩,⟨(R u23 Z1577 23),(R (R Z5479 u62 62) u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2499 49),Z6372,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3522,(R Z7252 u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R (R Z7333 u16 16) u88 88) u92 92),(R u65 Z23 65)⟩,⟨Z991,Z4965,Z991,Z991⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5596 u62 62) u126 126),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,Z7536,(R u1 Z199 1)⟩,⟨Z1130,(R Z5082 u78 78),Z1130,Z1130⟩,⟨(R u104 Z1870 104),(R (R (R Z5752 u62 62) u93 93) u126 126),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2720 113),Z6734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z480,(R Z4150 u78 78),Z7773,Z480⟩,⟨Z1312,Z5219,Z1312,Z1312⟩,⟨Z2178,(R Z5990 u92 92),Z2178,Z2178⟩,⟨(R u107 Z3028 107),(R Z6934 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨Z1427,(R Z5363 u93 93),Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7390 u16 16),(R u1 Z40 1)⟩,⟨Z1008,(R Z5004 u93 93),Z1008,Z1008⟩,⟨(R Z1646 u16 16),Z5640,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2558 113),(R Z6488 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3854,Z7598,(R u8 Z262 8)⟩,⟨(R u23 Z1153 23),(R Z5117 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1964 u40 40),Z5780,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2787,Z6779,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z522 43),Z4196,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1338,(R (R Z5256 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2224 43),Z6050,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3071 64),Z6967,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z809,(R (R Z4616 u62 62) u126 126),Z809,Z809⟩,⟨Z1488,Z5400,Z1488,Z1488⟩,⟨(R u45 Z2333 45),(R Z6282 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,(R Z7134 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7430 u88 88),Z88⟩,⟨Z1067,Z5030,Z1067,Z1067⟩,⟨Z1749,Z5674,Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z6554 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4050 u78 78),(R Z7653 u88 88),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1172 23),(R Z5150 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z2018 u40 40),(R (R Z5830 u62 62) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6839 u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4248 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1361,Z5282,Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z6112,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6999 u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1545 u62 62),Z5447,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨Z2435,Z6338,Z2435,Z2435⟩,⟨Z3467,Z7200,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3733,(R Z7489 u88 88),(R u8 Z160 8)⟩,⟨Z1104,(R (R Z5056 u62 62) u126 126),Z1104,Z1104⟩,⟨(R u43 Z1793 43),(R Z5711 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2669,Z6674,Z2669,Z2669⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4094,Z7697,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1276,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z5872 u62 62) u126 126),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2976,Z6896,Z2976,Z2976⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R Z1410 u92 92),Z5343,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),Z6152,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3270 64),(R Z7054 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z931,Z4939,Z931,Z931⟩,⟨(R u23 Z1581 23),(R (R Z5486 u62 62) u126 126),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),Z6388,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,Z7263,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3599,(R (R Z7339 u16 16) u88 88),(R u65 Z27 65)⟩,⟨Z996,Z4984,Z996,Z996⟩,⟨(R Z1623 u87 87),Z5614,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),(R Z6450 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R Z7569 u88 88),(R u65 Z225 65)⟩,⟨Z1140,(R Z5087 u78 78),Z1140,Z1140⟩,⟨(R u104 Z1880 104),Z5758,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2734,(R Z6738 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z495,(R Z4160 u78 78),Z7789,Z495⟩,⟨Z1317,Z5238,Z1317,Z1317⟩,⟨Z2202,Z6000,Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z6942,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4548 u62 62) u93 93) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1431,Z5373,Z1431,Z1431⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,Z7102,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7403,(R u1 Z44 1)⟩,⟨Z1019,Z5012,Z1019,Z1019⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5652 u62 62) u126 126),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3868,Z7603,Z283⟩,⟨(R u23 Z1157 23),(R Z5130 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u104 Z1972 104),Z5793,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u120 Z2815 120),(R Z6796 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1342,(R Z5260 u93 93),Z1342,Z1342⟩,⟨(R u107 Z2228 107),(R Z6061 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3099 u128 128),(R (R Z6972 u88 88) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4644 u62 62) u126 126),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1492,(R (R Z5406 u62 62) u126 126),Z1492,Z1492⟩,⟨(R u109 Z2356 109),Z6298,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3439,Z7141,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7440,(R u65 Z115 65)⟩,⟨(R Z1091 u87 87),Z5035,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,Z5686,Z1768,Z1768⟩,⟨(R Z2650 u56 56),Z6586,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4058,(R Z7658 u88 88),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u104 Z2025 104),(R (R Z5841 u62 62) u126 126),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4270 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R (R Z5290 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u43 Z2245 43),Z6120,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3218 64),Z7005,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z905,(R Z4911 u78 78),Z905,Z905⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5456 u93 93),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u104 Z2476 104),(R Z6354 u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3493,(R (R Z7228 u88 88) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R Z7504 u88 88),Z176⟩,⟨Z1108,(R Z5063 u78 78),Z1108,Z1108⟩,⟨(R u107 Z1818 107),(R Z5722 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,Z6692,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z423 1),Z4104,(R Z7734 u92 92),(R u1 Z423 1)⟩,⟨Z1284,(R Z5191 u78 78),Z1284,Z1284⟩,⟨Z2102,Z5958,Z2102,Z2102⟩,⟨Z2988,(R Z6905 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u45 Z628 45),Z4468,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1415,Z5347,Z1415,Z1415⟩,⟨(R u107 Z2277 107),Z6158,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (R Z7058 u16 16) u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z936,Z4949,Z936,Z936⟩,⟨Z1585,(R (R Z5492 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R Z6402 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,(R (R Z7297 u16 16) u92 92),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7310 u16 16) u92 92),(R u1 Z9 1)⟩,⟨(R Z983 u87 87),Z4957,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u23 Z1590 23),(R (R Z5501 u62 62) u126 126),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2516 113),(R Z6412 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3762,(R Z7522 u92 92),(R Z189 u72 72)⟩,⟨Z1113,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨Z1853,(R Z5731 u93 93),Z1853,Z1853⟩,⟨(R u49 Z2693 49),Z6718,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z463,(R Z4124 u78 78),(R Z7743 u92 92),Z463⟩,⟨(R Z1305 u93 93),Z5203,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2996,(R (R Z6920 u16 16) u88 88),Z2996,Z2996⟩⟩,⟨⟨Z688,Z4484,Z688,Z688⟩,⟨Z1420,Z5353,Z1420,Z1420⟩,⟨(R u45 Z2301 45),Z6178,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R Z7065 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7354 u16 16) u92 92),(R u65 Z32 65)⟩,⟨Z1001,Z4995,Z1001,Z1001⟩,⟨(R u64 Z1629 64),(R (R Z5623 u62 62) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2551 113),(R Z6460 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R Z7575 u88 88),(R u65 Z237 65)⟩,⟨(R Z1145 u88 88),(R Z5094 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1904 45),(R (R Z5766 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2763 120),(R (R Z6767 u16 16) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,(R (R Z5245 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u43 Z2210 43),Z6018,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3052,(R Z6959 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z758,(R (R Z4582 u62 62) u126 126),Z758,Z758⟩,⟨Z1436,(R (R Z5388 u62 62) u126 126),Z1436,Z1436⟩,⟨(R u109 Z2325 109),(R Z6242 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R Z7115 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,Z7415,(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5018,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5661 u62 62) u93 93) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z6526,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3883,(R Z7639 u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1162 23),(R (R Z5140 u78 78) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u104 Z1984 104),(R (R Z5809 u62 62) u126 126),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2827,Z6810,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z557 107),Z4226,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,(R Z5267 u93 93),Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6084,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6978 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4688 u62 62) u126 126),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1524,(R (R Z5417 u62 62) u126 126),Z1524,Z1524⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6314,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3456,(R (R Z7176 u16 16) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7453,(R u65 Z127 65)⟩,⟨Z1097,Z5042,Z1097,Z1097⟩,⟨Z1778,Z5699,Z1778,Z1778⟩,⟨(R u120 Z2661 120),Z6616,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4076,(R Z7680 u88 88),(R Z352 u87 87)⟩,⟨(R u8 Z1215 8),(R Z5165 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 Z2076 104),Z5854,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2949,Z6860,Z2949,Z2949⟩⟩,⟨⟨Z609,(R (R Z4306 u62 62) u126 126),Z609,Z609⟩,⟨Z1398,Z5300,Z1398,Z1398⟩,⟨(R u43 Z2250 43),(R Z6132 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3252,Z7014,Z3252,Z3252⟩⟩,⟨⟨Z921,Z4922,Z921,Z921⟩,⟨(R u23 Z1574 23),Z5473,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3510,Z7246,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R Z7320 u16 16) u88 88),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),Z4961,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1605,Z5591,Z1605,Z1605⟩,⟨Z2522,Z6422,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u72 72),Z3767,Z7532,(R Z193 u72 72)⟩,⟨Z1127,(R (R Z5077 u78 78) u93 93),Z1127,Z1127⟩,⟨(R Z1863 u40 40),(R Z5744 u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,(R Z4142 u78 78),(R Z7759 u92 92),Z475⟩,⟨Z1309,(R Z5211 u93 93),Z1309,Z1309⟩,⟨Z2175,(R Z5982 u88 88),Z2175,Z2175⟩,⟨(R u43 Z3005 43),(R Z6928 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z695 u16 16),Z4496,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1424,Z5358,Z1424,Z1424⟩,⟨(R u45 Z2310 45),Z6190,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3326,(R Z7085 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7360 u16 16) u92 92),(R u1 Z37 1)⟩,⟨Z1005,Z5001,Z1005,Z1005⟩,⟨(R u64 Z1638 64),Z5632,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2555 113),(R Z6480 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3845,(R Z7588 u92 92),(R u8 Z249 8)⟩,⟨(R u23 Z1150 23),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,Z5774,Z1939,Z1939⟩,⟨(R u120 Z2776 120),(R Z6772 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4188 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1326,Z5251,Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R Z6037 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3065 64),Z6963,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z774,Z4600,Z774,Z774⟩,⟨Z1471,Z5396,Z1471,Z1471⟩,⟨Z2329,(R Z6260 u16 16),Z2329,Z2329⟩,⟨Z3417,(R Z7128 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7425 u88 88),(R u65 Z69 65)⟩,⟨Z1042,Z5026,Z1042,Z1042⟩,⟨Z1742,Z5666,Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R Z6542 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3888,(R (R Z7648 u88 88) u92 92),(R u8 Z304 8)⟩,⟨(R u23 Z1167 23),(R (R Z5147 u78 78) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1996,Z5820,Z1996,Z1996⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6821 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z568,Z4234,Z568,Z568⟩,⟨(R Z1357 u92 92),Z5272,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z6104,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3124 45),(R Z6993 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4724 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1533,(R Z5443 u93 93),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6330,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,Z7191,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z151,Z3721,Z7459,Z151⟩,⟨Z1101,Z5048,Z1101,Z1101⟩,⟨Z1782,(R (R Z5707 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u120 Z2666 120),Z6638,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u8 Z365 8),Z4088,(R Z7689 u92 92),(R u8 Z365 8)⟩,⟨Z1270,(R Z5171 u78 78),Z1270,Z1270⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5866 u62 62) u126 126),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2970,(R Z6891 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4364 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),(R (R Z5310 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3261 u128 128),(R Z7037 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,Z4930,Z926,Z926⟩,⟨Z1578,Z5481,Z1578,Z1578⟩,⟨(R u49 Z2500 49),Z6374,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3540,(R Z7255 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7334 u16 16) u88 88),(R u65 Z24 65)⟩,⟨Z993,Z4979,Z993,Z993⟩,⟨(R (R Z1620 u87 87) u93 93),Z5597,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,Z7537,(R u1 Z200 1)⟩,⟨Z1131,(R Z5083 u78 78),Z1131,Z1131⟩,⟨(R u104 Z1875 104),Z5753,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2725 113),Z6735,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z483,(R Z4152 u78 78),Z7778,Z483⟩,⟨Z1313,(R (R Z5220 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2198,(R Z5992 u92 92),Z2198,Z2198⟩,⟨(R u107 Z3031 107),Z6937,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4512,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1428,(R Z5368 u93 93),Z1428,Z1428⟩,⟨(R u109 Z2314 109),Z6206,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7095 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7399 u88 88),(R u1 Z41 1)⟩,⟨Z1009,(R Z5007 u93 93),Z1009,Z1009⟩,⟨Z1654,(R (R Z5641 u62 62) u126 126),Z1654,Z1654⟩,⟨Z2574,(R Z6494 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z263 8),Z3860,Z7600,(R u8 Z263 8)⟩,⟨(R u23 Z1154 23),(R Z5120 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1965 u40 40),(R (R Z5781 u62 62) u126 126),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2801,(R Z6781 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z531 43),Z4204,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨(R u43 Z2225 43),Z6052,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3076,Z6968,Z3076,Z3076⟩⟩,⟨⟨Z810,Z4626,Z810,Z810⟩,⟨Z1489,(R (R Z5401 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u45 Z2334 45),(R Z6284 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,Z7137,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R Z7431 u88 88),(R u1 Z91 1)⟩,⟨Z1078,Z5031,Z1078,Z1078⟩,⟨Z1754,(R (R Z5678 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2626,(R Z6558 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),(R Z4052 u78 78),(R Z7655 u88 88),(R u8 Z309 8)⟩,⟨(R u23 Z1173 23),(R Z5151 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z2020 u40 40),(R (R Z5835 u62 62) u126 126),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2893,(R Z6840 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),Z4252,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,(R (R Z5283 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1556,Z5448,Z1556,Z1556⟩,⟨(R (R Z2457 u16 16) u40 40),Z6340,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3488,Z7206,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3735,Z7492,Z161⟩,⟨Z1105,(R Z5058 u78 78),Z1105,Z1105⟩,⟨(R u43 Z1801 43),(R Z5714 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 Z2671 120),Z6678,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4098,Z7702,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1278,(R Z5184 u78 78),Z1278,Z1278⟩,⟨(R u120 (R u104 Z2089 104) 120),Z5903,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2982,Z6898,Z2982,Z2982⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4461 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1411 u92 92),Z5344,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2274 107),Z6154,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3271 64),(R Z7055 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z932,Z4942,Z932,Z932⟩,⟨Z1582,Z5487,Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z6390,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,(R Z7293 u16 16),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3602,(R (R Z7343 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z997,Z4985,Z997,Z997⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5615 u62 62) u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),(R Z6452 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7570 u88 88),(R u65 Z226 65)⟩,⟨Z1141,(R Z5089 u78 78),Z1141,Z1141⟩,⟨(R u104 Z1881 104),(R (R Z5759 u62 62) u126 126),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6739,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z499,(R Z4162 u78 78),Z7791,Z499⟩,⟨Z1318,Z5239,Z1318,Z1318⟩,⟨Z2203,Z6002,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z6946,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨Z1432,(R (R Z5380 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u109 Z2320 109),Z6226,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,(R (R Z7108 u88 88) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7406,(R u1 Z45 1)⟩,⟨Z1025,Z5013,Z1025,Z1025⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5653 u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2588 49),Z6506,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3875,Z7607,Z292⟩,⟨(R u23 Z1158 23),(R Z5132 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u104 Z1973 104),(R (R Z5794 u62 62) u126 126),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2816 120),Z6797,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4218,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1343,(R Z5262 u93 93),Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R Z6064 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6973 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4650,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1519,Z5407,Z1519,Z1519⟩,⟨(R u109 Z2357 109),Z6300,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7142,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7442,(R u65 Z116 65)⟩,⟨(R Z1093 u93 93),Z5036,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨(R Z2651 u56 56),Z6588,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z4059,(R Z7660 u88 88),(R Z348 u72 72)⟩,⟨(R u23 Z1206 23),(R Z5157 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u104 Z2028 104),(R (R Z5845 u62 62) u126 126),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u113 Z2934 113),Z6849,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,Z4276,Z592,Z592⟩,⟨Z1384,Z5291,Z1384,Z1384⟩,⟨(R u43 Z2246 43),(R Z6122 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3220 64),Z7006,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z906,(R Z4913 u78 78),Z906,Z906⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z5457 u93 93),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u104 Z2479 104),(R Z6356 u88 88),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3495,(R Z7229 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z177,Z3758,(R Z7507 u88 88),Z177⟩,⟨Z1109,(R Z5064 u78 78),Z1109,Z1109⟩,⟨(R u107 Z1827 107),(R (R (R Z5723 u62 62) u93 93) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2678,Z6694,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4114 u62 62) u126 126),(R Z7736 u92 92),(R u65 Z434 65)⟩,⟨Z1296,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5960,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2992,Z6908,Z2992,Z2992⟩⟩,⟨⟨(R u45 Z634 45),(R Z4470 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1416,Z5349,Z1416,Z1416⟩,⟨(R u107 Z2278 107),Z6160,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7059 u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z4950 u62 62) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1586 23),Z5494,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2511 113),(R Z6404 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3569,(R Z7302 u16 16),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R Z7311 u16 16),(R u1 Z12 1)⟩,⟨(R Z984 u87 87),Z4958,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1591,(R (R Z5506 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3763,(R Z7523 u92 92),(R Z190 u72 72)⟩,⟨Z1114,(R Z5072 u78 78),Z1114,Z1114⟩,⟨(R Z1858 u40 40),(R Z5735 u93 93),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2694 49),(R Z6719 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z466,(R Z4126 u78 78),(R Z7746 u92 92),Z466⟩,⟨(R Z1306 u93 93),(R (R Z5206 u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5974,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2997 u126 126),(R (R Z6922 u16 16) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4490,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1421,Z5354,Z1421,Z1421⟩,⟨(R u45 Z2306 45),Z6182,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R Z7070 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7355 u16 16) u92 92),(R u65 Z34 65)⟩,⟨Z1002,Z4996,Z1002,Z1002⟩,⟨(R u64 Z1632 64),Z5625,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2552 113),(R Z6464 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7576 u88 88),(R u65 Z239 65)⟩,⟨Z1146,(R Z5095 u78 78),Z1146,Z1146⟩,⟨Z1913,Z5769,Z1913,Z1913⟩,⟨(R u120 Z2764 120),(R Z6768 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,Z5246,Z1323,Z1323⟩,⟨(R u43 Z2212 43),Z6020,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3059 64),Z6960,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z764,(R (R Z4583 u62 62) u126 126),Z764,Z764⟩,⟨Z1437,Z5391,Z1437,Z1437⟩,⟨(R u109 Z2326 109),(R Z6244 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7118 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7419,(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),(R (R Z5019 u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5662 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6534 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R (R Z7643 u88 88) u92 92),(R Z298 u78 78)⟩,⟨(R u23 Z1163 23),(R (R Z5143 u78 78) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u104 Z1985 104),(R (R Z5814 u62 62) u126 126),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2830,Z6815,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z558 107),Z4227,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1354 u92 92),Z5269,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2235 107),Z6086,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,(R Z6979 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4702 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1525,Z5436,Z1525,Z1525⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6316,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3458,(R (R Z7178 u16 16) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,Z7456,(R u65 Z128 65)⟩,⟨Z1098,Z5044,Z1098,Z1098⟩,⟨Z1779,(R (R Z5700 u62 62) u126 126),Z1779,Z1779⟩,⟨Z2662,Z6618,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z354 8),Z4082,(R Z7683 u88 88),(R u8 Z354 8)⟩,⟨(R u8 Z1218 8),(R Z5167 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 Z2077 104),(R (R Z5855 u62 62) u126 126),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2960,(R Z6885 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4308 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1399,(R (R Z5301 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z6134,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3255,Z7018,Z3255,Z3255⟩⟩,⟨⟨Z922,Z4924,Z922,Z922⟩,⟨Z1575,Z5474,Z1575,Z1575⟩,⟨(R u49 Z2495 49),Z6368,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3517,(R Z7248 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R Z7323 u16 16),(R u65 Z21 65)⟩,⟨Z989,Z4963,Z989,Z989⟩,⟨Z1608,Z5592,Z1608,Z1608⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3769,Z7534,Z194⟩,⟨Z1128,(R Z5078 u78 78),Z1128,Z1128⟩,⟨Z1867,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2718 113),Z6728,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z477,(R Z4144 u78 78),Z7771,Z477⟩,⟨Z1310,Z5214,Z1310,Z1310⟩,⟨Z2176,(R Z5984 u88 88),Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R Z6930 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z696,(R (R Z4506 u62 62) u126 126),Z696,Z696⟩,⟨Z1425,(R (R Z5361 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R Z6194 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3327,Z7086,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7362 u16 16),(R u1 Z38 1)⟩,⟨Z1006,(R Z5002 u93 93),Z1006,Z1006⟩,⟨(R u64 Z1640 64),(R (R Z5636 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2556 113),(R Z6482 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3847,(R Z7589 u92 92),(R u8 Z258 8)⟩,⟨(R u23 Z1151 23),(R Z5101 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,Z5776,Z1943,Z1943⟩,⟨Z2779,(R Z6774 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R Z6040 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,Z6964,Z3067,Z3067⟩⟩,⟨⟨Z775,Z4604,Z775,Z775⟩,⟨Z1477,Z5397,Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R Z6264 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3418,(R Z7129 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7426 u88 88),(R u65 Z70 65)⟩,⟨(R u23 Z1044 23),(R (R Z5027 u62 62) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1743,(R (R Z5670 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u113 Z2614 113),(R Z6550 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3889,(R (R Z7650 u88 88) u92 92),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1168 23),(R Z5148 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2012,(R (R Z5821 u62 62) u126 126),Z2012,Z2012⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6824 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨(R Z1359 u92 92),(R (R Z5275 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6108 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R Z6994 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4732 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1536,Z5445,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6332,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3464,(R Z7192 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3722,Z7464,(R u8 Z158 8)⟩,⟨Z1102,(R (R Z5049 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1784,(R Z5708 u93 93),Z1784,Z1784⟩,⟨(R u120 Z2667 120),Z6642,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4090,(R Z7694 u92 92),(R (R u8 Z374 8) u16 16)⟩,⟨Z1273,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1273,Z1273⟩,⟨(R u120 (R u104 Z2083 104) 120),Z5867,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2972 u62 62),Z6892,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z616 u92 92),Z4448,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1408 u92 92),(R (R Z5312 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2271 107),Z6142,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3262 u128 128),Z7044,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4935 u62 62) u126 126),Z927,Z927⟩,⟨Z1579,Z5482,Z1579,Z1579⟩,⟨(R u49 Z2502 49),Z6382,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3553,Z7257,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7335 u16 16) u88 88),(R u65 Z25 65)⟩,⟨Z994,Z4982,Z994,Z994⟩,⟨(R Z1621 u93 93),(R Z5605 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3797,(R Z7567 u88 88),(R u1 Z207 1)⟩,⟨Z1138,(R Z5085 u78 78),Z1138,Z1138⟩,⟨(R u104 Z1876 104),Z5755,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2726 113),(R Z6736 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z484,(R Z4154 u78 78),Z7779,Z484⟩,⟨Z1315,Z5221,Z1315,Z1315⟩,⟨Z2200,Z5994,Z2200,Z2200⟩,⟨(R u107 Z3033 107),Z6938,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4526 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1429,(R (R (R Z5371 u62 62) u93 93) u126 126),Z1429,Z1429⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7097 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7401 u92 92),(R u1 Z42 1)⟩,⟨Z1014,(R (R (R Z5010 u62 62) u93 93) u126 126),Z1014,Z1014⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5645 u62 62) u126 126),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2575,(R Z6496 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3861,Z7601,Z267⟩,⟨(R u23 Z1155 23),(R Z5124 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1967 u40 40),(R (R Z5786 u62 62) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u23 Z2802 23),Z6784,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z542 107),Z4206,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1340,(R Z5258 u93 93),Z1340,Z1340⟩,⟨(R u107 Z2226 107),(R Z6054 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3080,Z6969,Z3080,Z3080⟩⟩,⟨⟨Z813,Z4628,Z813,Z813⟩,⟨Z1490,Z5402,Z1490,Z1490⟩,⟨(R u45 Z2336 45),Z6294,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3436,Z7138,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7434 u92 92),(R u1 Z100 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5033,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1755,Z5679,Z1755,Z1755⟩,⟨Z2628,(R Z6562 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4054,(R Z7656 u88 88),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1202 23),(R Z5152 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2021 u40 40),Z5836,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u49 Z2902 49),(R Z6843 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4263,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1381,Z5284,Z1381,Z1381⟩,⟨(R u43 Z2243 43),Z6116,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3213 64),Z7002,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z883,(R Z4909 u78 78),Z883,Z883⟩,⟨(R (R Z1567 u93 93) u126 126),Z5451,(R (R Z1567 u93 93) u126 126),(R (R Z1567 u93 93) u126 126)⟩,⟨(R u104 Z2472 104),Z6350,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3489,(R Z7215 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3737,(R (R Z7502 u88 88) u92 92),Z165⟩,⟨Z1106,(R Z5061 u78 78),Z1106,Z1106⟩,⟨Z1807,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1807,Z1807⟩,⟨(R u120 Z2672 120),Z6682,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4100,Z7710,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1279,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1279,Z1279⟩,⟨(R u120 (R u104 Z2092 104) 120),Z5954,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨Z2986,(R Z6901 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4462 u62 62) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1412,Z5345,Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z6156,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3274 64),(R (R Z7056 u16 16) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z933,Z4946,Z933,Z933⟩,⟨(R u23 Z1583 23),Z5488,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R Z7294 u16 16),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7344 u16 16),(R u65 Z29 65)⟩,⟨Z998,Z4988,Z998,Z998⟩,⟨Z1625,Z5616,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R (R Z6454 u88 88) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7571 u88 88),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R Z5090 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1882 104),Z5761,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R Z2757 u56 56),(R Z6754 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,(R Z4166 u78 78),Z7792,Z500⟩,⟨Z1319,Z5240,Z1319,Z1319⟩,⟨Z2204,Z6010,Z2204,Z2204⟩,⟨(R u107 Z3042 107),(R Z6947 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z753,Z4570,Z753,Z753⟩,⟨Z1433,Z5382,Z1433,Z1433⟩,⟨(R u109 Z2322 109),(R Z6234 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3394,(R Z7109 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R Z7411 u88 88),(R u65 Z62 65)⟩,⟨Z1031,Z5014,Z1031,Z1031⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5657 u93 93),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2590 49),Z6514,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3880,Z7608,(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1159 23),(R Z5135 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z1981 104),(R (R Z5800 u62 62) u126 126),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2818 120),Z6801,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1350,(R Z5263 u93 93),Z1350,Z1350⟩,⟨(R u107 Z2230 107),Z6066,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6974 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4666 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1520,(R (R Z5410 u62 62) u126 126),Z1520,Z1520⟩,⟨(R u109 Z2360 109),(R Z6304 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,Z7147,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7444 u92 92),(R u65 Z117 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5039,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1774,(R (R Z5691 u62 62) u126 126),Z1774,Z1774⟩,⟨(R Z2653 u56 56),Z6590,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4060,(R Z7663 u88 88),(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5158 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u104 Z2032 104),(R (R Z5850 u62 62) u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u113 Z2937 113),Z6851,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z596,Z4280,Z596,Z596⟩,⟨Z1385,Z5295,Z1385,Z1385⟩,⟨(R u43 Z2247 43),(R Z6124 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,Z7007,Z3237,Z3237⟩⟩,⟨⟨Z907,(R Z4915 u78 78),Z907,Z907⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5458 u93 93),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R Z2484 u128 128),Z6358,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3496,(R Z7234 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3759,(R Z7512 u92 92),Z181⟩,⟨Z1110,(R Z5065 u78 78),Z1110,Z1110⟩,⟨Z1833,(R Z5724 u93 93),Z1833,Z1833⟩,⟨Z2681,Z6702,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4116 u62 62) u126 126),(R Z7737 u92 92),(R u65 Z437 65)⟩,⟨(R Z1301 u93 93),Z5195,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5962,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2993 u126 126),Z6913,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4472 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1417,(R (R Z5350 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u45 Z2298 45),Z6162,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R Z7060 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z960,Z4951,Z960,Z960⟩,⟨(R u23 Z1587 23),Z5496,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7303 u16 16),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38904 ok38904)
