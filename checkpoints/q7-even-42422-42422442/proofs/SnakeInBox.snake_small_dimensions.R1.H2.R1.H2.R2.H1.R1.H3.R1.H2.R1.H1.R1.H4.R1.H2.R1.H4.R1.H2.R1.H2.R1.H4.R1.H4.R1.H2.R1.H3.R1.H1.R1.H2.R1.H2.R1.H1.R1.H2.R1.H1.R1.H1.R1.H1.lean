import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1098992670904811580) (lf 57349)) (node (lf 8486322021408760414342) (lf 83570937397272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744817) (lf 1004392885984198664) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1099008061383475220) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 11274666024) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053955576127045770) (lf 1098956383530893320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110620845065368920025317422) (lf 114361826410556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898505) (lf 107215269593152) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833297) (lf 927847081589604398) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 828740406157099020) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 1153024869706203172) (lf 16577880247) (lf 16577880247))) (node (node (lf 828746454143238280) (lf 864770301345923088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559987) (lf 1008908579166224442) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728715) (lf 140753864065036) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 936849889374634032) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3309929) (lf 8707800059272789360708) (lf 1335443)) (node (lf 101716705222823) (lf 7379454321087469649950) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 14161412144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 96768163708966) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 107213658619944) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 8265006128515753967656) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 17180983304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 130855843250256) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316510998665) (lf 1597516) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213598867) (lf 983086) (lf 133603213598867) (lf 133603213598867)) (node (lf 974871) (lf 129751768203276) (lf 974871) (lf 974871)) (node (lf 208915397443644) (lf 8560081975002093977638) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 10403094669) (lf 6198817661073102192664) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 105561169952832) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7674584203072756809742) (lf 778319) (lf 778319)) (node (lf 3408183) (lf 8560226095687728234544) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 140753864867950) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 7084387480700872769566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 950373881590972452) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 114360618450986) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121270329483268) (lf 107215269134382) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026184060971) (lf 131952670539816) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192783) (lf 7231889363602151653384) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074131) (lf 1597560) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578646) (lf 12214435894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 6936741460621285212172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3350935) (lf 7674638261661448142890) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572064459407374) (lf 6715389545532692463640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 113263120072776) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909264) (lf 8560136005003482988558) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3547567) (lf 8707709977384637136946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 878296495001272336) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 10603823134) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 16376291512) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 12349489202) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 102265520816186) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416622097) (lf 113261241024556) (lf 35737416622097) (lf 35737416622097)) (node (lf 101553901350691461164236816) (lf 1153024867827154952) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443662515) (lf 8707655926492527198244) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 756683910288834576) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 900822185156345914) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 1062950676525318156) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 1153024870108856362) (lf 3522833) (lf 3522833))) (node (node (lf 88255274378863047984037892) (lf 7600896311467144855576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144299327646) (lf 983116) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 97866467393556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440975) (lf 1062977067757174888) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1099005865044541500) (lf 1106053)) (node (lf 22542605918217) (lf 1008889885857841176) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 14161117196) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 96768029491236) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261243017) (lf 13087473688) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 8264961092519480180776) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 93467615510536) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268774) (lf 16376102972) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44533509398541) (lf 927851487487967304) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607889) (lf 109956263641134) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 8707502790911056789516) (lf 1990867) (lf 1990867)) (node (lf 206716307161192) (lf 7674728330355460833316) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 972878684850667656) (lf 8855337954478412857360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 103916399583387) (lf 12483231802) (lf 103916399583387) (lf 103916399583387)) (node (lf 1663131) (lf 93468018163726) (lf 1663131) (lf 1663131)) (node (lf 3211559) (lf 7010609521500759752752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3244397) (lf 1153051260133146692) (lf 872488965)) (node (lf 128105521160359) (lf 774706000413687838) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 1827000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 114360350015526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 900812290088566824) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 6936714436824497684488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 130857453863016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 792713258540826760) (lf 123158389325908) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089973376418857106) (lf 8264979114614571089974) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 6272631652368769122316) (lf 1777863) (lf 1777863)) (node (lf 208914457788476) (lf 7674692302657953431590) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14832607373) (lf 7084261376612771282968) (lf 14832607373) (lf 14832607373)) (node (lf 499771) (lf 113262583201856) (lf 499771) (lf 499771)) (node (lf 1826975) (lf 6936723447322287325198) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 8707908134668730171440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 8855274911780210950174) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 140752454975524) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 17181261866) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 1597486) (lf 9731940485) (lf 9731940485)) (node (lf 61026184060943) (lf 819749695819005996) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418185) (lf 6936768480020026228744) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347121) (lf 828755800930730020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876947) (lf 684626316250775568) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 100063611879478) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 8781415867995595816972) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 1153018273038991402) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 83567984361496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356211743) (lf 123158724870216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 1153025967741452302) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1098982774628925490) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852274697) (lf 900827137522073616) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 10603888670) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 140752455172156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 16376021042) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (node (lf 62125695672337) (lf 1008900882584829996) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 8707745983091911983112) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443654372) (lf 1098976176619536420) (lf 16443654372) (lf 16443654372))) (node (node (lf 1253401) (lf 864770297587679248) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 102260219150394) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007691) (lf 8707709956493916209164) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 8560226092389193351210) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284316102818) (lf 837753101628162072) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356260913) (lf 1008919574282502222) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 114359142055956) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 17181868216) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1153051259596275772) (lf 1597573)) (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 950349690858405902) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 104464611000356) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793297612932) (lf 107212987891742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 837761894768394280) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 103363220307976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877774) (lf 16376119358) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389090457605750792) (lf 13423108168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 8053686318) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544200349672429731860) (lf 93467883945996) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056315) (lf 8781587017975575740452) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 1080943082922934288) (lf 1269907) (lf 1269907)) (node (lf 138001528610987) (lf 8265042170506912530496) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 114358739402766) (lf 6510321749) (lf 6510321749)) (node (lf 3244331) (lf 8707709976285125509168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 8781713142954398154832) (lf 4630618117)) (node (lf 128104984289445) (lf 927828389891784734) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 14161674320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 16375922726) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 927836092177694764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1008898681950797864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8781388844198808289288) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 16376496236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936845489248256136) (lf 1080987068958376032) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3422855189) (lf 864791189650931766) (lf 3422855189) (lf 3422855189)) (node (lf 2023635) (lf 7674584201973245181964) (lf 2023635) (lf 2023635)) (node (lf 17248813248) (lf 1153024869840420902) (lf 17248813248) (lf 17248813248))) (node (node (lf 120958896783500) (lf 8855148807692109463576) (lf 120958896783500) (lf 120958896783500)) (node (lf 4362575917) (lf 123158187999296) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 8707628892800135020558) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244351) (lf 1099008063262523440) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 8265006123018195828766) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 1044957720908464176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 104465416306736) (lf 15906726091) (lf 15906726091))) (node (node (lf 774698310208405636) (lf 107214598144054) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743823) (lf 102266124582956) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418129) (lf 855785093397463048) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 8707628904894762926116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080579607) (lf 7084261372214724771856) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 6936768482219049484300) (lf 6510288921) (lf 6510288921)) (node (lf 3244301) (lf 1062950678538584106) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 83570937151512) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 1080977167783411788) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 8560226076996030562318) (lf 1990887) (lf 1990887)) (node (lf 3408201) (lf 134153036562492) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869319544422404) (lf 107212048367632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898317) (lf 131951999451166) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 134156258009196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957302051044) (lf 13960151120) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 927828394321764490) (lf 900827140743299136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91882494649641645491191848) (lf 11543707692) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085524113) (lf 1153035862943596552) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443654372) (lf 1062950678135930916) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330573011789929414664) (lf 819734305072136208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 927843783457488954) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 8560226075896518934540) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 864774699392434200) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 123153356161108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 17181081620) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 7674728343549600366652) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 7674728344649111994430) (lf 1597575)) (node (lf 57727649128457) (lf 131951596797976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 14161313828) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 878301994170105896) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059301) (lf 102265856147496) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 127552476479496) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 16376168516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059469) (lf 123158389325900) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225610002451) (lf 688174) (lf 63225610002451) (lf 63225610002451)) (node (lf 680007) (lf 104463000387596) (lf 680007) (lf 680007)) (node (lf 16846315707) (lf 1099008062457217060) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579275) (lf 9664364560) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 927847081589702720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761941) (lf 6125057700878335901710) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 1098982774494707760) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1099008067020619880) (lf 10000343173)) (node (lf 101716705222793) (lf 7379517371482252951582) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1999071) (lf 15503843527) (lf 15503843527)) (node (lf 1080992019110461640) (lf 12349423658) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887652990688889487364) (lf 107213927415852) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 92367030485032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 8560036922513145774088) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074417) (lf 2097396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 169328817504276) (lf 900819989085880374) (lf 169328817504276) (lf 169328817504276)) (node (lf 1826967) (lf 1153011673955860492) (lf 1826967) (lf 1826967)) (node (lf 3162371) (lf 140753864278054) (lf 3162371) (lf 3162371))) (node (node (lf 10551960965571011592206) (lf 756688305382555672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685107373) (lf 927851479636213832) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191888) (lf 936849887092932622) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440961) (lf 855785096216035378) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204834) (lf 109961766567966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035269) (lf 116011094704188) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 129754184122416) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863553039) (lf 864793393975787578) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585039) (lf 900814491527741484) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192721) (lf 8560136001704948105224) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 828759099465662500) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 7084306408210998558736) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1153018271025725452) (lf 15101272265) (lf 15101272265)) (node (lf 3375377) (lf 8560136020396645777450) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 819738703118647320) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 1080987063388209228) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 1099005861957533710) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 134153170780222) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325703) (lf 900827138058944536) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 900812289283047464) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 6936606350433440595976) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233580) (lf 1999032) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9346855575561) (lf 107215269298240) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390276241) (lf 1008908577555300398) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322158224) (lf 140753864032264) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 8560136017098110894116) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 837748703581650960) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399019) (lf 1080966172667183162) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 8707908114877520871436) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1153051258388316202) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298439) (lf 8265042148516679974936) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421873) (lf 983124) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 134152767832084) (lf 16443613413) (lf 16443613413)) (node (lf 3539285) (lf 1153029269363392572) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 1153035866433257532) (lf 90117)) (node (lf 1035927981061849222) (lf 10201169944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 1004399483054063624) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 140753864130580) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001391241) (lf 83570937061400) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124849165) (lf 6863008542915004121128) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 81372987424776) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 127555966140476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398543) (lf 12886237248) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751733905) (lf 1008911876090232878) (lf 106114751733905) (lf 106114751733905)) (node (lf 942163) (lf 6936615359831718608908) (lf 942163) (lf 942163)) (node (lf 16577781943) (lf 7674701308757696561188) (lf 16577781943) (lf 16577781943))) (node (node (lf 972861642219094152) (lf 105562780467216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 123157785346106) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056403) (lf 81373390077966) (lf 2056403) (lf 2056403)) (node (lf 3309861) (lf 1044936280431722544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1098992671441682500) (lf 1597587)) (node (lf 97318121824393) (lf 8264898036627138740254) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 14966718512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 97867675353126) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 92369916166184) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 8855301938875533361192) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 6125057697579801018376) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 16376266832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697043081) (lf 113260637093966) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 7379535399074901999670) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038938879508502) (lf 130851279847436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 208915397312572) (lf 846777896155971622) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 12684845197) (lf 711652307095502872) (lf 12684845197) (lf 12684845197)) (node (lf 4362575931) (lf 12885524544) (lf 4362575931) (lf 4362575931)) (node (lf 778271) (lf 8560027918612425900046) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 8707800048277673082928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 837756397210255390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 1044957720103157796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 127554758180906) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 123158389325870) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994343) (lf 11275272232) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 7674611221371986198536) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 6198790635077291409424) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503480342) (lf 927841586850152502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 7674611223571009454092) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031887) (lf 8264916047727113371672) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244527) (lf 1008916274136907848) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 8707709957593427836942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 1098981675117281330) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 107212047761424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 113260301500446) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 17181597880) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194637) (lf 103366038880306) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 107214866645050) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446959) (lf 1008900880974118956) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 7231979435594699227144) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 1098975077107892260) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 7600959380553625829434) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 7231970430594467725324) (lf 1007709) (lf 1007709)) (node (lf 3358995) (lf 8707718980185845383210) (lf 3358995) (lf 3358995))) (node (node (lf 95119098552453) (lf 837753099212242968) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565935583390) (lf 1008919572671791182) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 12349243412) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 1071984267011932264) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1153049060572987452) (lf 1138821)) (node (lf 57727112241189) (lf 1080947480969510936) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 116010825908236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 97867541135396) (lf 7449927719) (lf 7449927719))) (node (node (lf 6198790635083801870468) (lf 107212987531294) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90671650296583557193433100) (lf 819747499211669544) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162573) (lf 96766150443016) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080995317913796814) (lf 17181409340) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 1008916280780783688) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446778294416) (lf 927851479636181038) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728659) (lf 8781289767206029213708) (lf 1728659) (lf 1728659)) (node (lf 206716307161176) (lf 8560172045895129923620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 972878684850651272) (lf 900799098364952592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001394393259) (lf 900825483691229248) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056347) (lf 96766553096206) (lf 2056347) (lf 2056347)) (node (lf 3309863) (lf 7231970450385677025328) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 140753864523844) (lf 2483101701)) (node (lf 128104447402121) (lf 6715389548831227346974) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026930679425286276) (lf 14161510460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 127554489745446) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 13087604776) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 900812292504485928) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 7231862342004387381256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 16376463464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936828446616682632) (lf 13087211604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061901273685835922) (lf 837769594302578742) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 6493992581253686394892) (lf 2023641) (lf 2023641)) (node (lf 141303419248833) (lf 8560136018197622521894) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 103364428988556) (lf 7379409281792660979736) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094124077) (lf 105561170018368) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 6936741461720796839950) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 8781695110963702595632) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 837756400163045406) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 1004399485067329574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 97868346441776) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 837769597188259894) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770743847) (lf 100067101294636) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388905489) (lf 7231916385199915925512) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057660081) (lf 6936741473815424745508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 83572547584016) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 12214501430) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385241) (lf 1098971776962347020) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 8707664936990316838954) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552427150) (lf 83568521232408) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356146207) (lf 1080973869785677896) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876163) (lf 7674728318260832927758) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 140753864376370) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 107212048007184) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 1008893186003435550) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 134154580164676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016382146554406048989228) (lf 12617973820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 711647915559436422) (lf 12482797626) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 123156845821996) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 1098986070345285640) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443654372) (lf 855785095276511268) (lf 16443654372) (lf 16443654372))) (node (node (lf 1261021641035644936) (lf 79172890640400) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897448) (lf 1008908577555447866) (lf 105565532897448) (lf 105565532897448)) (node (lf 614427) (lf 8781496932788888633356) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 8707800044979138199594) (lf 3473689) (lf 3473689))) (node (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 1080977168320561230) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 129752305074196) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 8707718990081450033212) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1099009163579473980) (lf 1138823)) (node (lf 26940786647049) (lf 1008889887468552216) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 14161182740) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399558) (lf 10940039198) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511147) (lf 837761895305265192) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 104462731952136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 13423370312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1080969475564830864) (lf 622638) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 729171) (lf 96766418878476) (lf 729171) (lf 729171)) (node (lf 1007731) (lf 8707908128071660404772) (lf 1007731) (lf 1007731))) (node (node (lf 1269899) (lf 9664299024) (lf 1269899) (lf 1269899)) (node (lf 138001260109995) (lf 8855337980866691924032) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 127552879132686) (lf 6510321741) (lf 6510321741)) (node (lf 3326251) (lf 1098981674983063600) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 1153051260938453072) (lf 4630683653)) (node (lf 101716168319113) (lf 86869472034846) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 14966980688) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388457) (lf 17181229094) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 107213927120940) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1080956277062467624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107185) (lf 17181802604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845489248239752) (lf 123156242038880) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4093943829) (lf 105565330604086) (lf 4093943829) (lf 4093943829)) (node (lf 1728663) (lf 8560027917512914272268) (lf 1728663) (lf 1728663)) (node (lf 141303352131776) (lf 8560145025396877279270) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282450497676) (lf 711652312061558808) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 499757) (lf 1080969471739166784) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 8781415869095107444750) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1153051258790969392) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 8855301933377975222302) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 134154580000816) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 107763951239216) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 107214598209590) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 105564659515436) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192777) (lf 1044936277747367944) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 8781415881189735350308) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691192343) (lf 8264852992934283558928) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 12214796342) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 8560081960708442816524) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 7010609518202224869418) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 10200924184) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 123151745450060) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 8781587005880947834894) (lf 1892547) (lf 1892547)) (node (lf 3424585) (lf 140750106329148) (lf 3424585) (lf 3424585)))) (node (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 10604183582) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 140753327775852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152620) (lf 15570763880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394321764486) (lf 105564055633984) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 91882494582086001678942224) (lf 100063611633710) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178546321) (lf 8707908112678497615880) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007268) (lf 1071957877390688292) (lf 2007268) (lf 2007268))) (node (node (lf 1261056275853262856) (lf 100065222246416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105565532782744) (lf 927843785873408058) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810643) (lf 8707800028486463782924) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 8781695107665167712298) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 105563317338136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028272) (lf 15033172052) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 1098968478964285460) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 8560172059089269456956) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 8560172060188781084734) (lf 1204363)) (node (lf 97318121824421) (lf 10201530392) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 14966620196) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 837761900606865448) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 7379562412976084877352) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 129751499767816) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 17181474884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97316511015049) (lf 131954482479180) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816619585683) (lf 123153356161070) (lf 102816619585683) (lf 102816619585683)) (node (lf 679959) (lf 107761535320076) (lf 679959) (lf 679959)) (node (lf 16846250171) (lf 1153051257985663012) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550660251) (lf 1008885489422041104) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 105558754033728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 828752500919402510) (lf 761933) (lf 761933)) (node (lf 3424565) (lf 1153025970023153712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 1099009166532264040) (lf 11074084997)) (node (lf 128105521225897) (lf 819741999237611550) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 2097363) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110461608) (lf 103365502009386) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000834017446539126980612) (lf 11544059948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 11274977320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 8781397851398063046664) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 6494001601647080685604) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 131954482544752) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 6936723446222775697420) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 828759099868315690) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 8264898033328603856920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 1080973869248512072) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 134152767782926) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473729) (lf 1044936280565940274) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 927828389892030494) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 116011631575108) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 130853695766576) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 900822190994817082) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 109962706092076) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8707709954294892953608) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107209818288) (lf 6936768495413189017636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893319) (lf 7379454313390888255504) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 864793388674187322) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 855785093665898508) (lf 15101272217) (lf 15101272217)) (node (lf 3440913) (lf 8707709972986590625834) (lf 3440913) (lf 3440913))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 123153356161100) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 1044942878038360132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370119) (lf 107212584878104) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 92364077383720) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 7231754255613330292744) (lf 5167996939) (lf 5167996939)) (node (lf 131957302001836) (lf 2097336) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 26939175854093) (lf 1008913531800387648) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030833321) (lf 102262634922030) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360086160) (lf 78074720927756) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147447) (lf 8707709969688055742500) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 102264245534736) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 102262635135034) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 8781695091172493295628) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 140753864310826) (lf 3522847) (lf 3522847))) (node (node (lf 819747502366670982) (lf 900803496411463704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197744829) (lf 1080987063925211232) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676933) (lf 1098981673104015380) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 8560226102284798001212) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 8707908141265799938108) (lf 90119)) (node (lf 1384489) (lf 927825094175735832) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 116010825875464) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 91270471270436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187435657) (lf 83570937323544) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 819747496258879528) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710789) (lf 90169080578056) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192058063) (lf 129754989428796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607913) (lf 105561169854510) (lf 132504104607913) (lf 132504104607913)) (node (lf 679955) (lf 7674485122781442850828) (lf 679955) (lf 679955)) (node (lf 135805928259766) (lf 8781505953182282924068) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667668) (lf 900799095412162576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528627387) (lf 1080966173204283450) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728667) (lf 90169483231246) (lf 1728667) (lf 1728667)) (node (lf 3326245) (lf 1062950678941237296) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 1153035866970128452) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 756691606870229022) (lf 128104984289447) (lf 128104984289447)) (node (lf 125357748953282) (lf 14966734898) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129453998121) (lf 12349390886) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 107213658685480) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 105564391079976) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 6272631650169745866760) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 17181573200) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559501) (lf 13826023502) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089973376620322978) (lf 837769591349788726) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777875) (lf 16375709708) (lf 1777875) (lf 1777875)) (node (lf 1711434935858593852) (lf 1044936279760633894) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 12684796045) (lf 6715326495137909162008) (lf 12684796045) (lf 12684796045)) (node (lf 4362575931) (lf 8265069192104676802624) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 8707601871202370748430) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 8781587024572645507120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 837756397747126302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 1071972720797663268) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 129753781469226) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 131954482479150) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 11543101484) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 8707628889501600137224) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 8781397866791225835556) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704458261) (lf 6862873421732043227152) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091763) (lf 113261912113206) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 8560054939110678544396) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 8707655929791062081578) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 8855211858086892765208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 109959216529480) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 8781496933888400261134) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 1153024870645727282) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 1008893184392724510) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 134154580099132) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194605) (lf 104465550524466) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431687) (lf 1008913531397734458) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695688721) (lf 1080958476085788716) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595529) (lf 8560145008904202862600) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315699) (lf 1153018272636338212) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 774698305845559312) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 900822185693216826) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 7674692288364302270476) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 7674728333653995716650) (lf 3375385) (lf 3375385))) (node (node (lf 125905692598437) (lf 8264979098121896673304) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565935550622) (lf 113257751412814) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315726437) (lf 103364025614356) (lf 7315726437) (lf 7315726437)) (node (lf 3490127) (lf 134155989352552) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8781713131959281877052) (lf 1204357)) (node (lf 26940786663433) (lf 83570937462808) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 134154579705868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040927463) (lf 12349374500) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 1008913529518686238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238057828838834188) (lf 100066832859176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 97865662087176) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268750) (lf 114361960628286) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10035389073414974177288) (lf 1080973874818842696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080969475564863656) (lf 109959216431150) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12544200349672429731908) (lf 90169349013516) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1693419988264484952) (lf 8560226089090658467876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3959676955) (lf 109960827043856) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276715) (lf 7600959383852160712768) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 97866064740366) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326247) (lf 7674692308155511570480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 8707908152260916215888) (lf 4630585349)) (node (lf 101716705222821) (lf 94568603549726) (lf 101716705222821) (lf 101716705222821)) (node (lf 125357547602052) (lf 14966816828) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404873) (lf 129753513033766) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 878304193461829676) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 109962437656616) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 8560027915313891016712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 17181769832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638247921714299016) (lf 1335380) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094058533) (lf 102266795671606) (lf 4094058533) (lf 4094058533)) (node (lf 1777815) (lf 828752500785184780) (lf 1777815) (lf 1777815)) (node (lf 17248944352) (lf 8781496947082539794470) (lf 17248944352) (lf 17248944352))) (node (node (lf 120956615032972) (lf 711652309645639704) (lf 120956615032972) (lf 120956615032972)) (node (lf 4362575917) (lf 12885590080) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 7674611224670521081870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 1099005864239235120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 25841543503883) (lf 102265185058846) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 1044957720237375526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 12349472816) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611021453) (lf 878307492667850806) (lf 11611021453) (lf 11611021453)) (node (lf 25841409253391) (lf 7379535393577343860780) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 7674638242969750470664) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 7674611236765148987428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83572884127876) (lf 6715326490739862650896) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505339063) (lf 1008906380142968886) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 1153014972490792972) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 846777896424407082) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 1008889885857529880) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 131954818023496) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 8560172033800502018062) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 855787295641944124) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 1008913528579162128) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 123155906297886) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 140751649931332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 12752191550) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600770206283894702214) (lf 13087752250) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695639569) (lf 1080958476622889004) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178595473) (lf 8560226073697495678984) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007282) (lf 936849888569327652) (lf 2007282) (lf 2007282))) (node (node (lf 10330573011789929414664) (lf 9664053264) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897432) (lf 102262635069498) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007643) (lf 1153024868095590412) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 8781587021274110623786) (lf 3490073) (lf 3490073))) (node (node (lf 1026913085091496068) (lf 864774696439644184) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 13825409102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 130851816718356) (lf 7315693605) (lf 7315693605)) (node (lf 3342673) (lf 1098982775300014140) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1153052359107919932) (lf 1204359)) (node (lf 57727649128485) (lf 123155503644696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 14966489108) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 114360215797796) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793767399556) (lf 13087522846) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 8264979106917989695528) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 107761266884616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946281) (lf 127556503011396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 113262784528460) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827363070096) (lf 13825065006) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974937) (lf 12349177868) (lf 974937) (lf 974937)) (node (lf 1007723) (lf 8781695104366632828964) (lf 1007723) (lf 1007723))) (node (node (lf 1532059) (lf 8855364976076177129488) (lf 1532059) (lf 1532059)) (node (lf 7010609527555859234970) (lf 900825486644019264) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794717) (lf 16375726094) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 1153024870511509552) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 140753864622160) (lf 4630814725)) (node (lf 128105521160357) (lf 10603577374) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 15839420524) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 96768432144426) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42332338626571) (lf 1008913530458210348) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709976289488486564) (lf 11274911784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 828753600028393480) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 16376512622) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 123158389522528) (lf 3422724115) (lf 3422724115)) (node (lf 169328817618980) (lf 900819986133090358) (lf 169328817618980) (lf 169328817618980)) (node (lf 1827015) (lf 8707601870102859120652) (lf 1827015) (lf 1827015)) (node (lf 141303352131776) (lf 8560226090190170095654) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 120958896734348) (lf 86871619387416) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457315920) (lf 828759097989267470) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 140753864359984) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 105563719991326) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 140751649767472) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 114361021104176) (lf 16846282987) (lf 16846282987))) (node (node (lf 25840603766799) (lf 1008913531129298998) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 900814488574951468) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 7231970428395444469768) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014928) (lf 1098971778572959780) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691241495) (lf 86871082516496) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 7379562422871689527354) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 8707655913298387664908) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 7231970447087142141994) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 6863008534118911098904) (lf 1351843) (lf 1351843)) (node (lf 11732412989545260630046) (lf 8053751884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892515) (lf 8707908115977032499214) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 1044939579503476798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92918464454791) (lf 878296495538143256) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 774711502937882664) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 140753327874156) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 15839199340) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394254614662) (lf 107215269232704) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 91882494649641645491159056) (lf 12214255662) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353681) (lf 8781695088973470040072) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 134152767963172) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275853246472) (lf 837748701165731856) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1531963) (lf 113262180548666) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 8781587004781436207116) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 8781713122063677227050) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 900803493458673688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011888) (lf 131949449314388) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241477) (lf 1098975076034150420) (lf 15638241477) (lf 15638241477)) (node (lf 3473749) (lf 8781532987974186729532) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 8560226103384309628990) (lf 1335435)) (node (lf 101716168335525) (lf 6715371534432717832222) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 14161362986) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 16375906340) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 900812295390167080) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 864783492532666408) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 130851011411976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913457) (lf 127557308317776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059465) (lf 13087211596) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 15033172014) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 114358605185036) (lf 974919) (lf 974919)) (node (lf 138004951548090) (lf 140753864261668) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 1008911876090331200) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843421) (lf 6936714440123032567822) (lf 1843421) (lf 1843421)) (node (lf 3522869) (lf 1098986073029640240) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 140753864818792) (lf 13221568645)) (node (lf 128104984289417) (lf 819742001653530654) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 1004393987374891044) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 104465013653546) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270329483274) (lf 13087637548) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709976289488437388) (lf 1008898683561574440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 6494019600652427411464) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 828753601907441700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 100061195894838) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 6494019602851450667020) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 6936768498711723900970) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399822) (lf 756688308335345688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565801365676) (lf 13422395464) (lf 105565801365676) (lf 105565801365676)) (node (lf 1153045214564942040) (lf 7231970431693979353102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 134152768077874) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1080950779504328734) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 127557510299752) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 16376004656) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 900827140340645946) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416622125) (lf 1080958476085723180) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 8781496930589865377800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9445818464106941382832) (lf 7674638258362913259556) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 756683907336044560) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 936849886958714892) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 8781496949281563050026) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 7379535382582227583000) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 15033172044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 91269397528596) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 134153573433412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432581) (lf 107212584943640) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 92364614254632) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 78074452492296) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 104466221613116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 1080971125838446656) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766673) (lf 12482723886) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 6051171644292049518604) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986896951) (lf 8781496945983028166692) (lf 7986896951) (lf 7986896951))) (node (node (lf 119309428007061) (lf 7379562399781945344016) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 12482936890) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 1099008060846604300) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 1098976177424842800) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981128999074) (lf 109961363914776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691389105) (lf 15033368672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 1098982772615659540) (lf 15906676901) (lf 15906676901)) (node (lf 3408215) (lf 8707800054874742849596) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8781695117560772362300) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 113259898847256) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728433) (lf 1044957718224109576) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449944167) (lf 93469494558756) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261177481) (lf 10939990040) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 819747496795750440) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 91268592222216) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796814) (lf 130854501072956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361882121) (lf 109964249628744) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030800529) (lf 12885426222) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 8559928838321111941132) (lf 1728707) (lf 1728707)) (node (lf 1693419988264484952) (lf 1098982773689401380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7969822186296669536392) (lf 7600959357463881646096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648939) (lf 131953878499386) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056395) (lf 91268994875406) (lf 2056395) (lf 2056395)) (node (lf 3162407) (lf 134152768061488) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3195245) (lf 8707908145663846449220) (lf 1089541)) (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 109964384813188) (lf 1728696) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500509225) (lf 103365233573926) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 1008913530189774888) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 900812289551695912) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 129757942218856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844559497) (lf 123156241842260) (lf 114910844559497) (lf 114910844559497)) (node (lf 1089971177395601554) (lf 837769591886659638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 17181016076) (lf 1827033) (lf 1827033)) (node (lf 1711434935858593852) (lf 7231970444888118886438) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 14832279693) (lf 6862900447727854010392) (lf 14832279693) (lf 14832279693)) (node (lf 4094124077) (lf 927847084408291392) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 8781388847497343172622) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 1153035865627951152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 8264979101420431556638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 140751649669156) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 16375955498) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 1335342) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060967) (lf 6863008545114027376684) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 828759097586614280) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347153) (lf 6494019616045590200356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704425477) (lf 8855121781696298680336) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 1008906378532257846) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 8707628891700623392780) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1098975077510545450) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 94568200896536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211759) (lf 13422461000) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 1153024868229808142) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 8707718984583891894322) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 878307490117713936) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 86869472346142) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 140751649865788) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 114361155321906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 12482723875) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 11543412780) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 7674728314962298044424) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 6936777502612443775012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 94567664025616) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 109963645616186) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 8560136003903971360780) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 8560172049193664806954) (lf 3408153) (lf 3408153))) (node (node (lf 774711505958748292) (lf 8855274908481676066840) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1581121) (lf 13825114190) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 107762072190996) (lf 7047258181) (lf 7047258181)) (node (lf 3539279) (lf 134156257788012) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1099008064067829820) (lf 1335429)) (node (lf 57727649128487) (lf 10201235480) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620096901296) (lf 140751649472524) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577798375) (lf 103365099356196) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90673421238059478307602444) (lf 7379535391378320605224) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 12349145096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436235982) (lf 127556100358206) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10035389090457605750796) (lf 109964249989192) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080961228892078224) (lf 13422362670) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762089264516544363790356) (lf 91268860657676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206716307046488) (lf 8707800041680603316260) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302683) (lf 927820693310636048) (lf 1302683) (lf 1302683)) (node (lf 105015911211163) (lf 900825484228100160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 103363622961166) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 8560136023695180660784) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 8781695128555888640080) (lf 2483134469)) (node (lf 97318121808009) (lf 864777994169073694) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 14161576004) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 130853024677926) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 107213927055404) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 927833887450169384) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 8707601867903835865096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363565) (lf 130857722298476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 936845489248256140) (lf 1597524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094058517) (lf 864791189114060854) (lf 4094058517) (lf 4094058517)) (node (lf 1728711) (lf 6936714439023520940044) (lf 1728711) (lf 1728711)) (node (lf 17248944320) (lf 1098981674311974950) (lf 17248944320) (lf 17248944320))) (node (node (lf 120958896783508) (lf 8264852997332330070040) (lf 120958896783508) (lf 120958896783508)) (node (lf 532541) (lf 1008911877701107776) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 8560054940210190172174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 8781713125362212110384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 7600923336363444011038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 116010826203184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 103365904662576) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 900827140072210486) (lf 11610988677) (lf 11610988677)) (node (lf 61026049810471) (lf 837764096744439852) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 8560081958509419560968) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314353) (lf 8560054952304818077732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 6862900443329807499280) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 828759097855049740) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 1044936280029069354) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 1080947480969199640) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 13422755912) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 1098986070747938830) (lf 1925351) (lf 1925351)) (node (lf 3375433) (lf 1044938479991849020) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605864921497911300) (lf 1080971122617221136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 1080950780041494558) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 140751650029648) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 13154844740) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927820697673220230) (lf 900825489529700416) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446929) (lf 131952938975276) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 8707800026287440527368) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443654372) (lf 1044936279626416164) (lf 16443654372) (lf 16443654372))) (node (node (lf 1261056275853262868) (lf 6863008529720864587792) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717040758936) (lf 12482871354) (lf 101717040758936) (lf 101717040758936)) (node (lf 104576584825608356753915930) (lf 1153029266142167052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 1153035865225297962) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 8265006119719660945432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028284) (lf 1080987063388209236) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 16375775252) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 1153025970828460092) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 140753864458300) (lf 1335431)) (node (lf 57727112224777) (lf 1080947481506611224) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 116010825973780) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 819747502097350696) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 837761897721184296) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 114358336749576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 129755526299716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015053) (lf 13086916684) (lf 97316511015053) (lf 97316511015053)) (node (lf 3959873587) (lf 8053751854) (lf 3959873587) (lf 3959873587)) (node (lf 729111) (lf 103363488743436) (lf 729111) (lf 729111)) (node (lf 1007675) (lf 8781713118765142343716) (lf 1007675) (lf 1007675))) (node (node (lf 10671579283) (lf 113259361976336) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 109964048269376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 17181032462) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 8707718983484380266544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 128104447385737) (lf 6863008537417445982238) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 15839518828) (lf 13490512007) (lf 13490512007)) (node (lf 132506789159081) (lf 97867943788586) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217707533) (lf 1080971124496269356) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 1008898681950863400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 6936723444023752441864) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 17181818990) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82814444134824463330082835) (lf 15033720928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 169328817618964) (lf 900819986669961270) (lf 169328817618964) (lf 169328817618964)) (node (lf 2023647) (lf 8781388846397831544844) (lf 2023647) (lf 2023647)) (node (lf 141303352131776) (lf 8781695105466144456742) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 6862945483724127797272) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 12885884992) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 6936768483318561112078) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 846777896961278002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 837764100167843978) (lf 900806794946347038) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 134154580017202) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 127555160834096) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 13087719478) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 8855337969871575646252) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 7674692286165279014920) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014896) (lf 1153014974101405732) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893331) (lf 6715371526736136437776) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 864793388137316410) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 1098975075497279500) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 7674692304856976687146) (lf 3326223) (lf 3326223))) (node (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 688204) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 8781695092272004923406) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 1062953978012991550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110510650499207) (lf 878307490654584856) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 94569274638376) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (node (lf 131957302050988) (lf 15973417070) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1187857) (lf 105564055699520) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 864793387331960878) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670280) (lf 1099008060578168840) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147507) (lf 7674692301558441803812) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094462613) (lf 8264979093723850162192) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638710399027) (lf 1008908577555513402) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 1153035863212032012) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 1099008062859870250) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 900803493995544600) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691421881) (lf 16107044948) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 1098976175545794580) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 1098986073834946620) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1153035866567475262) (lf 1597579)) (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734143692805) (lf 14966669354) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 17181212708) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 900827139132686376) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 864783493069537320) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 16375676936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856716849) (lf 129756331606096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559503) (lf 1335372) (lf 114910844559503) (lf 114910844559503)) (node (lf 133602945163411) (lf 16107044910) (lf 133602945163411) (lf 133602945163411)) (node (lf 581655) (lf 127552744914956) (lf 581655) (lf 581655)) (node (lf 208915397443676) (lf 828759099599880230) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12550627467) (lf 9664659472) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1080969471202000960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 7010501416418004992014) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 1153029268558086192) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 140753864851564) (lf 10000375941)) (node (lf 128105521160329) (lf 100066161770526) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 1004399484933111844) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110232232) (lf 107763548586026) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797121270128132100) (lf 102265520603182) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 123156577386536) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523123217) (lf 6936741458422261956616) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191877809) (lf 6936723459416915230756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1335416) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 100063611813942) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023575) (lf 828755799320117260) (lf 2023575) (lf 2023575)) (node (lf 3293443) (lf 7010555475006696325162) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777367054) (lf 92369177608216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 8855365006862502707272) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 7674692289463813898254) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 7010609522600271380530) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 878288798419763216) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 86869472280606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 129756533555308) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 17181311024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 107214866579514) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 11543347244) (lf 26941189333009) (lf 26941189333009)) (node (lf 101553901350691461298454544) (lf 1098981672298709000) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818463007429755056) (lf 8560081973902582349860) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546515) (lf 7600815242275805528080) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1044936278015803404) (lf 761939) (lf 761939)) (node (lf 3490065) (lf 1098981674580410410) (lf 3490065) (lf 3490065))) (node (node (lf 3020234789) (lf 837753098675372056) (lf 3020234789) (lf 3020234789)) (node (lf 105565935583414) (lf 131949449314380) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990819) (lf 96766955749396) (lf 1990819) (lf 1990819)) (node (lf 3408207) (lf 134154378739792) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454789) (lf 1008895936929988632) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477755949) (lf 1008898681950552104) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 6936615357632695353352) (lf 13893197963) (lf 13893197963)) (node (lf 13503521126143666995246) (lf 107764756545596) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175854089) (lf 105564055994432) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607917) (lf 900825483422728238) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898621072) (lf 6272532573176966791180) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986798647) (lf 1098981674177757220) (lf 7986798647) (lf 7986798647))) (node (node (lf 119309428007049) (lf 7600923328666862616592) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665754) (lf 8855446063959214129210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 1153051256375050252) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 855785096081817648) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 1080947480969445400) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197744825) (lf 16107110512) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1098986071150592020) (lf 16443547845) (lf 16443547845)) (node (lf 3473751) (lf 8781587031169715273788) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p25880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c41a1505b89ca416a3dac5a30f692146385835986b22142867c3c502a20fbc86790e6a227168c17080d522260fc28abd0532206455687587b6a27b155c89e5153874a1c5c86c51298a9e44a28a8c3a91d150d66429883e86af0d5c29f8358a2071c5c881511ba2361c1a8a7c5770af20e62288c5010a2143de2d490f6a29b145c8a5c5210e15452686783f2a28f021483451458b4a1cac8925143a0d606b28a0d065107d44fe03e8073004943662cf854f0b2a436289ec16f218a41323d4c6fb0e151e861a0837f0f42214c3d4513b8a0210742865139806e034289bc5010a921664288479f90ba1e7a89ac7f110a644ce41f870a9f730c5c7dc51098b3a063c2d481590ab616b483a85bd07f60ffc0d89109035d44c6385909fa13e1e7a3fdc85d0ff6148a897c5a509de15642dc512d865a3832870c59121c144ae3988e7a8f7f1f043df5129a1aa412a3f1c8390fc5449e0348172a09f1bec827512589ea16fa891c6210e1944861eb83b7081544160c79104a23f14242c6511d89da12b288dc51d089d44662d491188a6f14dc29f911987b241423bdc7c10ef51e8e42187a2a22f05bc868c80f0ed3210c3b448118cc640fa3dad0d103751dc63da87bd10ba204c3b88811037615942d85107a20e1dc287cc59f098e16ba3bcc77921f20fc288ac0e70951444e3de90d7037944464098810a21f04ec191409582a2439a049c09300120252886c501028a1442885c717074a1c8a871c3af21c544260c4809f00a643ca883c85d101544162d483db02ca071a881c3a90e45038e0b180e28333066406f81c4a20316740d750df8a96140486f50ffa09643f61f790fb902243e640987bca1ef0f740b29050a1eb063438b85a302aa0c5c1e7837f0f52214c3b981baa1e7052c0a48024a1e316942ce85bca1df10cc23850eda0c61c8a875c85310a143a62a585010b32051486f50e78b460f140c681ba866f0c5c19b50e58fee204c42c872288a311443e8c7f110a61f42871c72320c6412a3f9c8430fe5438628085450a22419c82550df8a2205bc86ec7f110a61d9a86dc1590309436639185b120c7418c42850d790261de286ac70b21a720444098846a1a30fbc867c77110ba1ed2866c15920a1078601a81e0a197028c4c3478780de1e1c42587488c33186c30c8540a193196434450a383ae186c85150c78bb6173c02b81fea18b211c3b6c8130ed9430e2f8863a88a717d4229863ca18317c433a50bf8ca6028c150825ca17b02b42c650bb8ca6096285cc6c50be2184c112863a905b076c41650b78c960b5404d824ea16b184c1129098a16702a412d50b18f1e1df2857c1db0dca0c9a3e4c8090f9142b684a877ca1570a540518256a1530a5412e50a7886e0092852c1db002a0c9a848c5f32121428e03082008bff011c2ff50a18c9a19ca0cfc19f033a009284fc85d10791ce639c80068e771cec00347978cb6163217ac79705e9411e0ea90468edf05cc3a3c7470edd07b60ea85f703d942762fe909b83aa07b2216c4150859079e0ea8041055a079a84cc05b03fd425e30081e983aa07a2416c13b17711d063a0882ca12b212c3c3467b8132123433d8250a1270754024860303d9193e32786510b191e5e3c3884b0f2d07e62f0802503f21784012870302ce0d72848c6e10dd5410610d81d5212207ac2e285c720814246004800b03fe173c12d508f8ca6096a846c6c90ce507be0ea800b03dd422e0ca8398a11307540f7442b882a0124301842aa10f07542fb81e88f1f212c3c7504183fe004c12d4bd1a0d606ca5dfc82b0ea720243a9483b8ea21f1e41d87c697731b841944ad9813209d405f499583aa079a4c7c1d50092180c0f5482990521e0641d878093131974057825c90331d3c05f473d8e7a20642e149878cb2096a33dc66b0f1e212c41246778cee171c33d44c583a2014416681f281e721743b840f181e2004c07944bd898a263c25e84c909662652262c4c5097a262425b8986898b13145dd84b9177d131626884c5177126460ed8191032a0ca24c7c4d7099612fc5e84985a08240f225ec98f132212f44c24a75809e18240f9462594ea189456c5041a07e1a5482050858a4e14940c99083815e1632053c5270a4a029c055858ca10302a4329825e8fab0fcc42088430f711d1618080cd025d1d0e42288470e861d143ea876d089e147c0b8507f908a41f641c87d4a0f716942ac84f10b75038e07190748c831b3431fc6410b8a18fa4e7c2ef05c2273a83cc20f040e32b283bc015001205340d65075831e071282dc5a720b5114e22e84530a811a2e32c868aa0e7196c12d50718caa1a1a837c39d08e71c6c38c85e088db11cc294846c8bff10542ff842c8caf075430181ee8cab195c32a858ca0db11f42c68655095d41ae0c88193004941a62ae8188a0cf2034832c8530fe1418e429880ca0c311dc248505f9c2608b4729505d9a1a08b468947e58e8a1f9282dc4330959416621985a509c612a2347c65904bd1a3634785cf0d19415e0b9877110ba1d921cbc25704b6065432d818b8cba16320c0c18b0a5a06021cac3970b160e5282ac6070c961a02829c3a307dd41460cd81c6a09f0c5c1a0504d8aae1c2a825c59f0a8a16442d845ad831e071a052c5510b59028605080a50b1941262ed85c7208f01140f7504582760c9a821c1cd03c1) (q (ReplayFast.packedGroup 6 0x129a386c0690c421c32903c3d301aa06fa902c65d015e096a901c5fd2403010484446358b8e096a317c62f0c6a17828ffd0d32319200640087c908411db603391eb108e1db40b951fd83d600240ff40a582a202928fdc0d7234147e62cb9061233614328fbd1410e0d47d638b87fea3e71bec3e6c70f0f9a211a3d7c37f0f5e216a8f8d1110b6147be0ae8188a3db10cc25351eb8c461c3a8f4c5690929479e04281808a7f14ac29f8182a3cb010c21351e38a7e061224ec42f0939465e2c88545098e10748cb51e181ca00928e1c5910a8a470a833c4c7083a419c2d751df885e2102883d1070b5d47760418180a3b705640cc80e321e5476618e86e6a3af107481051d58fa6201c88d50bb8ada42ea8e9c63709e60c1c2368249008e4746301842ca39f056483a51cd9d3a38a41058e14a39705640c451c9879e06340dd51c781a206b28e2c15b2311413e1e7904ea38704fc28851c180ae090a8dfc0430141114620e859708a2143a8ded1350a2146ee0218428a3731b9482251b78fe21c7a8c2c0b3230905b60a880d702da1dd63b48774a36b027c06851a78b3a06c2323c4e5234d001e3238006a36712542b4871ea21b166488651b180a602328d7c1511083035c42047778fc61dda0b7d14b02dd437686e816a8143028406851ad88fa1a0c25348098c8a1794314866b1012207a862d19f20491c368d190c50e1946ae01c808c8fa31f4428651a98152261a3bac7750fc221028b9d1730a191f963f288588cab00dc06880130119129632a84a50901469e21984a8a34b10748ce51a382a605ca8d0c42f093d467e01e8426a237188488d41678b3a41ea0b0c16702c146762c8904b20cf419c286448f883a143c247919b8fb21fd28ccc79f209d46560718119018603248ca485d90ba41d28cbc50f20ca20342d751438b3a450a8cad0752303057c012517f838a066c1ef51718a5a41d2379d1410a191bb637985c90dd944ce2a58599223b144486f90650a4244ca871c59d0b75110637d854b0a0216648c6883d107e1fec83284410a1915ae2b5849ea177034c0dc50a98bd2410a83cc59120db16bc833851094eb057c09e485d81a6127a003c0071001214e0a891808caf012432b449d88ee1272426c5f50849212e0b3884380b215020b0c161004921062d0917e8cf717ac33d48398b2a438a3b8c59f0ee11d0e2aa8742872f07641cb48318aba45c2417c5a720d9209e02086569047169c88e41e18bde078240dc1d92175205e0ec90a89027083483c47c1842229d20dec5a3037916d62cf85b483e7073c0f9424f83a2093a128c1d104a11086208842088471044211449f8b42127a286c5010a1916ce2cf85b28383168c0e041b98b4606e20dfc5a3037d12762d0849c8943168425047af8f821eba3cec7c10f3915be409856e8f9b204c3e6475f90261d7a39dc84d0e751f1642687c48eff21343bf4809909a209a3ecc8390fb11d7641c875c900f210c420479b90861e6a3fec8530ff91f5e42987d68f2b214c3ca47ff90ba1ffa09bc85d026d1e9e42e87a68f671ecc41848058f66208a3f6c7b30fd91f2e3d987ca88632024218474b90121d2a2e1c84b0b851ce642587389007212c41745c3902e170a400c81b0b8515be403856e8fff200c2b747fd900a15ba291c7ff0a451f3640085228ec71ff429144318f9a10c209bc763026d464e30481f5839e07d20ddc1550b4606ea2d7c59f0b5d46460c7918f82b2071a8c6c6fb209945b62ae916ca21f076c88750b783a242da859c1d9216542660eb9098a197076486540e38b52038a83ac5a920e942060ec90809773076c5dc507383b241ca347c1d90d1d109620a84248dcf1424373413d8a1604f20f5c1d503d508060eb82008407075c101425783b2095a2dfc5a50b7d16f62d285bc8b7716942dd45b98b4a16e20ffc1d703fd07f60eb81fc83f7075c0fd448188321202213c415084d10a620a84288953169c25445c18b4a170212fc1d904bd09660ec825884bb076412e425b83b2096a255c5a70955129e2d384a6895b169c25644af8b4e12ba194c1db06510cae0ed832a864f076c193432383b60c8a192c1db064941160ed9044839716a40e541c58b520712828c5a920a1071e2d481c6839316a40e450bf83b242fa85ac1d7216926260ec8988a0830a44820518b8192030c8c4c02521e6055c0c151258b3a169489251878b3a16942ac84ef0b75461609f81ac8b5b16a42d651838cee198c73a5181828a05ba8bfc1b90ad6127a8bec015029902962a8859f02e64344052476f8ede20528bdc037011545e62e8863aa2ef051486f5175818600920ccc5a9033145ce20d846a8fb7216440987da8fe31fdc42c47678fe21484429876702e116c62cf85b0a2e313cc04281830a7a11c2866c5a5219945be2d1815103751f4e42187d2a2db05640428182a22b16a421984e722291c3637d870ca2d702cc24a51698fba1f3a287c5010a1d2b5e311862715ad1cfe217844e800f001c404873e930f07644c3516782a205ba8b2c2071c99458e04284f3026145860338172a2bf06048aec18302ba0daa8adc46b211f14f40c147f790261fda3b0c7c10ec132ee3b4875a996333d4658820b19751f7642e87dc82eb0764847416b82ea145c0b551598ed21ee241bc6270aa601ac21784bf089d0d0e41c883683e3) (ReplayFast.packedGroup 6 0x220c3ce8361249a44a24ecc5d70ddd2736043927a938327344e08331065e383a4e6cde11cc60ccc70549c386ce001c44192670f3a0d842ca85b11267203c40392510e15220e4418bf8910b0ea487a488386ce286c59588848f5b03248ba479d800e2cac1b383610f5a2d34509879d17e2051451e479d97e2152c0a28933126a063c376910d0ff21e7493c83b722320f6444181ab1bf6058c0e483b3013e2ba40678024935f13cc0994927832e29d23d2c3cf02aa0cd40c687a521ae0702441c15f223121fe38583590e511eb60038b2b06ce0d8444189d70f5a26bc0dd89e506ce001c59586ed076e06540d58def1d120ccc1d98e1d13860874116829b1c6239744e682bf1c8d1eb6440887f124e1eb44ec89e4924f063c1db83d9223206ac37681c902c6057c6f78e89013e009419980411c39220e0038b2b06c2220c4fb8885124e24a45328195076e0f6488c81ab0dda07240b1815f013e009474480cf07662b8a4fbc88514ca4a0c5bb89d98dda0ea47348e8906460fdc4d2c15f0b5925d60c781ae910b05143768dee9107001c5158bf28f5b275c18b89e48f4f18a43b2c06f0e96208227ec4a309f91c9e23b84a08e4b0c9c1cc41bb866a06ec8e4470d82c6460237fc5490aa627da2b7c55909e211c219fc4770ff90c9633187170e49051e2ac84ef0b81050e20e8e9a800f0d9c59589a5000e050c1928146866f44d4286433582aa413a192c6fb0a92166442841478b3a27544f581452481050e4d28b2b0b3a27541b0814316fa1bb42ce8de513aa0c5c19283a9028d0c962ce85a5080a0fdc2df85bd09d6149419a83250646175c372801b032212042c64335862e4a2c1e78fc8828f06bc7e181910645050e5958de514d22694595859d13aa0d840a183ff080a06bc0c8832316fa0c5c1e783a91f7d050e4d28155000e1bec595859d13aa48ac0a3814316c906ee86b87a4828f16742de85430b7e12c44d28155000e2cac4ea8367028e278c4ba806923461d9407987dd23be2dc491e870d16f1051e4d28155000e1bec0a1c317031a0f3c1a087a521ae06ea003cbf906ce2cac4d286ed0b3a27546f2921f000d02760c881ae800f14049348885110627a44d98317031a0f3c2d185990e2e0ea41bf87ab0f5a1e9c3cd87a321ae15bc4278337066a0cfc1a081c10e4e051c0a186fd0dfe027402885ed000d26961b089a516920d9c4ec81451656379492c49a5965637944d28361169537962ce818f035e101491449a5965616744d289d5832a0edc0d749c19bca0cb46ed49a596560d9c1b086ed134a0d9c1b089c113aa487e0a28dee93830d9c1b08717075228ac90f89c10812100c80b49c187520d9c1b0929513820eec7445295875216741309293035e06d47c9819303220c8c7e183311dfe01049259089201e171c134825d1ebd4a4e2028eb8a43f37ec20183bb1bea487c4e04a2b828a437a4d2ca37134a1c5c1d481451bf6100c1dd8a2b1be94a4606682bca51f1c5c1d490d8a51b1654428528ba5162912515d21f1455437e0a8859921bd4a2e18b8fca82db10bc0b652898b3243968728510a50f03d427580eaa50b1e043a8528396ee0c5c5a352818a9649fe2cc910d245f1fcc917527d8cd21c9286ac2b321020af2595d0d506ce0d84595527b8c6e13cc2365279866e2e02939d27324f649e479e82831a7949ee131827904ee350293cc26b04da3542939d2731db634ac1388ec6a4e749cc694827d1d9549de131827b04ee3d6a93ac26b04de3e42939c26704ca34ba8bec00922f949c6022926f8c024222936c00b00360532933c54f24cd49ae023842c82db01a40b6526982aa054c4d952678a92155c50452658b2e144222ac46108aa1502931c6110c1e1502930c5910a2127e62a2854b0a8e27e292fca0d0aa22fc292ed1410a21466e2cb84952336144292dc26b04ee3d22925c5fd05624222918c6fb12e5435637690d507fe3ae286ad23106ce0edc0ca813f06c249740d8858f0b3a496c928924b0a9e43542d8525d8dda48c41b383b7027e00fc0a6813b072a497414d923f9d1248fc734525d8dda0d9c1b0925b1d120ecc573525b8a9244cc2cc924d237949664ec8a3d1691495e3768eb8a4ab1524929c5972379143e20e850ea4a31bec5a5524ba4962822918c13f2461493e38590d30b5d493637d89daa49749242ab91bd17e5492637d8b4ea48f1b8c82252458dc24112921c00b04b5487e1d985490b3214443fc87f30f3a215419c827b0e4d28f62cc921f21be054451e52418b32487a8fcc41d23f148fe1968e1ca47b13a42df523b854205d2918d2310b32166c5ea523197f20d9c50d8361243e2d4a595d231165548e620285bc9657286c09f8bf90a96166488687f310aa440c90f8b2aa46f00fc0a65231827e0d9c1b09230a46b1524919c599237948c69188a0f16962df48c683370f3a2122918c5490b3246f428886fb0fe62cb4917c855220548b620e8e98866f0ea419b522b8ab216f2914c5bd07ee14b40e35227888e3a6a428c8512205489667d8c7d020a362a3b8c3c902aa1dc41f7522381120d940ae9068a44314a42dc5211a42211a290fc15321bd48763098202a43743ac3b952198016023290bd0eb0e4548560548024a427028c12d517b80ae45ea908c03d0859483e20c858ca41b4634869904aa41716442d752098a52))) (q (q (ReplayFast.packedGroup 6 0x14160aa9206886315148ce41378a0a04da209c413086146de2ce91b69807088c60152418c1a49028dcc03b23711bfe2ab86fea21b02a412b41e18a9644320e6c1cd03c142ae0ec90aa90370a5c40d529982b24462948c36302ba4a62705c4ad095610ec70544a581561292917c19b038922b617e88ac91730e9419248ad87761ca606682b88de33dac7d182651ff9091e17e9290840722b42e580110832105c00f85d300321bc41dd82fd019a102c0d58729224206541ec81b104061674396824721360af435786c7094e03d409742478106091c36681328de3172c00885d300324224378808323ba0c0c12087292242080a378c8b50b96176433c85dd0de222e418488b71fcd22e62e585d90cf222e453b88a10cd23f9a45cc5cb0022422495448b58ba6172c31e8ca30c7522b62ee85cb0de23fa2394c8ad027e0ecc45c88e3116a166428887f310aa1ca433488de917304fc49785990e2e439445ac5450a92151c49a890f230e33d2459c545251122b609f88b5116622b438b83a9117122d645a85d9003e097c00885cb07764c3417e80cd0566426c04181330d8e19c245ac5d9003e097c00885cb116a0eec17e80cd081e0acc1b3909a916b4aac09f88b3115a22d42c88545245e144245cc5990e4621643fb85110a9222e2986c5d9003e0bf406683bb04be0ae2915c59b0e3e1ca42b483a1092a02cc0d548b7a456198c33488b6a457246c33288ae9d8b10642ec84170ba613ac9154cf5882a105c2e985cb0ab213c4234846b010e18ea658ccf51962084410b8ec4a6171c742c6492b8a8e154c4955309a5164c1e40690eb22054c168168fa10d3240ba915c689094d3cde34484ae9dbf08bc0f54ec3927a19f44644cf599ea3cdc1048f14997348ac4984ca389e64bf2409cca31dbe204c761821319714c0e20a84170aba11ba980c1dd23be0a1492c438f871e163297fd2791ea209ec79d527984c609bc7c24915a4f20ad2484c915096a131c4844915922a12ec48352fd882a105c042855d08d518c62ae86309e43353c6b082691a7d3b7e6518ccf1dbe082479052fb84624b9297cc2970ce94bde47a841d11f14bd64908913083a24ba40bc0a3102d4bce070847f095146de27585be8e4316648db85108ac71c842b18728a557167495550798a9e41e2978c00900260342600d2dd18014bbe02191fd8bf610b263ac97b079e25ca634c613043617dc8fe4c4984ae096400592e8986f31d463482851891306e6168c37050a306a91dc1db03b20e723e0c0a32475073e0e787c0a2f704841854c03824245ea600cc0118054bb62e7825aa5d715fc2be85a925be0e62914c04124514ba62e381ea983f307c60d52e78146095a60fcc2304c6307a972c5f725c701040f552e180ae04aa96fc34b07c94b7630981fca5b7085413c8a76a5b3184c1a581fca2df06348b74c518bee08dc621c03b03d5301e037874b0f0530066008c070426310a600c215180130fe36090c2980730fc601821718a14b5e4aa83c512f54b1e9638a549803086460052d58c2e07f2580c05b03f525a658080d712d14b4e322866aa5a3126c82a52cf8072023a966c05703fd313602b81fa9897015c30981fe987b312c9668c3d042a3132966c20f040e310a625cc3f18a2082c62552cb81f202e2964c7830ea602e2963c3cf16bd4b1630b81fe83eb013c0fa52c38d3a4b063038628a57f014416b860b03e54af604f80eca5771aec34652b981521a3a95bc80b2417151490552b58c524ace402878ca563014c07652af8c2e4262858d0b1049d4ab6054805b01e94aae2ad85bca5533bd47f282151f0d4a9e0159042a54b17f414e8678a547194c14b90b2905317b494f88290cd54a8630385e9147a4a7e0179042a53b116c215529b819a06aa94cc55b03094a5e3268670a52b1a1421c84a68c63021441881830c6214f4216846aa51715342da528382ca0f6c0e5527b9aa23b6c1438f90a4f3096412f80a30579117e01e85f508be10a275dc6530bfa0a7433a4ea99d5e396c3518ea899670bfc3444ca3996608541078219194532ce75d8217041632ca767cecf24f23e5275dcebb194d49e677282831ab13b3e7678f0104f235b2767c27704fa34e256bcad71eb23be41318f8e95af2b5c13282771d9d2b5e76f826b1e85189653b8ad70c4a2bb2934c0390121477e93491df1a8209bc69751df84ea477a934cd691df609b47ad5259a4b209c41418ed0a4b3351c1358d34a49b09d47fe524b822e049425452418d5a430a915c9350c42242a914c5fd03d541b62a2906ca43f1d8440a51e99a2209ac68651df850e3b2a8e4c04113293b8e003836e9dab3b5478c82691dc53aee1088ebaa37308bc4ca51a397020c5c5a651818bfa411a8bac5fd03d144d63078704a253164c2d7511d904218a287ac1d703aa091286bc61f138542b60ca81b0a09f1b847e4c5f90dd53efe2bb857907353a6e29e81630952382e23f80249bcb194424046db84b6196432986da9bc3063c0d84b77873646e41ca407f80fe01d401241b58082492a0d5c1ab0af206d25b2c7170e452cae04f80ee95d31c7c05b91e895c715442d84a75810e04c251ec6290f0b20143c249f7833607224e1c52d0a7a11ba441c43b01ca12a23cec5e9208642b40f9400791061e741b3800724ce270c4fb8591028a44724fbc9c306ce) (ReplayFast.packedGroup 6 0x2a329d2c5490aae282a9d1c6fb16a14e8638b8a98a73f0a9c33b539d9fa20ccc77a424b836e092a9cdcfbf13a93806700900f06663c629ccc29527190d5638b8b8686a70d541a98540a72f0aac33b45278a4e16329cac32913811b863709370a72717242eb8670a72306dc50a938b8e56495a898c5a322612f0e2a48553178545860ef8ef4942b092c31a8a6d136a04fc2c9816e8c6b458431a8a14a3a712d48945167810e474a50ad161142a092a89ec5fd2111285650a813f02aa1bec89e5161849628ec8b0916713b545861258a3b22ce45849c59374a71b028c068538b87ae04fc9c58361137e0ce44e3938d1296133c9c7d079141d4e364438889076e04fc184935f019a453c936917d141e04ec0129079007212c4099433987660ce49c4538b87ae0edc2a785932632252c26785b1101a2ba44e382ff2241478607091e0a2c3459c8b0479b819a04ca19cc1df10aa1e6c19c51678a9e04fc9b1880f0ed2459a51dca3b14294e2633483b30ac54e1e300909a947328e45c15383880639ea9bbc3d3163944767b08f4904ee3b5a125c24b223a285298cc309081544761258a3a957f2bac9c18abe9beb37bc70e83331d1128ee9a58bf28de7189c2cb841d0de528e61e88b1c8497092c31ac54f0b2616c4407880726ed104e209911c849737d44da8df526ea092c51c86350a9e164c52c84c70b5e203c40387690e1614848938954947328e49548a3a9beb4dd41258df5263147068e08248a70b0eec94d531993fa4aa45074df5a6ea4e146fa9363101e1da40a8854f02e64d2c18488070dda145472e8e7904320d8455d4df5a6ea092c6fa4fdf87a245ba6fad363101e1da40a8854f02e64d2c4069065178e01a49c348418666387a146c3bb048d092e125828d13691d1e403932a851b092c14646358612153c3768a69263205140f085211bf237d43fc906506c21d1c41f8a2702e2086428a428da69629a2125c8411fbe18d48b083b713aa0f5c9b081ab1f7e02cc066824b05194e0e0ef83b31dfd0a362a785930b6220343ca89bf138e077c33483b3051918d69b1880f0ed2201c0a8854f0c6a4d8c40690eb0b264d2c8d7d10316f918d627983b713aa0f5c0d58fbf0192030c066817300ca18d4216846d0c3e14527efc9db0dda37bc0a28b4a90833f7c42051618a9e164c2d8880d21d6440c9c189e290831bb42c9854f0b62203c403880b0fba03cc4a58a0f099e452c995851d1082281c2728ea29fbf4e149b1880d20ca4e1c3769363101e1da4403880d20ca202c3ee80f302a2153c267916103c21c2c55d851d06c246bc7ef84e517cd4e1e0f08998a70b276c2c9854f0b62203483281e116950eae38b83aaa4fb19b42f051c1a38202321d5c3ab24f94e0e3ff89eaa45719a491553818cd202dc24a4163831e058c2d6537f81ce41d20b1c1c9013e058a0b7c54f0b62203c403876902dd4df6911915ca6f7203c9bcc8070f514dde37d854f0e154dd63969256a6e710cc999536b806e102c1ae81210446015c0475253a1d641942cd85490a1a4dac92946f18cd21bc29b8c6010dd54dbe334903ea6db4d2c57247ff8b36153c2d8850108622034875880b0b46166c0c687170ffe4dae242871e95d343ac3eb859b0cd22ba29b4c4b126654d9e21b9332a6cb12c430f846ca6c7164c571536186c20c0c89050d1a2ce4344571535f832a03341dc81b0a6bb0d6428a535b87920f1459652f9a5f229329acc18d074a444a9abc3af07de1ed49aac7b70ada4d4e8759351875e1c8a9a7c3ed269b45542b1534ba63214848bb47278cfa1c9a9a4c009001603aa877c55909c643ba8a4c0d5079645240df534788ee035c0dc8777093d4d161d2832522aa0fd2867c3a3219d4d0e1d682e707e945de2cb9176a683198c2b1514383b2450c0518024a46f06bc91b81b09f8f1bec5994fc18326031c0d84f4b9e963d8c7e3837b1fd53d2e7e08f5b06ee3d2a7e0c37d06f23f0299fc4170a0e1502065c0c501960092379c5490de5471629691c4a67b08d422c804a9dab3b5499e827b04c63dda99ecfb104de3d1a99dc5c70b9e18f299cc15702794cde29285330309478e29591e2a2bb1574042915d23cd0d6e0ed81d706b54cd6298850906520d6a847c529211d4c0e21b8062916b021445a9302a5f30f1497c533388e211ac998c5f508594cbe0298037011d4cb62ae8183030a02241b5532b8a921c2a2dec5bd0b7613bc39752538a02165c3fe51738aa6166c20e87d18fa2112a384c54924a61c2c09f883f0306419429e91728a2b1c2428a870e88a313243108450a3eb165c2a48621083a1bce379870ea26306348fa43358df644c419a5329979a2d445fb86fb263d4c9e0ae8083264b0d940c450d78a921434387841b21ad4c8e2a48720a643056c03d8182a63f154c98d49d98b8e2762915c59b0a9e16bc40690eb0fae41e409f922aa63b156427185baa637166c20e8336a633155c0a29252a62f072c0e4852d0af216ea98ac59b083a442c989c7f10a194c4629485ba94eb13cc53a530f89d616ec294852d09524c362c481c48a1f165c287416382c604e401252f9878228fa414c28710510c962cd8324a2c3155c8b052a98a9a4692952c55723d512962ba84a488a3151c22851138796444a93ac65325f141b62c8906ca4bf194c952520784c649d28ced26724bd)) (q (ReplayFast.packedGroup 6 0x4aac395822b27524ca420281ab0dda13ec06780410cee24f227dd2ab04564ea4376840522020644191872b06ce4ca444e859d0ab616ec27d858b0b1216140d584090b4a11d4050860502f2023c9978059095e150430a87030e0a172484d893d8cc63802302d101032606442ad818302b6471430291430b9a228e2ed86710569227695593a9080a44040c981ab08120d9c115872b0b3a156c2dd8167270a048c064863f132a060c23a91c503ae204c9d3889d263e228a425c619040120be2e585d30c751c0e9c9870502e317140b8460583aa426c2e591888a774e8c6af44758b96426c4e0435f8ba61774382933e86b717742ec841926150d4e2e585d30c710bde5a581bb16f908ae955872b0b3a156c2dd85a506c6057494881890dda052c11583b7032a0f5c89081b1024e4e5c9cc83950736076c2c185870e360bdc1a9931d00f6115c23285410e0641c41ad8eb11d6a1a54755435ba5561cac2ce830f1f8224f48794353824e4cbc96784fb26d6004c02c870301a232cc25742f787ae0edc1b1912127320e540ed81950736057491182f7045e08f49df936b01a21814381801f08e508ae948814b029204fc1b186ed02ba156c0c4859d0b764aac395822b17e60d4c20081272782015c047846506b620bc9ca435b83ae3f0487985d303fd0d4e955872b06c64a4409f8bf30ab616742dd822b081616940ae818906a606c41ad86f51abe1c0c29d81930b12052c0a486ed06be1194417435f8dda06dc9df863f08ea4f0c27d84af0d12171c326909b057a0d7a23ac203227e17340ea81d90bb619c4456835e86b7064c2c2815d06b64cfc42590f286a7052409f86ed02ba156c0c4859d0b7616940d0812306a6115c2328475105f20bc2a4926520ca20fc8f5866327421c82417cabb0c463f9223ac13f0dda357c37a899d0a822b0458f82df18a50d4e09180b3027e1bb4258863f259e4cbc27d801300b2015c99a884b105e0d4c37a870304be1a2425784751abe11446fe85491f5a40ec34c919a9bfb2df47e78f4f06f63eea6afd25517ed2fce2ad92ab0b3a16ec3959291045605240ae8363031206dc911932700f213ec7838bf31bfa357c8c14f078802088c9e04dfda5561cac911859d0ab616ec99384fb06c64a44115815d031201e409f81b717e64e546afcfc1250e43cc247c5d3082e176420c8f368457052c0a4813f06c61bb40ae818907420eec20383fb092e06949e0822b132a4e54247845b08ca0d7e1af8fe11abe12347ed435f8c4629dc333835f1f61123e09f93950dda18fc75584518c42188c556422b82ba0624032922304564e546fe862108a22df42478fd49bfb2f1c2a492650fe621549a047a5952a1e945444df58b9a175431d4bf38b9a17540eb81d50c72090a5a7c54923792afe00480d08c4b1bb43128eb89473027c9e1462582724ea41b192490c4a04fc91a8bf28c4b189409c93a90dda0ffc1b18a3903564e6c55f829b169e3fb46fe83331e0d2d3e9bb8b4e957f4ea41ff8139147218949cd81ab0dda0d9c55f938d008237d255fc1ab0192265455f462582724ea437683630c4a4b6a929c5a3031a1c5c92953c5854a46e29e1c05301d528e692b83fb080a1bb41db8a38a7830d741ab8701065128e651c8fd8935f02144d7440f800e0bdc20751d1809247429dfc42723ca011c0d545f5884e1094215803d0bea09229dec04521354eee232863ea773027c07553b182760ca29d2c43b0a814e460fd81fd00be186289ad13508a94c8e0d0858ca5b70ffc7484cbb815e097a554c2771e352856329825c8e8707540ec82b28ac30cb477a4497877619da249c4930ac2125a312cb83079e2d3a30dc1b5036516de3118aa8891f0f4458c424b8e5a103a09cc24b0272198c25e85b70dda123c2ce8eb1076e06540d88693027e19dc9c982a126be189438893230c3518961cd839d07ae411230dcabb141e26642ab81510ed9123e09f81390cc64ea437685b70d261d0c31281670cee1bfc31f848f0c3640e2312d3a90dda16dc09c8663027e1d0c8be86248e873ae42048e5d0e864c8c899871713d51d0e55d82ed13311896331813f02ce0bf406686ff24d2123c099932309622aec5078bc70c464a9403687428c374c8c3118aba8b6f001c9d444c98a921442247c6630b3615a438b8b7d16ce132424744bd849604e437686930e5a3ae21afcd7d25b63c6219cc3bb0cee3ac2123c6530ce105c62e7867082731bb475c824727523b8c8be926d036e285437693910c4a4e94003859d027e0ffc9d88195036248dc059803f0042008c2858139027603441ca839905420a6c07583390ab216ec258817114310ce62c385a50c7e479430284730e060d7c30c86170c3616dc25784bd1d45091e0db8a1527521bb49c88625000e167409f833926be033465d81b10cc2064412393b7808a05329dac72b05fe103a9d8cb87275f0ea47445395997648e63348aee99770d549918bf686732bbc19c8ac082e305445608b1f133a0354033817119760432125c24b0dda48e42ce93b1035e06440d5866313aa4e449d793951d614ece029808aa72b4e4c1589394a28345048f553afa7224eba9d8d39107764ebe33b93ad8cc63ac29d5ca0f083a27f291cd39114324d2c5fb4625800e16741dd9239080a19dc2ac903f0c7e19a4312903ca7531bb473c53a78df6) (ReplayFast.packedGroup 6 0x11462ca8ae3101a43ac832854f075611d40f090d1027e40e4569938917350eae22883ab140542ee2c481b088a30eac2ab845116d649fc5e947af8cc23c8413a82811e7506e60a89057037111461d5859515c62034875910316dd10c62cc87ae875712f423a89f308a2153c23a815126c6202c406880f01e643ac403876921a205cc09f80650dda0eac75c8e79019a1cdc1b981ab060e0e8409490bb21b10eae2cd843115a645541d592a916b52d6625a8b58a2d71b2433b50d18b2a4342218cad30e4a2d6c218922b0a2a106c9b2515596aa1c94569424181060be40c482490482056c90e50598aea41628a5c04101460a6c974825a82230b8408851498cc648e28a1c3a1035545068ac83f4a26706bc885c13f24693f7604381329f8f016c0754bbb93c212cc4ee449d896612725c9c54f10692c0e09f9136908b189c28a473fa2fa46aa23ac4750ef60f2c58944c98a2a16642a9883f108a419483e84c90e7e04fc03281828f9b0cdc21f87cc956716648854aa395462eec3138ab29547188c3108aa6906b16542d847f98b2a1ed62a7924e8f3f0514899477b875e0fbc3dc8807229a1ed22face5f1942084c70f45bd8a2e20d223ac6ed02720f9c2d583c98e623ae209cc475079204e45d645b78ab62c0a28dc6210b6d11d609c851b14164aac397851b1416156c2ce85bb09d213bc27a83c9178e26643bd8be68793146c505813925561cbc09c83c908ea3f1c28d8a0b0ab616742dd84f50b2e1524258859d09de1c2c41f9065224210744be88510f3e2d7a23ac3c90a36282c2ad859d0b7604e423a898309e24c9c27a8b9723ea2a8a23ac1390792146c505855b0b3a16ec955872f09de13a45cb8ba9083a3f3c23a9120879304e428d8a0b2556156c2ce85bb0eee17d428d8a0b0ab616742dd92ab027216f41e446f3883a44821e4c72f09d215241e49231263626321e4c3c916761dec5a245bd9416167428d855b027216f22fac1390a36282c955855b0b3a16ec3bb81390a36282c955872f0a36282c2ad859d0b764aac27786d30dda1fe44c6841d0de6258c1b285f51fb91fe628d8a0b25561bb42ad859d0b761b1c36984ef0b2e39e472e836505ce0bac53b87f9155a107474c8427085647949df8a9902960adc1c481ac95472e4c3798aa29fab11dc7ea479f832a15248328ae924ca2b4c09f8f4e87930f243cf51218a92165c286479f82aa1bec2a48597237a1e7c38551138f7e0ebc1fa50a785364e32841c2e105d629fa838c261014121261dc81b28f3f20f4424879f0f7e0d0419783ee884b17ec2124fcb86463f2c1978331202e3c741de823503ca078c21689c2a0770c044d7503987724a6a7edc43309ce4cca7ddcdf508dd20c68ae86371061357e1b291dc9477166c8854a0b82721cc492b451b8272146c51d49cf8f7e414a2dcc0c90355138e2ac84e30b71272e15a82b30cc245aa3fec6230a291f563ea870a8ff30e941e2910b22aa0fba387c65d0901146e29d8fbb0b36146c1d789d30796444c9aa83ee8a37146c29d81671295146e7dd853b1fb627f428d86ff0b36283c50393ab1f9e11d4286451b8dfe146c2cd870f1416107428687f90f7e0ebc4e783f48a371bfc28d84e909960ebc3768d5f200227ac1dc89c68a374d6498a89ca8a33035c23b859b0b4606341e28717037a14643b9851b0ff91dee2a9859b01ae3f3c3f0877b106b201c8a5470f85de132c33186210d5620d440385530e1d3f861e589d29fb73eec29d894b0a763f6c79b8fe10cd2271a7f0c6ff0b36271c9d58a0f07624c4c2b14fdb8a7627ac37f89fd262a283a7eac4b9093d3f3e265847723f53eee29d89f29f5b19dc18886631cb13d3e1dc81ae9e6f16749af4f078b3a48da700c36d27511ed61f787b50f6e15942b692169bfb156421984e308d537d620b90a69abf4d0c1d88669269922761738ac48227132c089453b82a2227429d83cb26962c62659c7d721d646ca629c36d1cf12fce1888e5896ef1564581c59d0b79228e45187f127112be627184330ab248448774ac18bf617c423449ef84760dca3bdc7df0fce43ac3bd93510ada06e228cc5a308ee035c25c9347037214643fe8772927b0f4458348a38b362eb489d8b96913b4d2c5d647af828a43923c3c2631e011dde27a872e8e531c5c5af4727a1060e5a392c59b07551c0e0e7804f0f0d07de0fb80248c4b0334865461585c24522302c3010e5114ee2cd935683ef05840fb807501ca10ec03144b7896e036c0e087770e4d11d63f187f488a304e4228813908e913ee2e685df0dd511d623a83cb078a2be223ac47516b911462cd845088eb0f44581445188a227bc5ae916f2436440a228c45122ae2792228c15126ad0bde3d791028457172c2ee86ea827304e431292ab0e5616742ad85a5036e08ac9d48367080a0ffc17b819513aa2ddc0d88149029605dc0bd81d901460d7c8c4845120f64c740789303272214242c1872488a34ca4228863f032a06c437687c10cc640e217bd2ab27520d9c115872b08ea04fc29d82f70a92165c92a851122824e9a23ad2ab2752101420483670456156c395910103560644191889d09f64c8423a8df5105e41ac02089c088eb156c9909101032606442c5858503564aac3958475006e010c30244758b3a169423a80a1004a450c2e681d5114518164e1818289f7)))) (q (q (ReplayFast.packedGroup 6 0x393439c821d009e388240cc48d1031357e01485e5091a34be223842099db08740fd4cbb8782414a5e1c59d22892e6e32990b2971f153c9464b8b9dc60db25b8d35b25f112962c484a496d315149304b638e0247625b0c54f1785143e2a3850e96ab04549974b4b8aba4c8232ec65d19751db62ab876c967b151c8ea444182a6110240cc03110312cde0af8e9a8cf7074433d48b98b3622e259ac595260e20d20dec4c3037a4ada598c0a91f8d06f626181bc965f04fc8704b27857242741594b23850234ba56ac02300220532555c13b276d25864b0806915552b362858509064d15ae88888348a3f154486841bf8032007c20b80eb095106f63ee80f301ae06fc0de851f0ad52b260a881be9523154441a45b5a1f616d2227c621089d2a3e02090a6892b19a424a4a8787961dea542c507241d29d61388f48941741ac2c649afa01e3d7c1348f92926706540d94849832a2122491c63708d123ce2a7937b106923be034911a8d57199417486aa91c31bcc5d645a78b4e4a542f08473223d236e21c8822916318b423648a3a416434c422484799da3c341048f34906347dc28847fd8a9e164492e87fc8fff16bc86987fc88a302cc228416f8b2205140b747cd84de38ea3dace1f040e38ca227c065089d1c261438e588e0f14a425446358f661e322d1c1391561134e8f887bc899301144ca44839942387c1048e3281eb04a409984e701e91146094813301a612c424f43358a920cd221fc69f1ce10f4e1838a7483ef076c0ec839483bf01149c3407d80fa11d42d181df03ee27b45cd855b0a0215240b38b8b07a62e7c310843f165e055437d8707107a1fec2178b9909d6438a21fcb9f0c42156c0ae90e30ab612c427584c917310f4e2ad84f521c50eae21784b3089907de0ef85ab027107c60aa83d303e101f623a807d145607da19bc55723e507de09c8b9a80fb16ac03e41df8c6a01f60fb83ab03be1574042807d087e20c40428363066e1bec5a0443f810a15743e684b1096a4dd41848483135e04fc0a58149019a030c89b8fdb26661fcc6fa8855271222c203ec3ab03be01f40fb8bd7010a15741db85950a9e10fc2d7880d101e43ac403938908a21ea48f39147029614f40ae9333159213cc17e824a88a30d8c92887b4887f02142ae84b1096a4dd41848483135e052c0a480c326663f6c4918df483bf0eac03e86ed03ee0edc269870903be11445a086fb087e48d47e8813f07664e1456a4451876e0f5c9b093190c7e2a8c7f241df876e0d8c1b3845106ce1bec21f9235154e04fc9c281ab15aa03241d981df132a3bfa228cb35150a211422888468e13228c38487fe91470d8c3ffc5950a9e419c59d86fb0f52495441f813f21d64e149c48ada89a72f5c1d5807d03ee16542a784d30e12228c49985ae8e130edc1eb931926e9134e2ca854f06c60d9c45185af0f6a203c37d8807166e2114543407d83ee0eac03e855d010a134c38487ff1063479c8a3813f029614f49b490788fff15742ca854f06c60cdc37d8b250e2e0ea488190e510b2215409f87f7100e435c0c143378aba16542a79235066e1ed409f841b0962456a384c4d3010a15742ca87ff0f9a12c438491e7228e052c29e93328f9b41e409f848326e91c261b180850aba12c438486fb1659134e26983630f9a23ca269c0850aba16542a791e7228e052c29e815d266612c426947cd8b2a0d8c3e681bb16951f361b388b506c602142ae88e1164e1bec3da9375096212d4184916302662dc4072918a80fb07dc1d588ef0dda01f43e68831177910fe28085950a9e168c21f48318b2a153c5b787170752440c8728855027e201c8ee884515691f362ca836306ce20c446d8b250f9a282a46dc1bb22062d5454247cd8a0216542a785a3164a2a4437d81550c4e1f32418cb6103762cd203ec5950a9e419c3ff88dd11b62c8c03e82fd270a033409f814920f212c425a813316c620c4097407d959a4e2442c87f7226e04fc0c091dd00fa2a3c4ca916096470d8c59186fb03761ea492a883f027e43ac9c29389159923be4778bd691e72cf40dd8b6891df16542a788a30b5e203487591ae9147131c5e344d38b5e1ed440686fb21d6440c5934483861213cc4d780c90c6107de1d58475090604fc0a58149175a41e489b84b120ca1fcc41f885503ee157404292fd266610dc28a861f08da49ac2e6918b17464e249ba903b15a507de2a787a90962228c47988f517162cbc26984bb108a2e7c5cc8a9d01060c1c0fb80c30265228e25885950a9e419c25a938911de23c49ba8b8d15a60c040668745026620c6070913e89070eac23a848320722b4c37688a322aa20c439b8b9f0cee199481f48a388ea120c4518ba2887f1bec0aa87a90f6a0cdc41e843f0ff5228e81c8ad30a9e228a241c3ab08ea2cc45c78d5f09062d5c0dd8b2e9abf1bb4042883122ba479c996873702ae3f2c7014b8f8b2a357c9be848316ae2e2c54e910316ab189c9ae44838a0216542a7906716aa440c929884f10b2203489887f70b5e120c8904b318b2a153c5ad8b9b0376440c598885926fa444487c8b8ea2ab40e44188ad30e6e19dc9b74a0b8df61ed21d5c3ab0c6b282c5ee43ab875645540db8635140545561d5847513e511468888b928757153c1d58451076e434409f938503561bb40648e791d12001c19989951c39) (q (ReplayFast.packedGroup 6 0xfba2b6d26d22fa03ba22ac41110010806309909880bf121c2228420804f15b4013820100be115430981fd03fe0d1c4e084031cd20dcc2f98b4b0c79115622a8e228b3f156c2e04455a12238c2229c34703f9017e2b6859f004e08043b98ddb1bba017c85c8dea80bf42d46c18c13182a184c02f85ed03fe015c641802b08aa114c6f48de7088a040424384210f8e1fac26d8ded0d7218ec2f98dee89b71a5c26d47738ada009c10087730f26184c2f9863b0d9e1e92418cd851c220b4470347a58662387a26dc49b09b5115636884550c7d017e296834f00bd1e4e1988e1c8f1718b473e837706fa38ea3b9c0270ada08041988e048e430a8c0f4462d86ee0dec71e42518c920942100c5f7213607a402082a30355009e2b68e210c5a4b741a38e4b0bee009c84d405fa146080402f85408c5b377c7048e210ada18b41a383311c9518b6309820106de2d2c31e85f31cb9167e2b6860f0b3e0d440fe459f8ada38842cf860f0c7617cc718459f8d9e38ca2b6c23b045238822aace4f040e389a289c56d0a2615541968df68adb37cc77f832f1dd115566fd851386660cc47e144f181fa344a275c0130016022a25bd1df24b20a241398d2888c31a5c969445988c218fa127c78d0f2600160f98005049d10d62aa912688171cac91e433f827e4a4215bc05316550a363eb906521f1065e0cb81c4849710749df8c948483437428741cb828a43740f041c189d6072a0b8c3f706d9055e67084471ff103d600f801101a1032e00a801b01dd012e042855d05fa456c065836700964a641da80cd207604a40ab80f5001201740ad828d02e247f42374157801637d2025c0cd010a0bf409984f10252034c81d80cb06ce22d41b181c122b61574120916d1696423c0c181570496012c89f800b01e9012e02581fb1025012e22c81710096485415b424b94461e9455e424181960d9c8ad817705fa021409483bb02960a348408b2682e305c486140cb810a41a40ab915b02b6090445a80cb0aba144a120c085030204fc834815d02b614f40a7878b0382456c17e855d22ce09040f281e324d63f6c99989c309e203341dd820320d606c430f840b0b1e092c1df833f14d62fa45ed8b1b17f644845c0433f867e299409c8bd2867f152428888310fe61bec42a9103165107060668435010a0bf4003818122ce41a40ad814f0f1615748ad813309ce0cfc2a782fd026612c409480d3030216ac12584b70776080c0a5862d20d606c420586610b1e0efc2d7880b101a03cc87581c10ada1c7a25bc54f027e0eec101814b20d606c42c785af101a43ac83c910314890cfe0038181027e4c9c2d582fd04960cfc5258a6f14be299c38b85450cc61c8219fc15b029e165417e85ab049604cc258812901a6060409f83bb0406052c316840b0cc20efc45684b716e60cfc5a144b78b3e0cfc0c68b3f096e2bca2cfcb7b16da2bec2a284b70ada1c8221ad15b010a157445a843502ae056c065851385fa04a49c283bb029637d48c4433f8e2e167c0c690d70ee603cc40585af2416144c5ea833f17c922b65fa8b8517d62f7c5378501241611dc898880a886b02142ae8183029622d48ad808505fa157421a88ad23fa11bc21b80cd077646240948df581522c9a456d15b051b02142ae818305fa033414688ad029204a489f80a91be918b617e80cd115a46240548128886b10d42fb85f1051910d6042855d030649ac84d8fbb086a11bc316817105193eee04282fd0aba060c935915b019a0eec0a4903b02522c9c31d80a91f75456e17e81d503b203341dd82b2971f1bec5c7515591ca235449a81bb1119451e37d87f8980330049c8513fa126426c2fb846ea243063425b424b876a092a88fc2992237487c0874e039c063832883d09d0572265287dc8592222482a87cc41d0a1e461424850d7831a05541e781c0a1a7013401480f900dd43462f2860908921a8431450a78bce073c21087c50f11419e70782631c753f4686a8045213a426c15c85c71d3702a412f4b239d362c8a505c06b0996325a2b0cfbd0ac23f4229cc1810312052c299853902b6282a542c5a9031e2a122dcc14b0b71414e0c78de1236a071281cc4a7095610ec0754fe5930e004c0ff4fcb807607b2028c051058a07ca777ced91dde083c75e4f5f831e072274dce9b1ebe09dc13c8d689ebf3a6c6aa828324f53a6e142828704f63542591ce9b164634ac144927a964709fc5914e9b9dc234d413e8efa9c07393410a8e7299db10141b948198cb609623c5c15920d10a662c984cf0b6501260ac917f009107c626791070a09074e37d81f08397039c98785750af212a409ac53d038902d61b19146809305640e540278092394c20880411a2600ec64580451bbe009c00481d3026a0cbc7268e5d1c9e180405a8e3501320a640f48261055e396432488190f1e1ce4128804f06fa3884728873b869633b214cc0411a2601146ef8e4d065e393c72e8601016a38d404c80491ca600ec6458027040a08d410e8e031cae38843a487c3088e179c0278071028a108a05ac0451bbe04d40e980491ca60104689803b1916009c005829903d2081411a821d1cae388422385e7009e02d474d833d1ca20e0c12b40b588221e243c587c50e761d2c21080b500dd3a6e10282352326395a701c0491ca6104401d8c8b008a377c01381d3026a) (ReplayFast.packedGroup 6 0xb2c09b41f5a1ce3eec13a8d0d00e240ec1308121212238320a0d0e71f7609d4686903b006700cc3154071a0763eec13a90e700e200b40198667028209a411781f4828309a42098c8a80e33eec13490e700e2182428180710c12115487380710c120502038cfbb04d2439c03883190a0601c418c8fbb04ea0984111821b1a1e361c02090e48447439c03883190283381411090dc80e308141a0903b0bd610447dd827504d20744873809b098a128440e881f10421f143a584230ace088c02680710e7205042e1821b0ccf3434315c1a51bb5170e68781a51bb9159e7dd82691765128610285eb04c218a433386a108421f2c3a684a10a073824710821d1c9912861028223009a01bc07b84551c3e3854242c40718251156116821b1c49088e1118c8704363212111c223045e38121a0c5eb0f12435c3c64319840a0d048538fbb04ea09a4873826103ea0c64209ce09046639321a0c2051f7609d4324826903a2439c130824d059a0b3c165813703ea2ecc18cc22f1a1a361401b8121236907d66428c8b045a323a09bc5eb0822013c1a0881d103e208484a85c30e721f143a581f50a06017c697842300e201bc0a983190dfa199c242854b0282043c3ac875d0fba04dc25085670826148a1a0c04f0bd61044315862921a2199c69784550f861f2c37b90950e721d340fa807100de054c18c810f06821e8c3ad503b9f7609a413990e70cc2098486690671c9e010481d8205045e08c410d8c911d06389c85382cd1b1e439604f90e4a14f1824223802d0bd6429c0e78667256940ee33090e720764332898c04120d309844ca503b84c24724833465784c2195a7ddd0e71c0e3eec83490e71c0e098484b8e469f7709848738e070cc23eec81d8b40a24f17dc900512184c2446e01d8994a22309848dc510b880643f611c830aa1f301540bc808aa1cf09bc3768e46a1cb045c06850dd9c1a09bc71c50d78f8a201421086670c51419e8338d171a2209cc69050cd9c0e38641398e0e8f9b433414287cca19b39141358e84a17308e40bd83729dbf00ec76f50638bf2098483190b904ea09b470c916b1c3d42e683185f904c2381c1438e4522d63922851d0a31c0e0a0c71d50a384e209b4707509188060c2a831c2610bf2424483190a3016646040d550a38bfa1c8471c5063a122418c2fc909104e217f474487211cf142463768eb104ea391a831c60104c2418a83fce4304e23a0a834c22d1c71419e8338e4504e23a12833c28904ea38ea2fcc26120ae17e45d98c1f20ce099c72385fd20c5419e2fc8bb3183e415c2fe82611a4a418e4ec8678983f307c68882631a19307e13c82671c0d2ece2fc90571c6a344c130826d1c1217f433c89d91cb917e682b826120c6307c834907f176606a40d185f90c9e19e25d9cbb304ca419a83fcc2104c630622fcc5f920fe3972847c43d011941fe2fc82631c3941a68318c1f04c2415c60e8e351c0e09dc71d81a90346193c33c85f91c8d418e0da905784c23eec5a08fdb20ae39141318e19008249bc758505784c209ec1348e07207701049378e469fb709847dd8b411c6a39641378e09008249bc72e4fbb9f760a0413a8e349f7739141338e589683344c69082691a211f565eb8fbb140615243ea8bdd2096203440790eb100e2acc3d48b6f1682200423a8a608fab16642a48fbb14060f9c3de88ad08ea13d4530899323220efc8ab87d516dd3eee3cf8bd69e9f038c3d644318a9610c23ead0f7219a2d041df8b130df60b843ea4f09a356023401b81ac88a310bc23b845120c13bfe05b866909253bee23b938096ab2d540d64ef5a0ea006400f80ee9dd3063c2d48507150a0e141ad4edba2b205aa763c43d083a132c68e91e51d253b062a991f88b67446c2d94e3d883a0eaa711c3af1d1512762cc854721c90b2624e849f05920efc1f647bd8e5e4aaa3afc75f0f79145e881884f10b203cc88890e70a2e20d257dc18f076e0f6457d4dfba38a06226fbca9907a2289a6facfbf21590d5e0ed81d706ad34be2f38d2e800b182c32582cf0009211e6fa8ec10422211a6fac1dd042e211a661cf65088e330a659c4471e112ece71a8e4f04d638224c4cacd208a1b942c6487f811241a241bc9890ca642f412e47db8df6442a3d5c7ab0166165c331932b196620fa3d5c5490b2e198c91a887f027e450a24ad389016e1f6c24a47a18c7e08ec11e81808b7b41fc41b456582b207121bfc717075e0c5c37d837f0aca4d44428884f0a2e46621bfc6fb06fe1e842de87aa973f223c23a893a94a72e7c5298139176537ce0ca8f4e9bdb344c07c8c8a90774bdc47844818bb6120205fc83b017d37ae1988ef49bcf056c4214aa382722a8a641cc831c11360e13a8ec6990738d41368d1298271b4c1884bfb907e41940f04beb97d649dc9038f3c97d73b6c77d82691d952fa6073928297cb019c2a5905722dd2f6e9ce8df897ab08c48434bd3832a0e2c3934721845a1c825b9c2a323712db61c38328969717b4143929e96870b1c3404b2982b248ba58dc76908692b96334866315c92bee2ce8de1035e058e01f816295e713342d9456b8ad621620a3c72b028d15362a684c70e4a134e831912887e3134c1f84a6fa1fa16c24e0c06103fd0bde38b82f6915b156c871480187ba46423d2c1650b591dce8088f0104de3d822dac5510b6a))) (q (q (ReplayFast.packedGroup 6 0x24d431384b30aa610bc22887e10fa6112c3e7c41d1251114649a8627096611dc217849f01a604e444690751d5a3a7436984508f9b0c1c2598477126a10bc09c888d08a241d42d680d3077e127c4e787e688a324d42a985a1029e059446a86fb08a224a23e1c08b08d506e62ab81b88f670dd43c4c5d90bba1e223d1c4b523fe482a3d0c415082e156427789228c5b39f43168e64896f4c0425b478d82b23bd23c4c71d0b3a2a123bac1651de91d8e9138eac86ff0f041bf43e1832a0f823adcfbd1bd637e23acc2371f951d5e3e690cc8e8f12c497e89088e7334b469f826f1ac11c7e1db83948dfb0a8c84b46f78cde49f2348c233270d19f62ca90fb220519d62cc91028a0341fc68f43db8a921ea2065c0cb163e140438b8b2107b62bd458c8b130df61664331871f0e8e2152333c547224514061ec8afc81971404065859d0815032e0c780ca8adb03ec63b40cb8a021cac06581c50a4714b487841538b3a16fa065c52302a6032c280850307ee3c1a291c5010e564aac291455f9a9e34b41318d3e8a4714043958153031e1674878840b0a5a41d4291855f0ada06b22afc09f157e2caa291c3bb27690eae217841d08ee0eac8b4849e8a030f6457e8b1d07b6199c57a41538cfa054c58e43378b4211420a9c153066e1cac58f4337a24a2c7a0a9c3db15ea07040b38b210df619d42ab815307b22bf458a8b0f0b4210bc31083370abe2142228c4b3085e14042cb841d0ec61fec29187d70f9e1f8c22846758cea274a33ec67d07b2199c57e467d87b62bd233ac3d915fa0f6c57a88c71192442458e8667971e2c82315c3ff255518560ac937e8c070ecc5f545c382a21852120c0690481159e09c88ae8a230d8c8f74483890629da281c55b0e5643c2242cadb094214448c38aef115a167498e8167230e4aac56f8ae10a061214569451182ce259a281c5ab117a22ec5789109098b04e451644a189422b6a242c2ef0909128626284a10a05121656292bb0622121472d450382ce1a4c33b850312ca2b4c28882e315891446331869317e5140e0b38adf15a60bbc3498fac898b461c4e28add26da2bb2250cadf09422bc42cd9105138e22f445d8acb0aae2bec37d885115a112865168adf0b5604e457844858cfa2bba228c3ab00ca114221ac0d7097e10bc0a88775086911762a3841d096610bc3e8418b83160e7a208c59908211156730912d1cd507c62c981f0884700b469744139e4a085478f44118a8e14421fcce05042a38aa1a0c2131c090c662858585246d0c5601c814c861f011c2134241828a0902169c15920ea063c5aa8182849b05f40bb854083eb13948f641cf831e3784829803f035d06e6033818d037104de245882881bb19343598674806740e40784027804e00cc86e407189521a42019c0270066195c737402780663eec13a826904e6439c3308261004e433473f8e4f045a263a013c02700e2346c82e898e80e348040f3860320bd009e01385e51c1234347098403008604dc06e8e1501a2027c6c28071068208141108e050c120b340e7878d100a109c21e86290d261cbc70f40dd826e03748858c8483a315041a8884a81bb1a8409b84030bca112406e8d8503a207d470282d11c36093418842d18c0e18a440e9095059e073a0fac22103e90746102821103ea381206ec06501a6026c026810101b904de2f280f70242045c0928c851b0a385404d804d0d42037609b8e1b05aa126c82a81d101b904de6428d85089204dc702822108060c34126c6bd1c3d04de30482110c524acc2624027826e09346868e17004e384a0e8c7b30ead009e70484030476192401381d10629009e704840304760b4470a806501ee045c6c2809b009a0b4c34986b91c360b5424d80dd0eae1ecc340860b034a009a169c2d30476100c0d287a108ba457a169c40313dd09361878e53104e344a019cfbb04ea09a48738261207600cc12682d3061e344c8938e56861f08b45ea81e71a3d0b4e7048e17080608ec0e8830c85a31b440928314849b43740198e731f7609d4330826104462f545a0422384c2449a0e8c6cf1c3d04de0e88e091a1a3214201823922f500ce81d8fbb04ea09a487382610066111c221813700e301c40e8c1d103ce265401d8c7683a308b41198c8a80e338246868c85080601c487e4137a1ce3eec09b80332076110c22382751a1a385413082691c1201c42428e1e826f00cc223903b1f7609a47268b73191d01c60908125192d00ce81d8fbb04ea09a48738071006638240f38d12806701c481d8fbb006609d4130813703ce26545b981e9001231dc2e281ff1a1e050610890a6826f093413a864904d2074413081e7028234641fc830b061a088c6878609059a0b3c67d811b18ee00b410881368447050468c822319f60b5469186170d7e4b840ff422396020d2c68a414185960b4c1688d0f1a464abc67d403380e240ec7dd827521ce098468681411c0a07d46c2803305aa20c470d92d506964372019c61f044607fc30b80328447106c004801300ae03440928e1508da121c5844033806607d46c28e1b0446121c70a812506320c3a1a0c403062a0c663698e1e844717ac21086950f86200c82a8e1f0936101c39786d31c2907d604f81171f8e0c2c8828b0082833eec13a864904d207448738609028207d464282110682429c262824d059e) (ReplayFast.packedGroup 6 0xe441c7405f80be11143e387eb09b5157e2af87891db2099c764478984f209b479d4747983e320a387c44719dd032e065919085c70b8c47e88c105ca219a171c2e3118a0b8443742e385c60bbc431470b8d8a4e5a220c59b0881017e2f5805e8acf09d42b34705822a28e2114c22925b106fe20c81be891f123c06b46ff9d8a035a252c58109491a4601d86908d0f0a9497d467b856248a2057c0af0e1d154e84c85cf21650d5e2a988ee83f30d5c0fc463189e618c22d0c23f2679159e324867a837f06fc06b4521899e447a283c71916c5130604c80be817717b4821402f805e4a145a5402f805e122c07e80ba897b09ec1408d0c897712ec65a8f1f04323c9225dc4bb041a083c66944bb998e08447c14413882612ec777441388263af225dc20704163e0a250ce9f091a3a4a22ec5211635112e2f692a6888312e477d440f9d52103c34c869d1d4d103e72c86951cad02062ae808103050bc63cc82f086a7063c02289a5231e0532101ce271c9e0b1c743416d8b9245e2076c3d901ce27da06bc0ed128205b42258203081e035c220845d097a0d4a22ec3b7032a00442ec8023003e0f5c91b814d1f7e4e1412d444b881e05b422589408407103c4a089250882080c00388b5094224a448c88a71216166c313845c8943250420784410406001c45a8b6106c61d1c3e7880f100e1c2c37d88d688831e8c0b6440f82da25042d58139124103b60b6894101da103c09c88f4881f05b423a894081db25042d5816d036e249400f801900fa03b43e687311b2d035e06b88ec86b717742e586e91d71071e2ac90f082db035c0b6889506b61e24472416d838e0d6c4a0816d1102155c20788d50df624a40a29232881f43dc44a41c7912a43dc4a081c70a5a103c2ce90f10e5e275409f88d70df648d4497440f881e24944a0889502da071c296819b0b4210542ee85cb0032167487884bb0b761cac47886e911f213d443b88cd25ee3c242208cea881f22540b681c70a5a066c0088023081e16742dd84f5029a004400f8df3238d103e1f389250bb2174c343872f1d863ada0e3c941112a414446b819b0df624bc2ce8ee9226505b644a85a902b2071c207855b02d9103e1ad8938838f22541ad80d711ca16742e981590b52156c99f85dd0e0a16ec0c781590b52156c99f801f0032071c0e2834d01de04748e5435b81ae22544768921124a25042a791d3101e201c3d490f711ad0d4e468887b241a245a198c8150ec20432195c0691c7908ae1e383f283731b24752416da1ee0d7a07ace610662383206bc94106a60dd449285dd0a0e174c2e5832b045613043d987a10b4a167425d872b224a16fc37484b106b605b405981a301ea0bfc207840d0c7a1ee41df80d682db12ec37f8011004605b40dc814d035506e62ee85cb0dd200442ec801f0776097433c90891daa159a0b6c59d0e5616fc25891250022176400f85cb05fe0c14365825d03d64e0c0d584b7027e128443a816d10c1035e06b81b910f221a40a88be48373189c75540d7933221f406b81b88f73227c4528ec111411e863d087b3865608ac3d9880b17251ece07988891fbe23223d0c44b065513062ee85cb0dd224942ec85d30d0e3b0c75a422b86560d4c2e985cb0f421ecc10183670c7622d411584c10b562a8c75544c186a61ecc1018367116a0d8c3d0832b036e0dd4492915509822e3c46944c1866a2d4444c88cf0982228a3d9c32b0f4706dc492801f003203b411587cd1b291e8619583530f421e8c1b1820310e51e8e3d187b3037621923d9c54f194606ec46988d1234a233a3d1c50312711e8600c832b036e007c07b80ed124a035c1158d94865722541a9892506561ecc88288d71272222449087a3125d1e367ab8f4104ee3b32195c375004617741a99105065616a400885cb232205643c6820306be001c1fb817d21361bbc28943538f42250448283530eeb04e43ea435386a603dc3dc87c30eea222c44785d90bba172c374867127590d4e3dc87a10f8625041a987d1127233d43ba885e8fa304e448c8cf510d51ee63d087c306a624143dc8b5111aa33d443282ef268a23423dcc90506a625043d08b770f711f3e894920b122d1f0e482894122a60d4c8c389388f731bec65d87b9100e4cac49444bb82ce12ea3d0c94122a6241225dc4150022105c00c85590f4213bc3e14451911a112e09c891886a7241422584510e6e24941a9890d126212ec38b859525164d4c4064353924a0d4c49a890f09824a2c40690eb117224721a9c717074a0d4c115903d21b232e2228c5a506ea141c2ce8451031e0d6a228c5ab08961144447893b0272246a228c941112a112c1a9845100fa249400f801901da18846c987cd81ae21ca228c5ab08a11d7e2ec85cb0ce1112e482844b0ebe167449283750bb2177438e8a850f9a2474438851911211f362ce85dd06ea176438e8a8508ea22523afc5a506ea141c2ce835b031e250403e889488a304e4483444b920a112c4859153121d112e4928451089513e61338d26893f3d847ca82692021114625d85952611112e2258918889b1d7c1f9444b924a2414259844b10da13e4228844d088e1f3420a801f003203bc6e5444d924a24d443684b3085e127c2a987e10fa61f3c226449f896611dc217849f0f9b036446144519252165c22e444b8ba6172c3e6863d114e)) (q (ReplayFast.packedGroup 6 0x1292146c597051912562cd8494849710f4125435789ae0d5a168c21105a127be1dc8bd2816b02d49be49d585aa4b42423c065108d273e2598ec0938b05145a748098c0e20222b6d2251bda03fc2b649c185c22bf231ac49b05ae18d223ec2e116410956341825508f926ce23b89b29047105c20c8822936712cc8d049658fba3f52076d2f301d9250625480d68883110457843ab8a8e12cc1d5493b832e03b21f8c3cb05ba0fc249cc2dd1fb50f061e08b2d07862bd21e0c3c7078124be1438d16913b24bc170889c925f259c16e896c924b416427149238a82247e30c89c087830f0457e491d9c42395c1088c8a815b1a3c95c80ac92370ad424182b8921b2eec4ef4909a1da20d219ecfb71e460cf47e6447d88fa197a481c15b0311236e3518e9c91a704cc36382bc914f100472748839d9e1f043c34823895e035a3f5c36327511e363c687eb1df20a2469947eb850a0a1c6b3478d9af23c4c1419004898b131456f475b815e163230ac55b117516d634288da8827104c25d803b2139120e02081ec8393131c945413599c23c0410b900a81db03b407384ed026a1a140e48009001e1d6c39c83010d661af44c381ff09061d6c8dc80410255120e1fb81ab006e1d5c24143f7807e00e409541c98c2a03b4073857909da0fdc0a685cd0bbe1bac0ea81db0a2503b6073907502b2039c07684ed0af207241fb90750a7a234c2c48575026a1ce41b980c9035a00e42da475b826200dc09747398af20c1c03f81308b6b04c435e8e7a8393177c0ea85cd03b603b407384ed039204ac098830720ea05940ac8369034a1d6a0e4c13501da039c27681c9025e0c1c35e907502ca05641b48e7a87a7229c7a8873904da3bc20e4c13501da039c0e0937f0a7a05940ac88d30b12072449b812103aa075c2da83d306d21e3420988a88f1b1ad427d8fe88b6b0efc1d08903123e244444384c70b6903b6073857909da0c24098812f006e03b41fb413581ce13b425588230b1204d21fbc0e7004a2cdc986888281db13b40738309025e06942ef81d50b9a2fa4076832301ce3d7c1fb875b8dd61d6a17ac78d05ea09ac48442f5921a3bda162c0c9010a15749b3918a80a30b1417a80508f4f013c30487a68c3b33241358cbc8a5714a4295861c8e031c047ca8a751ab115e620c87ea816315d42bc80b0922f3d0c6a982711f1d243e133827d1eb11c063808f6104fa3532486c78d04ca3b72484cf5704c63e32477c8ef121209ac13b8e34921338241328e0691df383c71d82631c9d1e1e88e88ef0f0e3e52477d25b04ca3b92476c4170832129c06b48e5882e106406b84ed11a9235e051825c91ab129c3fdd1a9240a12a23e1c5970f851fae20b88d301ad1c0613382651ad91b9e3f586e70e02099c3fd47018dce3d6c13e8d468dcf09fc14082691a810c7e2ef8701004a0c7c37347b58f6a397a469c4ed095122d646988b4919b009c73a48b5919a3b62384c0270fce1c2472c47e7804e3912384c2631c3112f638484bd1c3209e469047099c121c2468947e38fc622d20e2c257221a02b605681c487a30f4459042599e8e352c1408f7683df096412b85c703dd1ebe89e87af0fcd22d645a88d5050e360a46acd2b04de34f2469d2ff1d9209a477848d18502313a467c6012401233693c8f3a918f06541cd482d80d22882316d2ab0299115619784551cf220b43c544558c5a0cbe7358e6108aa0cbc6f181df1cf123161ca90af0735220646293a88f1739ac70683331bc518b673c8bb9001a4e1a1bcc62d0f1622041bc8e36918b102492b48c39bee2a021e6c3cd150123064608a96879b2a641e68a8c9183153c41a8b35101e4de45414895912a224245ec0e7025d22ee0ac818286630cc490548b58fc63b847a2826d1aa922be34b869f1cb100be143802e914f1ce413a82871d9122968a081729147101472f48a18d2a4b4a44fc5eb00621082404c6951011226644a8c971b2203fc72a4895912a040c0858c7c912b322c0808d8a9123395464b81051a39223e35c86bf08e1223658783cb14b117a62f4821720851c0e01487028943128468e42af8bfa0abc823488b8b0e15dc90485ba9113467493385450a96284a165cfef1ec20b2c79848818f16398a269cfef1f8a0df47b04325899a134c192487990f232da43ec4d90cf902d60ae80b490f321e4795487b808a07b243cc2171d7d21de2c285730359116e22d919e8c83173c84c446588ca190243ac189029921c62c285730361219e29985250311219611a81ec80a318240284863807a47f2430c43d0125217e2b98525024a16ea418c17b0629209e1a58c4c8d0316142b981b28653142428583810651149e2928526827b069401281a30279017e080848700bd18d630592bf0c6a1a023fdc2651ad11fae3f587fb1a7a09cc6a847fb851209d479e47eb9aaa3d141388f908f5f1ebc79082671ea11f9e3d78f848fc71f8c13c828104ce3b423f1c7e31a6a098c6a347e384d209ec69447e1a54e112451e47d389b62e8a2e2c5c50b8e1a223e8c547075e4a223e7c09f1f8d1f3600c801f01d51f1e5ed83810eb507c62a281f08f87151c89d47b994ae01a44d947b394361e8e2e18b208f4315d425347898f1235bc812848b20511e263c49033091235fa3c4c487091a35da26dc7d517c10e4605480ea802b005400d80ea871f) (ReplayFast.packedGroup 6 0x2e610b8211012e00bc369844901721cac2d282931b32366c2ac855b06e20d2c04d8d9e817303dc36982db0d2616ac1d0849b09be1fa4401889f02ce121409580b305161e543db83ed077e026e98b888c812f00bc36986cf0d921cac04b809b131e11b42648aa501722c1c1a78dd105aa0b5c7b490411e690d3e37e8dd9131e0b5416b82d90202410462483831e6504067b8805f1ecd02e65cb862700da27c42ad915e8137025c017872b15a61b4c36786c9013602e442f8aa502022c1c1a882d505b20d3c7b4901d07064b9a1a8cda31baa09bc1c48dae869f2c1c16a834f1ee2017c0b391e51ecd0d3e42f83888203085c0808da10712059c76682d5160a189c57f4293982236646cd939106a20d3c4914097805e1cac56986d30d921af404d809702564b8c2e381f31479025e04d802f0da61b3c36486bd0e5602e442f8aa50526025c1c4c5a525ce48141c583890b3a1632149cad3052640dc1378f148527085c78881018892059c5cb40b981361b4c095409b805e1cac18540979ee6085c769402f85460a4c154830104c21b4c36786c90d7a1a4c2d5809701363dcc7698217005d026e05c809b19720404788902f0d6235d2080c04d020234dc6bd802b042e112460385e88203026c01489ab0eaa1d043f68101206e3c542f6848b0c9219aa080c4490d6213842458f168173375c6e98d0b1b4e026408386b0812f1b4c36786c90d7a16ac04b80b9216e1e443c084dd020203e46b98d311ae2085c22544dd85aa25b205cc6d30d9e1b2434985ab09ba13fc05c8cfd1a0e085c4b140b98052026405c87510eaa1e043a087ed0fc237546d185ed091611823f0c5e90892369424584e089ff34146d08dd101321ac226ec6cf0d921a4c26e810719fa341c68482170bca181c3f044dd8da6364204bc69312be13fc04b849b09ba34a46a282170892256a26ec02913561d543f684df09ba11242458f70812f3b347b480971a8513fe6d88daf1b5a33fc24584fe9973040407c8d74805f3dd46d98d491eda00bc769495f92be350c0808cfe92bf03e40838dac92b7256c82d895e97e72fcc65c4457869e115a5c6c5fd056219e2259c4b3098e12d45c64677819a19da5d2c4b9099e2e9204bc0970d610ade08a82b699770a845c84cb99ff6335c2238ff0996b00ec84d405980b211a20cbc15f032d0f860c783e09283105c20c89408027004c90c4b91814644e258dcb1b199235440838f8c89672e442598ba4830f14cc0c34ca9a146345a2aac5551c1d328e2678a9c99070a1c6b6497d85364b9a3c2c97d0f0a33225a7c6171fc91ade130825a8c1b1adc30646f9969e1be25ddc06919211e165dd8f8c81830304727473b9eae49346b2468b88961e1439d460d8c1a1a2a02ac05510852dde0278b76989f324468b81071d0107a60f489950b8e490a60fd14f21592ff618680cd06252a9e77e826f1eb925764ae8aa700d226e253cc2d514f12fce5f98ff3089233525f9c443088a33625eecca919b609bc65f4bd397a63ff243ccbdd10f12fae6e18d03050e36725f4c1fb03fa004c9764be58b8e10b25eecbdd041608446544bdd9df233641048f2a97b33ff477b82871ac92f4e7ab826f1ded2b965728bd6817f123405f46f98df235425ddc1011b6d2ece30690c896c7004c005809096372c6c5b14b378e1a41d258dc10b020a359232cc60d0bee18f2038d2b90cb21974038497d9636335c0818c7e81832cdc6c740bd92fa0922001c0bd000603025bbc02900dd2d8e63c8b558212325a5a7cb4f18f203ec63f4b4f81fe04146814b43832205320e3d2ab038e024a5a0c6450c6900163c78004966f03fc64841d180ae00dc09181d0965710f42144b1d8f0a4b0a58dc10b01fe36fa450c0f701d520ae32c81f28843112416841f3852a484a000c81d103e42543e281f30002108227fc5e5114213fc41580030ea602f258ac29b219520160bd92688d6300ac96485e880a31a9c02844638d62428222bc3510a81074687c808f08ae118c0e8424f857e18243148805049d2c26066825a95db1a549604add852202a41cb4abf8bfa0a9c76f40bf806202fc2104abd84c244f2551c57521752a6e0bd81aa89ff03045df8460824f049c27f4a8584c219da527c5fb237528be10282009357025c96548538cd22a9a2a5c54b10a50cde2a383368d17128c345497f8b8e4ef24b4c26101a1254601b93b282af055c805482d905a26ac03589a0905b019c41640d981b225a406a80db12fd03664a88a4f01b228ba2d1c5a315792a065ee813917f927b64f6813913e127264e4813913a1264e5308a69083a296245cc13913251e5e329865d217a097a04ac8b92436025238ec65d0f2d196e32d871c94eb391c72e82671a4928f60138eae9473009c7424a2184f2383a497ce85125e383a188c261062125f601b91c092b319943348bd8908b199433489fe8fe31fc437947b18f622564036897c8f6301a40338a9a8e7b102474547158e2e2e222dec5bd10891c4e06b80e70af2123a37cccc901f236da28ac26104c6099c70792031a2d0f5638a871307aa1be428a85630f62179439e49f780d201ac4df460b8c162d0a4eac8ed1c1522862f288a09147100c451405f805a017a017c097005d227e34d89d4863315cc18c473b842243422f4c02b0bd1165e246889e8af7016c39d44a58af6))))) (q (q (q (ReplayFast.packedGroup 6 0xa3614683bb076e1cac1fd802f00ca0e84456919109621bb417483430cca059c0418563066a4eec28d8eaa868722b425883fb23220a341dd83b70e56101c017806507421bb417486650ac60d0c044911b092e3b5478c8fb1172209e46be434390ae0d0c19a8999178e1884355433590b21fdc42a8b3d226e2d9c52c813f066a4a4459d42e9890a2b445738b3d0e2e21542b7428d87760edc20383fb07421c541468a1b08622fe2146d19114e60ba44cf816705190ba657882e917121bb41e88f9889033d7c08e84fe88fb418c690428d97c22f3c5c48af117f20a343924441936a04e450143f5a6ba15ba1f6c70d0b590f7e2708bb687a71e4c73443c19916395c10b8e0887034b1c599402f870200ba1c5cbad13e61ca42184381880a4ea21b8c3c314690d461c5875a869f11d45bd416582ca0f7a053c0a7142d0a3642c87f70f8504f606991a0814f26c409c89fe805f00bc39740a18d5e23b2017c02f0e562edc2ce802f0e5616ac05089f3115a16dc25884e9172e13845d18ba9031e473c23b80d3014e2eb2050c5ab074213845d19187172e2eb437990650fe620fc42a918d0ade2ccc87b8728805f0284395859d005e22b42db84b109ea13a45e78be1133e2fb423b813d14e6063c8e780d3014e2fe209ecfcf0a321f7c5c487d707721102017c0a1005e461c5e7813d133e13d409980cd23ca2fe45788be1083a19a47498c951d2e11243608e94827b286c034847d1915029e4d9828d0fbd0286017872b0742461c05080a7115a46448e78615096213d427483bf01a604fc0d2830f0dda1f4c08883b9113a4d3c7ce848d1aad04462cd8111027a0a4e5be8be7178e440c3f289b2827b15249449137246a1c5c3f7851d12ca2dd2088c9990a920a4a053c0a1230e00bc39580a7096213d4274811102790b2623b8494827b1f4c2cd83a1027a155c14982c9069e1e941df9156869f0db41e083df1cd90b265b380691382322a149c59b131a25ec4cb910310a210bc23b884f24621f740b2885c827b166c4f589fd140e0dfc881842f08ee276c427885b0f4a1f743df82c913a5029e0c791870b3a16ec11084ff0dda14b47748293077243dc1c0838506da029c2938f87113a070407181330192120409e42938dda0e841de87d302e20d3c3cd829313310d3e7518e5d0216327a149c97b05171c5c218417193d627f450787f10ce9044687b8e008143461c39585ab014222b42ad84b109ea13a43e9813914b2255453184770b7a12545138a2d077229341bf8a3f02ba4c92050d187005e11d44da80a112aa13d409981a523ca29a43768993028a37fa050d18708ea29644da802f00d2028464540df8b362f5a050c2e1146900be3958111176e044401786d30d921cac2d288ad0b3a02840c785bb0a4a05c418381170602037c0d68ad3072e0dcc26483d282e322b44f9918702e20bec2ce85bb0a4a169456983bd0dda27bc0138eb08143044439580a100fa2952050c59d0da622b4088802f0d9e1af439585a50b5603c49a490ef09be16ec44581710a4a14a405382fb0142129c075858920ed05c63d88370822300bc36986c90e561694456859d022205c40c785bb0a4a0a2c18381170602037c0d6839709920dcc1e98af08517461c456899f14362f3c03483ed192d05c645680d305b60e845908a1b09ba29ca088c6d30e56044445684ff05160bec1de83dd0dda05c473c428b86e64ea2088c6d3115a00bc06986cf05b60e84145830701e243bc1a88475146a26d452c806907ea1eec3ae811109962982145c6d3115a00bc367872b069e059c03e8293136a2964145806d19da334a1a7c5ab01e243bc3e98139144e2554416834e89ff16742d6852d0b7500be369872b005e13fa2b7c5990e4513fe5db82210b56138652a81391745137e4f689a8844316748b885ba805f00bc18386d3115a167411091870b7614b483a84df133e1ecc3dc44df86a211d44da806914b10886369802f0d921af43498205193a325c64d8c7d0c8a18d46438221191d13761e5877915910e262ab8151114900be369872b005e0e221f6cbcf09962f821c4c8ad06e30dcc647435188ea25521a7c30b07720dcc1f18cd319a2189c4464097812e12b216cc981172a132c5d0429380fa289a145c07d0c4e296204bc4ab0a5201262ba85ba805f1b4c395802f0092025c185406b8516019c03589fa8517262c0368948812f079c0954049805e1cac1858049005e1b4c36786c90b4a025c53b812b10be16740b380c901862ab421383970202111474e4101a04e3c2c1378f66812f012436986cf0d7a1cac04b8fe3115a0dca04bc167009200bc36986cf0d921af42d288ad0b3a438c09585250a5214b406480c3095a41d421383970202374481680971e1904062d2859d01860e5c2d5810106a2373422284848203126c08082d5161628c403689c8812f3da413782d51589012601786d30d921cac0248097061502e64b089bc813727dc556409794ee1694095885f0b3a030c1cb907b025603245568449088e38542138f6504de4082024c02f0e560c2c10b80970da61b3c35e872b017232c47798c451e220a2c224804901363c12024c34b25be01241b840b9842e00bc36986cf0172211c6208da11dda0a2c14982d505b23b34781834b17d10a4e587862700da22b44e8428b8b4a15642b7853d123d) (q (ReplayFast.packedGroup 6 0x3e647c983771ef903ce1e0849d190a086470b404b8096001c1da80f321ee4a640cd83d903ee14dc88c852d0a662bec79b859d02aa06bc87885cb0ba600441a9872b0c7607c445540f38096001c0aa80f30b56289c5618139156905561da859d032a06c406781af07fa102414a871f027618b2079c04b1e6e001c22081551332019c0b48b1901e629a2220c3b5009616740ca81af027e3cdc0aa90df039625520aac04b0b5605541b183db8882286a0aac04b0b3a0ed47e08195036206bc79b85a5000e0dbc45685032556156c0a4817702f611dc1ff88c503ee0a6c87981550732160c38c9391102644d431f42538ab24cca079c2df01aa322c1298d8a809703cc02541cb80ce072a025c04b07af2a04536435f92a6019c0e58a6484a713ac9e141fd83fa07ec2e890a483e3130c4098c3d21f2210c045417d8b46288a0aac17d02ee2b3482289890dc64e94057404b809603ce88292991dc5012e07983b500960f5c0fb836303e205540038a2714e615444aa8067106a203c4038769229a05ca0f8c0f3000e07c4247938483e307c40a88ab522ee2aea0f8c59508b6019c0e9c15121d22662079c04b06c626d41da804b07ae07dc1b1800701e6252c0aac2fd019a4e149af840d1bea453c396825315aa45f418d80250072011446940f393a626fc16f80d51406133c29080b3143606ac09f938e8097220400380f306de4d7c2b98571270a0ed40668743000e16e4025817702f605f40a48b27026604a412984b106be43cc8f0805d0a821bd40aa87f916922cfc9548b3882ab451c5e78a7317f22f840aa8bec81e7001c0798ac311e62a32079c6ed01e62bd44b982df1cb903ce0e980f314e62c845fc81f117c103ce2a786fb0f521fe441e84cf01e629842828b1283a725544cf896d1332074c84f83da89bb153c3ff44c3989a3002260c20f190d12761e082150426326224ac8b912a9123e09f851e89033a2c4208df088ef1f34247445d864e158222dc55102a21dbc571438b8df6199a0b7c9a702de292a12ac38b1fa5066637b825503310f4617688a307a110c634a8fa488433f44094419983ca1782076c4ed033214f40af80ec8333039c0cc893a882719bc48a43d18e7a393a1dcc69b0841074611381d0875700bc742439f8bca2bb212ac71b04a90e2e1fd88a6870b00bc39b4381822a25421bfc02f25350dd6017910086b3048c08a89410192030c59b435387fe0d4a1aac2110f4d0b1697e82c483171c6c0c5435184ea130218fc5dd063d0cfe102841286730844381433789da22f2174c47517110b4e2618b98859309843a38a150979059683a81651ebd0ade2ca8908851716542b58b6484f3009c759415582aa0cda12cc6691af905c642684250dbd04f66368c73091a303a089c069022500be0179256822313a40a940ef8b324cac1ac8b6481572dc41c0402f805e0a2c088813d13e61ddc456402f805e05c4088828b074216dc06f87290e4621643fb8ba3176e23845cb402f82220a2c1dc8ad3005e05c4456845b0b3a16942d587bd0dda1a4c36984e90d8e0f7c0ca8375239e46440298385070603bc15b8259015616346068c710ace31aa0b8c13d02220a2c01785ab09be0cfc19c413d85161cbc088828b0b560f7c09e84f521c614940b481110b3a0a2c01785a50742063c0e08221023604540d680390716063c1dc90f706a22b4c1b682e881bf166406f413d85161cbc0b48111051600bc2d5833f07bd0446145872f051600bc03283a102e222b42db84b109ea13a422d87d304f21bb42cd811116fa2fe45e38be7220611d423b884f14d21f7409e91ce822304449168bce822311d40888a4d14b20a4e3f88ab2822322b4258855b0b3a473c0698111027e436c169836505260eac98f86fb16890a4e5b3837f167509e61458171115a13d427487d3077212c413c8af1133e0b245f64279851605c445684f509d21f4c1dc84b108ea09e45168a630592255213cc02f02e222b427a84e907721bb41ba845b0da61a4c1d08b292322227415b83bf0706355c7ce934f0ace3d1a0b8c28b005e01941d08279086213d48718543077a03343a280d30fa605c41aa839e82e3166c0b3859d031e07040d6813f052605c438a849d179d05c62cd83d102e110c613c828b005e0cfc2188a73149a26d44aa8557230e1f4c52c859b1476214422e8854886309e42188a1b219e2e22218c5ab0ee90cfe2ce9187003109e62ce828b005e019413c833f09ea16ec2a1835514d201f45fc43558b320d5453989b5028a0f460f0876713890d5603e8354873f283c534853b17f10e265788a2d150e2b121aac1cb14350cfe13c83b9005e01941d08355141e29a44cc8ae7067e2fe21aac06506aa072c50d877b1fc20d56539879f136909e61dc81950b3a0a2c017918721ee00641b684f5090208841df811b022a09e40d68af115ce0d0e3ed8aca867f0b9c1c4433985161cba157c6650cd2297213cc3b9032a06b401c82e907063dfc6ad828104f23f5c1578eea866b05741b2818485d31ebc2af4019831e0ba400c8f0885d3063c78480130012005c0298b36851b1c441cf428b851a0a2c39583b706aa0e845fb843114310a36145872b076e0fec1d0919106aa2ffc5c38a7117ee06ec2a48b51067e4a22145c3bb076e1cac1d0828d0dda0a2c33283388517271c568828b15cd) (ReplayFast.packedGroup 6 0x44dc3fa907d06760c941498ad3090a16741a98aef0a06102c4e38adf06562b821a9caeb15e22b9c1a1813f226e419441f87f520fa0cec192829315a6121426b838b06ae199c56589c70a3a156c227851086872bac578859d005e06bc0c784c486772bac242854715cd0c96575829315a616744b3914515ce2bc4575848515be47d4577429395e20f9c149833b15a20d0c03e832512cd0d0e0ca8aeb15ce16740178a2d21ee0d0c0d7433b85262bac573859d005e433c5598a2d10b2063c3fb8b03035d0a4e149819507ce2bac2ce802f138e22b43de837508ea42b427a814b145a46d48e7429395d62b9c24284db05262b42192c5c315890c8e0178e2283c341940f08ae6862f165428b428785b60a1c16f42ff893e099413f8f7885fb1dcc17e8f1b04e63b5a17ec26b050a3de2030c06108ad0a7e14f921285ef0bdc7d08fa90d2e3eaa17bc2f70d421a6c7d742f788623e8a16fd3050d3e1a9481b42878d3a1a9c81841f183e203ec0818d5c83e336e40848d008397072c67e82891b49072e14282831a11071e0e38285050634820e3cd0d051238620ddc4f91c91066e7ed82650fcd06360c68277050a39620c6ce0904fe38620becd131a2e09dc68641739c9a0864647416fa14647a465441479c3e3acc1438d2681df3c7481f82871b01026e04d8962819712c483640bf8bd602fa035c06b08a9029e2a28b34800f001c9d440a58e3a097a03cc6a11f1d01ae03c89028097164c2c88bd6800f02940359105000e03bc5c54007800e0eec05282ff00d64414025836f23220ffc06591510dda2a647da82df12f501ae00380a5028e2f0c03580ef270a04fc02580a702fa05bc0cd89a081df0bfc1b39385019a0eec0774147814a01ac0a3836105fe0eec02581730b3a102c39581c701e22a644b183a9018105ce025806b028e0d840be8a99251e2b0a0a3c007028d05462e381e50825051e03580a500960dbc281814702fa23049478150828f28945118a1d171e287a035c06b270a02945e1804b028e0d8c0b78a4d136a066c536416f978604fc0b78a81027e147c38b813f1436153c1d49289141d05be1ec851f13d5051e03580a5040a0dbc17f83bb019a4e1410280ef80960c5a035c0ef014a0eec0b7817306c601ac102818d075229b40a3872b038e20b4670418d95021cac8a8406b840a12544cd81470e56071c1d4806b19c105ce0b7820506de140c1eb416f8b2a05bc1b18173031a019c22d819ba51e4a04533418da51e267a0b9d28f143505be947899f02a2297c267867d14cd05464428b5281df03bc05282ff0776012c102816906de05441ec81470e56024c20686ed06963ed467c820d1e7105462a88835101e1da4403859512f6019c22d8173229a292a077c0a5009603bc2ce840b028e140c4f089dd121a27a44ef842f0c4e45cc4f140ef809603bc1b189ea81df012c1ec8b2d11e62e22053c1bb136d02969ba80a5014e44145c540a78c564642052c0a701de0d841b180a5144a26f40a890e91571029605280a701de0d841b183bb009606341dd859d1f820bf4066938502ce05ba0c6cbff06c606340cd83a925020f444cc419b92f2072c5bd418d93d2285c4a482ed07521bb40f8819a814b029c077836106c6012c0528a97137a4a0455c40a5814e03bc1b1804b014a4e1409f818d05ee4a041b1888917ea4a041d48bf1064a2f5a17bc04b01de0d8c0539385027e063438b8a13075222cc50640a585ee0c8c0528bf486470514940818c814b26645f88a6700ce13642ca80a485ef27a450b8a0d129221f450941bb952a147c50f40a7814e4e1406682fd01de0d841b1937502ce49b40b7d17d100a04a49438132814f029c07783610776012c37693af02de29144a781cb143d05be0dd816f0f3e2a4a0ddc79f16f105be0a8876d13322fec95240a781de0d841b1804b014e26c44d389a10e2e0ea431183f51359029e0b785ab027203bc1b1804b0dda06ec4ef80a70b5604e41b0836313720eec17683a9202e07c62048f9283770d841b1833b13320d4c4a283a90e2e07c20b7c04b01de0d8c1b0816f03764a3c17b835f14450bde940815113322adc3b68bee83774a3c38b836306760ed45048a110c4611da0b7c1bb05ee29140b78a4685ef054417b897716fe1db454a42f782a2147c0a2899916f21db454941bb9112278c4a289e5136e279c2c884d90ffd06360c68b8081df03bc5c5418d93d2147c52540ef86ce0eec025818d0b56167445692ab1f8212c41ff8409013a03bc06693850b7205ec593812904be25fc86a40ef8dda0f0407782f712e22a2c5a882ed07523e4a04ed10f013a0c8a077c0ef16a20ea47c98fed037625341768a1c837731d41768a8c81df1bec1d481bb01de29a21e0cb89078228dc09c8b2487831bec1e08a49148a1eac52143c182722dba0c6c3670776012c0c683c105fa03349c2831782f6108217bc3170dda0ea47e1418d80960f642208b4d234629ac5f883a9031a0f3c2cc82f6888305a422083b516a22d1c311871708ef0ea41fa44418df60ea40dd80ef14c90f665238b8102722daa1e0c6ed07764ebc376836700960f044bc8a97170a0bb475c84091cb90f061b3804b11e625bc5418b510b2a136426e43b5876a0d841b389d6876b26ec1b18a8886a7250c1b1895683e3251c4a4862307e9066e1d4901682ab))) (q (q (ReplayFast.packedGroup 6 0x1d0c9398080803b0ad43018080801f00442ed8021047a0954202800f003a17342ef83fb03f2101c00381d503ae076c1db82590ce61b04121833f11360f347dc889684b308f412a8405080e001c04081d903aa22d212ac255000e177c2ed85cd0dd619e4003808103b2075476a4255a70608f6003808103b2076c12a83b30bb607542e6825b04c608f412c84d31dce09bc8468f4a84c700440ec81db072a177c2ed8021001e00740eb85cd117e098c20481f9067a232a131c1d903ae0b2a12ac0070102177c0ec81d503b6098c301825507fe3f242b04255800e09540404263800e020420082558766095212dc0070102176c0ec81d50b9a19e43014255800e02040ec81d51e023d843c3826307fa095212cc23d000e02041d3837d1f9a10247f7423d800e02041d381d903b63d3420484d284573f0404041bf8b3a00bc4ba40cd819a0202077c22b1029035e00881d9242903468ba899500820ae2050c011005e0d0c0d5814b20d5008e1d2828a803f001c0408371080e051a008c35b01de035c008801f09d2028200fc75f002300441f3872f01de007c00885dd0b961ba406b841509d223b435a8af901a20e9401181bf047a48b44358f3711bd08f64348f3711b906fe07789991e6e238a011c0d701de13a407b81bf005e008c2ce88ad031e48da068c0d701de13a447686b50b9603bc06b8af9005e17743748415200240247fb8443120e121c807401f802203bc2e580d70832176420b80810cf2007c27488d511da1af449c88c8803f004445b85cb0bb219e404080ef07620eaa008c0d1002203bc01785dd0b961ba42ec801f11ea001c040872b04b619e480b8f7b04e640fa008c0d1002223d2068c5cb0bb2096433880ef0bba1ba406b8415002223f4181866319ea37f457c82e3105e08f47d840118b96176433880ef005e17743748011003e001c04088b704b6403c7bb82711afa1bfc0684303920223e447891f511f9096607782590e56241212cc25901ae03bc27485dd0b961ba420a85d9205640d4243903f0cf2001c41d4259a30e03be077830311ea0964077830311ea17742e586e90bb219c439b881111f90c0e490830301de096639885dd0b961ba406b84152056096481a84e525e9096620a85dd0b961ba481582590bb2133c24484871b0240fc33c80cd10e50c0e2ec85d30d12208c47680ef0e6e172c2ec86710bba1ba406b85d30606039c2738639130a2e7a181c0ef04b2165439b85cb0bb219c42ee86e905c61054815903f1242208c06988ed0962198c24685b310dd0966077892904b221b447d85dd0b961ba448c830311920b8419d83050e62035c20a902b090e107481a84e512150cee07785dd0b961ba439883611f690c1607785dd0b961ba4398903e8607246407785dd0b961ba42ec89310ce21cdc4084259926a035c20c83891232039c88a8579121647d449840ef81de0964389838884b303bc4368259000e02042ee85cb0dd200442ec801f1232034433c80b71af9096600380810cd22462077c00701de22dc18280070bb2172c07786730022007c12c825b06be0d5c181840706750d7e2ec8007003e0c1407785cb0ce6096c04085dd0dd2035c0088419082e492c8448ed4860b001c077801f002203442ec85cb0ce60d7c07780070bb2172c339801f0022034445b82590102101c12d906684b317742e586e9207d03be1d48007010217742e586e901ae004420c85d9003e09640fa825b01a219e41ab86bd060a07ac077425984b20ed44cc92a910d50ed6495859509aa16bc4068921000e2ba40404259800e02042ee85cb0dd200442ec801f10d2034433c8907016e09621d4c0d7000e239418484ed010217642e58679076a24840038081082a19a448984c70a9a0ea437883b711c50ed647285dd0b961ba420a8011139a07ac76a43a9898e475a1c5c18f06850e262288934867707ac19d4371800e12f4040436f888633921b3d11310290d8e1428ee486c31b2c35988ec86bf096c1abc007010200442e590890fc5066e0cd8a3886a700bc7444343805e469a19dc5d9003e096c14942b98dce0ae404042ff85fe127c7a482731f650aee0138e851c7614547274293857612dc04041e195fa29341e58b5e837b0f141b8408183c20cec56987eb052602049478af08103020419d8ad3076e06f219dc33b159602041f383bd03c220041c4433b85260cec2a28ae686770a4c04083a10ee2078441a88150f7e0fbc1df83c7232228a2192c551106a20543df83ef101e201c40690eb0b2a41349a888f307a907860f089c681032b9c040896703c2271c149904b21c2203409f87d720ca43ac0d580b301922b7c3e1833b0c622b6a040c1e1052603dc040832515a6271c8e780d315ce438409f81ab15be02cc44e8520864b02040f08293138e4a6457380a715a106f61498ac711e62b3a040c34315be2034832808115b61f0c5734081945a0d0c56f880d21d61f5c5738325035602cc19d81e1138e0d0c40690eb15ce19d45688195035e15dc2ba90650526151456f85930a1a106c0d580f7010246d49c6864707362b841df81bc810315740408037008214f44e1846b0d9a12021a1c29305322b7a115c7bf045507861498551106a0784406433b852616545779149099a46ca195c5450b2216c440787690a950c96597829395d62bc45738343027e) (ReplayFast.packedGroup 6 0xf4c59040b98b4a13a40b880a90b3a0c0c4568283005e074c95c80b9032a106414a81b322fa03aa0e9c3e7094d02e605c85a509d205c4054859d060622b414192b908320cf407540b98b4a13a40b880a90b3a0c0c1418705019a2a3c5989039247a13a435a8245102616ac87788ad019a258c05c91e503a60b846668aad199e110c665433da2fa1082181c431060614bc261417189d200bc0ec8171086212a4255843b080a0fbc00588ad0b3a49b419e417182e20fb627483e78a52438a0b8c4e9095205c4274804887bb033c0f182bc87a71dd451a41d38b56074c1e98a3314562c5a0b8c4e9095215d432e8283005e16ac2ac855b02e20fb485681d301660f4c4b58b11161a3b1c58b417189d212b40b886af0d7a156c2ac828307ce00bc2d583ed277e0f6c26d83dd05c2255429d899e87bb395472c84871ca505c62748283236e05c42d5855b03a615641e9896b16222c3458b8069099610748628cf087a70f9c51a853b0fa5074e4e489a282e30a0c2ad85ab07b600bc2748283095212b42ba8559236e16241f381710d660a540d9830f0f121f4a0b8c55902e2074c4aa82e113263e7a0e9c5c303a50a0e1f384e9005e1694456859d04420e2c0df84ff0b7602a4074803f0a4a14a418180d70dda46b414d813b04be0f741b68560817320b44ae8139017105f6141817d04fa2882141c17d1c9e0a0c70443c9990e322c1038c84876f027c02d8024870f067c1ce43839816234462f41878a4a061a154c23322410a7e7408d1d050638520fad3c301e211fc0fa801283fb1bb40178007079106a65eb8999099e12e45f141a3868e07f20c5c3d31bdd03ee72a8d1d01f6364207ac2a901ea009c1db849c81eb0aa401381a305520e1c0c580f508a2171c14f41a3870642aa0c5c22d034606a4154802f03e612743988c3b0316276460a879318490e1e1c390aa8a0b11d45ff45038c9e17ec1e743c589e63f7217bc5f708b6114415c42df85be0bdc7cb82651ec50bde13f83c485bf3fac7a982691f110a1e17b82870d460b7a27dc041007604b227cc5e7088e0d52130c26111ad034613080d089d70984572415184c24282040c1510101139686a8080833306640404007800e0202270c261236913761308b4e83d309840f444d984c24bc2269c2611885133613092e288c70984231417584c205d2264c91b0101131613087fa8987098446a44bd84c2233a0e2c261038912de1308836893f0984860449d84c24b9a24bc2610aa5125694d8080876b0ed4040448f84c21322244c261210d12161308b9a81bb098406e448184c23b7a23bc261237d073e13081ce88e7272c040445b84c22f5222bc261212d11461309200889f0984609444184c22062218c261240910be130926e88432124040441b8c0a02021bfc37f0101106679b8080882f0984393441584c24602209d35f010110361308c6888170984628440984c24b92203c261235110161308986880709848ba440184c21b6a1ffc26122190ff6130927087f7098432a43f584c242ca1f7c26121950fb63a2808087d709844c743d984c241ca1ebc26120910ac61588080854f0a9c04041e383c602021eac26121110a8e1518080855b0ab4040429b85360202152c2a501010aa6154808085570aac04042a185420202067c0cf01010a7614e808085230a440404297852e020214ac2950101031e063808083d709840f5430b84c20c2a186c2610619095e130825687a319b404043018602020217dc2fb01010f3e130867884bb098412e42bd857a02020f2c1e501010e5e337808085670acc040430384c20e5a17cc2f901010316062808082870b8c9ba872f133a050c03e830314e1050e0178167277e2f7c5e5814317e90c0e87881530a5a0c0c1c543cd875a0faa1e5cd1304fe34821e2c2731e7d0f06132827f1ee1001684a800481a307a406843bd834e4c8a0c6c18d1d0a383c13d8e4e802300447a74199802206621ddc011166d0ed600886f680ff004403f43a9802237ea1d3c01123c10e86008870c8713004429c437d80221eb21b8c0110b4d058e008816286c300448e24161802205820cfc011033d0d7e008862e86b700448ca43578022476a19fc01121e50cf60088bd086770044835432f802211ca18bc01120dd0c1600885e0804b00440124303823241d2171c00701024ea437683b325263a22165c32f1cf249143c542b7876626ba0fcc1f917b10ad600391b883f307e414282891a610a361328ca4851724f452a40f581ea378a0ddc1bb1cbd09b660e8c5504ce303a131c01107d9096e4468b968487090c7808d3905123c6a121c24319064042121c285048509660e3881b02dd090e1418d7e83f33c3c1418d72838f071c49741ef9d020a2468e401f803e001c1db81ef000e020401381f8847b111c19c41f9892e3acc20284971ce9007e1db81f9003e100c24b8007119a02020fcc0070102007c24b8708803f07e424b801e83f3001c97341db804e3a7a007c00f03f2090c27d81d503b623dc1e990e083f308f41d0824303f209641df8893031e4644443855103b2076c14582b7051a23a212cc243047a09642a2892c84b316541d08a6e83f3090c18b81f903b2076c1df892d11d220e40ca828c84ab392470f826d1a4d090e49b802f047b177c0ea85cd03b61bbc91f41f98ef624fa010c1d903aa)) (q (ReplayFast.packedGroup 6 0x7f42c285090ae60c649b88031035a03d40da8fe68063142c9db401f856a007c1529111003e01040fe850b10ce05340fe801f00c614dc07a8c5e803f007c2c28342803f018c0188bd70e62007c215813c80c701ec2c2857300c6186a04cc231061901ee0fe807b070a318a03dc1a9005e00c42c0852f0d661b243658307094e01ea018c031013206d443b40998062018e20a82a68063142c031803102320514152809908a231942e3827303e630720a2c6810063046401881fd0a12142c2988533054603d45b68329064e30741ae82750436115c606411980621b846384099897a0a92031c045029a018c0fe85850ae6219c9e281b080c707f4299852516e60622018cc3503fa142c29985250232011443a811900c608bc24781fd16e608bc0a281df003e10ac1488c1d0062107c20e8c59181a026456c874f0f1e09441bd8c56828b077c00f842b18d504662b980630b0a0464031814505461a020a2c1fd030e007c215845b18b6302c6028c1718ba1234223814513e9018e2c2857300c606940f380f5035d079e0fe8c5e834b0a940d283d7043d018e1528063183a079c1fe8c7104e6069461541e780c63074152804103ce10bc63841e7854a03d4139823480c70a9402081d52082028c40b83ff0b8e120403140f581ea079a11ac2a5008210bc63241fd83fa0a94116857303ce161424781ae843f16142c181f3073907f611681a910e21bf46388c0d10e208b4151906900161c842e382750d6e30720d4c403054d007e8e8801e806331ac6068031091a0d442cb40bf818e009203dc1a918dd007e03d80bf003e00ec0fe8abd05520e0a00fc5250a5e11bc2fb846b043e02fc03d85850ae606cc0fe83d50912168431b8383003e3aec1c2826c83fb15cc03d8585043e07f40d9421f83aa160c2c0850b0a5e15cc2928045029a087c23788650711087e2858045029a05ec61340bf80f616142b980bf16e606c205fc0bf008a14bc292846f046244fa05fc07b0a5e149410f846f08b60a441538c1d087a302461a8c2f013202fa10fc07b0b0a15cc08ccb73036501ee297852500f6046434382a5222211ba03dc0410a1614bc2998525029a01ec044887f046a11ba03dc50b008205340d281d50a5e15cc2929131227e08ac03d833e823306d402081d50b061604284852f0a4a0ab4237846b227e18dc2fb835f043e114414d865f0946046406280628947149c27e84a3037e03c2293c0c700c50ab629785250eb211a40918527055a14de2c28573035d149e54785f88a471bb453a44c39a8a130c6b345218bb60f3a18dcbdb0276158215dd2ef08d90a3618d8277051a329a0cdc19b057510e625484ab08721af4344451f986a30641428c2a84af16741a190ad0326095a28ece411d0209ac70a451b9cea39ac1448d148a33011402081aa8a2f3c34142902c8a2b385474f82851d01018e299852f0a16018a288cbd30a2209cc1428ecc8a233dac1358f0e8a1f32941398cae84e335cc1388f6a8a1b00e419d44ff8bfa01140f544f989f235141448f7089f309cc1388d7889e33dd4806826b1e2d058e0b181be898709946a944418862110485e8256896f05bc25b81c68397072c5f5400d803600344b4449d836a10540d5419b8336127413e827704ca381c0da8d10893b38d4138826b1a2606d47044425884a1e1a248c037007e060222ac6d10d8605aa212c2ff036a1c021f9ce8b1d660a1470f43e181461ada1e9c0af1bca0072077c0ef17250f162c98af2876f3b6c1f9408185f60202028c20f00a10cf688382bc866b00b427c4323860e0f12122c6e504890af693982b2849f0d24923424b841e093a0c2c42523a247940b5cb230579044e017845481d316141f0815d066a060c0c28037011e0d346f340198b9a07542ed83cf0c05001e8c38019179e006400380e9230e037e5e381bf027e44dc2a490650fe620fc42a87a915662d9c87b8b3a8033001c07481bf0716044c0b58019027e44dc3f988550fea1f6406f80b309b6132c20e824a803305ac08982d9000e03a40df838b007e16748c3802f0dda073c19188ad0d7613a43698018864706fc3768113000e03a409f832321ee314a191c7150fa1073e007818f0aca49b41dd4019801e00fc09f80d3003205241db83af20263cbc7c982c71641006600c81cf14020ebc5dd416b8226001c0748547037e04fc20890650fe620fc42a8ab3133e1ea44bd90f712e5044e4cc82d9000e03a41c580b3037e04fc1918a0f00d205ac3b5875d17ae044c1708b18864706fc1c5803f005e22b48e781490d761b4c00786ed075e0edc8098f2f1f260b1c58c42d9800e0c8c074424b892215a49a841cf8a1e1fbc3ee89b3140a01a412540078b3a00bc003872b0a46073a074c33d1756167419e8ba10b36461c5ca88ff05b2260c0df838b007e02cc09f818f0a1e107421387f50fb23bfc83080c7174e0eec27480e9115a27c4784806919cd0cf65d19187037e0e2c01f8983175a109c19e8b97099610745d484e90dda408a19ecbad071602cc8c389cf172d0c6e30e8ca685070c6c1b6406380c60092122c3930cb507c65d184cb172d04266928ea30212397207ec1f11a9e36d407e8f8082e315d438340fb81f605c467d81091b1505c608184f0817305c4054828309d200bc2d288ad0b3a0c0c05c85890cba106400a923681d7) (ReplayFast.packedGroup 6 0x3c9a261c02f1fe1128e0178ff4892300bc7ff448d805e3372244c02f1ad51206017901488fb00bc6e2446f805e3a1a22ec02f1e01115e0178eca852700bc1494451805e383a00ec02f0039113e0178c2a888300bc61641b1805e06c20d9c02f036506be01781ae873700bc1cd4399805e0e62217c02f1ff510960178cd8884700bc7c7441f805e3ca220ec02f18f110560178cd6882700bc6d443f3805e32da1f7c02f1c9d0f860178c9087b300bc73543d7805e33221eac02f1b810f360178d02873b00bc1ce4395805e0e521e5c02f1eb90f1e0178f56878700bc6d543c1805e3d621dec02f1ec10eae0178cbe875300bc63f43a3805e363a1c7c02f1ad90e260179002870b00bc8054383805e3cc21bfc02f1fa50df60178ce086f700bc6e34375805e3e521b7c02f1fdd09ee13d8242843f087c130436384fe0d8a1b2c02f1d010d7e017851c86bb00bc91f416f805e05ba1a9c6bd0d190b2e017836b059506ae01781aa86a300bc4414051820601421a4cfa704ca3dba16ad38b000e16ac16a8982849b00bc0d581b10ae6093209bc02f1d7e3cb479481371a750ca60178efd1ffe401c3458cdc826f191409b431b805e389a184c02f1d110bfe0178e8a85fb0cfc99c42d5933e1dd44aa41c385c61cba000c5e70001029605481c3071e029215ac4090535090e0178e8483cf00bc17f87870c9a2e320d2cb5d16b22d5a06ec02f019a03740908117024a032433b870b079e1b2415d86530ca210a425583b31ec2371c80a8bf320060b5424d8b0a816b00bc0618125060e0c24066813508a2069417e82b504861adc21883d90daa175c1de89d917b6079c1b980b5267504d601780cd0b8e0c6c0f9830722621d5c0178121022e049418385c703e6033435986c50bf60aec1d98f611b8e40545f9813514f10c6e18d85c701862c2218dc02f084a0332141c02f05060c6a121c02f05fa0fbc1214327805e3a0a000c609000218a20cdc02f00820f542e383e103350c6601788ee857f00bc17f42b385c60aa41598730856b00bc61b42b3800e0b8c2d583df09b60ec433483aa855b0c745c542a9805e0fca0e3c02f038d0a9e0178756831b00bc0c642a3878e0f320aacd8b02aa362203dc037013e01ea140c121061509d61198cb4805f1bb40178eb884e30114432409981320a9a0adc59d02b509761718030801b4494006425b83562d0c0d8419d803610c422083d9033a1632128c73b04e20a241398d42849f32cc64b4245848a325c80c8447203909161228ce30892406a122c44506dd00660ec8018845708cc26940b1816204c210fc5c7099901e610f86a500f1087e7fd86a31f190606261890f122d05de0bb8e851cb209f4690417782ee0a241e541779c9e0a0468b415b932206bc09d923682ab0afc6c341138dda062a078ccc104ea31ea075c649049503a65d28b9c81b310ec0cf40b1880e1b62057c0e3031e0eec0cb837d016206c2055c5eb091a19ac5df8002805f0b8c01787308143093c29f40638b3a00bc2d280cd082606c42c2858b00c6027428c802f0b3a03340d8819106fe00c40a6409d85661e5c0b5406b83c20a2c1e180ea80c70be4031859d08260be4089406386e600c695588ad0ab6167401787bd09ea087c36384e90156018c04e80310dda02bc54790ad00d60282057c02f0ac2318405740318ab6167401785a5035606bc99b91e303021244018409d8f7a16dc376802f043e4aac45686c70156018c15c8491277e1b342ad859d01b2019404e83a901e23a64074822b088e0f0206cc6ed005e3a2406c80e98f7a1bb4017821f255622b436380ab00c63e1a06cc8ad0f7a13d4376802f043e4aac36380ab00c60ae424884e9000e03a40ad80d902a9056e13f8eb082ab1ef4376802f043e4aac45686c70156018c27484f5000e167411592b11b7503a62ad859d005e33dc1d4827f045502ae0ea81d90039018e03186ed015603a40a48831193d03a645687bd09ea16dc2ad859d005e16940d580e9035d02ae3de802f0b6e4efc45692ab0d9a1bb404e80f101563a62078c5b7075e2e5a04ec6ed06a5018e3de88ad09d213d4003802f0dda018c0ca8375029220c4078809d19be0364640409d82b622b495587bd0d9a16dc37684f5000e096c01784e9277e0274055c4471d5502760788dcf01b23fda031c15b00c6052441888ad0f7a13d400385ab07be22b43de84e909ea001c128821f005e03c406083a303c1018e45687bd09ea001c0ad80ab06ca0944376809d043e156c017818300c60d240f088c305160bac0aa415b8dda3a4204ec59d005e05740ad8177035e065419d809d0a32144a057c59d005e16940b5801d034202bc122858c80c7156c2ce802f0b4a2a6c0bd803700c606ba04dc59d126501b62e3825c80cf026c036898d00ce27f2136c04109c109ae2ae846d08e214d423b4251a5ae260a11acbdd0a1e0a141358cc480db026c4fb806d1295087e45686d3255507e636986c903f107f655a84cb1559079e1b581ac80b300ec049808b09de156402c41ad863611720d2cc67188e0a1463941899dee1b4c7804187954e13c20a2cd3b1ad62d046b4413d99462a82013c02708f90466171844e816f111c40f88210f8a1d2c21180b716ed03661d780d881eb058c1c5407b80a60092031c5850063015419d401f8a6614940fe801f0312)))) (q (q (q (ReplayFast.packedGroup 6 0x3403d8925236e058a005c4e90016006c1cb80bd15f2016407e801301260bec36e82bd0d1e1cfc04d40fd89d2167a02cc01b072e218c0058abf05c613a401d8af905aa00c402c91b1046603f205ec2e300360e5c00584e90d5e02f401d803115f2023604691b1087612b205ec6c90d5e006c00584e9057a025c029908101ea0e4200dc4e9003617042df85290aea46b425383cf0bfa02f200dc4e90d921abc04b801b0bfa121415e401b89d2006a005c4e9001617f42b7801b879e0f9c8d6400b85c646dc36480210d5e13a415e80630ca61adc242800b0036275205ec6b306a1005e2748017022a17040b885be802f0b8c2748af91976058c1e882ab006213a436e868505aa00dc57c80932362023405e82d9002e0c140be82ad05a505f617185ab07c601ac2748f9b1b92040c80f4163915a0fea0a7c6570579044e3608350821f0b8c39840898226037c32b810f029e06c40c586571872037c1ae810f029e06c40cd817d01be195c087814f0362058c23b84f30111066e32b93b10bae098497782a6829f16142bf858b029d058e32b810f008e058c2e4842882c7195c087835d01be26449d881b1149e0a9c28f85350726105a044c657021e39e41ae80df011226449d8904503620d140b1818ba5de147a0b1c1630afa05f61c98503054d058e0d88553082e1f0429a40898cae043c1ae80df0a121b94044857f029f06540d084b681130b8c32b835d0dca175c284810f1cf2037c0d880890a0e09842fc82a70d8a42e415d408985c6037c0d8800f05960db431b8089058a09aa089c0df0cae17fc0d78113032206545dc410f861238741998dee81bf037c08780df029e058c4ec84bd03e60a9a0b1ce79029e069c06f8163054e028c0be82b30316158405a417d85c6167439b82a882c708b4898414f81be06ac0e3848f045a146a087ca850d920ecc17f40df81be03be0c6819b02ed037e2fc849d014f1f040be4085810a008a04ac2e306160a4203ec28d08da008a025c1570d8e00ba011c02300962f2403e8bce80470b8c1f8804b179200c44fe8023219e2d9a025c02316ce029c5e3402380460fc406f8bc9009620d440a87bf012a296458782dd05460d9c59d880113f902561f880df1792165402583b101dd008e06f809507e2008c5e485451789025604a8bcc81bf0b8c5de803113fa2f3c29d807d81be0fc2025c3f100fa02541f8804b077e2f3407a8bc9075e43fc5e340f58832001a025d19113fa07dc07a8bc90aa2043c24a85ad009604fc0a791170b61043e0fb80f5161e0fc45e4898d05c20d9a04ac09502c6263204ac2e3021e11d45e4803113fa12d41f8841916ce02545de416385c60fc423a8bc9006227f408785c3161d043e1f88475179212d44888a59071602cc0b180cd018e033c5de83bf131a0eec26882ef01a61134087447585c61a4c2d5873308e912d634983f107621994542824288eb15a41f8436786ce2a421f8c2e3172d03be1f88b0e804701f40118bc9131a11d459d80ef161d11d640084b481df0b84077407d979e11d452c402385c62f3c01180ed00f9008e5e78531036e008a03ec07d14b114c6171807d0a6102fe06780be86230b8c188453194ae008e0118a58874b0e941b240239782037c01184b5978e1e7c4fe402396c212d44008bc900462d9a25acbc916761bec3fc84b50fa9037e06f8a58862f1b04361831685eb00dc01d816a851b0bd42988449051a00ba18bc50f06fa11141c441ed8a3207b2075ceb11c8e397471880eb1d550b4e0ca831681d30b8c07484cf05a515be1718062861b0b8c186436b85c60daa2b5c1d503b214841534569875e0bfa1b4c2e306d1159e3b2839e8ac305d435b89d90566171c064842d031a0acc0928121060e1b3c23683b31cf2090c01781a30ac2214a290c5cd0a4111762bb858b03610d8e247814684f70d442b3836304f611721b1c3631551159e1ba83631f65159633d90568ac702a4019402f805e2fca0adc02f02b501e60178078803300bc00c42b7805e0ada0bbc02f02ed096e017825a815f00bc0574187805e061a0c0c02f03010276017809c835b00bc0d64561805e21e2146c02f051907e601781f884a300bc1284145805e05120c4c02f0311026e017809a8abf00bc84544b7805e12da28ac02f0a290a7e017829e82fb00bc0be4455805e11521eec02f07b9156e0178a9a8a3f00bc28f4235805e08d20e5c02f0395146e017851a87a700bc1e94185805e06122abc02f0f09140601785008a2300bc2884257805e095a28cc02f0a3115560178c1e870f00bc1c3449d805e127217bc02f05ed055e01781568aa700bc46342df805e0b7a068c02f01a11256017849483df00bc0f74259805e0962010c02f0041153e0178aa2810300bc04044e5805e13922a6c02f0aa9152e0178b1a8a9300bc37c4547805e313a060c02f0181150e0178a38899300bc2644541805e1e3229fc02f21590cf6017833c857300bc15c4203805e080a17ac02f05e90de6017837888e700bc239416b805e05aa0fbc02f03ed14e6017923a883700bc20d4537805e48da29ac02f183514ce01792ea8a6300bc56b42bd805e0af218bc02f062d14be0178d3a8a4f00bc6b34525805e3be228ec02f1ac5144e0178dbc8a1f00bc7fc44fd805e3d52278c02f1f15136e0178e7e89a700bc7f944cd805e) (ReplayFast.packedGroup 6 0x1ac8e8822308da008c1d9802e80d7142c2d483d3003a02940e2838d034e249a034c56b0199019e279802280c7139c9bf91150a5a057c2a780cd019200449b981210031016602c822107d6347c092812108da008c0318067088a3a52033c0590442347c0928e9c80c701641108d1f0242326202cc2a51a3d01262238022806705ac12382bc80630ebc0a982fe803f0b2c00dc3af0dda0c22009c5590045003608782fe801713a40058013001a006c16a803121c6007c2b785290862129a018c01d02420a4a00dc01b230e008a00dc0f7087a00c405c801a80630034009800b09d20074149816305f601aa00dc0f7000e00562d582a8801b13a42d580150172003400d825d003e0b5400382a3004601a40f88c96803f15bc312825680370034009800b09d210cc2ac8dfd2666223c021816a801b005427485a50b3a00342b790e30606222c842400d8b3a13a400a8007001a162412e81b1035e025c8be93b8802b004c005829309d200548f280430866094a00ac6ed0026002c00e801505f60c0408886bd0d9e37f4011829309d216ac12e80c7019e001c81c801b0b0e16242a9839d050605c40a687c6802b37f40118013001608d4009800b0526007427482b30a22045c2248445012e1ae408040138b3a075400584e90b5600cc009801f0092005415286d904ba001c34184a50e0a1f3c87791d10046006c0ca837103ca05c425d8030802b002c019804900260974003801500c643bc02981f507220162031c0490026001c9a4825d236210ac0118049000e00cc27485ab0a7e006a00ac049000e0974009803309d216ac27191d1002a4d2401191b10036053404d40598d7a0ae2024c56f003f004c01984e903aa002c00f80e50092010408b811501620cec0d783fd056d012600f80130066002c2748017060e046c1f590ef0b76008c2948049235a0fd200fc0130066002c274826d002e088411790ef09d2002c019801304da005c110822f003e1694011842b15ba0126017825109f2110c22480f119d1005e36c84070571004e01984e903aa002c02480630db21a0c03880170026010458a84d912d2067c23f83710c020ada009c01705aa01c4019800b09d2018c36c86830572225426286b708660974009401780b200cc00584e900c61b64024812f09f6075458a81310382020c03a819f0b7614a42548587070e005c0ad405980e213a4031805909f641a202cc03309d201640334071809203d4038428185c60a020d2c2e303490a0e171828281330b8c04c413d85c604f2165c2e313050aee1718a5283e30b8c0f8428b85c60a2a0f0c2e303c10ab6171912a82cb0b8c0b242ab85c62952154c2e307bd0a8e17184de851b0b8c259427585c62ff2135c2e30fa50986171853a84930b8c299424585c62a82110c2e3061507f6171831283ef0b8c5d141d385c62a720d9c2e3173906861718ba8833b0b8c5d6419b85c62d6a0ccc2e3153d062e1718b5682fb0b8c46c417185c60dca0a9c2e30e69042617183e281fb0b8c57b40d985c6294205ec2e31481027e1718bb681270b8c5d7408d85c62c1a040c2e3176901fe1718bb080fb0b8c5af40718066002c27480630db21a0c02481d500e207940f1807d095203641b8407d85c60124019800b09d2018c36c868503aa01c40cc81e5065e162423f8017162a1bb428383e507320c8439c810905a901c601984e900b215bc033c2e3004613a416a806b0062282c3e9403185c60b54274803100ce07f464b406b85c600c40494063809213a4035806300fa0a441718031032a01c4210407d85c6018c274804900d6007c2d28031032a026c20b807195560e72031c4e9009201ac00f85a500820a94031907080d7161c38d84a908724882031c4e9224a1af404b4049809213a403186bd0b7d018e2748096809300cc274800b0db21a1402482b9262201c2024c00b09d225f402482e30b56088403583e305bd012601984e912fa012402c842b05c6008c00584e90b5600c420d82210126006a02cc4330ab2424c2344049a30e0b8c2158023006613a404085ab044201ac00d83e30dda09d47ec403389d20124019805905aa018c11b82311131018e2fb863d0cb218442564059806601242fb84e90b6a18f41838237026100ce27480330d6a16fa019c4e9006616ec294854f094d00ce02c84e9013e001c00a80330b120b8c018853680b30b8c0ea800b0b4a016402083a700fa0bdc031407d8a16067414d405989d201643ac813280b31b3c2df4049a25e1ad42748433094e18dc24185890c6e21ec0d9400b89d2002c36086ad0b8216fc29487a080370b8c1f1806b0489005e171839d07360c741f2400b89d2002c0a9400d8ac612aa005c00b0d5e153c27481d280171abc364800b21de13a4527800d0f8201f45c6865103a50036171800b0d5e1b2427482b1001a027c00b83ed094e15d42c38589019e03340188007003606bc0248059076a45f4376831e80b31f3c29540498016033436482b105c600c48778b8b0492019c647401b89d21abc1f68049094d005e0eb90f5102622a2006c4e90d5e025a005c2e309d2002c01b800d0d5e005c00d80310119006e005800d0d5e006c1cb8af8803713a400b803702c6138482d4017822a025a006c00b09d2006c00b8af903aa0ac433d8163001a01fc97985290b81006e27485cd072e)) (q (ReplayFast.packedGroup 6 0x3c2c78a8cad00be368a021ccf3088a409a016c449088633a41398cc0805703242164029860200b4015810900520ecc1b7402d805a010c13c8300808700b41808307016a07a40a3402d805a0c043e080df0a7d00b618381a90602095409a80dc805300a414581e080570c0418380110356123c0158043002206ac1808307052607641ff83f506ae43dc2eb89d906d206b2015c01103560c04183802b08060d5c016404386020c1c02384030085011e183801103560c0402386d306c5011e1808011060e41d409591cf01c606ac1fb8091038e14f429683eb081611a2021c0110d9604ac08d81210d961b241808307008614b429e815904aa194c0ba8b6315820f3a021d22f04b100b63658301005a046c0cb8315035500b609592a302dd00ae2e685db004214841808670805306f40f040178086005c014802d0d0e00bc0928311002e00b401480430d0e00bc092802b044100b600b8029005a20ac02386b90a8617c40a84047802e00a40168043005e049435f8310805b005c0148043008e00bc092802d0f820acc1884047802e011c0368310808f005c0148117024a00b40268205044a1f04121804701ae123434b8414808f00b400b8029024a01340f986430f82090c1128205022e010c23780470986144c26686970c69013604b82fe808f090c08b812506ca017c1d1402d808e00b400b8311005a19dc014404788a200a400b8243030e09bc1de8047024a0462023c24304de005c0218029046a0ef401783c70d9e026c08b8310805300a40238a84805300a40e340478052005c01680470da6051a023c029005a005c021802f0d9e051a016c043008e005a014c043002e00a401680478d961b14017402d8086005c04a802d08b600ba016c4b1002e0b6c0ee80290cc2011c147879510660f84038852f009e010c28e802d01ee047c1e6804d0a4e0394223821100de1d2484a92bf0d51011e00b83e100e200a402380990086005c01785fd062203dc08f851307aa104c93a8463047a0f0c167847c808f0f8401485fd00e2010c02380b7005e03c4231831b01f60b5c16683ca81f703e419c850081e3010c07d40b78052013604c8016808f3aec014c3e100e2010c0238017048600bc05b82ff01f6013428e84cd09a60c44108804f0052008c07b84e70ace0d4c251404d80460c4407b811f09ce01342cb87cb0e9a03c41ea841304222dda078c5970f961d3486982050619013601683cd0a4e14bc02682110ace0d4c24440b78086011c01780170d7e1b4c121807107c204dc078850f070a0e3c1c18481016e0e7a023c01700da011c00b4071802e41042a180170436010c186840d0d9600ba023c231061900ae102821b045a08c4015837e8087010c00b80890621010e04480710086011c0d54071884e01c412180170cae071c0078167024a0b1400884eb12b20abc1958844812b0c4400b407181122a1200bc0ef002e4bbc0778017012a19dc04a80ef002e012c01184f3116201c44e6802f187e09ea04ac10101de005c04a8a8501dd025636380948203007c1b283e102160fba038c02f139a102200bc177002e0af4080842b0202008c00b8129030201c4096844702890406088810109e62a12088c1110253005c0948a84828b107413383aa825b147413384fc82531b040dd4111805e053c00bca850222040400b812909e6008c13d842b009504a609684070db9005e08881010d8e005a088c6530202121409686c3093d040600f81770a92121429140b184ba286204ac01f06ea0df413d80ff04da0dea015c0950d8e1aec3698101031a114418d83e104060c9c01580b08203025408784ef004610ac07dc3e1064e111c26d407187ae01c421140bb84d202ea072c51d066a149a00bc12d090a005a05dc5e5049502560878095005e061404a81670ab211c421b801f0aae152c00580072579025635e86c901ca04441108243025210f408081110442007c12180950636041c05d8489054a0ca205dc10701f601642928527005602ec14a877d000a0f0207dc68b01f502561108693083e124421785e5073e0b4440f83c70efe02542258188826f0e141be8211070504a60948427005d04a601780430a8e007a088c02f01120bea080c3f3084a123420a839f101220742458005083a0a541d540fb8a8e1794152829506520ee422b40f18112055a072c307060200bc1f580f70d26025c35e86c9052607e42a080e507ea06ac2e3926a81cb090c09b85e501ae072c224814500520d5206bc3f3091a10545a083a880db1b3c17f405d80da043c02e8e7a814304bc07d801e80bb01742ad817080bb4ea40b8809d035605240a580e501ae017407881010a7e06542b8824d014215541a6836a820313944bf8e9a81eb1b1c0a940f181a212140b540e5867a146415e40b982d6420415e409d82520392036c3430b0a01b40ca859d0b4a162c05c809c81cb15b400f40b98a3209742ce825a80db06540c981ab0592146427f81eb00da0ae2058c04f0c12082c3ce4097812e033405280b10f820632058c0cd019241a2052c5650631026e27e805f0785025e09281210192033413a86c90d9e150c0178be503e501c622384f080d70d9426d8443064d012e18b804a80d3037c0d7402f88da00bc0114011818601a406482630776004408b80e706b20d6c1d080cd00d606d40ba831880d7) (ReplayFast.packedGroup 6 0x24601b805703ae033405f833b011605ec99c817f02f20d1c425406580d203cc004808107f200ec0168069001202041fc807300c9020610782071c2d01fe03f82a1015d017e007837700bd01fe053806980760814048808100fe19ec2fe8069014a125c115809c80d3081414e80650af601a203fc0990102024401d807f015e0a6c0168064815f081402e40aba18e097a03fc0810012081405582b9013a02a4580909900fe173c87b8e9a815708140209387193e08647554099840a0342040c03b01020022048c009007608140d1808181021a44718820f1d550206040821909810206715820d1931002601d8e5700122474710820b1c121a4472e40099842308c01d820500e600241a58065010203cc02b92c50106029c150805c810705ac0e880668103452c02e407f80b64abc95688a1081e019c03ec0e7006100261028c4d03f603cc00493871cb901ce01d8205068e02d462680f2807739347018205007601c633d805c8077380c10283d91cea39cc13f820f0d4605cc712805700764b140338e7701c2191468a929d015639ba01dce03040a39cc0b9803b041e389402b8c271852022c047804700e20814739820f1c4a4b340b940718c32057462640698562027401d833c80cf0a1c36c803080cb0de41ca800e80bf017c3208e9a80bf075c02f805700ba00dc05790bf014600940c680b70116033202fcd8d1c96323404e80ff015e42fc0c680cc807f3a3c70882151ca1006e1248441184a0ddc007c01b002206dc007807d007e2e0c5c483af06ce23ac47382e1064900fe01f8031001e05a4003805e807f01f434981c30ad1003e4f5800f04ba2e0a007c00f13d5006e03f8a4c801f006c0be819b0316003c0388065027e06ac06780c706c200fc0c14065a1c2066a007c19b21c204fc0c581ab0166019403380bd001e133c19880d501f9019e00791cf01a6066c825880d102a41943b0818b099e019c032810d0166470c0d540678316066c825880d20ca2da409f92a9008e22ea01fd2a9008d008e0338030801f09745c18011001e29140118071019a292c0d5813f20f212c400f802701be00c43fe8a1e8047003c008825d148a2e0c04292a91485003e01f800f035604fc12e8b8321c20d3a007c1ab029604fc007825d1706066c034818b00e6465c19f80470122032c0114073835604fc5c1906d0962069406b80f080e30ecc00b4069833609745c18085232e062a01fc00f019a030c06483b3002e01cc19f833b00d100c601f80310101008e0119331013100fe05886ed00e206fc1c5803f027e16740c78081028605a429b808302760efc1ae8109054a39740a1808105c22c7a084c2e7075a005c03283b681ef03dc847408f81ee023a045c0f70115041e07b8968820303dc43040fb81ee07f207ac0f70441007e099801e81e304ac00f40ed8262007a033c067003d021e043801e80ef01dc00f4085810a007a066c0cd003d039e276801e81cb045c00f40e389ea007a070c123003d037e17c801e80eb01d400f40dd822a007a064c0c9003d0316062801e8187030c00f407380e6007a06bc0e1003d0046008801e804f009c00f40bb83ce06ea024c049064d0116022836481731a8c05d40b783220bf2052c0a50a4502d610e81a2815f087c14d40ad8faa07da003c011000d023e21e808e813710f431f402388e2008a04cc46b0045025e31b8022810f021c011409588ce008a03bc0770045024621b8022810726940a6407f85d201f203cc23f277501c69ba80710b560aea038c50514e101be2fa86cd01e501b6277802280c701e4121405f8b5609ac1ed8a4d04c22e22026cc8b1122041c689404b84ee384a024ce1704ee395a022ce1504ee3952021c349071100ce23680488057002c5f64011802200cc013804d064606ac0108357066e00ac09f818f0362163c1a1805f033900ce008806c8057063c00883430356153c021937f01ce03b4031853d095212bc0a98023061e171494b8033024e01140158292808b010c0768011031e0d0c2a7937f0a7a039c254806302a612bc2e28033024e11740b2853903560c3c0118045015e00ae5d9802a80670044026809d1cf608cc019404380de00440258133025e01c405c90f7031e0d0c08780431cf501c6008804d0266063c1a18233055901be0138011031e0d0c018404b8022012c01184f300db063c1a19374809700440d5818f068610f427b802700420d5c036806f009643dc5c582ac80970044013818f068606ac21e830f00420d5c022804b057249b41d080ad021e39ec43286d680970ebc025406f804e0044036818f035610f4187834302d6115407a802a80db00440d58039023a073a006c3af0019017e02f828d03ed017e01189f90822419440685af00fd01667048c8501fe3612027c7c101490136008805c808f1574011404386d6020c5c5402d844e209a015c763194100a674f8ea10d323952013c30100521b24015802706020c1c0f48301005600a436481c6805700a436986cf0d7a1b241808307022e025c016804303e6171c015404380521b2418083070d7a1b3c3698117012e00b41f582a6805b0a04059846d0046011c021914b005a0162023c28108da008c059804d229601646618273008d013623680230a2e011c142824e808f1c3c8104043808611242218cab050a33a2021c043050a))) (q (q (ReplayFast.packedGroup 6 0x6c01c802f1d42014c0164039853a08dc033402d80520b6c00d8009001e05ac0168025007d00be16d801b007206aa014c03b1caa000400782a107ba00ec72a800f05423a7c14d8e150bda002401780a303b20d9401480411d1a0fa401e404180763954007829b1c2a0d9419683331d46399c6f48e71068a491201ec0cd077e098c38288a1192e016c9538e290efe0b0c17840298076395400782a11d3e1a4c0148bb3002d00ee01780a3052a4a8c07285150082041a017cd91007600bc01e403b86ca395401d800f05363854022c32d0666399c6f48e71027620c201ec295007a41043e08514807b20ac75082951c521f0474f85150d0e4f1474e8c970d2a050401880891d2500be3e0829510561454750904105ae38a2016c08f01ee00b405480a1047239c2016ce1506ca0764199833f1bd1009600d8e151a3a003c00485fb007a009422f8b2b25423a72012c69d08be3a7200dc891003d005e35288da801f003c2fc87c1090a0282007c00f000205dc82b80a3080a00a40338013812e00c2007c0010026003c18c818d0ca62a141e786330035003e077801324be17f429180411656005c132800e802f38fc22184451c86102c644401386ca011413f82651d3e497c720400f80d6102c00b40018002004c18c818d0ca60f3c0008013008a063400785f1003717ec024806b0886012a009c00f0012017405980cd005e0b8453d8ec714f9003e00080090026006c012801d005a0b84026800f14f6133c53f400f874a003a026c2e114f629fc26783651c2a0fa4746838d065a399a016c0010012006c009813d1c2a0024009824503a60a644069065027a0d941998b6903310096004805d004a000400d801301661984150802d00620bbc172824503a604f41e285931c2a390440687d708e6124c23c847b21620732016c00900ba0094000801b25de00b401fce151d4a3a4c36086af039a17bc74e8b1d1d4100b6009813d05c2420c2678a7a804b000400d800900260114173813c8037017401280cc8003017433d80011cea0004004805d003600b4066840907d609fc035402d805a39c2017c1d31d8e0662016c6a50996135425f80311562002c557401b8002006c0f68e728027167400985ba8037017433d861f00ce006c01680cd01861014052402d80ba19ec30f8067000200b405284dd04fe101c1738365063601441d1402d853638e200dc05d0cf6187c0338001005a38949578617009d000602e867b0a324e1c00081a303da424c834909b0536178c00d8eb0805b192405c401b9d563a6475186a3088603aa000c519270e017433d8eb10a324e1c02e80011d4609fc06380cd03aa042c0818c9f00363652000c1ed0012017433d851903aa1104227832700c60d94849906900d600bc26d80cd018e0a6c04884870206006c6c381550001006e03d838100a602da004c009040a00b405284c9003600fc1028070805300a44578e5b0d4a3aba00dc009005a013400e8759003501360268009040a026c030804d00aa006c004803105da02140708205248205c402c4055840a018400d8037001217c4026802d014a308c6108e4d00f2395403280950c76183c931806900aa05e40454069810a01dc04a85d524c6017c1b4406580c201340188205005a029426b80cc80c3002400d802d0eb20af202cc43f1ced006e102801b00b201c4645804d00620bb4034404d840a006c004804d00ca0164241806080cb081401680a50012019436084c880d300b415c8205014a0332032c01b0f6a1d64004404d840a00b405280090d861322016c01b001208140168059056a027402683e1191631dc13e829d193601843068c9d0d3200c43668ca080c331dc6458b55003d013601682050012006c02c82b5013a0134710831b1a1e09f4082829d003e38b43068e2f0d3200c43668e32809b083401682050012006c02c82b5009a397c366816d26e23972026c04d003d01661e4803f807e08241068e08807f006c1a08e20805b006c0048205007e00b402c809500c238940bf809b02021ed4032800880c3002402c8095007e00b4102806902fe026c080806100cb1b04066816a80b300fc00d854d040a016403480651c120ccc0b8817b1bbd0196102800900ca00fc02c8465005a081c70a806f00621b0435a816b1c32386c32290e308be384c2f5848708c22094401860b0932126c6c280dd05d603a2037c69f0d4a386c9208e1880d345947064065807e018600d87b480b300fc00d8e251c0a1534102817102f60ccc6ee403f8012081415a805c8037002402c82050012006c01f84830139016630982052599006e00d80591c99017e01b815d02c2022c06240598036308461180090c26081410092dd259a07fc01d806100de116200dc0090c26081400d803f009f4b3401d403f945e002200dc0090036007410286130d86430a01dc89901d900b6004818d0ca6044c24f401b840a017400d8025809e063200dc01b040a017400482010c26033496680590426323a00dc2050012184c229801b001208a4102805d0402184c0eb80250abe0cbc2f985f1031a033402c8213193d009600d80090452081402e8201217e063406680590182084c02f8c92803708146258009840a00ec004806901e602041fc8065005a00fc03982f500ae075c00e816b01460094285801b258a020a032c07f00c9) (ReplayFast.packedGroup 5 0x36006800280130ec40044011802e00b400c805d03560d0c00f801b0a19000e04681f70022005c00a8003005e06ac06680c30042043c0e484c710161f74009807d00620682009c0290085000e00a810f002e008c00180cd018609ec01482bf0176100c00980248007000c02e402f827e00540088021232e0672010c02f01b1006600c80cd004100c64d980db055500560088014805f06cc09c8092800b0014018402d81c600c2015c02b0061001e00380308053100401840278d26070a012c6dd006100760878eb8803701d400f4017804e00c2007c06d0061002e00580308013003c1f74005800e298c09c802a8007021c00f40019d4a070c0008e1500363a4c001835f1c821a4c00280091caa00740e6877d1006005c74e8ea50d5e3a84160864b0c0e19fa00bc0010006001400e86c11d4900160128ea50036005c001800106be0bec0138693186230cc364802d0d7a00dc750800503ae015c60181fb03fe023c023805f0c31001674e80011c2a006c749803500060d7c7208e29239a00143be90a88037000470a836506663a8c2ff8de88003000c000801b03b606e49cf40258d9e3a9200dc001003608bc15281ab03be3a8a00dce7100020a9400d801704e206aa00dc001045a424a00bce9d192e00cc74940018006390472a8001001e07940f180250036325c1588e9f0c9239c4432821d1d3a005c71485e50496111c5958e92804b3954017800080070d9401280391c2a000c1968ea3209e399a001c025007238540148d1d1d3e05ac01f8c97008236440228b4b0052000c012803902d600ec74e823b1ce100ee3c187c9005234740d5803f192e3a7c6af803b1d25000e3c18753004a00e4014816b1a3a0a7c34980fb007a000a022c209042e38a485a8e9c807b00a401e404181a603e4078403f804a00e470a804506c900e6349802900720a4414e8e5500363a7c0008237002d00e601481ef1d763a7a012c0291a3a00c40128d910142009c07c8c9700720a4411780f4807300a468e80251b2200c4050802701f2325c14f82971d4a00b674f8031053e0bec68e8e1506ca1b3c35e8ea10c8a3a8c0168829239a0cb402b81fb1ce20d1c733402d894217fc0d54025806200a468e8365004a395495180271d3e0a2414882fb1c2a00b475086451d4a1b3c01c8829007b06ac250803b8bfe3a8a01cce9d1c2a02a48e6821700b62c0464b88a121ee02aa016c6bd1d490096012802905b6006c000802d005f08cc738402d85b600c40b586af1d49009601482db00360024007800100623a8401c8e1502d6009474981cd0efe1e6401682f3058e38a41138e70805b0b6c000800f0052)) (q (ReplayFast.packedGroup 2 0x41358139013d00060038001015a297a000c009000a000c25c8000800b001c00585ab001a001452d40098012001c0058a63001200362d5826b027200aa004c00700122984004825d000e26d4004800f000e000c1208a688013003c2d5800304d604e421a825d1435000e0018017001a00b400880090199) (ReplayFast.packedGroup 1 0x92b802700021bb400e400184ba001c2d583db000a000c13585ab000204e43d140058b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25880 : (runProg 6 (evenMask 217) (s25880,get4 s25880 0) p25880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h78 h80 h87 h90 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7785 u58 58),(R u1 Z3 1)⟩,⟨Z986,(R (R Z5033 u102 102) u124 124),Z986,Z986⟩,⟨Z1660,Z5972,Z1660,Z1660⟩,⟨(R u113 Z2557 113),(R Z7288 u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z4104,Z182,Z182⟩,⟨Z1111,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1111,Z1111⟩,⟨(R Z1939 u102 102),(R Z6746 u58 58),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2810,(R (R Z7364 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z360,(R Z4580 u124 124),Z360,Z360⟩,⟨Z1243,(R Z5544 u87 87),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6891 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7460 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4865 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,(R Z5744 u124 124),Z1493,Z1493⟩,⟨(R u109 Z2322 109),(R (R Z7036 u58 58) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R Z7646 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7819,(R u65 Z31 65)⟩,⟨Z1020,Z5199,Z1020,Z1020⟩,⟨Z1754,(R (R Z6246 u16 16) u80 80),Z1754,Z1754⟩,⟨Z2645,(R (R Z7308 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),(R Z4284 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z5377,Z1131,Z1131⟩,⟨Z2020,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2020,Z2020⟩,⟨Z2852,(R (R Z7385 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z391,(R (R (R Z4648 u63 63) u102 102) u127 127),Z391,Z391⟩,⟨Z1299,(R (R (R (R Z5585 u63 63) u87 87) u124 124) u127 127),Z1299,Z1299⟩,⟨(R u43 Z2224 43),(R (R Z6928 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7507,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4921,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1519,(R (R Z5765 u102 102) u124 124),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7076,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3574,Z7673,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R (R Z7852 u58 58) u64 64),(R u65 Z67 65)⟩,⟨Z1036,Z5258,Z1036,Z1036⟩,⟨Z1841,Z6326,Z1841,Z1841⟩,⟨(R Z2680 u124 124),(R (R Z7326 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4384 u87 87),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1152,(R (R Z5414 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2057,Z6811,Z2057,Z2057⟩,⟨Z2877,Z7405,Z2877,Z2877⟩⟩,⟨⟨Z463,(R (R (R Z4728 u63 63) u124 124) u127 127),Z463,Z463⟩,⟨(R Z1383 u28 28),(R (R (R Z5686 u63 63) u102 102) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),Z6962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,Z7572,Z3328,Z3328⟩⟩,⟨⟨Z750,Z4954,Z750,Z750⟩,⟨Z1573,(R (R Z5801 u63 63) u127 127),Z1573,Z1573⟩,⟨(R Z2486 u80 80),Z7140,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3620,Z7701,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1095,Z1095⟩,⟨Z1880,(R (R Z6562 u28 28) u58 58),Z1880,Z1880⟩,⟨Z2734,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z330,(R Z4530 u106 106),Z330,Z330⟩,⟨Z1209,(R (R Z5493 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2075,(R Z6855 u64 64),Z2075,Z2075⟩,⟨(R u113 Z2928 113),Z7430,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4796 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1444,(R Z5717 u102 102),Z1444,Z1444⟩,⟨(R u45 Z2299 45),(R Z6997 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R Z7604 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z906,Z5005,Z906,Z906⟩,⟨(R Z1621 u127 127),(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2521 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3683,(R Z7759 u28 28),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7789 u58 58),(R u65 Z19 65)⟩,⟨Z992,(R Z5042 u106 106),Z992,Z992⟩,⟨Z1669,(R (R Z6038 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u49 Z2579 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z187,(R (R Z4120 u63 63) u127 127),Z187,Z187⟩,⟨Z1115,Z5358,Z1115,Z1115⟩,⟨Z1956,(R (R Z6766 u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R (R Z7368 u16 16) u58 58) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z369,Z4596,Z369,Z369⟩,⟨Z1247,(R (R Z5551 u87 87) u102 102),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6897,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z7468,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4872,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3500,Z7652,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R Z7829 u64 64),(R u1 Z36 1)⟩,⟨Z1024,(R Z5208 u87 87),Z1024,Z1024⟩,⟨(R Z1780 u102 102),(R (R (R Z6256 u16 16) u28 28) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2651,(R (R Z7314 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4310 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,(R Z5384 u106 106),Z1135,Z1135⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,⟨(R Z2864 u64 64),(R (R Z7389 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4676 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1305 u90 90),Z5658,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2228 107),Z6933,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z7533,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z717 78),Z4927,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z5773 u63 63) u127 127),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7086,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3591,Z7678,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5264,Z1041,Z1041⟩,⟨Z1856,(R Z6348 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1158,(R Z5448 u106 106),Z1158,Z1158⟩,⟨Z2061,Z6820,Z2061,Z2061⟩,⟨Z2881,(R Z7413 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z486 78),(R Z4748 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,(R (R Z5695 u106 106) u124 124),Z1390,Z1390⟩,⟨(R u43 Z2245 43),Z6968,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,(R Z7577 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4971 u87 87) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1578,(R (R Z5810 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R Z7151 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7710 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,⟨Z1099,(R (R (R Z5302 u63 63) u106 106) u127 127),Z1099,Z1099⟩,⟨Z1884,(R Z6600 u64 64),Z1884,Z1884⟩,⟨(R u62 Z2754 62),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z344,(R (R Z4550 u63 63) u127 127),Z344,Z344⟩,⟨Z1217,(R Z5500 u124 124),Z1217,Z1217⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7442 u58 58),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R Z4816 u87 87),Z565,Z565⟩,⟨(R Z1460 u90 90),(R (R Z5726 u102 102) u106 106),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2309 45),Z7005,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,Z7618,Z3434,Z3434⟩⟩,⟨⟨(R Z931 u90 90),(R Z5009 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1627,(R Z5844 u124 124),Z1627,Z1627⟩,⟨(R u49 Z2526 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,(R (R (R Z7768 u28 28) u58 58) u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7793 u64 64),(R u65 Z23 65)⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6110,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z191,(R Z4244 u124 124),Z191,Z191⟩,⟨Z1122,(R Z5365 u102 102),Z1122,Z1122⟩,⟨Z1965,(R (R Z6770 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7375 u16 16) u58 58) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4618 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u87 87),(R (R (R Z5563 u87 87) u102 102) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2178 u58 58),(R (R Z6919 u16 16) u80 80),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3105,Z7476,Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4879 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,Z5756,Z1507,Z1507⟩,⟨(R u45 Z2330 45),(R (R Z7062 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3521,Z7656,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,Z7837,(R u1 Z42 1)⟩,⟨Z1028,(R Z5228 u87 87),Z1028,Z1028⟩,⟨Z1807,(R (R Z6270 u16 16) u80 80),Z1807,Z1807⟩,⟨Z2666,(R (R (R Z7318 u16 16) u58 58) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z244,Z4342,Z244,Z244⟩,⟨Z1140,(R Z5392 u102 102),Z1140,Z1140⟩,⟨Z2049,Z6790,Z2049,Z2049⟩,⟨Z2869,(R (R (R Z7393 u16 16) u58 58) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z404 u80 80),Z4696,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1315 26),(R Z5666 u106 106),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2233 107),Z6940,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7538 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4933,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u62 Z1534 62),(R (R Z5782 u63 63) u127 127),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7103,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3609,(R Z7683 u58 58),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,Z5272,Z1067,Z1067⟩,⟨Z1863,Z6476,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4484 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1162,(R (R Z5463 u63 63) u127 127),Z1162,Z1162⟩,⟨Z2065,(R Z6840 u28 28),Z2065,Z2065⟩,⟨Z2885,Z7419,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z519 43),Z4774,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1395,(R (R Z5704 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u43 Z2249 43),Z6973,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4976 u87 87) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R Z5819 u102 102),Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z7158,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3653,(R (R Z7739 u28 28) u58 58),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z165,(R Z4040 u124 124),Z165,Z165⟩,⟨Z1103,(R (R Z5309 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1888,(R Z6694 u58 58),Z1888,Z1888⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),Z4556,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1223,(R (R (R Z5507 u63 63) u124 124) u127 127),Z1223,Z1223⟩,⟨Z2093,(R Z6873 u64 64),Z2093,Z2093⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R Z7449 u28 28),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4846 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1464 u124 124),(R Z5732 u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),Z7022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z5018 u124 124),Z941,Z941⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5854 u106 106) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,Z7776,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,Z7797,(R u65 Z27 65)⟩,⟨Z1008,(R (R Z5053 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4268,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1126,(R (R Z5372 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1996,(R (R Z6774 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2844,(R (R (R Z7381 u16 16) u58 58) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z383,(R Z4632 u102 102),Z383,Z383⟩,⟨Z1270,(R (R (R (R Z5576 u63 63) u87 87) u106 106) u127 127),Z1270,Z1270⟩,⟨(R u43 Z2216 43),(R (R Z6924 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3150 109),(R Z7484 u58 58),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4893 u63 63) u106 106) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1515,(R Z5761 u102 102),Z1515,Z1515⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7068,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3546,(R Z7665 u58 58),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7844 u58 58),(R u65 Z63 65)⟩,⟨Z1032,Z5249,Z1032,Z1032⟩,⟨(R u107 Z1827 107),(R (R (R Z6288 u16 16) u58 58) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2675 u124 124),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4360 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1145,(R (R Z5405 u106 106) u124 124),Z1145,Z1145⟩,⟨Z2053,Z6801,Z2053,Z2053⟩,⟨Z2873,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4708 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),(R Z5677 u124 124),(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u107 Z2237 107),(R Z6945 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3317,(R (R Z7566 u58 58) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z746 u16 16),(R Z4944 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u78 Z1553 78),(R Z5789 u102 102),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2482,(R Z7131 u28 28),Z2482,Z2482⟩,⟨Z3616,(R Z7689 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R (R Z5284 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1875,(R Z6534 u28 28),Z1875,Z1875⟩,⟨(R u113 Z2720 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z310,Z4514,Z310,Z310⟩,⟨Z1168,(R Z5478 u124 124),Z1168,Z1168⟩,⟨Z2069,Z6851,Z2069,Z2069⟩,⟨Z2889,(R Z7424 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),Z4789,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,Z5710,Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R Z6981 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3392,Z7600,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4999 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,(R Z5828 u102 102),Z1601,Z1601⟩,⟨(R u113 Z2516 113),(R Z7165 u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R (R Z7746 u28 28) u58 58),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,Z4088,Z175,Z175⟩,⟨Z1107,(R Z5331 u87 87),Z1107,Z1107⟩,⟨(R u45 Z1898 45),Z6722,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z354,(R Z4568 u106 106),Z354,Z354⟩,⟨Z1239,(R Z5537 u87 87),Z1239,Z1239⟩,⟨(R Z2097 u102 102),(R (R Z6883 u58 58) u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u43 Z3007 43),Z7456,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z599,(R Z4856 u124 124),Z599,Z599⟩,⟨Z1468,(R Z5739 u106 106),Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z7027,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7629 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z982,Z5024,Z982,Z982⟩,⟨Z1653,(R (R (R (R Z5861 u63 63) u106 106) u124 124) u127 127),Z1653,Z1653⟩,⟨(R u113 Z2553 113),(R (R Z7255 u28 28) u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3715,(R Z7781 u64 64),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7786 u64 64),(R u1 Z4 1)⟩,⟨(R Z988 u87 87),(R (R (R Z5035 u63 63) u102 102) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1662,Z5984,Z1662,Z1662⟩,⟨(R u113 Z2558 113),(R (R Z7292 u58 58) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z184,(R Z4109 u124 124),Z184,Z184⟩,⟨Z1112,Z5352,Z1112,Z1112⟩,⟨Z1944,(R (R Z6748 u16 16) u80 80),Z1944,Z1944⟩,⟨Z2816,(R (R Z7365 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z363,(R (R Z4586 u63 63) u127 127),Z363,Z363⟩,⟨Z1244,(R Z5546 u87 87),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6892,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3045 107),Z7462,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4867 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,(R (R Z5746 u63 63) u127 127),Z1494,Z1494⟩,⟨(R u109 Z2323 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3495,(R Z7647 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R Z7821 u58 58),(R u65 Z32 65)⟩,⟨Z1021,Z5203,Z1021,Z1021⟩,⟨Z1755,(R (R Z6248 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2646,(R (R Z7309 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),(R Z4290 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,Z5378,Z1132,Z1132⟩,⟨Z2032,Z6779,Z2032,Z2032⟩,⟨Z2853,(R (R (R Z7386 u16 16) u58 58) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z392,(R Z4650 u106 106),Z392,Z392⟩,⟨(R Z1301 u90 90),Z5654,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2225 43),(R (R Z6929 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z7522 u28 28),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4923 u87 87),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u26 Z1520 26),(R (R (R Z5767 u63 63) u102 102) u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7077,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3575,Z7674,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,(R Z5260 u102 102),Z1037,Z1037⟩,⟨Z1849,Z6332,Z1849,Z1849⟩,⟨Z2681,(R (R Z7327 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z275 78),(R Z4404 u87 87),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1153,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1153,Z1153⟩,⟨Z2058,Z6812,Z2058,Z2058⟩,⟨Z2878,Z7406,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z469 26),Z4735,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1385 u28 28),(R Z5690 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,Z6965,Z2242,Z2242⟩,⟨Z3335,Z7573,Z3335,Z3335⟩⟩,⟨⟨Z764,Z4961,Z764,Z764⟩,⟨Z1574,(R Z5802 u106 106),Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z7141,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,(R Z7703 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,(R Z3996 u87 87),Z139,Z139⟩,⟨Z1096,(R (R Z5297 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1881,(R (R Z6566 u28 28) u64 64),Z1881,Z1881⟩,⟨(R u62 Z2748 62),(R (R Z7344 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z331,(R Z4532 u106 106),Z331,Z331⟩,⟨Z1210,(R Z5494 u106 106),Z1210,Z1210⟩,⟨Z2080,Z6856,Z2080,Z2080⟩,⟨(R u113 Z2934 113),(R Z7432 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4798 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,Z5718,Z1445,Z1445⟩,⟨(R u45 Z2300 45),Z7002,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3401,Z7608,Z3401,Z3401⟩⟩,⟨⟨Z921,(R Z5006 u106 106),Z921,Z921⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5838 u106 106),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2522,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2522,Z2522⟩,⟨Z3684,(R Z7760 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7790 u64 64),(R u65 Z20 65)⟩,⟨Z993,(R Z5043 u106 106),Z993,Z993⟩,⟨(R Z1672 u80 80),(R Z6062 u28 28),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2588 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z188,(R Z4224 u102 102),Z188,Z188⟩,⟨Z1116,(R Z5360 u124 124),Z1116,Z1116⟩,⟨Z1959,(R (R Z6767 u16 16) u80 80),Z1959,Z1959⟩,⟨(R Z2836 u87 87),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z372,Z4604,Z372,Z372⟩,⟨(R Z1248 u87 87),(R Z5552 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6898,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7469,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4873 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1501,(R Z5753 u102 102),Z1501,Z1501⟩,⟨(R u109 Z2327 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3505,Z7653,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R (R Z7832 u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z1025,Z5210,Z1025,Z1025⟩,⟨(R Z1781 u106 106),(R (R Z6258 u16 16) u80 80),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2652,(R (R Z7315 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4312 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,(R Z5387 u124 124),Z1137,Z1137⟩,⟨Z2046,Z6786,Z2046,Z2046⟩,⟨(R Z2866 u64 64),(R (R (R Z7390 u16 16) u58 58) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4684 u106 106) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1306,(R Z5660 u124 124),Z1306,Z1306⟩,⟨(R u107 Z2229 107),Z6934,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3310,Z7534,Z3310,Z3310⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4928,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u62 Z1528 62),(R (R Z5776 u106 106) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨Z2435,Z7098,Z2435,Z2435⟩,⟨Z3593,Z7679,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1042,(R Z5265 u124 124),Z1042,Z1042⟩,⟨Z1858,Z6356,Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,Z4470,Z285,Z285⟩,⟨Z1159,(R (R Z5453 u63 63) u127 127),Z1159,Z1159⟩,⟨Z2062,Z6822,Z2062,Z2062⟩,⟨Z2882,Z7414,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4750 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1391,(R (R (R Z5697 u63 63) u106 106) u127 127),Z1391,Z1391⟩,⟨(R u43 Z2246 43),(R Z6969 u58 58),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4973 u87 87) u106 106),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1580,(R Z5811 u124 124),Z1580,Z1580⟩,⟨(R u113 Z2509 113),Z7152,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R (R Z7732 u58 58) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,(R Z4020 u102 102),Z160,Z160⟩,⟨Z1100,(R Z5304 u124 124),Z1100,Z1100⟩,⟨Z1885,(R Z6646 u58 58),Z1885,Z1885⟩,⟨Z2757,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4551 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R (R Z5502 u63 63) u127 127),Z1218,Z1218⟩,⟨Z2084,(R Z6867 u58 58),Z2084,Z2084⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7445 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4823 u87 87) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5727 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),Z7006,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,Z7619,Z3436,Z3436⟩⟩,⟨⟨Z932,(R (R Z5011 u63 63) u127 127),Z932,Z932⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5847 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,Z7772,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7794 u58 58),(R u65 Z24 65)⟩,⟨Z1001,(R Z5048 u124 124),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6170 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z192,(R (R Z4250 u63 63) u127 127),Z192,Z192⟩,⟨Z1123,(R Z5367 u106 106),Z1123,Z1123⟩,⟨Z1966,(R (R Z6771 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2840,(R (R Z7377 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4620 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1252 u87 87),(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2210 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7479,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1510,Z5757,Z1510,Z1510⟩,⟨(R u45 Z2331 45),(R (R Z7063 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3525,(R Z7658 u58 58),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R Z7839 u64 64),(R u1 Z44 1)⟩,⟨Z1029,(R (R Z5232 u87 87) u124 124),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R (R Z6272 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2667,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z247,(R Z4348 u106 106),Z247,Z247⟩,⟨Z1142,(R Z5393 u102 102),Z1142,Z1142⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨Z2870,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z405 u80 80),(R Z4698 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1324 26),(R (R Z5671 u63 63) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2234 107),Z6941,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7541,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4934 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5783 u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7104,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,(R Z7684 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z5273,Z1076,Z1076⟩,⟨Z1866,(R Z6486 u58 58),Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4492 u106 106),Z300,Z300⟩,⟨Z1163,(R (R Z5472 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2066,(R Z6843 u28 28),Z2066,Z2066⟩,⟨Z2886,Z7420,Z2886,Z2886⟩⟩,⟨⟨(R u43 Z522 43),Z4779,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z6977,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,(R (R Z5823 u102 102) u106 106),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z7160,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3654,(R (R Z7740 u28 28) u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4048 u63 63) u127 127),Z172,Z172⟩,⟨Z1104,(R (R (R Z5311 u63 63) u124 124) u127 127),Z1104,Z1104⟩,⟨Z1889,(R Z6698 u64 64),Z1889,Z1889⟩,⟨(R Z2782 u126 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4558 u102 102),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1224,(R (R Z5529 u87 87) u124 124),Z1224,Z1224⟩,⟨Z2094,Z6874,Z2094,Z2094⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R Z7450 u28 28),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4848 u63 63) u127 127),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5735 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),Z7023,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,Z7624,Z3462,Z3462⟩⟩,⟨⟨Z959,(R (R Z5020 u63 63) u127 127),Z959,Z959⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5856 u63 63) u106 106) u127 127),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7200 u58 58),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,Z7777,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,Z7798,(R u65 Z28 65)⟩,⟨Z1016,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1016,Z1016⟩,⟨Z1731,(R (R Z6236 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4270,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,Z5373,Z1127,Z1127⟩,⟨Z2006,(R (R Z6775 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2846,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z385,(R Z4636 u102 102),Z385,Z385⟩,⟨Z1292,(R (R Z5578 u87 87) u124 124),Z1292,Z1292⟩,⟨(R u43 Z2218 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3151 109),(R Z7485 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4895 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1516,(R (R Z5762 u102 102) u106 106),Z1516,Z1516⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7072 u28 28),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3566,(R Z7666 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7846 u58 58),(R u65 Z64 65)⟩,⟨Z1033,(R Z5252 u106 106),Z1033,Z1033⟩,⟨(R u107 Z1828 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2676 u124 124),(R (R Z7323 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z270,(R (R Z4366 u63 63) u127 127),Z270,Z270⟩,⟨Z1146,(R (R (R Z5407 u63 63) u106 106) u127 127),Z1146,Z1146⟩,⟨Z2054,Z6803,Z2054,Z2054⟩,⟨Z2874,Z7399,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z440 65),(R Z4712 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5679 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2238 107),Z6950,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),Z4947,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u78 Z1559 78),(R Z5792 u102 102),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R Z2483 u80 80),(R (R Z7135 u28 28) u58 58),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3617,(R Z7692 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R Z5285 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,(R Z6542 u28 28),Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,Z4518,Z320,Z320⟩,⟨Z1201,(R (R Z5480 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2072,Z6852,Z2072,Z2072⟩,⟨Z2890,Z7425,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z547 107),Z4790,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,(R Z5711 u106 106),Z1410,Z1410⟩,⟨(R u107 Z2275 107),(R Z6993 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3394,Z7601,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5001 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R (R Z5829 u102 102) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2517 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R Z7749 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z176,(R Z4092 u102 102),Z176,Z176⟩,⟨Z1108,(R (R Z5332 u87 87) u102 102),Z1108,Z1108⟩,⟨(R u45 Z1899 45),Z6724,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z356,Z4572,Z356,Z356⟩,⟨Z1240,(R (R Z5539 u87 87) u124 124),Z1240,Z1240⟩,⟨(R Z2098 u102 102),(R (R Z6885 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u43 Z3009 43),Z7457,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z605,(R (R Z4858 u63 63) u127 127),Z605,Z605⟩,⟨Z1471,(R (R Z5740 u106 106) u124 124),Z1471,Z1471⟩,⟨(R u109 Z2319 109),Z7028,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R Z7632 u58 58) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z983 u87 87),(R Z5026 u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1655,(R Z5863 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2554 113),(R Z7263 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,Z7782,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7787,(R u1 Z8 1)⟩,⟨Z989,(R Z5039 u124 124),Z989,Z989⟩,⟨Z1664,(R Z5990 u28 28),Z1664,Z1664⟩,⟨Z2574,(R (R Z7293 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z185,(R Z4111 u124 124),Z185,Z185⟩,⟨Z1113,(R Z5355 u102 102),Z1113,Z1113⟩,⟨Z1949,(R (R Z6764 u16 16) u80 80),Z1949,Z1949⟩,⟨Z2819,(R (R Z7366 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z365,(R (R Z4588 u63 63) u127 127),Z365,Z365⟩,⟨Z1245,(R (R Z5548 u87 87) u124 124),Z1245,Z1245⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6895,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7465,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4868 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1496,(R Z5747 u124 124),Z1496,Z1496⟩,⟨(R u109 Z2324 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3496,(R Z7648 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R Z7822 u64 64),(R u65 Z34 65)⟩,⟨Z1022,(R Z5205 u124 124),Z1022,Z1022⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z6252 u16 16) u80 80),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2647,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),(R Z4292 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z5381 u63 63) u127 127),Z1133,Z1133⟩,⟨Z2038,Z6780,Z2038,Z2038⟩,⟨Z2856,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z395,(R (R Z4672 u63 63) u127 127),Z395,Z395⟩,⟨(R Z1302 u90 90),(R Z5655 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2226 107),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7526 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4925,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u62 Z1523 62),Z5769,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7078,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3578,Z7675,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5262 u106 106),Z1038,Z1038⟩,⟨Z1850,Z6338,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4408 u87 87),Z276,Z276⟩,⟨Z1154,(R (R (R Z5430 u63 63) u87 87) u127 127),Z1154,Z1154⟩,⟨Z2059,Z6814,Z2059,Z2059⟩,⟨Z2879,Z7408,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z475 26),Z4740,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1387,(R (R Z5692 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u43 Z2243 43),Z6966,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3337,Z7574,Z3337,Z3337⟩⟩,⟨⟨(R Z772 u80 80),Z4962,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,(R (R Z5804 u106 106) u124 124),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z7142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,(R Z7704 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨Z1097,(R Z5298 u106 106),Z1097,Z1097⟩,⟨Z1882,(R Z6594 u58 58),Z1882,Z1882⟩,⟨(R u62 Z2749 62),(R (R Z7345 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z333,Z4536,Z333,Z333⟩,⟨Z1211,(R Z5495 u106 106),Z1211,Z1211⟩,⟨Z2081,Z6858,Z2081,Z2081⟩,⟨(R u113 Z2937 113),(R Z7433 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4805 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,(R Z5719 u106 106),Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z7003,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,Z7612,Z3432,Z3432⟩⟩,⟨⟨Z922,Z5007,Z922,Z922⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5840 u106 106) u124 124),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2523 49),(R (R Z7179 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3686,(R (R Z7761 u28 28) u58 58),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7791,(R u65 Z21 65)⟩,⟨Z995,(R (R Z5044 u106 106) u124 124),Z995,Z995⟩,⟨(R Z1675 u80 80),(R Z6094 u58 58),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2602 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4236,Z189,Z189⟩,⟨Z1120,(R (R Z5362 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1962,(R (R Z6768 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7371 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),Z4608,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1249 u87 87),(R (R Z5556 u87 87) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2176 u58 58),(R (R Z6917 u16 16) u80 80),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7474,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4875 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,Z5754,Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R (R Z7057 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3506,Z7654,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,Z7833,(R u1 Z39 1)⟩,⟨Z1026,(R (R Z5221 u63 63) u127 127),Z1026,Z1026⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z6260 u16 16) u80 80),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2660,(R (R Z7316 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z4328,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,(R (R Z5389 u63 63) u127 127),Z1138,Z1138⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,⟨Z2867,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z402,(R (R (R Z4690 u63 63) u106 106) u127 127),Z402,Z402⟩,⟨(R u26 Z1312 26),(R (R Z5662 u63 63) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2230 107),(R Z6936 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7536,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4931 u106 106),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u26 Z1530 26),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2456 u64 64),Z7101,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3595,(R Z7680 u58 58),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1045,(R (R Z5267 u63 63) u127 127),Z1045,Z1045⟩,⟨Z1859,Z6384,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4476,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1160,Z5455,Z1160,Z1160⟩,⟨Z2063,Z6823,Z2063,Z2063⟩,⟨Z2883,Z7417,Z2883,Z2883⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4772,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1393,(R Z5699 u124 124),Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R Z6970 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4974 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R (R Z5813 u63 63) u127 127),Z1583,Z1583⟩,⟨(R u113 Z2510 113),Z7153,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,(R Z7733 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z4032,Z161,Z161⟩,⟨Z1101,(R (R Z5306 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1886,(R Z6650 u64 64),Z1886,Z1886⟩,⟨Z2764,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z348,(R (R Z4552 u63 63) u127 127),Z348,Z348⟩,⟨Z1220,(R Z5503 u124 124),Z1220,Z1220⟩,⟨Z2085,Z6869,Z2085,Z2085⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R Z7447 u28 28),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4825 u63 63) u87 87) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5729 u102 102) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z7008 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨(R Z933 u90 90),(R Z5013 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z5851 u63 63) u124 124) u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7185 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3696,(R Z7774 u58 58),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7795 u64 64),(R u65 Z25 65)⟩,⟨Z1002,(R (R Z5050 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6172 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z193,(R (R Z4252 u63 63) u127 127),Z193,Z193⟩,⟨Z1124,Z5368,Z1124,Z1124⟩,⟨Z1967,(R (R Z6772 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2841,(R (R Z7378 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z380,(R Z4624 u102 102),Z380,Z380⟩,⟨Z1253,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1253,Z1253⟩,⟨(R u43 Z2213 43),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7480,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4885,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1513,(R Z5758 u124 124),Z1513,Z1513⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3528,(R Z7659 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R (R Z7842 u58 58) u64 64),(R u1 Z45 1)⟩,⟨Z1030,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1030,Z1030⟩,⟨(R u107 Z1818 107),(R (R Z6278 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,(R (R Z7320 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z251,Z4352,Z251,Z251⟩,⟨Z1143,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1143,Z1143⟩,⟨Z2051,(R Z6796 u28 28),Z2051,Z2051⟩,⟨Z2871,(R (R (R Z7395 u16 16) u58 58) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4700 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5672 u102 102),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u107 Z2235 107),Z6942,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7552,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (R Z4936 u63 63) u127 127),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1547,(R (R Z5785 u63 63) u127 127),Z1547,Z1547⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7108 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,(R (R Z7687 u58 58) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,(R (R Z5276 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1869,(R Z6490 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2718 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z308,Z4496,Z308,Z308⟩,⟨Z1164,(R Z5473 u102 102),Z1164,Z1164⟩,⟨Z2067,Z6849,Z2067,Z2067⟩,⟨Z2887,(R Z7421 u58 58),Z2887,Z2887⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4783 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,Z5708,Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z6978,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3380,Z7598,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1598 u63 63),(R (R (R Z5825 u102 102) u106 106) u124 124),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u113 Z2514 113),Z7163,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3656,(R Z7743 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,⟨Z1105,(R Z5324 u124 124),Z1105,Z1105⟩,⟨Z1890,(R Z6700 u64 64),Z1890,Z1890⟩,⟨(R Z2783 u102 102),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4560 u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1226,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1226,Z1226⟩,⟨Z2095,Z6875,Z2095,Z2095⟩,⟨Z2999,(R (R Z7451 u28 28) u58 58),Z2999,Z2999⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4853 u106 106),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1466,(R (R Z5737 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z7024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z7627,Z3463,Z3463⟩⟩,⟨⟨Z960,(R Z5021 u102 102),Z960,Z960⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5857 u106 106) u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7236 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3712,Z7779,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,Z7803,(R u65 Z29 65)⟩,⟨Z1017,Z5196,Z1017,Z1017⟩,⟨Z1742,(R (R Z6242 u16 16) u80 80),Z1742,Z1742⟩,⟨Z2626,(R (R (R Z7305 u16 16) u58 58) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),Z4278,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,(R Z5374 u102 102),Z1128,Z1128⟩,⟨Z2017,(R (R Z6776 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2847,(R (R Z7383 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z386,(R (R Z4640 u102 102) u124 124),Z386,Z386⟩,⟨Z1293,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1293,Z1293⟩,⟨(R u43 Z2222 43),(R (R Z6926 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7488 u58 58) u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4900 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R Z5763 u102 102),Z1517,Z1517⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7073,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3570,(R Z7671 u58 58),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R (R Z7848 u58 58) u64 64),(R u65 Z65 65)⟩,⟨Z1034,(R Z5255 u124 124),Z1034,Z1034⟩,⟨Z1837,Z6296,Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R (R Z7324 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4368 u63 63) u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1147,(R Z5409 u124 124),Z1147,Z1147⟩,⟨Z2055,Z6806,Z2055,Z2055⟩,⟨Z2875,(R Z7401 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z455,(R (R Z4720 u63 63) u127 127),Z455,Z455⟩,⟨Z1371,(R (R Z5681 u102 102) u106 106),Z1371,Z1371⟩,⟨(R u107 Z2239 107),Z6959,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3322,Z7569,Z3322,Z3322⟩⟩,⟨⟨(R Z748 u16 16),(R Z4949 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (R Z5795 u63 63) u102 102) u127 127),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R Z2484 u80 80),Z7138,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3618,(R (R Z7695 u28 28) u58 58),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R Z5288 u102 102),Z1093,Z1093⟩,⟨Z1877,(R Z6550 u28 28),Z1877,Z1877⟩,⟨(R u113 Z2726 113),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,Z4520,Z323,Z323⟩,⟨Z1203,(R Z5484 u102 102),Z1203,Z1203⟩,⟨Z2073,Z6853,Z2073,Z2073⟩,⟨Z2891,Z7428,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),(R Z4791 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,Z5712,Z1411,Z1411⟩,⟨(R u107 Z2277 107),(R Z6995 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3395,Z7602,Z3395,Z3395⟩⟩,⟨⟨Z883,Z5003,Z883,Z883⟩,⟨Z1610,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1610,Z1610⟩,⟨(R u113 Z2518 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R (R Z7752 u28 28) u58 58),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z178,(R Z4100 u106 106),Z178,Z178⟩,⟨Z1109,(R (R Z5334 u87 87) u106 106),Z1109,Z1109⟩,⟨(R u109 Z1930 109),(R (R Z6732 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,(R (R Z7362 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z357,Z4576,Z357,Z357⟩,⟨Z1241,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1241,Z1241⟩,⟨(R Z2099 u102 102),Z6886,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u43 Z3015 43),Z7458,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z607,Z4859,Z607,Z607⟩,⟨Z1477,(R (R (R Z5742 u63 63) u106 106) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R Z7032 u58 58),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R Z7641 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5028 u63 63) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1656,(R (R (R Z5867 u63 63) u124 124) u127 127),Z1656,Z1656⟩,⟨(R u113 Z2555 113),(R Z7270 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3718,Z7783,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7788,(R u1 Z18 1)⟩,⟨Z990,(R (R Z5041 u63 63) u127 127),Z990,Z990⟩,⟨Z1666,Z6012,Z1666,Z1666⟩,⟨(R u49 Z2576 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z186,(R (R Z4118 u63 63) u127 127),Z186,Z186⟩,⟨Z1114,(R Z5357 u106 106),Z1114,Z1114⟩,⟨Z1955,(R (R Z6765 u16 16) u80 80),Z1955,Z1955⟩,⟨(R Z2834 u127 127),(R (R Z7367 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z366,(R Z4592 u102 102),Z366,Z366⟩,⟨Z1246,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6896,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7466 u58 58),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4869,Z615,Z615⟩,⟨Z1497,(R (R Z5749 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u109 Z2325 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,(R (R Z7650 u28 28) u58 58),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z7823,Z35⟩,⟨Z1023,(R (R Z5207 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R (R Z6254 u16 16) u28 28) u80 80),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2648,(R (R Z7311 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z4296,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,(R Z5382 u102 102),Z1134,Z1134⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨Z2859,(R (R Z7388 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z398,(R Z4674 u106 106),Z398,Z398⟩,⟨(R Z1304 u90 90),(R Z5657 u106 106),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 (R Z3183 u58 58) 62),Z7532,(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u78 Z715 78),Z4926,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u26 Z1524 26),(R Z5771 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7079,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3589,(R Z7677 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,Z5263,Z1040,Z1040⟩,⟨Z1853,(R Z6346 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2687 49),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1155,Z5443,Z1155,Z1155⟩,⟨Z2060,(R Z6819 u28 28),Z2060,Z2060⟩,⟨Z2880,Z7411,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z479 26),Z4747,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1388,(R Z5693 u106 106),Z1388,Z1388⟩,⟨(R u43 Z2244 43),Z6967,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3339,(R Z7576 u58 58),Z3339,Z3339⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4965 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1577,(R (R (R Z5806 u63 63) u106 106) u127 127),Z1577,Z1577⟩,⟨(R u113 Z2507 113),(R Z7144 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,Z7708,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,⟨Z1098,(R (R Z5300 u106 106) u124 124),Z1098,Z1098⟩,⟨Z1883,(R Z6598 u64 64),Z1883,Z1883⟩,⟨Z2750,(R (R Z7347 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z335,(R (R Z4549 u63 63) u127 127),Z335,Z335⟩,⟨Z1215,(R (R (R Z5498 u63 63) u106 106) u127 127),Z1215,Z1215⟩,⟨Z2082,Z6863,Z2082,Z2082⟩,⟨Z2942,Z7435,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4812 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1456,(R (R Z5724 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2305 45),Z7004,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,Z7613,Z3433,Z3433⟩⟩,⟨⟨(R Z930 u90 90),Z5008,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R (R Z7181 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3688,(R (R Z7764 u28 28) u58 58),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7792 u58 58),(R u65 Z22 65)⟩,⟨Z996,(R (R (R Z5046 u63 63) u106 106) u127 127),Z996,Z996⟩,⟨(R Z1677 u80 80),(R Z6098 u64 64),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z190,Z4240,Z190,Z190⟩,⟨Z1121,Z5364,Z1121,Z1121⟩,⟨Z1964,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1964,Z1964⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7372 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4612 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1250 u87 87),(R (R (R Z5558 u63 63) u87 87) u127 127),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2177,(R (R Z6918 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z7475,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4876 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1506,(R Z5755 u106 106),Z1506,Z1506⟩,⟨Z2329,(R (R Z7059 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3517,Z7655,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7834,(R u1 Z41 1)⟩,⟨Z1027,(R Z5225 u87 87),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R (R Z6266 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,(R (R Z7317 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),(R Z4340 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,(R Z5390 u102 102),Z1139,Z1139⟩,⟨Z2048,Z6789,Z2048,Z2048⟩,⟨Z2868,(R (R Z7392 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4692 u63 63) u106 106) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1313 26),(R Z5664 u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2232 107),Z6937,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7537 u58 58),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4932,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5780 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2457 u16 16),Z7102,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3596,Z7682,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,Z5270,Z1065,Z1065⟩,⟨Z1862,(R Z6454 u28 28),Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4480,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1161,(R Z5461 u124 124),Z1161,Z1161⟩,⟨Z2064,Z6824,Z2064,Z2064⟩,⟨Z2884,Z7418,Z2884,Z2884⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨Z1394,(R (R Z5701 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u43 Z2248 43),(R Z6972 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3372,(R Z7592 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4975 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R Z7156 u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3652,(R Z7736 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z164,Z4036,Z164,Z164⟩,⟨Z1102,(R Z5307 u124 124),Z1102,Z1102⟩,⟨Z1887,(R Z6670 u64 64),Z1887,Z1887⟩,⟨Z2773,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z349 u87 87),Z4554,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1221,(R (R Z5505 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2092,Z6870,Z2092,Z2092⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R Z7448 u28 28),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4838,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5731 u63 63) u102 102) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R Z7021 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R Z7622 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R Z934 u90 90),Z5016,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5853 u106 106),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,(R Z7775 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R Z7796 u58 58) u64 64),(R u65 Z26 65)⟩,⟨Z1005,(R Z5051 u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6194 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4266,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z5370 u124 124),Z1125,Z1125⟩,⟨Z1969,(R (R Z6773 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2843,(R (R Z7379 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z382,(R (R Z4628 u102 102) u106 106),Z382,Z382⟩,⟨(R u26 Z1255 26),(R (R (R Z5574 u87 87) u106 106) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2214 43),(R (R Z6923 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7483,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4888 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1514,(R (R Z5760 u63 63) u127 127),Z1514,Z1514⟩,⟨(R u45 Z2334 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,Z7663,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7843,(R u65 Z62 65)⟩,⟨Z1031,Z5247,Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R (R Z6280 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2673,(R (R Z7321 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z263,Z4356,Z263,Z263⟩,⟨Z1144,(R Z5403 u106 106),Z1144,Z1144⟩,⟨Z2052,Z6797,Z2052,Z2052⟩,⟨Z2872,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z429,(R (R Z4706 u63 63) u127 127),Z429,Z429⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R Z5674 u106 106),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u107 Z2236 107),Z6943,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7558,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4941,Z724,Z724⟩,⟨(R u78 Z1548 78),(R (R (R Z5787 u63 63) u124 124) u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2478,Z7109,Z2478,Z2478⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),(R Z5282 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,(R Z6526 u58 58),Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,(R (R Z4512 u63 63) u127 127),Z309,Z309⟩,⟨Z1167,Z5477,Z1167,Z1167⟩,⟨Z2068,Z6850,Z2068,Z2068⟩,⟨Z2888,(R Z7422 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z542 107),Z4787,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R Z5709 u102 102),Z1407,Z1407⟩,⟨(R u43 Z2252 43),(R Z6980 u58 58),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,(R (R (R (R Z5827 u63 63) u102 102) u106 106) u127 127),Z1599,Z1599⟩,⟨(R u113 Z2515 113),Z7164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,(R Z7744 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z174,Z4084,Z174,Z174⟩,⟨Z1106,(R (R Z5326 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u45 Z1892 45),(R (R Z6715 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z353,(R Z4566 u106 106),Z353,Z353⟩,⟨Z1238,(R Z5532 u87 87),Z1238,Z1238⟩,⟨(R Z2096 u102 102),(R Z6879 u58 58),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u43 Z3002 43),Z7455,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z594,Z4854,Z594,Z594⟩,⟨Z1467,(R Z5738 u106 106),Z1467,Z1467⟩,⟨(R u109 Z2316 109),(R Z7026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z7628 u58 58),Z3464,Z3464⟩⟩,⟨⟨Z970,(R Z5023 u106 106),Z970,Z970⟩,⟨Z1652,(R (R (R Z5859 u63 63) u106 106) u127 127),Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R Z7246 u58 58),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3713,(R Z7780 u58 58),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R Z7807 u64 64),(R u65 Z30 65)⟩,⟨Z1019,Z5197,Z1019,Z1019⟩,⟨Z1746,(R (R Z6244 u16 16) u80 80),Z1746,Z1746⟩,⟨Z2628,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4280,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R Z5376 u106 106),Z1129,Z1129⟩,⟨Z2018,(R (R (R Z6777 u16 16) u58 58) u80 80),Z2018,Z2018⟩,⟨Z2850,(R (R Z7384 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z389,(R (R (R Z4646 u63 63) u102 102) u127 127),Z389,Z389⟩,⟨Z1296,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1296,Z1296⟩,⟨(R u43 Z2223 43),(R (R Z6927 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z7502 u28 28),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4902 u63 63) u124 124) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z5764 u102 102),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7074,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3572,(R Z7672 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R (R Z7851 u58 58) u64 64),(R u65 Z66 65)⟩,⟨Z1035,(R (R Z5257 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1838,Z6304,Z1838,Z1838⟩,⟨(R Z2679 u124 124),(R (R Z7325 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4378 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1149,(R (R Z5411 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2056,Z6809,Z2056,Z2056⟩,⟨Z2876,Z7402,Z2876,Z2876⟩⟩,⟨⟨Z459,(R (R (R Z4726 u63 63) u124 124) u127 127),Z459,Z459⟩,⟨(R Z1381 u28 28),(R (R Z5684 u102 102) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6961 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7570,Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4951 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,Z5798,Z1572,Z1572⟩,⟨(R Z2485 u80 80),Z7139,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,Z7697,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),(R (R Z5289 u102 102) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R Z6554 u28 28),Z1879,Z1879⟩,⟨Z2731,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z328,(R Z4524 u102 102),Z328,Z328⟩,⟨Z1207,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1207,Z1207⟩,⟨Z2074,(R Z6854 u58 58),Z2074,Z2074⟩,⟨Z2892,Z7429,Z2892,Z2892⟩⟩,⟨⟨(R u107 Z551 107),Z4792,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,(R (R Z5716 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6996 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3397,(R Z7603 u58 58),Z3397,Z3397⟩⟩,⟨⟨(R u26 Z894 26),(R Z5004 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5832 u102 102) u124 124),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2519 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3682,(R (R Z7757 u28 28) u58 58),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,⟨Z1110,(R Z5335 u87 87),Z1110,Z1110⟩,⟨(R u109 Z1931 109),Z6739,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2809 u63 63),(R (R Z7363 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z359,(R Z4578 u124 124),Z359,Z359⟩,⟨Z1242,(R Z5542 u87 87),Z1242,Z1242⟩,⟨(R Z2101 u102 102),Z6888,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u43 Z3019 43),(R Z7459 u58 58),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z611,Z4861,Z611,Z611⟩,⟨Z1489,Z5743,Z1489,Z1489⟩,⟨(R u109 Z2321 109),(R Z7033 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R Z7644 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z985 u87 87),(R Z5032 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1658,(R (R (R Z5870 u63 63) u124 124) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2556 113),(R Z7276 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3721,Z7784,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25880 ok25880)
