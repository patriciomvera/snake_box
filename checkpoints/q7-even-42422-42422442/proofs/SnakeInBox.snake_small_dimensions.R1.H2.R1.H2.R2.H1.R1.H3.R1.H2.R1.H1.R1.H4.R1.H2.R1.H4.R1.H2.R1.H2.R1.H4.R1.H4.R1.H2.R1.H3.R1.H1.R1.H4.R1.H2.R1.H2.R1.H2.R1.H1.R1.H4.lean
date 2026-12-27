import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 8855301938875533361192) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 855771899257929736) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 134151156957232) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1138699) (lf 1144021519279570988) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 7822257256844736544822) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 1153025967338799112) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 8707691955289546227748) (lf 2023655) (lf 2023655))) (node (node (lf 1261056275651919880) (lf 1144024267454660680) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105565532897448) (lf 8855355995265201438784) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056347) (lf 101158828245004) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 1098981670956531760) (lf 3293443) (lf 3293443))) (node (node (lf 10847144904496058220550) (lf 7084387480700872769566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551866527) (lf 950357387842568212) (lf 140200551866527) (lf 140200551866527)) (node (lf 15503777959) (lf 1153051256509267982) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1153049060707205182) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 774708756708950046) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1080956277868068904) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 9002749773083725561864) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946257) (lf 1062952876890751036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301854223) (lf 927848737836482614) (lf 5301854223) (lf 5301854223)) (node (lf 7852204069) (lf 7822338321638029361206) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 855761998686830604) (lf 1728707) (lf 1728707)) (node (lf 140753999134952) (lf 6567806593440074252326) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10805797013) (lf 1080977167783411779) (lf 10805797013) (lf 10805797013)) (node (lf 103916399583387) (lf 918844283468480584) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 1062950674377408524) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 1071984262045827120) (lf 3473689) (lf 3473689))) (node (node (lf 31339370061863) (lf 7600959365160463040542) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421881) (lf 1044951123436044330) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474212521) (lf 765693303735009300) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490125) (lf 1153055660864077932) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 954852741804097566) (lf 13221666949) (lf 13221666949)) (node (lf 16040419471) (lf 837764097012875308) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 846751500763267080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192074449) (lf 1071986464424575084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219405) (lf 954865381221621818) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123407855638) (lf 7822284280641524072506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 114359947362316) (lf 680007) (lf 680007)) (node (lf 14020088513050675347548) (lf 846770192460939306) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282391) (lf 1144046259834699888) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723839311931) (lf 8855392030659290234956) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 1062963868517138444) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1153051258925187122) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335525) (lf 9371900839435329765406) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 1044951125986181200) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 9002839851673342902292) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 819749693805658147) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 8855355984270085161004) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 7674674271766769500168) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 828752495148138532) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 954868679756505152) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 927843786141843514) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729173) (lf 846767993437601804) (lf 729173) (lf 729173)) (node (lf 1153061709118554302) (lf 1153051258388316202) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1400995) (lf 7379472335485979164702) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 950352988990685192) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 846754799298150414) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 1153029269363392572) (lf 3359031) (lf 3359031))) (node (node (lf 10994520700901422022666) (lf 7379517376979811090472) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 639585917098639368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823949) (lf 140748495519780) (lf 132507057823949) (lf 132507057823949)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 7600959370658021179432) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 1062937482117349384) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114734831) (lf 855781796473192498) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 878304194132918326) (lf 10403045515) (lf 10403045515)) (node (lf 3825623061) (lf 7379562420672666271798) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 8707800026287440527368) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783975) (lf 7674692301558441803812) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 927853678659469379) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 8855365002464456196160) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 114354578391052) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1071961172301299760) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 7822257243650597011486) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325151) (lf 116011094507580) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040680) (lf 87970862727188) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293509) (lf 8707908152260916215888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 878304192522305566) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 7379517379178834346028) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 6936723444023752441864) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856716849) (lf 1044939577892864062) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113810124955783) (lf 1144021519950659638) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236821) (lf 7822347328837284118582) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 81367081844748) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864818872) (lf 882796790993518630) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10738679956) (lf 1080980466318344227) (lf 10738679956) (lf 10738679956)) (node (lf 105015911211163) (lf 927851482723237960) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876131) (lf 1044938474622779404) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1099008059235991600) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999399) (lf 9371846796239801221150) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 116010825220144) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 846758097833033748) (lf 15638012073) (lf 15638012073)) (lf 3440975))) (node (node (node (lf 1006706695) (lf 89620801880094) (lf 1006706695) (lf 1006706695)) (node (lf 16040583311) (lf 7600923344060025405484) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323589) (lf 1044909887320358920) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347153) (lf 6789149506826970382372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023082331209736) (lf 1080971125435793466) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135802102669491) (lf 7527172404258653405242) (lf 135802102669491) (lf 135802102669491)) (node (lf 974919) (lf 134151156957196) (lf 974919) (lf 974919)) (node (lf 114852565098911132447113276) (lf 1062942977795948586) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771900802187406) (lf 6715371534432717832222) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362575917) (lf 9372026965513663807564) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 140753326931980) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 8707709980683172020280) (lf 3244331) (lf 3244331))) (node (node (lf 128104447402121) (lf 6715389554328785485864) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 140753326932051) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930637) (lf 9002857866071852417044) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 335881) (lf 837764099630121004) (lf 335881) (lf 335881)) (node (lf 11216124835161333661736) (lf 8855364991469339918380) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1071971074416656582) (lf 1153022668803866632) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566579) (lf 1044925280483147812) (lf 8389566579) (lf 8389566579))) (node (node (lf 253975) (lf 105564056027200) (lf 253975) (lf 253975)) (node (lf 4362543159) (lf 9371900854828492554298) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 93461709930508) (lf 761883) (lf 761883)) (node (lf 2105599) (lf 1044932977064558640) (lf 2105599) (lf 2105599))) (node (node (lf 6778363941) (lf 8855211861385427648542) (lf 6778363941) (lf 6778363941)) (node (lf 69823216705591) (lf 140746615939080) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 6936804512115580141582) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 9002947960054632546364) (lf 3359035) (lf 3359035))) (node (node (lf 10994736881380117200906) (lf 819747499480105000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 1152999579059339272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152652) (lf 846770199171924010) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 9371846801737359360040) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044949476249747592) (lf 6125057697579801018376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 855785095008075832) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 900819985864613942) (lf 13624500363) (lf 13624500363)) (node (lf 7852236851) (lf 8855301946572114755638) (lf 7852236851) (lf 7852236851)) (node (lf 16174948559) (lf 1153049057083326472) (lf 16174948559) (lf 16174948559)) (node (lf 16577896681) (lf 1153024869706203172) (lf 16577896681) (lf 16577896681))) (node (node (lf 1302683) (lf 1080976068271767587) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665770) (lf 954868682440998976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248690337) (lf 134148203610124) (lf 17248690337) (lf 17248690337)) (node (lf 3375377) (lf 1071964470836232240) (lf 3375377) (lf 3375377))) (node (node (lf 15503515783) (lf 7379562407478526738462) (lf 15503515783) (lf 15503515783)) (node (lf 35738356228145) (lf 950357388916310052) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282160193960214593576) (lf 140748226986004) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424585) (lf 8781713142954398154832) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 900809546275553310) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961386) (lf 8855256905078282829868) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928820162573) (lf 1153012773199069192) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 1062957274937262148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739465) (lf 900822184887869498) (lf 1006739465) (lf 1006739465)) (node (lf 11363716797751540088852) (lf 954863184882860086) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 102762974708232082422267924) (lf 140747420631052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523833403) (lf 7674674288259443916838) (lf 8523833403) (lf 8523833403))) (node (node (lf 12617777300) (lf 1144030862041055267) (lf 12617777300) (lf 12617777300)) (node (lf 9224227824150620029098) (lf 9371900862525073948744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 140750105313292) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 6936804531906789441586) (lf 3522847) (lf 3522847))) (node (node (lf 57727649128485) (lf 918821193724297246) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 129756532932656) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 6789203541226405904404) (lf 7315742763) (lf 7315742763)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 878296496611885096) (lf 10134560903) (lf 10134560903)) (node (lf 130854635782286) (lf 9371810775139363586092) (lf 130854635782286) (lf 130854635782286)) (node (lf 129756332400836) (lf 6789203534629336137736) (lf 129756332400836) (lf 129756332400836)) (node (lf 1153054011731837136) (lf 8781397866791225835556) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013707411) (lf 107214866972730) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 900822188377571386) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 828752495148040204) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902398014) (lf 8707691958588081111082) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319071) (lf 7527028273677414498334) (lf 1319071) (lf 1319071)) (node (lf 11658900736126696767532) (lf 9371900865823608832078) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7852564517) (lf 87970460073998) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 1153025970560024632) (lf 3211569) (lf 3211569))) (node (node (lf 128105521160329) (lf 7527046293573482151976) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 74770012012552) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1153055654958497812) (lf 68726792233005) (lf 68726792233005)) (lf 3342691))) (node (node (node (lf 110512261111943) (lf 918828887084204067) (lf 110512261111943) (lf 110512261111943)) (node (lf 7718002739) (lf 9371900847131911159852) (lf 7718002739) (lf 7718002739)) (node (lf 1071970524325265550) (lf 8560136001704948105224) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547861) (lf 6936777502612443775012) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 7527172407557188288576) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 882798990016725004) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 1044936275599491120) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 7084369466302363254814) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 116011093688332) (lf 12953575611) (lf 12953575611)) (node (lf 16040927463) (lf 1153024868229808142) (lf 16040927463) (lf 16040927463)) (node (lf 3244351) (lf 1153049060572987452) (lf 3244351) (lf 3244351))) (node (node (lf 102815948431499) (lf 7600896320263237877800) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754491495030974873608) (lf 1153002877594271752) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1067481769849749676) (lf 101165807632432) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 9371864816135868874792) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 6936714436824497684488) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 855787294031331388) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 4094107685) (lf 8855337975369133785142) (lf 4094107685) (lf 4094107685)) (node (lf 16174948553) (lf 87970459795468) (lf 16174948553) (lf 16174948553)) (node (lf 17248985321) (lf 1153049058962374692) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671579275) (lf 1144026468625399884) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 1144019866925105216) (lf 105016045559979) (lf 105016045559979)) (node (lf 843877) (lf 846777889042399244) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 1071971067906097200) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663461) (lf 8855301933377975222302) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047702584) (lf 950357389318963242) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175145189) (lf 7010501419716539875348) (lf 16175145189) (lf 16175145189)) (node (lf 3375437) (lf 1153051262549065832) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 918841536971112478) (lf 10000343173) (lf 10000343173)) (node (lf 11476983951) (lf 7379535393577343860780) (lf 11476983951) (lf 11476983951)) (node (lf 100344237589254090412032012) (lf 8560054936911655288840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312604388730732592) (lf 1098992669026058320) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435940873) (lf 927843783054745658) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930791) (lf 1144014369366966326) (lf 34638441930791) (lf 34638441930791)) (node (lf 134154714497172) (lf 10737811468) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846315707) (lf 8707709970787567370278) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399822) (lf 131952335093872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 7822347340931912024140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 936856480001851404) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 7010609522600271380530) (lf 3309861) (lf 3309861))) (node (node (lf 31339370061833) (lf 927828392979054622) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 140751649865788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 9002812830075578630164) (lf 15906726091) (lf 15906726091)) (lf 3539285))) (node (node (node (lf 11208351879) (lf 878304193193394216) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 8855337969871575646252) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465358) (lf 9002812823478508863496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 6936741473815424745508) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 135802505322675) (lf 918836586887086138) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 1062939679260966924) (lf 1630359) (lf 1630359)) (node (lf 141304358953199) (lf 8707709972986590625834) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 9371702681051725103134) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 1080980467123880020) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1071944681774759950) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 1153051259327840312) (lf 3375413) (lf 3375413))) (node (node (lf 8560118005452542083208) (lf 774711503206318120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 936823494652559368) (lf 13490512007) (lf 13490512007)) (node (lf 110016824881924623227781164) (lf 846766900637040676) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3309929))) (node (node (node (lf 900812293645844612) (lf 954857689941966892) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133602945163411) (lf 7084387493895012302902) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465229) (lf 1153024867827154952) (lf 5436465229) (lf 5436465229)) (node (lf 8523800679) (lf 1153019372147982372) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003734659206) (lf 1080973869248479299) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 900825486912454720) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 1071950177184858124) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 936852081955274800) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 7822239229252087496734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015911309471) (lf 17181597708) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577847527) (lf 8707800029585975410702) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1153052359107919932) (lf 3408193) (lf 3408193))) (node (node (lf 8633913990596238000266) (lf 7379562412976084877352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 87970057420808) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856897103) (lf 114359947362352) (lf 62129856897103) (lf 62129856897103)) (lf 3506545))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 864783495753891880) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 882793497022201864) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194347) (lf 17181179952) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 837769590141796387) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376418857106) (lf 8855274924974350483510) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436448841) (lf 7674728314962298044424) (lf 5436448841) (lf 5436448841)) (node (lf 2023607) (lf 8781478931584518651940) (lf 2023607) (lf 2023607))) (node (node (lf 1261056277933637652) (lf 1144024264971190339) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1531963) (lf 918839885421969472) (lf 1531963) (lf 1531963)) (node (lf 137453047988378) (lf 103358119936012) (lf 137453047988378) (lf 137453047988378)) (node (lf 3326211) (lf 140750105313328) (lf 3326211) (lf 3326211))) (node (node (lf 12282306727) (lf 7379535385880762466334) (lf 12282306727) (lf 12282306727)) (node (lf 12819292319) (lf 950362885400789012) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 1153052356020912142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 878296495940796446) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 9372026945722454507560) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772246155) (lf 1153011673687425032) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 1071960076145508412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 1080963977066709046) (lf 10671480971) (lf 10671480971)) (node (lf 7852204053) (lf 8855355989767643299894) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 936826793187459084) (lf 1990867) (lf 1990867)) (node (lf 140753999134904) (lf 828753594659766310) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12684894363) (lf 113260637421646) (lf 12684894363) (lf 12684894363)) (node (lf 138001394393259) (lf 9371864833728054919240) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 140749836845068) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 1099005860212703280) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663433) (lf 7822320294045380313118) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 1062965521945559082) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145161) (lf 6936741465019331723284) (lf 16175145161) (lf 16175145161)) (node (lf 3539277) (lf 1153055660998295662) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221798021) (lf 954870333990141982) (lf 13221798021) (lf 13221798021)) (node (lf 12819161231) (lf 9371783753541599313964) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082885) (lf 855758700152225800) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363537) (lf 1099008062188847212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436219401) (lf 1080966172666970147) (lf 5436219401) (lf 5436219401)) (node (lf 105015777091763) (lf 8855301948771138011194) (lf 105015777091763) (lf 105015777091763)) (node (lf 974931) (lf 127554087092236) (lf 974931) (lf 974931)) (node (lf 14020088513050675347516) (lf 882798990016774186) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282383) (lf 139648916504700) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094124077) (lf 954875279510765644) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 1098992666072973324) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 1153055656971763762) (lf 3326247) (lf 3326247))) (node (node (lf 92919941079177) (lf 1080950780309930014) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 1062965524495695952) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846250155) (lf 1153022669609173012) (lf 16846250155) (lf 16846250155)) (lf 3490139))) (node (node (node (lf 1122313) (lf 819749701120606252) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 918828890305691692) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 8560117987306438590472) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 846766893926055972) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 954870336271843392) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 9371873833230728282170) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729161) (lf 882796790993436684) (lf 729161) (lf 729161)) (node (lf 1153061708850118846) (lf 828760191729549360) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1466531) (lf 7527046288075924013086) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 950373879711924232) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 855761998687109134) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 8560226102284798001212) (lf 3408183) (lf 3408183))) (node (node (lf 10994736881380184383522) (lf 7527091329569755938856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1646665) (lf 6936615357632695353352) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 91270202916902) (lf 132507057823917) (lf 132507057823917)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 7822320299542938452008) (lf 33538124898317) (lf 33538124898317)) (node (lf 1044949476249747652) (lf 1071944681372106760) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194319) (lf 1062947379332612146) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 7852204083) (lf 7527136373262611120182) (lf 7852204083) (lf 7852204083)) (node (lf 14027448525) (lf 8781587002582412951560) (lf 14027448525) (lf 14027448525)) (node (lf 17114783927) (lf 8560136017098110894116) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595987) (lf 927853686511222860) (lf 2080595987) (lf 2080595987)) (node (lf 67624059232299) (lf 927847084676726848) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 127550328537100) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 140750239547440) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 8855274911780210950174) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371810785588751548574) (lf 129756533358700) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 108807456308923179341512744) (lf 801728704534691860) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342661) (lf 8781695128555888640080) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 864780749256523806) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237220) (lf 7527091331768779194412) (lf 103365704237220) (lf 103365704237220)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695761) (lf 1062953976402378814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 8855364996966898057270) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632900) (lf 846758097832804364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 936839987327270950) (lf 2056315) (lf 2056315))) (node (node (lf 103364831690900) (lf 1080980466318344259) (lf 103364831690900) (lf 103364831690900)) (node (lf 138001528610987) (lf 9371873840927309676616) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925351) (lf 1062952873400696844) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 140753326932016) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241161) (lf 7600977379558972555294) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 116011093688368) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 855765297221992468) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 107212987924510) (lf 2617319431) (lf 2617319431)) (node (lf 104465014505614) (lf 7822284272944942678060) (lf 104465014505614) (lf 104465014505614)) (node (lf 114362968260804) (lf 1062924286098276360) (lf 114362968260804) (lf 114362968260804)) (node (lf 141303419314385) (lf 6936723459416915230756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 102262903357475) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 7600959380553625829434) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 17181179916) (lf 581655) (lf 581655)) (node (lf 14020088509751603462204) (lf 1071950177184907306) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 855771900802154638) (lf 6862945487022662680606) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389140541) (lf 1144026463994871884) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 140753461166092) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 9002857885863061717048) (lf 3260715) (lf 3260715))) (node (node (lf 101716168319113) (lf 6862963506918730334248) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 140753327775852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 1153024868632461332) (lf 68727060930605) (lf 68727060930605)) (lf 3195235))) (node (node (node (lf 598025) (lf 878304193461829676) (lf 598025) (lf 598025)) (node (lf 1466419) (lf 927836089560449068) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 7010609499510527197192) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566565) (lf 1062939679261065252) (lf 8389566565) (lf 8389566565))) (node (node (lf 450583) (lf 107215269625920) (lf 450583) (lf 450583)) (node (lf 3825655849) (lf 1080966173472718906) (lf 3825655849) (lf 3825655849)) (node (lf 1007699) (lf 801734195516096524) (lf 1007699) (lf 1007699)) (node (lf 17249067249) (lf 1071954575231434800) (lf 17249067249) (lf 17249067249))) (node (node (lf 88255274378863047984037892) (lf 774706005648179230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 116009482878988) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449944167) (lf 7674674275065304383502) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 1153035866433257532) (lf 3391803) (lf 3391803))) (node (node (lf 12550774955) (lf 9371765736944066543656) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 720657313366704136) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 936842191719497770) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 7600977385056530694184) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249731208) (lf 738665108900970504) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773452495) (lf 936849888300892216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 909820593553129611) (lf 900827140072210486) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3422855189) (lf 864791192335286326) (lf 3422855189) (lf 3422855189)) (node (lf 14027432137) (lf 1153051256106614792) (lf 14027432137) (lf 14027432137)) (node (lf 16577896633) (lf 8707800041680603316260) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269907) (lf 1080976068271767619) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 9371900858127027437632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2097360) (lf 17180262412) (lf 2097360) (lf 2097360)) (node (lf 3440913) (lf 140750642249776) (lf 3440913) (lf 3440913))) (node (node (lf 127005875298439) (lf 7527136360068471586846) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 950362886474530852) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175145191) (lf 6567779561946705330196) (lf 16175145191) (lf 16175145191)) (node (lf 3457353) (lf 9003074071839315427408) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 900806791725080606) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 819749698503360556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132458639373) (lf 765686706665242632) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 1044949473497514064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288457229) (lf 900827140340645946) (lf 3288457229) (lf 3288457229)) (node (lf 11363716799950965997588) (lf 9371900852629469298742) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134704470204565) (lf 90170691190796) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 8560118003799113007142) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 1144030862041055299) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1080973870054113352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 936853181466918924) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 7674674294856513683506) (lf 3178789) (lf 3178789))) (node (node (lf 31338833158153) (lf 9371864810638310735902) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 17181597744) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 6936777493816350752788) (lf 7449960491) (lf 7449960491)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 819747502097350696) (lf 11208302727) (lf 11208302727)) (node (lf 130854635749518) (lf 7527172396562072010796) (lf 130854635749518) (lf 130854635749518)) (node (lf 1695823) (lf 6936777487219280986120) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 1153012775078117412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 1144021520219095098) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9371846811632964010042) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 846766893925957644) (lf 2023635) (lf 2023635)) (node (lf 14093884496544365527102) (lf 7231970447087142141994) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1581217) (lf 7822176178857304195102) (lf 1581217) (lf 1581217)) (node (lf 12953559227) (lf 1080977168588996686) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 846764700405825550) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8560226100085774745656) (lf 3244337) (lf 3244337))) (node (node (lf 828755251310133384) (lf 7600833269868454576168) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302198343) (lf 828737101985054728) (lf 5302198343) (lf 5302198343)) (node (lf 110016824881924623630630956) (lf 765702107344224292) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178857))) (node (node (node (lf 110512261111941) (lf 918828892922937388) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031319406406267060242) (lf 1080958476891324460) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 8707709954294892953608) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 7010564478907416199204) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546503) (lf 927851479636181027) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 7600959383852160712768) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 936842186350477324) (lf 1007643) (lf 1007643)) (node (lf 3187075) (lf 1062950674377408560) (lf 3187075) (lf 3187075))) (node (node (lf 774711505958748292) (lf 7379517371482252951582) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691372703) (lf 116011630624780) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 7674701296663068655630) (lf 16577798375) (lf 16577798375)) (node (lf 3277119) (lf 8781713131959281877052) (lf 3277119) (lf 3277119))) (node (node (lf 129205167038635) (lf 8855274917277769089064) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877768) (lf 738678308946083848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080994217999302828) (lf 103364830920752) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 927833890537193512) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 7674584199774221926408) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017742) (lf 882808891795603516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301723147) (lf 927841584031383587) (lf 5301723147) (lf 5301723147)) (node (lf 4094107669) (lf 900819989354315830) (lf 4094107669) (lf 4094107669)) (node (lf 1080978823360118984) (lf 78068546912268) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248985273) (lf 1153051257985663012) (lf 17248985273) (lf 17248985273))) (node (node (lf 12550660251) (lf 954876383787122766) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 7600977402648716738632) (lf 138001528627387) (lf 138001528627387)) (node (lf 876645) (lf 855785088431357964) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 1098992666072973360) (lf 3375385) (lf 3375385))) (node (node (lf 31338833174565) (lf 864777998195752990) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702576) (lf 950360687853895722) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388457) (lf 7674584206371291693076) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 1153052362060709992) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 927831144039825438) (lf 11074084997) (lf 11074084997)) (node (lf 16040419495) (lf 7600896322462261133356) (lf 16040419495) (lf 16040419495)) (node (lf 100344827885064449117683724) (lf 1153014972222357512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192107241) (lf 140751448309840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5436219407) (lf 927848738104918074) (lf 5436219407) (lf 5436219407)) (node (lf 34638307680295) (lf 7379562422871689527354) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 101165807632396) (lf 729159) (lf 729159)) (node (lf 16846250171) (lf 1153024869840420902) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777367054) (lf 131949717749827) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 8855365009061525962828) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 1071964470836232204) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 8707709977384637136946) (lf 3326245) (lf 3326245))) (node (node (lf 57728186064937) (lf 9371873817837565493278) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 140750105600060) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 1153019371074240532) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 918826688060915747) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 900814491796176940) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 1153019370268934152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 172051) (lf 918841539252813888) (lf 172051) (lf 172051)) (node (lf 7010591510958326464662) (lf 9371864826031473524794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 140748494503948) (lf 2023575) (lf 2023575)) (node (lf 141304358887615) (lf 9002857878166480322602) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 417827) (lf 6715389548831227346974) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 9372026969911710318676) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241445) (lf 738668407435853838) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 7674701321951836094524) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962468488) (lf 9371720700947792756776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503843527) (lf 1062924286097981448) (lf 15503843527) (lf 15503843527)) (node (lf 132507057873101) (lf 855774099891798052) (lf 132507057873101) (lf 132507057873101)) (lf 3342697))) (node (node (node (lf 900812293645844612) (lf 1080958476085461027) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133603213598867) (lf 7379535399074901999670) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 7674701293364533772296) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 6936804524210208047140) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675913) (lf 1080973874818842696) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719529) (lf 9371846814931498893376) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 1098971775351734284) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 1044938474622779440) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284114751620) (lf 8855256897381701435422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866551) (lf 140751649488910) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911047) (lf 8781587005880947834894) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 1153055657642852412) (lf 3440961) (lf 3440961))) (node (node (lf 1417261) (lf 7527136365566029725736) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 801728703729385480) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574799) (lf 127554087092272) (lf 69826572574799) (lf 69826572574799)) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 33538124898341) (lf 9371810772940340330536) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 936836692550746120) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 828760198708920370) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2885787659) (lf 837769597188259894) (lf 2885787659) (lf 2885787659)) (node (lf 4094107699) (lf 837769594571014198) (lf 4094107699) (lf 4094107699)) (node (lf 7583965261) (lf 1153029265873731592) (lf 7583965261) (lf 7583965261)) (node (lf 17114783987) (lf 9002839860469435924516) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933637640) (lf 1144024269602144328) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 34638710399027) (lf 9371864829330008408128) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820749) (lf 104457765781516) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 936853181466918960) (lf 3350935) (lf 3350935))) (node (node (lf 11342766215) (lf 7527109338470707314718) (lf 11342766215) (lf 11342766215)) (node (lf 17114325175) (lf 116009886548010) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1153055654555844622) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1153051260133146692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 819744752982736926) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 1144006672785571880) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 747672308155727880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 140750106132540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 4093943829) (lf 918834387863830582) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 140747017928716) (lf 1728659) (lf 1728659)) (node (lf 135256306679992) (lf 846767993437683750) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12684845205) (lf 113262784905294) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276715) (lf 7822347338732888768584) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990885) (lf 882808885621522444) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 140753058463792) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128487) (lf 8855337962174994251806) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151776) (lf 1098994318964588586) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145129) (lf 801722100888240148) (lf 16175145129) (lf 16175145129)) (lf 3359055))) (node (node (node (lf 882795696851320965) (lf 1080953531370700830) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16040583335) (lf 7379562415175108132908) (lf 16040583335) (lf 16040583335)) (node (lf 130306155323595) (lf 882780298319101960) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303419347177) (lf 140753864228980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023082331226124) (lf 1080966176089964602) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101717107957927) (lf 864793391358541882) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 129753110380556) (lf 679959) (lf 679959)) (node (lf 14020088513050675216444) (lf 936842186350526506) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 720663361889681550) (lf 139651063988348) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8389107771) (lf 9371900864724097204300) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 1071984262045827084) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 7674692312553558081592) (lf 3162411) (lf 3162411))) (node (node (lf 128104447402149) (lf 9372026940224896368670) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 1071972723750453328) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772246187) (lf 7010609506107596963860) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 73735) (lf 819749694678155308) (lf 73735) (lf 73735)) (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 8707691939896383438856) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 855774093315014692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 1080969474624847936) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 8855392020763685584954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1044926379994693644) (lf 761931) (lf 761931)) (node (lf 1148555360443678910) (lf 846774590507466800) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 7600833264370896437278) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 140746615840776) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547813) (lf 936826793187737614) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 8707800054874742849596) (lf 3424567) (lf 3424567))) (node (node (lf 10994736873683535806474) (lf 7600878305864728363048) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 7010402333927667777544) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057627309) (lf 936839992696242214) (lf 132507057627309) (lf 132507057627309)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 8855337967672552390696) (lf 59927477723179) (lf 59927477723179)) (node (lf 936859236700815496) (lf 1098966279136378888) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485263) (lf 140749435043890) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 4094058533) (lf 7600923349557583544374) (lf 4094058533) (lf 4094058533)) (node (lf 14027448521) (lf 9002947931467330224136) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 954875282128011340) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 9371873836529263165504) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 129749620228108) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 936856480001851440) (lf 3244301) (lf 3244301))) (node (node (lf 12282290311) (lf 837756400431480862) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 950352990869733412) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 846764700808478740) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375433) (lf 9003056057440805912656) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 7600878308063751618604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 8560036922513145774088) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 1098982773421408318) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892837519) (lf 878307492936286266) (lf 13892837519) (lf 13892837519)) (node (lf 11363716799950966112292) (lf 927841587118587958) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 102762089264516544363790356) (lf 855765297221763084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 1044926379994775590) (lf 8523849851) (lf 8523849851))) (node (node (lf 12617777306) (lf 1080980471888609364) (lf 12617777306) (lf 12617777306)) (node (lf 138001260109995) (lf 8855392028460266979400) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1071960072789655564) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 140753461166128) (lf 3473695) (lf 3473695))) (node (node (lf 31339370061861) (lf 7822338308443889827870) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 114354779979824) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 936830091722620948) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 1144021518340046878) (lf 2617368583) (lf 2617368583)) (node (lf 130854635782310) (lf 8855301941074556616748) (lf 130854635782310) (lf 130854635782310)) (node (lf 129756332400842) (lf 1071931485487235080) (lf 129756332400842) (lf 129756332400842)) (node (lf 1153054011731837160) (lf 7674593222366639472676) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 102265521143866) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 7822320309438543102010) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 765702099425329164) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 1098971775351783466) (lf 2089087) (lf 2089087))) (node (node (lf 855771350710796430) (lf 7084306415907579953182) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311917) (lf 8855392031758801862734) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 140753863868428) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 1153024871048380472) (lf 3326251) (lf 3326251))) (node (node (lf 128105521160357) (lf 7084324435803647606824) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670170696942895236) (lf 639585914816921608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 8707800032884510294036) (lf 62129722466349) (lf 62129722466349)) (lf 3228003))) (node (node (node (lf 4899282953) (lf 864785697394393132) (lf 4899282953) (lf 4899282953)) (node (lf 3959873587) (lf 9371873825534146887724) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656526) (lf 7231970428395444469768) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566549) (lf 140748494602276) (lf 8389566549) (lf 8389566549))) (node (node (lf 3691241495) (lf 1144019869408149568) (lf 3691241495) (lf 3691241495)) (node (lf 466999) (lf 9372026955618059157562) (lf 466999) (lf 466999)) (node (lf 679963) (lf 828755793682972684) (lf 679963) (lf 679963)) (node (lf 2105585) (lf 846777889042399280) (lf 2105585) (lf 2105585))) (node (node (lf 95119098552453) (lf 9371720695450234617886) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 116009885581324) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047274535) (lf 7674692289463813898254) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 8707908141265799938108) (lf 3506491) (lf 3506491))) (node (node (lf 11611234443) (lf 7084387486198430908456) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 7010429355525432049672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855504637150434525356) (lf 1062942981286101034) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 7822338313941447966760) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 6567779555349635563528) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1062950677867495480) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167751181) (lf 918834384642424867) (lf 5167751181) (lf 5167751181)) (node (lf 7852154917) (lf 9371810780636921724982) (lf 7852154917) (lf 7852154917)) (node (lf 132505178579145) (lf 1153052355618258952) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249001705) (lf 9002947946860493013028) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269899) (lf 1080976073842098252) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550600218) (lf 1080969472007602240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1704096) (lf 846774590507466764) (lf 1704096) (lf 1704096)) (node (lf 3457297) (lf 1044949469739221040) (lf 3457297) (lf 3457297))) (node (node (lf 8486322021408760414342) (lf 7600923336363444011038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 950352991003951142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257865) (lf 6789140490831622602772) (lf 15638257865) (lf 15638257865)) (node (lf 3490121) (lf 1153052360450097232) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 2483200005) (lf 2483200005)) (node (lf 129754989961380) (lf 9371765739143089799212) (lf 129754989961380) (lf 129754989961380)) (node (lf 59928551661581) (lf 6936741458422261956616) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510795824) (lf 1062963872007028816) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435940877) (lf 918836589504331834) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 1080963974449463350) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 91270202834956) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816747) (lf 8781478932684030279718) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150619963546) (lf 9372026963314640552008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1062953972912341004) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9002839868166017318962) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 7822347315643144585246) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 950362887414054962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 7010564470111323176980) (lf 16040960235) (lf 16040960235)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 837761893560287267) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176328683662) (lf 7600959372857044434988) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465414) (lf 7674647250169005228040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011597586640) (lf 765702099828031524) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013756563) (lf 900825489529700416) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 7822338323837052616762) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 936838887815544844) (lf 1728663) (lf 1728663)) (node (lf 14093884494345342271550) (lf 7674692304856976687146) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 8855193846986918133790) (lf 303139) (lf 303139)) (node (lf 12685107373) (lf 9372026966613175435342) (lf 12685107373) (lf 12685107373)) (node (lf 15906709733) (lf 936836692953399310) (lf 15906709733) (lf 15906709733)) (node (lf 3326257) (lf 8707800052675719594040) (lf 3326257) (lf 3326257))) (node (node (lf 1044936279962468516) (lf 7822194198753371848744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893181639) (lf 846751500762972168) (lf 13893181639) (lf 13893181639)) (node (lf 110016382146554406048989228) (lf 90170691289124) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211625))) (node (node (node (lf 92368171745412) (lf 927836086473162787) (lf 92368171745412) (lf 92368171745412)) (node (lf 102816619585683) (lf 9372026947921477763116) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 8781496930589865377800) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 7674647265562168016932) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 927851479636181059) (lf 12282224791) (lf 12282224791)) (node (lf 532537) (lf 7822320312737077985344) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 1044928579017981964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 140749836845104) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102818) (lf 7527091324072197799966) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114341567) (lf 116012436029452) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 1153025967741452302) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9003074060844199149628) (lf 3350935) (lf 3350935))) (node (node (lf 12550758539) (lf 837761897989619752) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485861384) (lf 747685508200841224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 104464342564912) (lf 1957999) (lf 1957999)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 8855392010868080934952) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 936852087324147772) (lf 1974385) (lf 1974385))) (node (node (lf 2080497671) (lf 927841589735833654) (lf 2080497671) (lf 2080497671)) (node (lf 7852236857) (lf 9371846809433940754486) (lf 7852236857) (lf 7852236857)) (node (lf 696403) (lf 828740400519954444) (lf 696403) (lf 696403)) (node (lf 16443580601) (lf 1153052357497307172) (lf 16443580601) (lf 16443580601))) (node (node (lf 12550627475) (lf 1080977167783411747) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 7822338331533634011208) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 936849882931986444) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 140751447654448) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 9371810767442782191646) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047669808) (lf 950362886877184042) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241481) (lf 9002749779680795328532) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 1153055660595642472) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 13221568645) (lf 13221568645)) (node (lf 12819193999) (lf 7822257251347178405932) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 801715503818473480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363565) (lf 1062977066146562152) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288440841) (lf 954865381221548067) (lf 3288440841) (lf 3288440841)) (node (lf 93694038668630720082395158) (lf 7527136375461634375738) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 103364830920716) (lf 974937) (lf 974937)) (node (lf 1144052310303654074) (lf 8707800042780114944038) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 86441664369572064459407374) (lf 131954482577520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 927853681746493516) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 140750642249740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 9002857882564526833714) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128457) (lf 8855392005370522796062) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 950373883738456132) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846282987) (lf 6936804515414115024916) (lf 16846282987) (lf 16846282987)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 918826688061136936) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 9371846803936382615596) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644899552838074382) (lf 6936804508817045258248) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 8707628904894762926116) (lf 16443662515) (lf 16443662515))) (node (node (lf 172037) (lf 927847087293972544) (lf 172037) (lf 172037)) (node (lf 9076653869361651925158) (lf 7822347331036307374138) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254024700054) (lf 765703198936973324) (lf 135254024700054) (lf 135254024700054)) (node (lf 1153061709118619886) (lf 1153024870108856362) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1351843) (lf 6862963501421172195358) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 1144030862041382996) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 1153011674090078222) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 8707718990081450033212) (lf 3424565) (lf 3424565))) (node (node (lf 1044936279962452104) (lf 6863008542915004121128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13893165191) (lf 140746615259144) (lf 13893165191) (lf 13893165191)) (node (lf 132507057873069) (lf 936838893184614436) (lf 132507057873069) (lf 132507057873069)) (lf 3178861))) (node (node (node (lf 109962438189190) (lf 1080958476085649452) (lf 109962438189190) (lf 109962438189190)) (node (lf 837769598262853778) (lf 7527109351664846848054) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 8560145008904202862600) (lf 5436465225) (lf 5436465225)) (node (lf 2023667) (lf 7674674287159932289060) (lf 2023667) (lf 2023667))) (node (node (lf 3825377289) (lf 109964250021960) (lf 3825377289) (lf 3825377289)) (node (lf 12416639145) (lf 7600977398250670227520) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 140748897206284) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 1062952873400696880) (lf 3260675) (lf 3260675))) (node (node (lf 10846928731713944436742) (lf 819742001921966110) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819325087) (lf 950349691261059092) (lf 12819325087) (lf 12819325087)) (node (lf 16040911015) (lf 1153035863346249742) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 8560226103384309628990) (lf 3473729) (lf 3473729))) (node (node (lf 26941055131685) (lf 7600923341861002149928) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 828750301493657608) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584177088541573222) (lf 129753110380592) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3449251))))) (node (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 7527172394363048755240) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1044923083607834632) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 846774597218435122) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 837769590745808950) (lf 2885804043) (lf 2885804043)) (node (lf 3825623077) (lf 9371783759039157452854) (lf 3825623077) (lf 3825623077)) (node (lf 7583965257) (lf 8560226073697495678984) (lf 7583965257) (lf 7583965257)) (node (lf 16577880247) (lf 7010609514903689986084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056277933621256) (lf 927853678659469347) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 34638710399019) (lf 7822347334334842257472) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369941) (lf 107756703318028) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 1044939574134423600) (lf 3514795) (lf 3514795))) (node (node (lf 15503532199) (lf 7600896314765679738910) (lf 15503532199) (lf 15503532199)) (node (lf 140200551833759) (lf 101165807853624) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129453998121) (lf 738678309751390228) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227973) (lf 1153052359644790852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 936853186835775550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 107214598537270) (lf 10671480967) (lf 10671480967)) (node (lf 7852236837) (lf 9371864823832450269238) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 765693303332175884) (lf 1744981) (lf 1744981)) (node (lf 140753999036600) (lf 855775192826642470) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12684894357) (lf 1144027568137027662) (lf 12684894357) (lf 12684894357)) (node (lf 138001528610995) (lf 8855365006862502707272) (lf 138001528610995) (lf 138001528610995)) (node (lf 1876163) (lf 936852081955274764) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1071986461069115440) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 900806795214782494) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901280) (lf 140751649718314) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 132506789159081) (lf 828743699055116308) (lf 132506789159081) (lf 132506789159081)) (lf 3408207))) (node (node (node (lf 1105927) (lf 1080971123556745246) (lf 1105927) (lf 1105927)) (node (lf 16040386703) (lf 7527136367765052981292) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871749) (lf 936823494652854280) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057856721) (lf 747687701318516772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023082331226120) (lf 1080966172667043898) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101717107957911) (lf 9371810782835944980538) (lf 101717107957911) (lf 101717107957911)) (node (lf 778263) (lf 130852622024716) (lf 778263) (lf 778263)) (node (lf 14020088513050138345532) (lf 1044928579018031146) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 855771900802187414) (lf 6346436652957855711262) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860077) (lf 1080976069077368908) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 140753058463756) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 8560136028093227171896) (lf 3195179) (lf 3195179))) (node (node (lf 128105521160359) (lf 1144001175227432990) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172896167502018) (lf 1098994321514725456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 7674692292762348781588) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 73733) (lf 878301994438541356) (lf 73733) (lf 73733)) (node (lf 7583834161) (lf 7822347323339725979692) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 8781478916191355863048) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 936838887815643172) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 954865383906115642) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 140748628738060) (lf 1007709) (lf 1007709)) (node (lf 17249067249) (lf 936846584397054000) (lf 17249067249) (lf 17249067249))) (node (node (lf 3020234789) (lf 7822194193255813709854) (lf 3020234789) (lf 3020234789)) (node (lf 34638576148511) (lf 140751649439752) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369543845) (lf 140747018207246) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 8781587031169715273788) (lf 3506487) (lf 3506487))) (node (node (lf 90068884532266470469812234) (lf 8855256902879259574312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 7674485120582419595272) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 93469226172458) (lf 130307497500845) (lf 130307497500845)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 900812292772921384) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 140748226887688) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 846777895753318456) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476885643) (lf 900819985864507427) (lf 11476885643) (lf 11476885643)) (node (lf 4094058517) (lf 7822284278442500816950) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595529) (lf 1153035862943596552) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249001717) (lf 9002857874867945439268) (lf 17249001717) (lf 17249001717))) (node (node (lf 3959676955) (lf 954875284275494988) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 8855392024062220468288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778271) (lf 130849266073612) (lf 778271) (lf 778271)) (node (lf 3293453) (lf 1044942872669356080) (lf 3293453) (lf 3293453))) (node (node (lf 15503646887) (lf 9371783745845017919518) (lf 15503646887) (lf 15503646887)) (node (lf 35738356260913) (lf 116009482977316) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282160193960348811304) (lf 1062937482922655764) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408201) (lf 1153049061915164752) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 900806791724818462) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303844) (lf 7822239236948668891180) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388872717) (lf 8781397851398063046664) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 140750240350270) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927828394254614662) (lf 900822184887795747) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11363716799950966112276) (lf 8855392018564662329398) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632852) (lf 936830091722391564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 140748628820006) (lf 8389615675) (lf 8389615675))) (node (node (lf 12617728148) (lf 116559172304980) (lf 12617728148) (lf 12617728148)) (node (lf 7010609527555859234970) (lf 954873080487510088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1098981670956531724) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 140753863868464) (lf 3490079) (lf 3490079))) (node (node (lf 26940786647049) (lf 8855355976573503766558) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 116012436029488) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 140747420860436) (lf 7449976939) (lf 7449976939)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 9597689991) (lf 9597689991)) (node (lf 130853293572238) (lf 864785694777147436) (lf 130853293572238) (lf 130853293572238)) (node (lf 129756131049668) (lf 140746615554056) (lf 129756131049668) (lf 129756131049668)) (node (lf 1085498367919587536) (lf 8560036937906308562980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 102262903431226) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8855337977568157040698) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 90163174998028) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 140748897255466) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12953329823) (lf 7379454321087469649950) (lf 12953329823) (lf 12953329823)) (node (lf 8389107757) (lf 954876379022393422) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 7674512145478718750734) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 7674701319752812838968) (lf 3178801) (lf 3178801))) (node (node (lf 128104447385737) (lf 7379472340983537303592) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 87970057125896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429645) (lf 1153051256911921172) (lf 68726792429645) (lf 68726792429645)) (lf 3309923))) (node (node (node (lf 4899282953) (lf 878307491996762156) (lf 4899282953) (lf 4899282953)) (node (lf 7717969971) (lf 8855392013067104190508) (lf 7717969971) (lf 7717969971)) (node (lf 1071971074416623758) (lf 7674692286165279014920) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662549) (lf 6789203550022498926628) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 1144016568390221882) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 846770192460890124) (lf 1007691) (lf 1007691)) (node (lf 2105537) (lf 936849882931986480) (lf 2105537) (lf 2105537))) (node (node (lf 125905692598437) (lf 6863008537417445982238) (lf 125905692598437) (lf 125905692598437)) (node (lf 11732696719620923932726) (lf 14160363532) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 7449927719) (lf 8707709957593427836942) (lf 7449927719) (lf 7449927719)) (node (lf 3195197) (lf 8781695117560772362300) (lf 3195197) (lf 3195197))) (node (node (lf 15772000427) (lf 7379535391378320605224) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 7674512142180183867400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080994218401956012) (lf 97867272699952) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 918826691282436136) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 6789140484234552836104) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 140749837697080) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270128132100) (lf 918834384642531382) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154901) (lf 7527172402059630149686) (lf 7852154901) (lf 7852154901)) (node (lf 16174948557) (lf 1153055654153191432) (lf 16174948557) (lf 16174948557)) (node (lf 17249001657) (lf 1153035864822644772) (lf 17249001657) (lf 17249001657))) (node (node (lf 1532059) (lf 112163273277516) (lf 1532059) (lf 1532059)) (node (lf 105016045559987) (lf 9372026958916594040896) (lf 105016045559987) (lf 105016045559987)) (node (lf 2097312) (lf 1062947375842476044) (lf 2097312) (lf 2097312)) (node (lf 3490065) (lf 1062963868517138480) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 7822284265248361283614) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 116009885630506) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257833) (lf 6936714443421567451156) (lf 15638257833) (lf 15638257833)) (node (lf 3539273) (lf 8781713156148537688168) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 918823944785068062) (lf 4630814725) (lf 4630814725)) (node (lf 12819194023) (lf 7084387488397454164012) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939109294114947140) (lf 7674611221371986198536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488242360368) (lf 1071971071261786192) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288457225) (lf 927843783054671907) (lf 3288457225) (lf 3288457225)) (node (lf 31339772796967) (lf 9372026953419035902006) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112082825364) (lf 93469226123276) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114816699) (lf 8560136018197622521894) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 131949717749795) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224218816401005428890) (lf 1144024264971616328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925283) (lf 140750239547404) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1153022671622438962) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 8855364983772758523934) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 140750105501756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 7674647256766074994708) (lf 16846266603) (lf 16846266603)) (lf 3490133))) (node (node (node (lf 10134610055) (lf 837761894164414504) (lf 10134610055) (lf 10134610055)) (node (lf 3288703017) (lf 7822320301741961707564) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 8560090965708674318344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 6789167521225479897124) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 8855355991966666555450) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 1044925280483049484) (lf 2023623) (lf 2023623)) (node (lf 115457101795695841518534718) (lf 8560136020396645777450) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 756691607138664478) (lf 319523) (lf 319523)) (node (lf 105565801365676) (lf 1144027563506499662) (lf 105565801365676) (lf 105565801365676)) (node (lf 16443580645) (lf 1062937482520002574) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 8707908139066776682552) (lf 3277107) (lf 3277107))) (node (node (lf 1044928033423917192) (lf 8855211866882985787432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503794375) (lf 855758700151930888) (lf 15503794375) (lf 15503794375)) (node (lf 110016824868412175078228012) (lf 801730904363253796) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3228009))) (node (node (node (lf 109960357789828) (lf 927836086473351212) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213631667) (lf 1144008871808827436) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 9002857859474782650376) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800691) (lf 9002812838871671652388) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159239) (lf 1080973869248479267) (lf 12282159239) (lf 12282159239)) (node (lf 466985) (lf 8855337980866691924032) (lf 466985) (lf 466985)) (node (lf 1728715) (lf 1062942977795899404) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 882808885621522480) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 7600878300367170224158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325111) (lf 129756532932620) (lf 12819325111) (lf 12819325111)) (node (lf 15638257831) (lf 1153029266276384782) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1153051259596275772) (lf 3375425) (lf 3375425))) (node (node (lf 15772115115) (lf 9371783751342576058408) (lf 15772115115) (lf 15772115115)) (node (lf 114912455614661) (lf 765699906710355976) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929871) (lf 107762877497392) (lf 62129856929871) (lf 62129856929871)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 878294296917508126) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 954855488301465640) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 8781388844198808289288) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946281) (lf 1044938478381236284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 927841584031490102) (lf 5301723143) (lf 5301723143)) (node (lf 3825508373) (lf 7600977392753112088630) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 846754799297871884) (lf 1745107) (lf 1745107)) (node (lf 17248886969) (lf 1153055656032239652) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 8855355999663247949896) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 1044936275599491084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 1062977062656868400) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 7527172388865490616350) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187618913452080) (lf 950367284923760682) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241449) (lf 1153011674492731412) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 1153052362329145452) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 954849988058570782) (lf 11074183301) (lf 11074183301)) (node (lf 16040583339) (lf 8855274919476792344620) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939107644646129676) (lf 828737101985349640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107217) (lf 1071984265401319528) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435924489) (lf 954865386523361338) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407855654) (lf 7600923351756606799930) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 104464342564876) (lf 729111) (lf 729111)) (node (lf 68727329366077) (lf 801734195516145706) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357582479) (lf 1144046257687216240) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 9371873843126332932172) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 1044949469739221004) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1153024870645727282) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999369) (lf 954849990743326750) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 1062965523690389572) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 7674674278363839266836) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 1144021519011135528) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 7600977387255553949740) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 7010591485112017682440) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846348531) (lf 1153014974101405732) (lf 16846348531) (lf 16846348531))) (node (node (lf 696341) (lf 927848738507571264) (lf 696341) (lf 696341)) (node (lf 9076653869361651925142) (lf 8855364999165921312826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 91262686642188) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118619838) (lf 8707800044979138199594) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1368227) (lf 7084324430306089467934) (lf 1368227) (lf 1368227)) (node (lf 69823350956091) (lf 1144046255204171888) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 828740400520232974) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 1153025970828460092) (lf 3506485) (lf 3506485))) (node (node (lf 1400875) (lf 7084369471799921393704) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 720654014831771656) (lf 15503777927) (lf 15503777927)) (node (lf 130307900154029) (lf 1062939682751217700) (lf 130307900154029) (lf 130307900154029)) (lf 3195245))) (node (node (node (lf 109962438189188) (lf 1144008874291871788) (lf 109962438189188) (lf 109962438189188)) (node (lf 1089973376620322978) (lf 7600896327959819272246) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965263) (lf 8707718961494147710984) (lf 7583965263) (lf 7583965263)) (node (lf 2089207) (lf 8560118002699601379364) (lf 2089207) (lf 2089207))) (node (node (lf 1261038683465875464) (lf 1144024264971190307) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953526441) (lf 7822338327135587500096) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 97859890708492) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 1071960072789655600) (lf 3285391) (lf 3285391))) (node (node (lf 10847144912192706764834) (lf 9371765731446508404766) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325179) (lf 950352989795991572) (lf 17114325179) (lf 17114325179)) (node (lf 16577781927) (lf 1153049057485979662) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 8707800055974254477374) (lf 3506497) (lf 3506497))) (node (node (lf 33538393350187) (lf 7822284270745919422504) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 846764700003172360) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143666995278) (lf 130852622024752) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p34546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c62a819702ba090411f8be718f6013415d817d0e7a1cfc37986f70fa61bd4826817b0052010c01f8bd919062fbc04183a901960022826c1cd190e0704615856d032e311c29f8561191218b42c4504b83f6311c0ae800d02f63ffe5ec8561043632221a8c15d05120a2c5f7835119193fc621384351f9a320a7f5c15d050a0a241458c6f17de32341128351807e15940bd4317988e05747f88bef007e03447f5817b0a4a156c2b085650506321c6448c8d0c5a0c5c1a8820304321dbe7ff8c3686a3065c134874f0ea21bcc37b87450ede411461b831d18de1afc1a850458b62078a18bcff117de057401f8feb02f614947d382b50aca32340688283188e4114637831d062e30dc63d903507223182822c29d071e31841618c7a9fd73fc45f780d1007e065c0ae9045186e412c8268c61038207348238c2b190e0ad4818856d1f4e1d1c3a485390cae197435c86f70df6323439f87cd0a8606047f58005008e2f9c28f80270b6616c408f8c8b191208a41248334a09b412c8228c3702de07ec7f88bef01a200fc0cb8c4716c640c43a286f30e161d3c826822918de2f6414e8393010a3234134861d01ca12cc08b8c830066025c21390518bd2413e2db85b90a0541368228c3720621d14379874f209641341aa8c6ea09b32240fd8197188e0a741c98c8d04d240de3169037190d40c68188c46a097411461b81fb1fe22fbc068815d201609f464682b5208e318414e8c6f04522f6464480850b62079c824c7450e8e1bcc37b874f0e7e3184068815d0506198c29c827d007e065c623904905ab071416a8c8718f618b41c88268a0930ad45b18c2b02fa011c026802717ce02340448502a08f40d461b50459fe22fbc0688c4702ba08941138c6f191207ac805827d191a0a7435f8c6105f60b0c63d838f1589410e134873d0ffe1d3a819c0f705c53fc60cb8c471fe230dc7fe81fb044a089c6378c8905360aa46308c8d038207346158c870ada15043169033064a31ec1c7903b84d21d4c37d87d70b1140ce32e815d05fa09fa7fec15d1ffa148c2928565191a0aa4637831d050600740fc4ffd82ba05ec006800f1ffa0a0c29981f89ffb05747fe8c61063a31bc1548c8d05fa40ea80ecbd9001a311c0ae8217043631bc644831d20393fc66238ff1205b08045ec4ff1a05a0ad4819903b191a0a8c63081cd190e07046158197188e410c2b085671fe23224641843517b1410e2b6815d02f6003c014804305022f6464185331fee109c21a85f1191140ee0ae85650cba05ec0078280a067065c62381fb207631840e081cd1856321c2b69033191216c42a0862d03c641063a2903f8de640f63e98588a06708a463782a9191a1a6c647502d832e311c816903b2066318281dc1fb032e311c14d82a318de32341148bd9191202142d881e70e8a1bcc3e987dd2072071464385410c5a17542138435190640841f1858ea0730b9c0ed90378d32323a816d03518c20a8c8168c8ca06b065c6239033838207346158c870ada05fc39f86f70e8e40c65ec902f810a08040f0502d832e311c0ae85650cba05ec00780130052010c1408bd91906021410081e10e8a1d1c37986f70e7e40ac0c18c2aa05705fc2b4856f1fea14f464584350b6a3222814c73f0eaf20043a346ff8dfe1d5a813c15d02f5409639f817ea047405c38550218756010c2b383caa03f0eac0218567079940762dd81f8a037055c0bf501982ba156c0ba50178ffe1d122f6c5bb0bd940563d6812e8baf175c809c0970fc61c3e3e2870ea023079c807c7450de63fd2806c70d0ff61e1a805c65d050540260ae8172a00f0574021856702ed40163f090038ff61cda439c87305120a4c6308c1b02f605d462381cd038221c464350018b8a02440fc4fff863a31ba7fec29b05120a8c6378c55191a0c747fdc5650cba0a0c007817a9ff31614439817b0ac23224120862d0c9e2982438cc2b0b0a06944e8856d10e221cc007802902e22f642f98ff7186e0904645862714c2193c2dd85f09fef02147fa86f30e7a1d140bf81e1056a09b4181827d18a93fd638580969fe71bec3e6851e9fe314fc2b08c890b6218b40f18fef8baa1d143ff87dc9fdb09f413f800f0a4a05ea2f9cbd901662f9a2f7c5ef0a4617ca7f5c159009a06027f4c7111fcf204c3934fe5899e1cac3fe87bc9677306c63782a517dd2c9e59d8fe5163e11e45934fe5890a11fc58d4fe382c6044c08b82829677121c241847d16753f86025856d03013f7e04885029fbb023428147938fee1e4a7edc49f09b930760d2819918393f6637685169faf122c20c846a828b04440a24fd587f21372779cef30c6218bc7ab4ef39de218ac7794fd38b7a186a7e8c3371f9f1aec35c853c823304640134fcd875612cc2b183ce8b7f05742b3817a8b7b16fc2de85028f5b044c08a80268b23201c3d9458f8b2214642c747078e0e1eb2263c4cd098e1b427e5c3d5083212242354fc9891a3f1e1ea846e9f8b0f54246846a9f871adc3704bfb8926144a15bcbfd17ea0adc5fd4fc18d6e198c1414fbf984a30fc0d48c489f7b04147ddc72710261c6a7dcc6d11f6f1cbc3e3881a86631714281432f866214041974fb58236051a7d9c2e906b609b41604fb184da0cf41574faf8222051a7d6c0ed026d3eae29b85231f5300fc0bd4fa781a20a027d2c15502d5) (ReplayFast.packedGroup 6 0x21421a900f03c90b565ec827103f605ec2b08317186e311c2ad8c87191218b437a853f0df6320c28c8085086a1d1a138c17b188e05740ba8561191221c42f9417b8a32020c181815d05aa05ec630835118aa09c464682a30ea509c60ae8ffa82f70b5428c808306060574138856502f6003c01f900b17de31541478c6f05f630dc1868c7b07420d5a17dc15d0a32020c181856502f6003c8058c55007e2fbc5ec8043001a311c0fc85bb1912086c4394271839a321c16a851901060574646827118aa0bec63787e5055230dc37b8bee84e307346438543038230ac2b682d5032e1464041815d04e209b414b8bef007e05ec2b085671912320c1d486f7186e16c40bf851f0e7e20043e546f79f5600fc28c8083060605740fc904b0fa10bee16a851901060c0c17d86f68ea72fbc01f80d102f6149414142fb85aa1464041830305f60d5a37bc15d1fd90b560cb85190106311c0ae81fb0ea630dc37b8c5505aa31840e081cd1856321c2b687e518de08a45ec8c89010a16c42a0862d208207923f2c303060e31ec161827f04fa19740688c8d05522fba16ac6f718aa1464041830302ba0b54644822918de0a6c14e8bef191a1bce068900a85ab0b9c37b8c550ea630dc0fd851901060c0c2d88bd9010a0b5464682a317de41240f242d58ea630dc0fd86f718aa2f6404285b1032e14640418303188e057432e827f03ca1d14379874f05aa40e237bc753186e07ec28c808304da0c24637822917b2322404285b10fca31841458c8d05122fbc28c81fb0ea6020c1368c37061231bc5ec8085045232242d8830d18f605b46238ff10dee071464385410c5a1d1e2ea87dd0de61d140f246f7986e16c40cb8c2b03ca1d1c37b873f02fe05f42b7804d191609245f347e5986e065c0e081cd1856321c2b6817f205207923a9c16d03f6065c28c8083188e089c1128c8918de2f641a2875318aa0a3c7f5829104da2fbc6308c8d038207347f88c2b190e15b40bf85410c5a1d0c2ec87058e0a1f923a9c51901060cf40cb8303188e05747f780d117de0aa414d8c8d18c219740e081cd04fe30ac64382b50ea53fbe28c8083067a065c1818c4702ba402c13e8c8d056a0a7463081c1039a30ac64387538ada18b43a982688a931ffc39e451982ba055c0ac815b185630dc62a8549038231847f7822518de0a6c14e8bef191a034428c4fef82ae30ac2a481c118c2056c62a8159186e05747fe8bef007e03440bd85250aca0a0c646831d053a31ba2a4c159186e05742a483170ac2089c0ba454982b631540ac8c3702ba07ec80e8172862f0aec2f983171919020e623815d010615240fd8fff02e921c610d8bd88a93020c37d8c83188e05742a4856102ea05e41148227001e004c014803f18de2f6461b8bef010a0aa414d828f191a318462a865d05020ad4162903118561d143a386f30dee1cfc81581a50f9b1a74643454981061bec641815d19120aec64686f50be60c5c61b854902f200a45ec8085086a40422a4c083057632342f98317186e1bd464485490df6320c623855b190e18b45ec81e7810a10d47f781e68df70574021856702f117ce6448c4702ba401c0ba81731906156c6438bd908a218b421a8a610be621c4123864e8deb322462385af0b62322c61b82410be50c5e0ae822518de0a441548c5517de00fc06881790a4a07ac14142bb991205742b2817502f2003c0148043007e2f646418bef05760c5c2d88c37044a31bc1478c550a3307ac80542bb8576322218bcc890a9610d41d485d50fc21bec3c380df0771020e6238197062e31540418c61050a0a241458feb06a231bc5f78c8d186e07ec0b6822920622f6464487450e8e16c437986f70e9e1f7439f8ff1057609a42ea82e90a3215040bf8c87038a30aa15dd037188d020e18b8c551fee020c1138c47039a321c644862d0a820704615856d032e40b462381cd190e32243168541038230ac2b68197057631ec81e86f30e7a08f40c0804d17cd020e04181cd190e0704615856d062e31540cb8c37208e40c413787470dee1cfc0c080050f9a32242a086f48f9b070461581cd190e15b40cb8ff7186e40c43a386f70e7e0604002800300021d2437d87cd0e8a1bcc385831718aa411c137816d02de020c1148c6f17b20a3c1488bef191a3fe46418fcd084e025a7fcc70b0a8a147c2d685b319163fe404b84270bd13fe631e8c8e9fef020c0e68c87038230ac2b6831718aa065c623815d1ff200340078029008605c401f8bd919062fbc1d48545051e31bc81f8c37206a40bc7fb826f0e92109c21a86fb19121f3428f85ad0be140fe64185450ada21cc2dd81f90bd60c6430e8c7b057640b60bf9025a07e1cf2439cc8317b23224228843510e53fe604181cd190e0704615856d062e31540ae817b0a7e15842b385651912320c64683a90cb21bd43e88c368ea71d4c0bf87418df61d023e8c15d02f6159c64185611912311c5ec8451086a3fe42f946f5a08a16c43a680cb8a3e1c143e84083988e020c8168c36810707ec0e68c87038230ac2b6831718aa065c623815d2096020c64580cb02f6148c29f85610ace15940fc8c891906323410c85af07521964637851f06321f2c63d86f705764092065c08303f6073418b8c55188e05c401f8bd917de086c14b8c89191a16ec2f5869b0ca5020e0fd81c11856)) (q (ReplayFast.packedGroup 6 0x127427080e901be040c38d871d1026201c39387b3026e13a4257505b8b461a9a82cc8131021415e286867b06c61b4282ac10505360402829c50d0cf60db4368504d83ee14f2825c37901ea3ed281cd03920933fec4e6503993b23fdc333834b1ffe145c34d82f51c1d3ffe1a586ad0a1a05444a382f501d241227fbc667109e214419d8fff13aa27647fb812302a605444e68357128e0bd428780e92072276c356904986ca0e643bb87791026201c3938805026e411e27486c4a07319bc33f86b70dd21b7436f8c8f06f615c418086a6a057274c24889d69fef276419d902b128e143c7fb89cd2072272417483610a2e1ba44ed86ad0cf64106368903f9022204c81ec777073140e67ff89d51fee0d5c08b902b128e19bc42788510d0640e44ed86b706f640d437250399fb240de4eb89cd06ca0ddc818c2671be940b608786af0a1e03b4136836706261dac4038729026d40ae7ff89d513b219bc333884f205a136c07780f301ea0a044e4903120563fdc4e650358c2a323a815c11113b20cec1c6902b06ae05247f689db0d6e1b9412083389fdb19ec1b18feca0632724176850913a23fdc28a8fd9139a0c0424989d7139e01f40358267187d40b67d78ff706fa0d5a815c35913b20cec1c6835707020de44ed89c90cf63fb27ffcfff0a0e27627ffcfff1ff6127419d86670a2e1ba44ec835713b6045c59d880d0f8e1edc80e84e1095d407606c81289fff3ffc0a88946a0230f54208500f900e20127ffcffb139a199c07484e1093a276428382f501be3faa7fec50f06ba043c09b4ffb82a63fda7fcc26d055d3fde37785169fe31edc3e3880d0d893fbe3d988070f1d1ed63fe87b49fdb14343568b3b0da2201440388149fd712bc0818fd58f66201c38e4fcd826e13343684fab86fe1b7a7d4c67f0b2614f435a86010db9381605080c6991f127c33885bd0a79322e17483989907199c3624c6f8f8e1cba61bc26d1c0930ae03180c697df0e645f3c72716c7204c3bb4b3b8d5a1b12211c4230a0505ae01b816a8fd70eec25b47e588423f122bfc5810afe13723e8c6b70d161b7a3e6c15f0b021f9206ac5330a6e035414147238f8e1c8a3e4c7c902ff05fc63747c9800e3154014828d183505fe0038c550052306c149817e8ee7023c281474b8ee61fac3a54007800e31843a2c02918360a646378c050052306c14f87448f133f8c281476f8a6617aa3a2c12717dd1bce0b186f28e7b015c26e47378d0616a435243b9875210d41dc45d3a02e1cca2bec1630cba0a022a8c1630cc60a0217dc7c50f110b262a48732838f0a9c1558c6f02ff2fbc0938c0482f7187c2e9405f87b2009a01ac085012d001e62380291836001c0cc8c2b032e0b140b181b1190e15dc0ca805d00be005c5b18fa90501001e62381630052306c0aa817f058a0b24181817b186e07f417d8551032a071c3b78c87006a195c2be87330ffe1d143e48fed000e021c3e88c8a8afb00a460d81550e7900d60148c1b03fa058c0aa8fa70e6e2fbc6458035048e05ac5f38733010e1ffc3a281e08aa300a460d852d0afa15dc6458c870a8e1cda17dc30300b21f345f3865d0aa232320bdcc4702fe0b2416281630052306c5b1823b046e0c746458c7b18de08440bd8627190e323c0e382fa8e6f058c0148c1b02aa07f42d981e30e921fec39b816b006a3e9c5f747cd858a058c00b82808aa300a460d855102aa07f404381e10e921fec39b873c800f16cc2b58006859305fc16281630052306c13f827d0cba034464682ab17dd05ee164838f0e6a05ec134417f988e00a460d815502fe1ffc39987cd0e7a1dbe0148c1b0aa21dbc64647cd8052306c1098bd88edf00a460d85470f990b260148c1b02aa0cec10882a7191a0b24644854d0e7b1cf40b542c982c619747d58029183605545b1855d0ede05ac59d85530a8e3e9c6418c8705920eac02084b31faa0f323b7c02918361cf60188bd882ff30ac623817f0edd174e2d785d282ff1d1439e80291836055415a817f02fa14742b78003009a322c5f38feb03ca3f327f5c029183607f47e6c241186d1dbe6158c4702c600a460d8fcd04fa0a0432e8c8d0ede00a460d830302aa3fac61b831d054e31ba7f5c7450e7a078c0f0851d000606027e6c745188e058c0148c1b01a22fbc7f58fcd0052306c7f7876f842207f43b74fef860600a460d815503c63fba7f5c029183603443a2873d1856311c0aa851d0302000c7f583031fda3fbe61b831d16753fb60aa81fd03c13fae0148c1b01a22fbc0b18fcd84fe19741558c8c82ff00a460d8155056a0b14615819902fd3eae16380d305013ea633084dc90e73f542d548718c7616aa3f2c05f03291f5e0208fcc8fa3091c5f3400783ca001c28f47538ff61f5a3a3c5b50bd5047608f811d004d1c261c982688de31bc400446f78ac217aa37ac56b0be7189c2c4453f8ff61f8228cc15d1f510f3e223850287431c24392417982ba156c0bc43518ac20c5e0ae817885f715dc0ca805d00be1a5426e42d580b6137215dc3ab079d09c602f84dc844b15c42d5417b90021d420bac565010705740ba402982ba1464041830302f609c40fd82d502f2003c0148c8d0576402c113822918aa30dc1848c6e805305ec0ae82d502f200fc5f78bd9005209c40fd86fb190614641548c6f044a08a461b8c890dea) (q (ReplayFast.packedGroup 6 0x293c5268f1b0cda292c25a8a470bde172478b50eb8d06289a872c0e921c943a62f790e78b923852872c0df0205438e1eb84dca1c30ecc1f750df826a13c422b50dd807201ec86dc01701c9436620c844ca1af01a407f50d587aa1372869c6670d494346352858507e942a615182ab1cf51e4633f8faa8f0f124c28a453f8a7e1e1a31bc63721521e42867c80d0f431f1c3d050cd8f6e2032865c55b0b55432633f86e71f571adc7d543ed9fde0fb2863c493218b291c861c5ef0b9237f2860c50f01d204da85fcd91020942f65b1839ca1771ddc1cd50b98ffa1e4285bd09502091c7e38f87fd0ef60e623c1c4bd20811c9639283ef0f061e5a408c8130a1a204436850b58d6214341b4867b0da142ce84e878c895b127425650b1a12e0e7a857c58718913ffe2878ffe8e271e443fe8712a15b0f4c1f950aba13a1c42854c7fd0fe51f1633f86a28e0300243e28700a14f03a408150a580d204127d6c50f06da3eb23dbc7c70f6d1c663c18718a14701fc03e90a180d2313a84fcd910e25427640987a4a13700e403a41078ae2186a07fc107097e03fa84cc6a120e63ea284bc103212b36443bd44b5893e12d23f5c49f0fd51fd63fb87f4a127136c35150918d02164c3504ea789ba1a842d183e09ccb310c753819d1cc93efe3bb839c837f3ab40df8fbea11f123c7e349cb8a1e272a846c35d01d20e645f38ffca117403c3bc508986963bb2843c36b1f7314347dc50418a1a4102842c0f502360532841c4190a05388e20a850285bb17ec71142db85b6136c16e4fb99f7204da3e8c34107310dee1bd87d09fff04dc5f7cbe707392ea65b1839a8ec7043c16083130ec61dae403876a93b712741d984aa8ec3204c3b0460f8c1e275a4ecc3d30f77204c3dd84ce93af1a14344853c93ab13cc82949cd8932144a3c0c7830f011ece40c87ab8fee1eaa397c06b020912e6287836d17dd05ce1c08fb480ff1cbc37689d71ff62734841826713b205cc03f89db0f660bd47ff834b0cda2ea477689d5024e12e2841cffb139a05cc39786ed13ae099c17a8df0a1030544818507f81be0402826cfcf209941f6151810086e704441b9507b85ea0e6283cc4a30a0541361bb8333066a09dc826504980d61f2281bc06b07e540c607a83831f5d40ae0358bf89393028c013472f9ff61cba4a3c4a902011cbe0b987b3139a1a8c28b868302a227244a382ef0e5d3f3634186a29c8b1ab48294e2f892e144a706c06b02012fbe3568bef1f591cc63c1873082e73fec0b94de1854e39e23b2c7fd0ec936463fe871e900b1a0433e853c82e7273403f89db02e6251c1b282e70a1a1ecc07489d90d5a0d2c1cc87770ef21dec40988070ffa20447e688050e3e1b4427486c5097a19b408189d501b2418a397c07f13b60d9428680ed13b21ab482988111036204c3e385130eee1cbc1ce813b04ce02848154bef9f6e414a0b9c15102e5272e5f78136909f201c40286c682e72734173807f13b640c44a3836502e61bb44ec89d70d5a099c1ce8777102620447e69053021e272481b89ca82e72734818894700fe276c1b28e2f06021ecc722884f0586383414b82951b22378401f8172a0632734173807f13b6145c37689d720923ebc07a89c906c640c2824c07f13b6276435686ed13ae0d64133839d0eee204c4089057209141de4088267102641da81fc363207e415a5b1cb63102141de3bb8396a0930e0c4e4407f80fe412283ac6b50d6614f2839c4a30d661992830c72f20c20e6a838c6b707021b92831c49f097112d61dd84b4a07315542f54c8b893e12d24e9c0d104f91c9e7dd810287fb03a47fe407f8dd21c9c4a3867f00fe0e240a0c6090dc501fe33f8727128e322c3d989d71c062ecc350814109ba0ff403f4141828203d436f8f0b13921adc1ad89ca87fb0ff41ea8f1d08fe274a4e7c3d909b901fe4e7806b189e01f603e800b00fd40d635b8356991740e41c486e28e4f19fc07490350d6e272c4ec834106ba3ff439388130eee418c1cd90390dc60e1464589c89f5316647d450638dce418c1cd50358dd22764074867f0dbe1b741ac9039206a1c9c409877707360d044e5837b139241be177839c90e315c42aa8870a073099c30489d6a06b143c7fe813b139602844e9837f0c321b927fbc5851e8f0b9c35349d184da3cfa428c66f0ce2185630786150a791ece7fd89cd2072276c33f8ff70dd227641a582f51e9a0c043d983850dbd1ece7fb903913b619fc37487b313aa19c47fd89cd13b20d2c428884f0cde27444eb82f51e9a1a747b88f470a0240d27a3c6dd1ef21ad430f85eb1eed2746374867f0c023ea437186a7070a0c023d9c0df1e8e13844ec8507093a40e44ed86e90cce12bc3d988070f1e144c2398497093212444e889cf13a60ecc1e9906d80d60fba7a3c4e113b2141c24e903913b61ba47fd89cd1fee199c4eb8f47095e03641338f030682272c835c117025d3d1e4ec87b30f6e201c3e38779101a199c81c89db1ff62734835867f13ae18144e5837f0dbe1a6c34c8ff705ea0d2c365839f0c5a3d1a835c6ab0d6e1b141a089caa0d31ba428b46058d5e0d0436246018c02181429e506785da0b027e6c50d1f990dce1b980f5028d41961a286c49f9b1c9c4088fcca0c7099c4eb505d85ea41727f5c4e1093a3faa830c7c70efd417e1a58b3aa0bb) (ReplayFast.packedGroup 6 0x445289bc6a70d420b9c333913581be3faa899c6ad0d9d44c62c283f2a25f17ec367512989ae1a9a88fc03d08a143de7ea80fe87070e0c87b511b89de1b3a880c4f30da143d638d8fad9fce41644eac9d51f59434e3e587d4a08b3edc3684707a2261c1a7d8c03900ed1c1e3838a4b149a1e94436886f1f62121c2428a45208a291a7d8ca4f0e0e292c28986e914a21ab424f815112be3ec4522806b09c61f248628a270d06323c88f50c5a0a644ac82ec3a110393ec652787071496144c3748a510d5a05444af80e9149a1e94436886f208a16a452385ef0b92142482e8fb10132445451382fd0e6e431433890271d260a6414f8f65024e43d282ec07307824172383c15112be29345278707090e121423f8a45148e29245fd83d51f96026428384e101d21e942d486e90822102c528806307621ab488a8a270e6e199c25587b90f6a0e84404810502020a6c3624f83899e391639587a90ff91c1e5278507094e05444af80e9149a1e9428986e914a21ab47228a470bde17247c18bc30b52434c0398fb10132445451382fd0d061cdc894866709ba1b04880870710193ec65238d79014229241ea8fc51f8e102c20a85f50762350421b80b30f361fc431a4e458a261ba45288a4f02a2257c88d912f0e3641647228a270d061e9417e871d0b22141c2708fb0a25f2914035912ea0ff138483f511b94a2293c28384e10f4a44c438d871d20b216447228a2705fa1a0c39b866709560ec488d5131949a141c52890d300c644be27080e920fd44561b6911520a5434e3d285a909c21274074850f08220f441ea8a490bf6028422d87a70f52164426790d30cf644b617e8a2688cf16f42338424a25703ac1768104a2030f441ea9100a253136426d840b0d4a158c15d50af883a112a822c3bb215e1fac03980712089449e1e98456a24b1624891c7bf0fa9434e82e84110762135c86984aaa20344045244f83894e291c522806b07661f247c19121807a0f2288fcfa900ed447607380f5020a0bb45134fb19f62446e2258451083617ac2cf855d0d4944662ae85eaa22f106c281481381ee204a88ac81b18de04ea889c6ed0a25117e36e845f0a050fb628283b307da12b2888c0ef004d443e35686d0a21b172431a510b948e293c52685ef0b923022874ca47149a43a452751098ac60f2a883c6670b8e1b22882c41908d1440e35883671f71440620b8456a1ff13c422b451f8e02147a87ec559079543ee7ea8100a1f3060c12950f783060b8a819c189206543d65268a4f148e17bc2e48dcca1e71614878c18303b516fe02185bea1d7105c22a50df80820f2a862ca4f148e29342f785c91ea942be1dd905ca1533f5425650a383060b6a843c4450a0542162fd8454a0bb16a42094fb187623ec2822c44b01c21074013502f85323a4a7f0c6830d493ec606f84ac9f5300e401e84b6991f03dc60ec05509b90f0e1e18c8a902703c4013480788ee1724400c43708aa42743cc47ff8cde323a3fec50b21bd079e2a581e68ff71b9c7d447f78a1e41723f6c2e91f611f9e15490a882d7154c0b5417b8a8205ea1dcc54b07711f7e0d18c1c8fb706ac7f047cf82b240ba3e3c159208904e6287813882fb055c0be427382b609ca0c0c157030107960ac81e483c305640f041e382b2078a0f4c15903d10ed61d483b4876f0ea41db44b1893a12c222bc50b08ad12be24e84ae8957127425546d18a1a1b4209ec50f027904d628781348277143c09d46d38a1a1b4a367c50d0d9d1b5e28686d688bb142c22e445b8a16116a22ac50b08a91166285845889eb1f1c27a47178f8e1c5a3cac7c70f291be63fd86f88f7f20043df478590021e1239ac8010e691f2e40087de8f3f1fdc3cf47158fee1c52267c7fd099d1d763fe875c8e07201c381479b900e1e6a3adc8070eb51ef640987bc8ed3204c3b447758eea1fb23e1c7750fb51e2e3ba878a8de31ffc37847c18ffe1f9a28fc7cf0a3d1efe3e5851e89eb1f0c27a47bd8f7e13d2381c7c109e9133e3de84ce80131c0c00446fd8dfa002237cc6f9001141ce358810f210d402e07681378a1e04da36ac50d0da9274e0b189d28e6f0bf439b4fc182c6402a62ac1631f810f1e1d583c6879b0eac1e646658946199206bc4a501ad05de0ae8176832b057c0ca44b7893e12da212c3af08490f261d583c887970eac1e543e1875a0f820fcc16103f1306e0148c1a800f001c62a428382c60a0a140c163050109f60b1827c84ff058c13f4fa782c63e9a1bcc37921090dce0a78372a0031a148394b6982c240023d2c07f21461bb47178fd9139a144c5238151148a01f4239849112be01a42718b69149203a41e984170142115c3d288130f1a1c4438d83f3018e06ec08250a380fe29348578265218a01fc03490a30a26313c77a840905e243ac35350c580fe29341328069218a291403e848717f2144462350c5949e01fc526826521e21e1c86250f180fe2934857851105ee01fc13280691dde30fc242847f148e29241ea8fd70832013c03a90ed807a112a857ca4d00fe01a413290af0a2e428c2898c4f02a212344af8a490142359c0278075218f003405750af80fe293413280690d3e431c522807d215d431e527869b0d3e01fc526826521da144486350ed80fe293413290ed090a11fc5238a4907aa3f5c2058411009e43be01e8074a1db)))) (q (q (ReplayFast.packedGroup 6 0x12b61d984ac8cc319847d351838a0e460a7a1c28d1e8546860f5833483e707cc29e519f8f6e1d7a7fcc3451ff11d5e3ab8750a33b32645ef80bd1aa13fd608b8ff4a3370f0407184b6a33301f45ee51978e0a17528cac5a30815460e075866d2305464e8078728a32309dc339518f801a01da8c6d00f0d891e2e3c58008a317022c01351898196019400451878b9210f237bc5bb0ded4616248860b0ca5460e1768feaa3031ee4087836b0d621ca4395876b1b2245fe0809055020a0a24189517d81be0bb4081517b807a0aea8bcc3af0a0545de03680c6a2eb19b483251738ae241d213ac18320660b6c13a8026a2e31a9c35a86b30ae2155c29e516f8d6619ca8b6d0750db91d9e3b3876518de275640b89d4a2d7060c0ea50658d5e41928b4c5a921e1459e00690149feb1adc19946f18de23fd28b2c5a90d4d458e0fb8334a2c3028409a47b9821e1ee28afc41b0895184e2d286a88c1b184c306853ca2bb157c1e5515b8bf61ab482c895f0da602641ac814aa2b30f8426e510381da440a8abc0a1224d455635787bc948f291c09a515387ba02ac7eb51519a3a0a8466a514f9fce04e28a4c563078d44fe37487c4a217135c20841d983060762874c3d508d143462c3806d07e9431627f844c9c8b0f4c87540a78146029c0134e4387a61ff26c7c6e7171719fc3534a518cfe1b72527c2770cc9293633d910e9497167c29e4a498ace0aea523c4cb08ad29162fd8a2788b6116426584f10269257e82c909d0d5a17ec36784c908b51eee3e987c10bf90e1e1c381468f730dac86044ab895615f686686c0815302a4239857d0a2902a6527857d015212ec25e84e3148a1e1c28a911d0a2e291c2468a4d0dd2292452884170bf61ab43d2c4550f661b3a054c57d1fb202a22c0cfa903b902a63dc8a4b149e15f45c580a90a12291c28a8787091629148748a4901b203841e98e0b12be04446c78c8b148a29241e9857d0a2e1ba434d868f14a21eec2c08a2681531ee45258b8b0afa434487480e301b2145c0548a4d149e1e9452385ef2216172403b8055218a390a3d2c57d0f72292c28b86e914a22e2c28a90d121d2038406c8a45091629241e987a519161a6c34787bb144e382c4af858181ea412c0a28fdb1f82016c1f0858105c1382e07480a102022e1e6c88e448f771434075912b05da19ec38d8b870f751e96527857d0f72292c28b86e914a21ab45c5851521a243a406c8a45076212cc3d28e0b12bd43a62be81290262045c1ab50d18afa1ee452585170a2a02a45c58a4d149e1e1c52385ef221617241ff84051c8612dc06c90c58dd21a3c5288fdb0d5a039c3608101077f0e8440740a997161ee45258a4f0afa199c1df8a4520c6322c06c80e30762145428b86e914a21ab43d2895f0152382e0888d8e815315f4885849b00ee03cc05481449b1f0ec42be848b025a29241ab83d320960fbc5138797074244aa3d2c7a501d243140808a270e420bf4341879321a12e2e3dc8a4b00d629141df806b148a2934527857d0f0e291c2f785c91c862934527857d00d629143c38a470b9217bc28b80630f4a450c2d4869b21d203f41768d8f144e038c0c1902703b10efe3dc8a4b149a127c527857d0f4a199c8318c8b096a036407183b1077e291c2f78737204e14242e48a271bbe03ac17682a7052a040c7108e0b0e3a04941ab831f0f36140c20a84368f73293c2be85070f7244fc06f866d171603ac0748a2712be412c0888357025944fe2be806b148a447624c8514a1f70f4c05091491c892e2e87d84ae8f732e2c527857d0a2e1ba452886ad227e257c08880df0e0e1ec43dc90590742040488e84cd028e0d64368514d81ea05128a4d0b907e544fe5c58a4f01d23e0e06f90fb0e0d2e2e527857d00d629143c385ef00c6129c2be8515091a292428b8a4d0f0e291c2e48b8b0f4a1ba42d48a510d5a17ec7208f8312be04442de861b0a420f5c20782bb008204a27c1c57d0f4a03a405091151aae289c12382fd03b51c1e283913e8afb293c8a48a4509c601ac2be870708e63e0c525849102a229244af83d3014203a472290b91b220fbc080914b8762450606c84b6a25b132c0824f838a0e15f43d285a5093a452452284e322821c1c239849102a244b4524895f0cea142c1e980a101d23e0a8a4c57d09321c1a8a3c6830d4d451601e8076a28719c41df8c8aa2831444383513f81be19b425751378b52167c1e5512d8f4a44dc35380eb2259440e0879102a27b013c03b47fd81421ff22bec1510af944ee1c491398d6e1b7a7a0c81701d6133a51bc6670d4515f62be8a4f0e0e1444526895f146e29242458a470bde17247a0445f822e1adc22f4f41948e2914271806b1796324c7a08a4b1f5201dc1ee805109ba1a0c33f8a2714a21ab48624f41894e0ecc8908f84946f03a42be8a4509c601ac52787070a2211cc1e980a11c8a44e485c8d9107e63fdc082457d82a21e942d48707091a29242498a47149e142452685c90bde14444af80e9014244e435386a1226e0bf4525849f0cde19c451b81170af93cee35b886e946f289c5278a3706ae09fc13683451e7521be36f86dd06b217d409d845910db1eac396457d944e29244af80a110da21bc6c089cf015e007404680f90afa140c26e8f4107ae09b47e78a36939f015c4e751398d0619fc5138a510d5a) (ReplayFast.packedGroup 6 0x1c9e07581030e4e1c6c279905920a54a4e7978e010a223c6a948c10f06ba3ffa947cdfd0a223c5a7accf591c294a169428e20a51b03840718026a517172436152899be64a1e78185111df14a167bb85111ec93bd677785111de93d667ac85111ea94a0e2e685d115d54a0621a8f0ca4ff3d142888f4c8ff31e843fc527d86fe1adc93dc11706aa468293cc115025949de0fc8523204d49d61d684a109b9363600e84a51b1949ce2e68634a4e349c479286471e5549c632586491e3d49be68884a91951108608a8421012549b60b1815f05c149ae26984a305060b82780cef71e0212a46d4500586ba4012934c5590575499e40a876b0625127624e85050e0545560879154a4bf20944138026a43b0df46c551ff891a14528f0c5c90ba225a2256c505095940161ad835f12fd3bce11090049c833bcc72051bd8cda46f28e1c50923853e0e2708f82a22b03b488a43ed89be0fb28ecc363243939d61008e748edb16ec8ff42bf85460afa188c56306211c1e3569056870f03d41c3416b89c21c1a0aac15502d50ee601983b88dc317ec8ec86d28d130c4c3b6876b18de205492f468588de11b41ee91e08c031a2434290750c021b82233c08d08cd200620b8800900f105c2848806a4cb0d048e14edf9dbe3c5c0ff8f649fe319b47f85263a01e2cea92bc6bd0a053e2e1d583af089d30467c48f150c463e2a3efcc1124ae1f7c72781af1859498625083ad0d26137292fc10f24bb0dac368925b899a04da92cc1651cb2087c8f943298652140a92bcc11189239a40ce8eaca32b0eac1d69194a4ab03e426e48e391b60ecc47152538dce29422bed1fb0bd216dc36e44af8a0e15f4257510d890a4432928c5f50b0a1932927c18306ee0b8a188c4b307990c3e18884f3061d292e2cb8a4aa2e31ba433f913f0dc645c436f46cb84be4932361c6c309ce1b2a926c5cb0c69492e11d81d4a4931cc440e86d2a48f28144a6836d13bd491630386030a791f6e0ab87daa487014c03a52419bae162291fc6450d4948f611e8336a477043c86052398ab6073c01d8176a45b0724916523786be2612911c1ef03da48dc911819480f3102403c52378a5e0644013523580a6013c1275233932e0ecc4c85231a4322672917c36b14f148b62bb922b80a60652914c5af0ba9440e33d9102a44f189c134522586ca0d8c1af896ea447006c29e522186d6281290fc35f12b148761b683691301486e025920aa4330d9c56352178572406a043c08703c948562d981e4a427189c2b5858aa4230c941c5520f809a482a906c36513ed482e2b78180a41318748fd52078bbe14f2902c04d240715b40c05201809e02ba2e9c5d303c90afe14d829f1d1d0af615f84cd057947fe2b082270be140162a691fd200a17528fec0311f493cce81083cb007a077273ac08503c936c673a8db1054a39ba73ac28f051a36521bcc0ad06f136de6db8dbf1cfa0a4c7994db7a3fa36dc14f8e74a3fb0a1c1448d9aa3f716d42f451f99b9a3a4c14f8f54a3ef101c2ac803d079947d62aa855d0d41033e0678089004d398e6818e6304423bf27a9c59f0d4939067aa8eef0c5a3d4a71fce411bfe18b471f4c13844e020a608cc13036206940de8c109827304c0db819f184947ae8fa91f71e05304e8f58c12a3ef39b410e8d12a3eb47d474882131a6147d6108821719b5335e66b8e8b1a52084c77d4cd7a3ea342c1088cd6a3eb087410b8e68a3df00e403d4e5fa3de397c67e821d1db947be8f7820b040a336a8f7d1ef1d2139668fa8e5919de08246694e59841e39628facd2b1d1a081c76c51f3a3e6082c10e8e5ca3e733dc1028cd8a3e3122c28951ef9a62081c76e51ed9d12349c1098ef89cb3088472c51eb8356391a041c5610105053e0a791dc8f171e2c1db51e982be05740eb51e7807e010c25b4fc38c323f0a8f2c117025947662778454939331e405b8d7081e703bc8ec8faf0222052407180f31391478e0c38582a3c3108401351df81c604c28eec1110259052e3d6812c823303bc0a5814901e604628edc9d70dc547660888128a3af1abc3625187890a461a8eac25f1bf9381e83a860f8dbe183c3704dd78f861cea6c5c11b02910b262a38fa5059206026c3cd8b1b0e0a4c1478dd89b17362c70382a51bad40b61a2902ca3a70a4416040ef81de3eba8e8c1110255473e0f58230a39b105c22c51bd81be46f28e5c1eb065d47262fd86d4a22303cc888508580d603fa6dac481082e0f4c84243a5851a36d21b8c3710749471e3c683ee93b3142c4ec51c58b921b1a8e1c5c90d5e1b1a8e0c11b015a05228dfc0630819460e06f91829b1b044c21285029b0f36341468d8689eb13d440651bd8a0e3faa393c0ed0e4e402a705c3d31c153fc67f884aea3771ad4372519f895e467c15751b989c2141c33687070f6a202483251b78ba21b1a7fcd19f1ff146d68da91b9236e3b0410e8ce8a37307f4109821119dd46de10282071a0546d68da8e63199e082c72a51b5a36a333410b8e58a36b08040ff8cd2a367033407c4ecd9e0234441058ecca1b7002c86d51b1807e46be2b29026a35b003400e80e4a35703a439390c0a353010415d4e0b80d6382a8d3c505095d15ce2ba857309b94696235824908d13d0e0ac81fd02d537867a191a51bc23cfa8d2c291052a3a427a1ce9f1e863dea8d1c0eb0205)) (q (ReplayFast.packedGroup 6 0x4fbe17a82ed15254636279918d0ef14fb63049252a7d71694353481190221dda9f4cfe720b21b4c36a84f324b54f9e32e93e58aca19ca9f1c2e70d494f86356834b207f0ba481f53df85fa1a929e3c2fd278d4f76118835104554f261a793c899a7086c66953db8cda4d8a9ecc0d125b5282e0358a0aa7af157433953d58d820a7436350618a4e14d41d79060a7a71ab4363507da0fa04126b2c5f508a9328e65180bd1ac94f4625284a305014f3e01d91aea72b0d349ca53cd8daa132437053c180d24f029e5c67b1f714f262e586c6a78f1a0c2d286a4a78b168c20953c38d3207729e0c2f1020943fe84e8fe7014204ec09c84cb21fd4efe074813aa77b174421e5179894245e29ddc20b1d9d4ee60508ae086870d0c562446d883211b29a5c11726954ede133825b1461291e12d834d073d13be84e8fe709e613bc5234a45814229129dac1eb04654ece27f844ea763135c03053af8f0a1f529d6c0a1144d4bfe12f92fea4e7097c93953ab8b964ea612f8638a74f179c11a8567089d43b6876812e98ab007462a53a5860e3b12244c419091243a29d1c06b018d4e860358b34a0f314f47e79078a73f0284523539d81be2b9a986d30d08954e6e1ed84dc9b6b161431947a9890236d42fd841707a61ea43d284eb099d4e6608788aaa723060c0e942bb8abe0aea90cd22f24322a5270bd3911c2d4e5e03181da862301041884189831201829cac25d07354e4e1108dfca723380c1c98e24a71f0d241cc47758eea1d0a906c35d24194aee1bb92baa71b03b41b0813aa44b0d94912538b86ba0d9456953898cce418a9c3c1a324354e160b18161065d4e0e01f92bca7030b14129537f87a611d41f7537d8abe157464547af8f5e1cc409a537b8abe17aa9bcd1930d8d4dde29585eaa1db13fc87687aca6eb13fc09653738a6e17aa9b8c7b702d53ef60748fbd02694d8e1a793629fe3141c7f8473d80b61cf29b7c36101da3ffa9b6cfe9018d4b5e2e492d6a6d7099c1cd5369a54e18e29b3c34d04b60e6a9b2d095073d41861d585eb089d0f161e29060a6c7172c3615361886e4c64360535f878241867d491e7008904de83081369c8b11d4722530587761fac85793049feb0dfc7fa4f5b86821abc7ad86c4a6bb122c28a535b83a238ca982d19b260a4a328a7d14f0eed4d6607491bca6af036485353558a121b1c2778436a6a707ac117426384c60e7a9a8c26107392d3699e8b4ca45f0db4917534f867a0e5a99cc41726714d361aa812a8b8b17142814d679a26313c0588d6690db028420b886ca6970d54097534986ee49ea8dbc509069a46da302c5090c094d1e20b80a126714d1612e9272a657121404a932b26414d0e24685128f471e043d1532da0424cb41e5486d827621b499c50118d160e140a04fdf84ce40422e2c6b71fbe0cd4212c5c508494d06133839ea67f2f9c09d533d8142105c284850f021e0d74357813909821ca42628702a67702840624c2b9f923d3c04c8c2aa67311e422b51578906105c8ab533786c24c4299ac3d5091a1032999c0af0495017e1d6805ea66309741a4839ea65f1dec94b532d8abe08b2995c0c50e331c643d14d7b8e22031a6accd7b0a223562994c7b1234d4c9e04a8d48a64b17d4234532384ce2882375c77b073905063758140a643121404a85cd08794c7e37584910a2513062878417014211e494f813509824c763818728a6371bac4e653198762199c6454ff181be3fc298bc68b070a1b8a98ac6ad0d5e2b1a989c2671ffd127620b849ca62314241a685d10732272c427c77909e6213a987c0a1026a21b48e6530d89fe04ba985c3df0b054c2608a8502a60f1404097530590264bba742cf4b054a3a126d8cdb11cf63cc41498dbca60715fc0ca52dd8a424b7292bc5390a6a0ebc92b4a4980862922980c1092181427e84f80c6a5ff173431c52fd812a03123b3c76706da0b0297dc03f25814be60688282a5ef0f7424d5109a0c6442425b52f5880a3ea41e552f38b9a097c978c0951a194bbe1ec8fdaa5db16ec0fc52eb82ba05841154441851a3a1221dc43b09ca110279bc28f1e6d3b8e776828f1dc54ba6971855f0a061aec2f450fd880643f2973c0b302690b7e06882dea5cb045c35b8334a5c7157c2dc85e8a5c317247ac52df8b7617a296ec52b0bd14b6e01f80e4a5b31afc7cc52d78ba229d296ac65b0d794b4e0c281d6a5a3013c03a52cf830603c616d82e301e20a0a966c18d05c54b2e0749160a5931abc3568aec85af0b6416b84dca58f1a2c37152c58306092a961c5250a6617a28aac50f22a94b062b090268e4f0db439352bf8ba20d3c361418b8316076a95ec565062d275639589d4a57707ac12852b983d6093295bcb370f722b4295ac06b153518063008140a567177429e52b18ba2025421e52af9146229401352ad8abe46a28ddd1fb237617a27efc6b71fbe0cd2506c06b14194aae08b92a986aa04b2953c7f50ef94a960749072a44b0d841ae8a86a00b4894802898ea5470d0484652a1872e422c36150118a120d049328f5ba1160e6a7a7c48d2021386670c85111eb52fbe5f7813a9c2338442888f4e8fd3098412d807e8f7f1efc3f4529f882e028409a886d08ad4a769478f2aa4ff3bd46f84e0fa4fe383a94dd08b073d4a6619e908ca52f0d2412d839ea52b0d944e584f32081) (q (ReplayFast.packedGroup 6 0x544452897b0cea19fc0749295156d22967fd8a91114652044f3834b05ce2aaca3f8a8302a225ec07491bd155e3eac55b836528262a643bb8a311fce4fa41aa81eb114a04ec2fa81c10132093a452c3650eee1de47f3900f218213a40f593d30b8e08b2451caab28fe2a0c7fd8a91114622941a582f502a225ec07491bd155e4cfc5188a99156e0dfc8b84a99955605444bd80e91ff62a44523877b1b221cbc54c8779201e228c3569295236e12f45518493237d4cfe555815112f603a47fd8a9105ea0d2ca3f8a8306aa49f47078ab71dda02ec1b29311a67e504a954c2f502092aaea3f8a83022e4aa4a41931128fe2a0c7fd8a911146229455583591b7a039c079941f155d2aae3568a31069a4edc1cd87790efa403c38a91b715464d743c38aab153211f490e809927454c46a3f8a831ff62a444bd9311255628c49db834d20d2145455b847309160d949f98aaaa62325ec5518ffb15220d2c8348ab706ca51fc54180e905ea504c98892950ef628c425e8d9126ae4d32a40cffb15220d2ca4046eb9b221baaa40cffb1522098417c8069073e1de43bd85911b2203fc06c948102d62abaa40c1971ff62a4413082f928fe2a0c25b83010df63984776816706aa28c2a3fd47f12f60544a409483a0d22adaa40cffb15220d04a3f897b0eff0bd40a881110d5e0d7c1cc90410ef6133425e8d91203a040a38bc7170efd51fe7fd922515213f2e24482491f9551f62ac86a086a714842b886730d41053e1a9814ea8f702546625479a6ea113aa3bc16302be0b6aa1bc56f0b6650da812d025030151d61b280e910d951ce64a8f9b07d23e1a1c4c5550bd105361c480ad0dca13f4280847109b20532a38c767051e4a52a2bcb690b761dcc0fc45d38b62515c04285d2a8df0cf41a5898ca8db128c141438782220e1a9ded2bf012a433c9de546b8c461b0a36dc6db049d51a61328b00a8cf1fa4054825784ae097c500534d822e4d32a32ccb901622fe2a31c5092561403680680968113022408880aea8c351846ea4e55841e39529bbc52126ed51866f382071971517e1ff805507c14b660af8161049d3a1627191a293a30d144e84d95a5b23e723f3cd950fce3a12737c2a71cdd517614884409e633cc414582a11ce13cc673d82951e61516e23f940aa75f1904929458da75e1632a2cc31d0505515e2a6822123f951562fd847f0d5a44343f79453a13a4164875945189921b3aa27c5d10b9229ba344c6b1021e0dac344526784da499c85a53cf830645ac9e781daa89b1244889544b8cfe3eae3748faaa893445c29e446d891611b2a23c15120955116376944382a2145a929c7fb0d66494aa20c38522e1098e1798262a20312f4880543f81ea36f2a1ec2f5073950ee06680e49e7b0d949f490ba8bc3178429e4e8f9f52442273bc5550d511b8e33f86e2941701a450540878b62021a3e6c5770f9a065402e84dc9b7339dc79e943b054e0a346dc4e77a87a39dc74782971ce139de14782a91ced50f66c98d9705223672a1dcf3d1b660a546e44f3d85560a941498f3ca3e702d465c4e599cb247cc111820d199950e631192288e9b1d0c3a694378302000c0f251a385de468aa1ac0ed02751cbe271872ea1ef43dc256543381be43dc0b5518d89d246323b3c67b0ecd06be0ce81af1d5d39e6a1994351b3e0a3c73c5435854a0a346dd54339d22372c1498f3e8f0b31e41f48f60806f00dc39a878502aa17341da4f9f8c4e18b47cf54318bf65082641cc8320c550be0f09029203550b61a8823120113c76a168f250c4a3c72a16c6290c4e3e3aa15c65d04fd50a608780ed06ce04f290bc5450fb60ed43c2873e99a7054c57b421f843e334a7a5c4bf09960fca79ac1a1242d11062208e771e7a0a6479a444188823a3c1438f4a88830a142205427822245e2a12c4cd1021508e341924f85fa493aa10d09d20b21eca7dbc3650d5a1b4c7db90c0a83f0bd48de541d8b7616dc19a541b896e19caa0cc03b02f145660d891fc9d1b014c0e1807a9cff398473f81a51c91398e0888148843f087c7318211042634aa731c21f1a1a0874731421f843e088410a8d0299a73a346698ccf0446398a669c21919a53a367358cd9042e3a322bfc57f22b1446e922864c9fcb42747f3939e9b83127c25186728f67116c22c84c922351b5e36b86d1102e206c2678c6f09da04f236bc4f309d63f9409e445d827604e426584cd09e213cc22e87b30dad36f60a88fae874f089c96042ff85fe0e9a6cacdbd1b820a9c6ca541786c650565d487068fa30d6c3e8541386960d9483d54118b3a165483a540fa81e0dac1ae8b0ca81f2afc1b28ae2a81b2b1c2fd8ac2a81742747f393ac944f02847f3909d21fe0d6437185f5144d4a6633883c2a44b0bd494c5005a44a4012233c4ff08cd293e3438a4ea5c7111c97144ad89be12b2753d0911d4d488e0af922284eb0ddc13a414ba3be052a721c47d1c85079e0ac81e6a4cb1424932537ba6f6112aa04c06b22fd45be2ae916ea80f1abc36451bf8776466c3f590af01b2038402f91bf0201501626486d6a8071974339540185ee42929ffd07d20c94ff62748b3aa4bb043c82c8fe70d6249729fdc3650bf64fa29e5c0ed279548f691e83328f5f02843d78458a7f3097c05453f785e60e7a9fac64b0c8a11429f9c39b21fe1dda9f8c3d70815) (ReplayFast.packedGroup 6 0x3fec46f86ad1142246c485c4e106963fc2450c6ad1ff6237c1d58c8b0cce0d2c45086c50d8614242e38f8b121522867fd88df1006203c82c87810e0e228434194ad282620f289dc37b2276526aa59c117071552c608d9178a833073ca0c54af8d0652b607a9274a95713e426e4ced99a233b41048d20a5670d745764d4381d2350a3a5c5e3256507a61b7874b03d152a68279038a94f1ba4350480787a60ecc40354a583964af273ac5b11ce9528e0598d70a94302cc5e750b3a57a1a8222bc3d30766105c9bf90b308ad441e883864ca93f17eca294369a16a205c3b283690cf6296aa1ec0eb21f54f1e9538634a69f15b4a1752d985ea45361ce9095a12a1cba87dc06b09c60bbc375c6eb02093efe1338363279a3efa861c0e91f5a0bbc520405f8822104c1de805ea0db323c7d48074a0cf01ac8bd4fab83363bc254cc5111e0929de34182fd27d529ce34185a505fa1a9a535c117025e4a340fa80a50841298e6c8872e94b703ac136906694831c6c3974a33876641b24b5d0c31ff60544054896b01d228cc53986ed1c5e27348898a6314b611cc24884e300d629ac5c390fb1d620b9c2c28d8f14ed28ce8618ffb0152099c96c815112d628cc03f82f9269e2a647d5839d278e29da519d0c31ff602a413392d902a225ac074914d05ce0bf49488a3314820d847d594a114ed4b66861815112d63fec05486830cfe28cc53b906f86c63eb4837514da1863fec054826702a225aca4f86a70dd229dc96c914d0eee50f2a4fcffb0152099c2d48a5b090e523617a927ea7d71bb49f553c7a29a1dda85dd25d21753ebe23f8faea1873fec05490c31fb229ca861ca29071a099c861906912d629dc96c914d0eee1c6c1cd833b01d2527c70650c39fb229cc8348a7721864b6654c835f1481430e133861d02a240c4a218a3320d229dc861906f8eee41ba861c6ef14e641649e68a6b229a25ac0a890c2a29b02a49e382f525b1430e056921d229a430a9e3c0a905ea03a49e3948ca79b416484e85fb08fe4f3254cc359153229dca5186ef01520d941b1896b288e28caa51c359153229dc28b944312d60d940a980a8a9433fec05480e925b21cbc52d93c70eee0e741338a73279f1bb44e653c79fce4fa409d85f5013202847e48a6aa5b31c6c6c88fad0ef628cc1ce82670fd229cc17e93c70b4a4f3a861ca41216a28ca822cffb0151295623b85c90d5a4f4c2fd8a2ba8a6200a27ac4f5238511762fd87b301421172514ca2b14523f6452c4a2994563fec054904514a628a44b0906914ba1454239848b1f5e2952514d0691ff602a45158267208a294c52e851514b611cc2458a550bf64b6451c904b21860bbc51452d98d5a0d041af8ba8a187412c90e8a2901320d8ca108fbea08b28ac52d85c90c3a109c2f78ffb01521214133929c94d302b490e4a2b94d23fec5154faf81d202841b287b3027528ae30e87870bde145423991ff0a2e02a41338a2b1f5e297c054851508e629ac8228a33206225ac07480a1027641a43d98a76a08b099c177839d0eee41648348a770bf619ec36a4faf8a2e02a47d790450dd229da822c36306ca28cc818896a9f5f1e1c28b91ff145602a4133861d2185297e2e4929c9457297c3748a630152099c53286ad0bf60d2c79e896317520d641b18faf01ea28aa5d4cba90da529a67fd911d0f0e02a453091ff14d241144b4903125b1411605480e9014241a45398a750d5a0d94a3a813b0992411296cc8a320d229cc9f08a74870703d43418382a2f70bd487b50e585ea4392706c4e31c1945462718e0a9d630f4ca3a4b87814211f41e980e9170e1cba6a1c4e300d643ea2bfc019003e02bc96c45638ac645ea138c2710afd125e28990631916156402090fd0806125c2d54339a2a2350a198c33106713aae34085930d4d39367268eef1d62066473e4e4d9d56399c0d08e4c9d57066c0d68eaaa93f0364098549d8ec23ecaa4dc01b004a03e493a4ff98cda037c0b582ed1ff14d369a6872ea93319fca0886a6a92f3acc0d88ea2a92b0bd4a1951738cfe1b8c8b986dea69f29044b583fd06ba1fa47f38777269d524e27d812c86eb0e141ba8300a92300e40724fd59faa12b2a47c0eb0e5d43de06f90f6a78303ac9e053f385a20b4c9f9514fa29e0e526bdc0a1281635ea7dec10f1f7925ee270897a8ec709b43b1509f80d6427c397548d8e5e296aa45c1fb0b7d51fe2e3947ea01307ec01d9008a913014403a50258ada4092a43c4d70d41521635086831ba719f41404cb79ba632dc0fe8cb29ba7084c1008dd2a90707fc65b548187c601daa3fd47f2902086c1078de6a90337b41008dfca8ff32e46628203196d4fce0c6857e9c3338647af53a38d5e0d049abc4e11fe14d3684a839492f70d74087897a898b0d949f444c3898a130c7dc47b38e62207439687ab014217ec3d944c7902a1ca435884c71ff9459634182fd22c94cfe1b293e91f7d4ac625e8104a313019c8c451ab9f6204a2551caa3095944e688884dca1330d9492e8e45868242ea5f3c10f068204da55bc3d308fa116a55ac41725612abe33f9098955719fc37392530d412a8e3d8909d1c892a66374867f22712a4684a80fe8e4b0ec43924a838916112a518c5a908211c9639280fe93cf0e545f383fc92f70bd4452c0df2355228e55a88a305ce2aac7fd8a910696))))) (q (q (q (ReplayFast.packedGroup 6 0x8546664bbfa0422ef69c18c8a895f13842574b63886a2ef255ac431177d276e24f8502903f137c4ed446589a2119428147e7873a2d8c36942bf8fce2ad415f8d9705423722220c81f1e621102613c48315ed207ea2e881e956b1f9c15f8299053a3672195c5b30655293e2d980850657486c81481e486530cac1944a45a4de341a49accb728c109fe17e827e924f0f1c8a4947c924b01ac64943b787d20eda48dc5410ad605ec869858a8aa700bc90b40378aa600da421c509108514be271852e9153084c8ac4021894a22a200fc021003d079e10781e6810f080c04346f7844e1bda48bc67f294d23f601d8e8c88cf13dc233442580765292048c091084923be16e8ea68f5314343d448e388fe2912469c25f265522ee23c929e9167121493948ad890a4bfa3b3c0ed0ecd22a626a926a803f007c8b341e78b62079a449c50722e922361b2922e91131a042cb86a68bb3063c171453f8d72293a1dcc545086a0ee4316853f0bb106fe2a68fa4837b085410d8cb2834306840de81bf037606e461641bd8342309c75181bd1d6506860d08889034606946314889834230fc0d58ef0834306840d481a7189106d60da88891cfe06840d48e68836b2234a4b81ad036a3ab2446ce491c8e06ec72748898332067c7d541478a0613540a34859852e0a4c74a484d8a66148c339484388f22ad241ece3f107320e431186271c7920e66fe861f1bf520a61f183e082e705cc26d9070829b18640a6452f88fa382a250c4a124ad130e807905e85bb3fec42c888d05ba20a441e85350986512c297861b109a212c423882d0bf611fc133945510720d2c830835525563de42888f668987130c41a917910721bb441683ab0026006c28b8077109601ac64283b3108612dc093885f869631e242cc85910be22247fd944b11dd22263668859111a20f429a80210a5e006c7fd88890dda239c30d85fb015e028423f8d5891133fec2898473112620f442c80a10036223401080af075622248bc84c311ae238c6bb489390b2223441e83ab0042006c25b80d9015e028444484c322a2235a444c6cd107a14d429788e70c3617ec6c1485f90b20b747fd88ac90b30b7441e88891126217c46988592022232242cc6e90d06028423f8267144e1c44063806900d621648b288b290bf224c444888d107a14d401085270036217c30e944b015e028423f8945115224642f485c91af236042888d569153004c00d88a90926241403b806b17be14445f448a987560ebc225485f91760dec4a084c314ee241442f82f9170d224e41e8893115224f42619179122e3ac447e48a986ca222448d80e7107a028498848998eee504a449cfaf1079222616e883d00260094010801b124a222444992af28963ebc454445d88fe1172449c893219222a2449d1791132130c7588892924b223416e8925124e2344469836109421c1c40d8c6f24ae042480549278cfe526a492d44b107a24944a282ef1f7e2e1c49e84c311f92496446802500364f8407c949b05de223441e83ab0042006c1a59183126a12dc645868f24c2145c0578127014235a23d9c47f0f65229e04a8d40911b054444682dd114e249483488d3124e251417780eb29621aac1a58267073e1de43bd900f1b221cbc4828787123214248e24925914e22eca2148a78d9a52bc41e85350a5e249430e861b296a3efc45354b584ce004c00d9455296a1e1c03b85fb181601ac7df8892a96b22647dfc2ef1f7d2496366838d1fb252d2446cffb288a52bc16e883d115a2234473847f02a223ac49286ab0d6e23bca4485fb10321fd436592ab015152d64518941127a4f8447354ad85ea03faa44c5fb0cf61b3a856c5872159396e76a8ec50422396a8a7c35d021e02848a754278d620d7c2fd8ba889eb1abc285841709e93b8674d8d49040e3b82a02c09902894b2e76e8f0304063dda92fc4b72362322a92cc10f01d24a7a8cac06b11f944ee05086b108fe116a7f8c4e3281139be08792ca9cb3496472c481f8882207c7378f30903f110414e8f3085bb0b747f88ffb0606207c4164ff185ba20f47f88ffb11d6043c3578509098303a42604ff1821e04cc16e883d0026008400d80a1015e44ec8bc8ffb11ce23ac074847f0d5e458422d88ef0dd22fec03b8ff0a2773fec46d4ff191ae01ac5f4445b8e62207439687ab0bf60daca02845a91771ba43768940903f128408894430dd2495a29cc35f1f15130e24c919485bb22ec89d85391fe20d04357903f24be128489d8303117620f492b81090a723fc41a086af0a16004c00d82dd082e142452a84c3108e1bb453b8fd9103e01d409193a380d231e2261c35f098e130c38142dd894244ec18188bb107a495c29c8ff106820eac29a852f2746489441c884322f212dc30d88470242049416e525f80260094010801b2936497c33a92a4a2f31bb47174ff1a44a213229cc53911760c0c29a8ff0a27722ec18185350a7248944258ff18d7a509a1c1c2fd07053e2e35885fb0da5249ea5788a89177489433f88a11176526c1a083ab0026008400d86e924ea144c83480e7015e11cc17a941f108612dc0938d311c1e35c417e9489016231e246fc3850bea4b1a45dc8a1244a212a450c6e9288520f645089270dd219fc89d88bb1ff6237ca21883c924b045c8bc48a19142249241ed2251079246e34192749143) (ReplayFast.packedGroup 6 0x42963338736a113179c90343ed87a611d41f650719ebe0e447a64ab7956e42ac7a3506189164362829c2ef26ca468a814c55f0825402e6f18dfb03562fe230ac61905ba18523f6d07514a112fe13687ed233e1d6425f84bd29393f6635a8a4a9b77061c83a447b88f636ea7d5c2ef0e3e468a7a8c2e7073d3d1e035847d018d3cc607492949de30d8ca1e4ee38c9e14443264edb9c223d4276cc6b1175136266c48daf0a2236b276bc4cd0e5d39163bd84cd217d1fe645987f92641372e23b91cc97cf200c9e94b9da89e17345ac457d8cfe47d42be4b4585ee435a5a1c6a90cfa19ca5a0c5fb1af52ce63f793a8963b189477d4aff84d61a22151cf4d1b9635dc1518fc11ef50c4e1ad833d04da0e5c5ce831295ab13f422545e18bb61782550c47105b926b62ef81ef046124362f2864c86f30364706437386d6043c358890c829f0de44d68151029e0de445089ac829f0de44d68b45163a2bfc1b9814f15420da456a4b1d96862d1476b8e44942b3c4c1f48c4e921f099c701490d868a499a1bcc3791ff62bfa1bcc90f121a28545a086ed06f22d1433f8513275e3d1c59c4379968628545a086ed139a2c7486183791541285676c8b450dd22854550837b15aa0d745a180e90dd20dec56a826717cd3b6676c8aa127c22d0a76cc379168528561778a1516822ce6373931f16722e1c4e68b1c942b0bbc07682672522512c56a451f85ea272a1bcc37904ce09845a08a77142900ae07483650d5a504c334866b05ea1ddc3bc877b2082272c7f384c5201e364425e8679021604349df93d320fa429c2d780490056147a1bcc37906c60d9476c8aa086f31ab47688aa106f22b5484c8ed9a10226b21bcced906f22ce42fd8b410d5a3b44550834b05ea0e6c820877b099a12f453b8d91214a28521bcced90bea1ab47688aa106f226b4074941305ea1ddc8a68fe7163a4efc04c8fc89c8b1ab47ec85151c8a2ce48ff8b1d1db63b445509031135a03a496c4edb86be0d8c1b28ad515420de44d64ed98d5a0d2c5d44e4588a6391424d4ed79fb2099c5a04ed1a0ae0bbc85e4ecf84c20be4034839b20821dec26684bd217d391628a878708e612645a082671f5e3efc4d68aa1209603d456a915b06be3912766c843219e46da764c23504564df496f432981220ca22c0d1e70b013a06356867b01da0db48298815102e403c3b286c10d8e4f548e94e5b8bf61ab428485c9082e514c3cc880326c1377e1b58f8a9b77138c03790ac9b5302442814bbfa3ce2efc95e9062834306d40d0803b06a133b617a82ed13bd083e1078ed119da081c74042059cb636ec1028da89b77377c7444d779b760a146bb4dbb9e7e0a6c6dd4ccd999a3c0c9dd8d129cd73b1c685820b1df5395e10082171dad33366668edd042e33f26efce5b03fe399a6d4ced503fa3be26d3c3ad075e11a416e4da583a2193267dd24b0c99207e282881e8a17182c16e9244893b142c24e4cf79d9a33dc69782011db533de10b81ff19f533be67b8cef1b4d33de7718cef99de0a6c1448ee499df36a41428da4999b08040ff8d3098c7318c6778cf70402333267bccef1db2085c67b4cef8432086c1018cee84f309e41724119814e04620dece57037a377c1098cc49caf37549c98cb8844330b41104e55807648e48d786a8999f39ac73642219cae333c1108e54999f333c1048ce89cd73b3c1038d129c7b030c05b8ca29c6b38f471883e51c69253e08b83348c6b01ac4a745518fde18d2197c32f0aa20cd272bcc2d1cd63b241038d0c841f33b410782211cad3b0626985bd10093ace64590df20c53a9e27190b91b2244b41f74ea38c3e48a2746c54b00660ed273fcdf9180a02f46604e698142264272ec547036e3e92727cdc10d4137b6a3f8cc51bda081c6ef4e4b8d5a4452724c2cd09b9381e16e8e070c35391e2b082290a3138fe35986b50c2a476a705c2bf25f21102186cf5f061a3cfa6e4c15f02c20932186c30d1db92e969c18ba497332e646144d9d9b0619c43504d838ab2155c64547bb8a8216bc3dd85889af319fc89f85570d4d35de1448dca97332e6475b4d698ce2418a683c35d06c22a125d2c6fb0aca506a5d1c03f02f12e861309322973f4dec2f74b9d8ed21dda5ccc1b71c952e5e252946c85e70bcc8444b63a4b6443a217c42f16c62f0a5cac40522412e362a586230b5e10d42ea4ab5834a4812217c42f15692dfe2b58543037617ca5b6c56f20352d860dd922685570aac5c68b6128320aac5c68b6100762e5c27b84a3093e12945d08b9d173e2db46ab8ba51ad2341c0e58b7f06a212a45d1844f086a28540d28297172a2e6416282809ad30aac5c68d5709a61a926abc4a3093e4f925d3c03b039601d25cec49f05562e3480f8b61080a29245ce84f7089a08a42df4b6196da355c5b04b9d972e0aac5c68b6d174e2e7405e8b609ab307340bc4d57817a2e5a5cec03b093e129407242bb807a0aea5cdc3e300f92e162aa86470b550aae5cd82ab16fe0a9c5c28b9c9a0f127c25294908aa70fa42a94b9b97362e925d3c4fb025d2e6e6838b9b0d362e9a683c299053e2e745bf8b85824e2e123bac56f241e1dd42ff4ccd83fe34aa65bc0bf1895318e6318cb719d208346814cb78446083c7604c639a1a3b241058efc985b30b4109821b04023972616cc2d19b207f467b4c2d8406)) (q (ReplayFast.packedGroup 6 0xb9c52886a70d663f62122d3430a260b74239820311d22b14585867f01d2043c20b80a110de1ebca088f710c4e3c0a101c5c90afa3dda0efcbb916062c0455e86af03be0d641b38a8b0d164b1c36f861915fa11fc0508f6b1ae2126c4e78241015e315418641df81d2043c7af923b0e521cac3b58d9103be3fc457841df96024d0c57e80a11ae209247818f7903be189c2d48f70810f4e7c78182032566099c78180871eee080c9598d31177209144ce8265017a02cc8ec894d18f235c44b89165227a00f47d492331ec109169dd940d262a142436388031fce0914563810f01d24b9a122c88d01d202cc341813523ea04248284203810e3c0c7af838b0406091418a89c5138626bc13092c9098e2554401880d22ca41643ca851305fa1a0c4d286d108e61a9c271806b0e050c5618a8b4916be2bb491d92c90a124de218acf7717720c549128aeb098e1a0c40191f51fce4c048284315a44a2b5a122cb01162e2b0c4cc8be71629080e7af838b010e3ddc781820304ce3c0c698838b0bde099405e80b3129a31e46b8823d009e4594115816d00ed080e78182671a62080c1228b05158e2c649d4923a848b091418a84290f1a200c2638af9158a0bf4341848109c64a9403586a70e07132489844c78a124f4a214cfe701664efa18acb03157a497495288030cea1b0c17e8a36848b01f405e8c7884072edc9a1916503be080c122841722aa2c62122c45d040709944fe41dfa8d227ea043cf03010e4acc70482670373264c2e4899a810f171c7818f5f0716021c12281b91332270c4d789a504c24784035820312a906e65db8bbb085206e45a48b5f15da423491d82e70e521a0c351900f0cce18120dcc5c71e0606e40ef8ad7159e4a0c0358a3f040731e434182fd0d4e073c11a41df8b8e3c0c087925d0d62131c3bb88030ed60e6418a82e703be080c118896b14c24a943028675146d06e64f9807d24ba31e43bb839903722832214cb01162e2b0c57b8b15184e142427192a52476043c92e86b100d61324394878d07de10a438142459e063d7c043838b048a26641308935a2ca2552122c51308e64d0c2e38f03176e09148b2946713e624d41308a22926b1ac449a49f384c227ca49ac10f098e1dac18a81df046109165808b1715862c54584810f0d62142420b8934810f0e2c15a86231ef20924122823f1ae23aec76e804d010e1d243a0826502f901be037927326460d7c0348958a64701ac4c1406fa4e64834037938aa46f48dc4d951558a124c54363880322aa4c8c56352b3a7c64f2c9598b16a81b4ef458c53f180d6267a704d3bb0b924ef47048b18a7774eec582835d15b54f8e4cc89c506be262a9e5c36506d62b0a9dec36b06ca2b129ddc36506d62af29d4d19323854e7e0a98e2497cf142492e8be6a63b043c98e4ba7809e2e9a9cdc23d1ebd408e8119214a04b150481253938b9617445a4537b938611fc4dc53619916112428a476f8a4a1dba995c5c30d7948ce9198992893b1ac424e88151bbd4c8e5618abf24de11dca294dd9a4ba200a3d3c50d0e061e9c40a945108a924d628787030e521e9c9cf4321842637620dec49f03f624d40de83211ca74df426f4d5b8d5a4d5a346c1a31ca509660b382591ab517b60fd85ec8bb31a342ec4d178b9a352266cccd9052a345a988d3110b9617345815311962a174458045ed843e46d49be85eca5ff17446a452af86da4f2a955cfd30499360e7598d830d49372e2fd8dcaa53f1ecc2fd916111c613343d58819226549ce035806913f132360348a04838f306c0e38c8ca4df503455f5259a4b232ea0f9cfcf03e5396e23b8e5aa4d7118c1254e7b9dda084c73d5267988202c46b052618476088292fc2011979496e8ae8234a44f17d49f44f818b8e41827bed2270e5938a67c08f7d0a2238a292cc5111a3907ce0f98334a4af026490e524b8a221f2248dc61f123529562848a549d470d2c4b546859b4e1a1272ec5411d45174e10485d2876f15141db402d805a3972746c4351d1935e63748d789153151c454401f802a007a3b1c3670ec5491628493bc8daf143436b445b8d62116a452c4e111492abe3738aae8773086c1dc522f88f24962263c36b098d350e23e8d42a33b4674a3280b7294148a670489c6a44f1eac23a4be981662fa290bc0690f91481e94392850c5a3dc2902c5bf24bd476e1e78c8aa3a71ddc17a934088c3118426e4475882e11d271fc26721752a861d683af1541183e71f860ea39b0d7409b512787761142716d319251538269128aee86633f3c198853c9bb738b46ed82951c11147e074851e88eb11d489351c5a7c2228a8d1c38b200a3d7a8d0c36115712e765ce944f12d53b461b18ed0a0db127c836414d8cfe0532824c4872091467e034806b142229dc54e51758b523d3c5aa44b597f6124c1dd84b50cde1a649f8915aa2cf199c35040d581aa16f28adc49f253245667e79448a22f1a044028fcf222d454684186bb1f9e20149cd5097a0820e6426684bd212d452624f937d20a144b623582dc9f570d6c7d544dfa09e17aa22bc4df08ea115a88dc5f51e79437e11e8f5ca1770d9485d50d78e96446a869c6810cfa1d2a867c66727c515ee2bd8fd2a17f3c342888f128aa311fc2fd93cd0aa142f62459104a15b1de49a050ab8a2231e208dc11b06fa4682330c66109b9) (q (ReplayFast.packedGroup 6 0x9a46b88edd06c64e6a0e4c1e71e0608b410141bf82a650640f341b1881210c20d6c5b1232e1d320a9cf0305f63ddc7818e91010e109c698823502a63aec0d68f710c5a06c477985af0b623de411d8edc82a700c478182150a9a021c2138199037e1ccc39d90170e0a39d40a941ad83ce10247488f03042a014c91681c900fe06b47a682c523de39e20a9c0b32872054a1d1cf0320e20e8c05445f388064082218c64108610b4e16984dc8ba73c0c17dcd3101823daa116c3e3045a152c746821b05f603041da80b30fc63dac0428d710ba63b720a9cf7902a63b721dac033201a0ed22e9c40904823dc472e8f788b8b07ec960459ba27a35c22c7ce9102aa22a40d681991ee23d3475d922d058a1a746f044318ae2073c8654371832e01f2194c1fb0bdd0c565298b1f0b962c8217fc5e9071240a2116c431086a3dac101c4051ec1078e0cf8f7082a709046b84087810e054c0f189cd00fa079e63c8f03017a34c20f1c1e3273e519c78141e3a39e07ac08b8bb920a215841154153810e045c5dc815305fe078c0f380a904064b2c72f904f0459080e17f80a91e0607dc1018f77045a47aa101c21b1a61079e043815303c63c0c0cb811706062ee40f3904f062a3b742f8855f0ac23d847488f4304061cca18ac1171772413c11681171772413c2f8859b0aba46140488503065a3782116c5610be1079e04381531e06273430e819706063ddc0f3822d20e20c0c0cb861d03ce34c478180b31ae202f41208da518f1079e7bb8edd062a3a448108f6103ce34c218ac5d31a6108b65dc832908a61dd2101d0170f9e34c20f1c1eb1dba07ec78189cd032e0c0c28985a51ee21eec7bb863f1ef215ac2d981e30e921d4c2f985470a8a3a448108f6082a7021c101815306e1080e1018197022e0c0c5dc831503f607ac93e8edd1e0638942c788c91eee08b43e390170e9e09a4311862f240e3de47b581c50ae249ac7e9458f83d60c0c4688f031dba07ec0cb85c70f8e08b480b874f04d218b43118f711ef2073c12489c8862b02a42f793111eed080e781820306ee0bf483842039e06045c5dc82031ebe41c412d8315268617142c787bc862b3c0c1018f5f04b641c418a858f1f861ef69db826706c629d22c7c30303d61f12101cf03032e0c0c5dc820307c64d0c1948edd0b523dc43de85ef1eee4b2c2c747bd9dba3c0c0cb830303f623442c7c7c70c5a1d243a9858e84070dfc7818203032e0c5422987bd0bde3ddc3ba92cb276e099c53a8969218629623bac23d047e35c47bc86230ee91ef618181eb0f7a1f163e288d19eee232608b8bb920a205bc11547c59dba07ec2e387c7045a1d240e081cd03961d0475d8f710fb631e23dec1eb022e2ee43dd8f77209e0e24828855d0d511eee2e382308eeb08fc11b8f791d7616bc3ba45c58d6e171217fc15305fd1e16284870380562cec84594128c6b0e642628776885300ec96840878406021a186c7851ee1080e0a88e24810f021c7fd89cd04060ad418686350852144c53b849100fa31e40358069233e281c50489ef254a1324a3a4429939a29dc2144635939a13d653b83bf80fa09fc63c430da022080a13fc0690c69080e13f91a3061a080a13fc9cd1c4a4c7c30482dd0dc60d641df827f0afe494c5558d8f1dc6199c17385c707321ddc3bc8fe7201e1b0c0748ffd277204ea13fc3bf0c121b8c1ac93ed0d6619fc7bc931f05ba1b3430e80e90852065c2d293eb04fe3dc448b857f1dc63cfc2b587bb0cce157483a81870b0613d41e886df957a21b455f44f5a4761ca480786c304da2a4a1dfc6090dc60d6498f83bf09ea25bc4c180eb05de1a2a27ac2dd0c1215fc92984f51b1e25d44cf82e701d61a2e84a839889eb494c5558d8f0cce0b9c1cc87790ef6403c6c88605134e523c4be43bf8c1219fc98f82dd12e2264c4c0882b1322266c21480eb0a122aac9f5866705ce475c1df872e885301f49398c78861b0e2c90c8f5e848b043c8e64203933a0e2c4b891d91ebd021e9cf808683bf49948c983fc810f021c0ef8203048a21144e189af1316211c357830d06b20d6c451860f0d16367448589bc861b3d7c289830d05de1f4407587790ef6403c6c886050e5e199c4d289170b5210249d189548407080c27a842915d513d627a835906ba232446280e90cfe45c430782e71b3a46f457244f589ea144c23982f501d20e643bb877b21fe364456f872f26862b3a27acf5f205a0c32101c4f504061b7c1ac835d1a0e2334468868b258e510413384850c320b9c570839f144e1dda36fcf5f0dbe099c24280e926d61ddc87f8ae126862b441c290fb15091b7e087826701d204da27ac24515ae10a6846835d05de3d7c186c385114509161338f0283bf2edc5dd81df133206e44c9899b13023ddc28484850d5e470c7b58803048a042427a87bd1a622654215848d1ec226442af83cb00d600f463c4245933206e47bb8bb9209e41441c4855d122d077e0ef824515862c54074810f0d5e142428984c11612123457b84e300d60c3491d83590c321b8a186c7290e56403c6c886c5020a199c17387c4848b09141ac830d158a1b8c0748485021e17d430c930f16150c361ac85c9061a3dda18acb2709363daa186c67f23ea46ea122c245040623a457c8ac511d619fc289806b01d248ec24d8c790e5601f46c8872f0c32) (ReplayFast.packedGroup 6 0x99c1cf877b0efa364438a87fd15a201ac39780c71097039ca0247fd84ce0e7c3bd8d910eee41641af86b1216a410426684bd020a420495a46fd95c21ac481f9081155914e67df85390eee4dac1ac835f0df914e682c93cd0a720d6437ed43f1509119e00486ed06762bac3748b5f01971ac481f8049a102228a004c6e90012012406589c705ea0d544b593310efa1fd438a877b1b221ddc84e8fe701d209743978b3708ce14543c391ff08e62d2c5ab80952675119e4a2894306aa25ac08b86ed0a22119c5ab87011e9e2d2c2c288ac88cf03a423f87fd0f920f440348a311449032e1aa896b0dda0cec065851508e6119c17a93310efa1fd437e89b9091647fc2f789b1134e17343ecc06b18111bf62fd934513621e1c6a989a688cf25ac12e80e906ca3ebc09b936b09d213c43bc879b26424b64233848b23fe2c82233cb3d0f0e2ca2065c35512d6045c37685110196212c42482f526621ddc37e87010bde119a380c41921b2112c3b79377173e157c8ac85b50dff134488246fda6f626e42fd8fbf284225f43e480690162255c17e8d1c819725ac12e833b01d20d947d7813726d613a427884f30eee1de481f8fe70f364efc99080cb05ea3072065c0b101722dd4699837706362a948418aac809348a4004804901950ab6156908d06be1ac44d889b9073217eca298776855b2634570836527f640f2065c33b05ea099c1cf82730eee42341af86b1279a41044dc84cd23fe032a024c00906761444091804905ea099c1cf87770efa416438a8273211a0d7c3588539136241043f389b9090a13342fa87c9229a01a44d389570b5230aa139c267073e1ddc7f3898d01d20d947d78f3d277e453457085f501323f2495b404989420cec17a804882d3099c122404984ce0e7c3bb9059009242341af86b10a7241043f389b9099a17d424480cba29a269a024c39f0eee3f9c466898d01d20d9494a8fad1b2e453433a8a8515ce4c1495b40098dda0cec49b893b138603a43748b5f06ca4894575811706aa25ac17a851f1b2e0e6494a84f3021604345ac87770ef21dec25e86770cf619e484b849f1fce13143ad8d91020a036406e93bf20c635a402486670d321a6c26f86fd0e02002437f87d904e60ab40b48167019616242d78f56859f0b3c72448a7a062228a233c9b1070312142e688a682e7044435b838102e6051c2338e629ce3037c858424581d2091272ec0c1187d3896356833b26ad382640193fc9bc32c2c5c38af89baf3f9c04c93be9b67143433d8f410e0d0b4e1b286ad0a3e504c27482d30ef136967828d05017e310a6cbc36505ea037c28f84f3212d363e20b92449adb42045424d61a01e46da6a9c25b205534be284814e979b02ec0608bcc9a0f2e1c5694c9b817e326a655d26103ad327e4cd92a5158931560a88514983b03a41b2839b0ef63644958929497cf0364169d00f19050b4616882d2876f273c402905a805f00bc1db4be3939e1fb2529c29f1e891dd630c82dd02c21dd251fd43b09b9034e069827c8aa733846948bd50aa63492506ca3f141a294a5ddc03b062d2ede1008d26973319bc3504b6d822252ca555c3ad075e44b251fca3f193d294e6b080b51df128fe68180bb1a4d28de00a918e941b03040598d6c940f2e4c5d5821316e127ce6558d25095234ba162c9d7058927be02a8470939f157473b42fb80720bea464c8c917fd08b611687629393136c9d848fd80d62ffa468c56d00060602464ccbd0162354a0d6c62303591f8e0288c1c8f8f00ec95e47c580964092112c55b04490a861508f6884ab0e2c12a47bda02639723ddc2871ce20a246cb4287850e0a7c6d941b78ad606da2a3c56d0a8e16246eb91fc83572e643dd819f035630620dbc547036e490401647bb9d1631c40ce8eb68e9b156c3a64775847e183a3b1d2671a051d3630c82dd02c208fc8b9473b8cde1a8a39cc0eb283d1c3e1d584b686a714b42bc83528e0b03a4a0f45d3a81e26522d8d1110289166e17e91468b1f204c170454d8086113a218c68306010b5604581bf815e06fc16a43cb961e460c58a43b589a613e436e43a381da1d8a17dd0db00e90b162c1916c845b080c5ea80b317c5085609084b6840702dc05e8c9e83cf03a4035907c8393044c07241bf80ae02ba0d6d043270d069617688a282ef0f8c24d415387c60f2a01ac207006200d204bc40900f9021e2e981e7034a054c01d85c502a606940f3803b010e34c42248f6100663c0c21381771ef206c47b88545035a3b740428097076a1c341f1874111fa3aec55a859a835b05dc7bc8d31042a3c0a0bbc153034a15840f3803b010e34c42248f6100663c0c21381ad1dba089c0bb81cb074608f4a5141ad810a408c04b41a582a6021c69884491ec2079c78191eb034a1c34801858e834b06b47bc8153010e47ac69884491ec200cc78184270166025c6b88085034906b60a9808723d63a4469884491ec200cc0f38f03084e163c39987390a921c3c05980971ae2000c0428edd04723aec0cc920a82a73c0c0a982fa834b090476e41539eee06fc7b885411e0618b40a981e7010e109c698821b0392080c7bc88fd1d7606942b681ad1dba085612094a284073ddc04381e702a606fc69881c91e06086c7b8862d084e16bc2b58e5d0fba1c142a490170f821d5447e8ebb034a2ad4a1b8b6d0bfa)))) (q (q (ReplayFast.packedGroup 6 0x1de43bd900f1b224d8c8db86670e06122c9ae8419024e112c83183ab10821c02381c14f20c6036409380ff23fe4fc218ac2670d5a0e6c5d487770ef21dec2fd8fe720b2403c6c8910f099a12f418a870312ca242c4a947038d5a2d8c27493c910ee21d4381431584ce0e6c3bb9059221e12f4266877b1b221de480786ad027626dc411882112160bd418a8967229a4a2c4b084b512c526de13393db12a74d8c18ac66705ea040c83e914d01b201a483189530e6e268a09dc26707361ddc82c910f099212f4266877b21721de48078fe70d5a2ea42fa813b16c60264274846d1f924f4c2e486210c3e40dc18a484786aa045c00486ed0d5a0cec4db8a5906ca211c422896905ea096c1cf8779201e46dc44289ae94b31ab452c8847108a25a448582f504b64d9c4de90410ef21334807914d236e269425a89ae94b3296412d887d10f6354a52cc6ad1e7a0e6c2fa87770ef21dec7f39059201e36448878b63099a12f4274813b27a61b1404c846d1f922a5c0f38a58952f46dc18a82f50e5d26de16e81170d5a2a041b28845136e25a448582f51d9a096c4de839f135e12d43bd89a51b2201ac23e80ff0f920364288812895030b743568a81108a26dc4b4890b05ea3b3412d89bd208226bc25a84cd229a2692540c899145b3f9c82c910f16c61334274813b0142248448e8702910b122c380482585a60cec376800906aa47149f0877f104a47fc9ae85ef104e0d944b9897523c21f62413c26727c21ab41cd8d6d1501209613393e106aa045c19d8511024e22141b28827104a256c38085ef070225d2442d3e10d5a0e6c5d487770ef217d482c900f1b4e443c266888509d2142409b8975104a1c02442d3c919061b143368a2e8eff4f84133877f06ca25dc4ad85fb08fe0bd499892a70d951dfe9f086ad07362ea43bb87790bf63f9c8078977145a430427493c885a700241698ab906761dfc840815126ba47fc19d888506be099ca0a826706be1ab473a8a81952e0bd482084cd229922164428359015a398a442c2671c9229f4a1e8ac88eff42043bf47e78a5614b435e477f8efe1b3408884a102a21f9c383836305d241da3f3c1110d5a29fc442890b05ea099c2fd8a810fce04a407080e306b20462460ca7d14aa29fa169cab9071a0b4c1ab48b988ca261c52a898485a7002419d82d3117247fc9ae88c118560d7c35682f5073241043bc877b099a12f48078d91020a470c9f848c19182260c133902a91830d94356833b05ea147c84b88bd8212407245cc33b117230ac1af86ad05ea0e6482087770ef21dec2669059201e36447c591c313561cbc3c389a091731ab417a8465130e099c52a85fb073e26143bb877b0f0e41646c88983116f3b5c36744658d5a0d94a09851f0eee1de427493fb201e1b1445c88b700550b4e00486cd0d5a0cec0918127117a0b4c1af8c2b12160bd41cc90410eee1de43bd84cd097a41648078d91020a1b4c8e185f50e5e01a423293f112a216a47a74465a0c2122485e846d0bbe268c23292d520c50b4e35682d304ce242c17a8989073e418c3bc8667201e4a2c3618f81130922f628886ad117a0d7c615890b05ea0e6482087770ef21dec26684bd20b2403c6c88f8b2386041441d89b5135601ac8df89a0917b1ab448582f505a626244c3906304ce11fc34d8ef485a71ab4485836505a6147c45e88c1183939d69b5908b24c939269b58d6d8b921de480784c69857099c84c4ab980121bb455c8049a7c2012255cc38d00121bb436686ad06764acc55c8c2b1ada489448582f506d209844de90971146255406c82fd0306418c34c81da9adb0e3436692b31316230c4638d538e0613a428f4c2b871a1b3495986ad1856426448582f5073626f482090970ef2133406c900f229a418c4d286670f0e18144d74c2b871a1b34959898b1186231c17a80e91ffe3076274870295730024376833b0a22049c60e82f5071a1b3495986ad073241043bb87790ef6133425e900f1b222ae492e8893137a041483180c3017a1a6c68e4ab9871a1b3495983990ef636443569041097a262c1698ab8983b0e3436692b30d5a0e6c3bb87790ef641648078d91221e133425e8c1d190613a42848137135e21148df92d91349307655c9099112626f255cc98b21ca2b924a1c36306ca25f23fec47f2861119e1b4804880131bb400484670e2e1ba417a81510a2a11cc1aa896b04ba412c19d839f0ef61df46c8871512862ae4075872f166e1e1c3fe8b4a92871ddc0a8851508e60d544b5825d1276412c90e8099015a50c45948ef1155924ee28a847312d61e1c8ff92570efa1c543bb943125fa2cf238bc35512d6054437482f516be145423992970e2e412c451896b04b63bc45998787168e1ff604a92570189119e00484670dd21ff249bc77720f51ff60a8851508e6099c3fe884b16ae47fc8158b36915b3a9c3bd484b90960bbc49b484b8676099c0a8839f0ef61df46c88715115a1e1c59b8f4710961cba456c33b04ce0e7c3bd8d910eee42743b4876115de0e340a8851508e62d2c456830f126f420455c430f81d60d6c1368fb3057a0c3c25e84c922564f0499c90eb01360caa456c1fb06ad1ff60888151067614e437e91ff0ffa0bbc17c8d6d06be1ac49b587770ef641646c886d1099a22b480e8e0c915b283c1c18a9a8ffb054429c86fd23fe) (ReplayFast.packedGroup 6 0x346e1aa80a904be30da66ccb19133a4d645894c8d960e356c5854c5f9ff6002419d8ab91566384462f80bf1a3531963178c61017a3472446c88d24622a52554caa9163130fe7aa8c65017e348261bcc3f1dea02fc6804c2b985637844cd4c2b86761ab461586ad06764d5c583817315e930ae9ab8996983b266c1b68a9296a3127c729445b97fa01ac646916915f504f6087845b02792b5e56b89931cb6265256bd3bb1cb6503a564cbfd1be202f465d4ab996322a5c5894ab392fe2a5c554d3bd13352a5e98a935692ff265c1b58ac0911b22344bf4a5b88e6097c93f49bb8186347208cc0ef023126de89d87b892ff47644b8496580d62bec94f8af292a7121c0358c60909f172c12e9395026e13a442749318b92403c716893085a742c41cf80d90ef20b4c25b49339352091456946ff883241845cf85b50dfe413a39ccadf21fe262a335c365246d0c6e5a489af24ba2b5a169c3b1126105ce80e852e801319ac0a886e90a2a04440b982d306760c6c1aa8009092604a406c908105ea099c9a087770ef61d846c880ff00d62b4c54e835b14b612f4829400986360d54374817305a6002419d8739110b0bd49a087790b22403c0b58ae92386053a39cc31b06aa1bb4335815100121ba428a8473022205cc169833b2292420439c869b28560bd497087a385ea2a9c61b8ada8e730544645906307620e3617a838d0b9224c4856438d93a62a9c56d826704da37ba18dc6ed071a19ac0a880090dd21454239817305a60d5c82587a309260c6c442866d0e72254c9b147398e7228d2442d04b16622acc17a80eb04ce495c84f431b8cd60544376800905a605cc37487a30636221451482f500d62ff445bc69b1819221617a87688637127c088929909be48140a8838d06ae145423986671916110c4ed8323063636f46c580e70132088451482f504ce427a3d1c151071a0d5c825833b0bde221445b893307c647fc51487a327b6254e9b8880c8f472d4417a88430f464cc2499c5c9126619b40b590cd251524ce3ec8b30916f053c39c8aa6910b17bc0a8838d06ae14542398111093e481445b83e323fe221451448b782a20e341ab904b02220cec09480d9116e254c945880d0e4624cc2e4947a92a704440a8812901b222dc2e480e1240a199c6458eb3076214941408cd912621c7404a8933945228d417a948e92631e6c8079354916f2a9c591826709c6414a44ec49f240a22166f6887d864636a23b4d33121164d8a335c17305a6002437686e90ed219a62888123024e21ec2fcc6e906760bd42fc93410ef21644807816b0fa2418c33386990d361b0c2e38e408bf31ba419d83550e0217de16e82f504ce0e7c3bb87790efa1644807871502d617dc9b1887f12da29b45388b87096a29722fbcfe70cce19a43359063126624c44e08b5101d211fc050945b22c217dc2fc80c7021604348c4487b867621ec1aa886390c61214412487b8bde0bd4133839f0ef21644807816b10f629945389389251521ee1c093632712053a3b4c17305a61da49ae87870dd2002419d82f510ce4d043bb877b1fce427485c8d9105ea21ec4d489bb00d6138c23d8bfd2256256417e897e90f748940748ae31c862b4a433c2f526ba1e1c374851506aa219c4b68a29170e29b2433c11705ea09742e593311bfa1de43bd84490b22403c6c8812902d64d8c06c866701fe322c0358b308ed31ba4004851508e605cc169833b0ed2218e17a88250b924d043bc879b0b22403c0b5928b26aa4c643e848259366489456d47d19382489457447698dd205cc16980090dda0d542f7872514ca28a42e487d88e4b0d542f7825d0b9637f20b9c173104a04440a882d300121bb49ae87870dd214549d08b3516aa0bd4239943309c60f4c5fe812916b61a6c06c8725191505ce412817305a60024376830f82a20cec3748b490a2a29d417a847306aa2bb484088a301d61f443bb877b0ec21da484e8d91061e1cbc5aa91ff166920960b982d30dda1ba4174c9c514ea48941aa8aec82e70e3400481fb06ae0b4c376833b10c6228c174886702a205cc3c386e9166a096c07593650e5d05ce0b98941127e03aca0f882516b5219e376886311460e3400481fb06ae045c169886705d21ba45a489c501d64cda431c38d001207ec1ab811705a61bb4a23886310cf1c0416e86e9127e27145aa82f501d22e1ca0f8b35096a2d6a380c1170916106486c844b173e0eac29b870090c71bb416981fb10c617bc00485d104b64bc2431c6e916911e164b4887d10f61e1453048478d5a0bd41cf8779201e46dc4d7891112261c0e1b28d5285a70b4c1aa80090dda0cec381882782a21ab49f088272096218c433890b06fa03cc517482782a2211c41382dd04ce4f8482586ad12160bd41cf877d0fea21dc44e88251551209e825935d23fe209c1ac91c0908f412c8e2482586fa03ca381c2d300121bb44128847062b0d5408b86ad0676099c18a83650e060b7441d882112ca242c17a8a550bf6259c1cf8963096a1ddc3bd896120b2364445b483b85ba099c356890b05ea0e7c3bc877b0efa403c6c887f526c646dc3338877107626d44d59063096a036484289a090ef17ec23f86ca8e070cec08b8355062a0d9413386ad0e06208c41082f5073e1de48078875110a258a43ac5c9098d1c0e1338355022e0cec48582f5073e)) (q (ReplayFast.packedGroup 6 0x42040d240a795ee2c5c1aa8ac30676266429782890d1102261aa935d05ba14542398787067602240889081025232fc2338a9705da354c07180e11116029c8ce483986b2362a14fc4e5167502261aa833b053e1a0c41c8089117b2aa412b483995722bec4ce8b0d093e01ac29780a101b22f7c0de812881130a7c1be849f0112265455f8af31037497434480e905ab01ac271871b05120402044c2e71036264417b83d300d6138c4a68089279a1e3487983f281130d648198183233a03c416a80890a5a4aaa40dc7b31cde2aec94f88bd0a5d0df698a883915661b4c40d8c6f06fa26543dc8abe86fb2a5c4cb8e6f15810a7e4468cbf07160df4176897082e74d743c38ffb01460024376833b06ae05cc57b8b09053e266482581a4853f1ba458b8b1502ce4814035852f053e2fca0b9cffb0dda002405186e906ae1454239935d02e6412c23393ef0c6f02a42e58357022e0cec31b84b082e700247fd86e926ba145423980a90f0e097c0b98b1915f2266c585806b168105ce0048ffb0dd24d74054851508e60cec1ab81170f0e172c4b284b102e525967fd86ed00120d5c08b80a90c6f2d448ea44b18d5a172c41c86cb0fde1fc484e9059201e1b3c9e984c909ca141c22a8b0688b7119c23d845b27dd11ee1768a8c88cf0bb454a445b8d5a21dc3f790590ffa5224050897086fb30040358965021e2aea12bcb191336117458541bd822a06fa0a3cffb06ad04663d884b081e7161c31b847a81471ba47fd86ed028e028c0048b150232054458b88e511ce0cec1be80f302cd051e08c80091ff6028c3768ac308ce2c5a08cc6ed01463fec0048b1706762c5408c8355028e1a6c22d8ffb0dda028c0048b1506aa02a458b833b1ab62c3c90281bc828f028c00486ed1ff602a458b833b1592049c61b82571ab62c3c83192052785046605180090dda3fec58a8999162e0cec56181190d36051c22dc12720c6059e6ad8b0e828f2b0c4cc8b171836467417e809914024a9403484bd1f7904665648511186e497438d80e9254a12f408280bd1375028e22d8167022205440948ffb0232511c180800906aa02a437685150d3e1a6c19d80a30bde317c723935d088a075c12f919d048e0df46ff81470d5620e458c9357162520e62fd8c8c815b356c58340a386fa0d54054811102a204a46de8e6323d202b405182dd222200fc655883c8233116c0b3811102a21a7c34d8ffb00121bb419d8357094204641148c5f157220e465b943e9073467418081d70486362a0a2ca97029d046622d816702a21a7c08c943f01ea0514124883c82333fec22d816702a21a7c08884a106ae0c048f4883902da054408c883d0492467265fcd6d163131f63698815201e21d44a9cabd06d22a2a41cc22f03ae08dc11c8e628b7f17ec57e8995151a254c585416782ce0d5422d8ffb0d3e1a6c004833b10721444093906315722acc2df822918fa0e2c65bc2cb05fa32da63ecda518ca31ec3188c7c98cb02f40618d328b7f0cec8318ab9156616fc17e8c7f04ca369461582cb0fbe01a4014862b189116fe1c58c651b4a18bc2df483982ce0d5422d8ffb0dda1a7c34d8009067620e41148c1b05fa317c55c8ab311da0b2c65bc7df18ff36a45014c5fa0c64d84092914898370e2c44688ed9bea32fc05e8c00907300247fd845b0d3e059c1aa851511da0bf441c8c1a987f253491089ec9837467441e824708c6402c4fe894d13da26dc502483984ca253450189ed140a4c541b587b910724922476c473071622347158df50b7f18b471445519ab6265a0b3c0091ff602a412f845b0dda1a6c19d88ed0a22048c0939063187e171c2f786ff19b2154417e81671616280c23f921682cf356c4ff8b0700d2059c23f8c1a8aa3317c2a885be987f116c7fd86ed0d36002434b869f11da049c83185110152097c1c0835719b2096417e8c3f18be15442df87011e9e412457845bf96162a348c18b0684b302a412f8c2b2622172c2289061089a266c5858a030b7e13dc20e80a1037e096262fcc1d18be25c48c1899698cb31fc69a80bf1efd317e60e836d01d246f45474c3fa622172c8308b1913362c2c60e845c98573c5c65b8d0c91db145447685ef26c21e1c2458357022e30ac0b9c99d15f605cc58648ed8152097c28a88ed1bf9254e2848e8091db4c442e58a5b1335116e22d81511591116e4768ffb08b6002468d48ed80123fec22d83550152097c6f8445b9ff623b41c5835900120cec61f8b19158e267422d8511024e48ec3948953201e2bec8e18b050fd62ae222dc0091ff6116a61fcffb001223b41c58ac90a220d5c6328c3f160612146308d1d017a30da61fc8ed1ff60e2c3768ac9001214441ab8c6502460cec62f8c3f0452452461b939104ca36a654b89fe98cb14441ac8ffb001231941148c3704ca4e444a6845d12a627f47e589f898cb30fc62fcc65186d296e3c3848b1bc123b67fd800918be23b462a835514b602a2476cc5f022205447fd8009067612846d488ed01e62ae26d4c111094250fc0a8833b1b1735b454b8d531b1622ac0794d8b86d2222c0794d6d958a0da45494d5395820da45474c5f9592049c09185110dda317c83186991aa60d545a88e409aa73fec3768c5f1592049c831866f0d3212dc091851106ae3904690c49f2292177c35e83ce98bf2b247fd800918be) (q (ReplayFast.packedGroup 6 0x5a44e044ef8cda363a210c2f5170d0c76366836506be4acc91b898714aa263216dc1ed084104a62499304809314e4024812906761ab40048063063a1ab40048063067613bc356903f00c625bc6ad84b10d0626241ac906d07e63ea40c182fd00ee0b6c078865d0e6d14e637786cd0dda0124094800900c60cec12e83978d9a0e5c17a8272872f1ac418ec35f0961097695989c315d6043c28f40cb8992471a024c0cb0d5a00240a8837d223a47fc3c3812900c60cec81f804909620d641af943f1181032e0a8800906fa44748ff81290676032c29c86fc8197032c57541298012018c19d825d0dda0e5c356812909de0d544b4831527c2256a094c1170dda0d540948b510012018c17a831c82530e5c356825d06aa0024031833b02521274277c36509630bd41b9449d9ab6259a094c2f5072e1ab4376825d06aa045c19d812906ca0e648208777099a213c52c8a2c82530e5c3568a47025235843bc4129872e1bb412e8355022e0cec24e87010251127641d8d5b13790e5e376825d06aa045c0048063067625ac17a839706632d4418ec1f706330bd494b877b1b22407407f41f786aa48140048fa9093e045c0938d69096e418c38786990d361a3c337820f07e6058418c8323063a07d40fb807700ea009c25a833107f6363422dc61723c50e5e1cb836501d2272c2798372872f26fc94b80df152109761aa811700120cec0a8837d07c644743c391ff145217bc413889d02a200241be911d288e0d5419d871705ea0f8c514825d08b624ec1cb445b86b20d8c7da93b71562039c2708e7087e7014402a8fda86fb04441be801b23550df608891ab146e002c00c804f0b610dce3c183991c8a4102178ca8b05e227ea16ad14508950a2e23f8e0483bb0fec7ed417392be1fba0a3c10f0939022658986ad0111051658281299ab6053a08cc173162503f64458afa81472b1c55e926f28a62afa044cb13029e04a4583400980123fec376808901fa05444cc812701460b9c19d8b1502322c0428486e9162e1ab417b82ed1ab628044518b0f20c6320c34c880324ba2b0c1aa920503b1046607e80090dda3fec58a8089024e048c28880a306761ba458b8d5b161e12dc83187eb0cde2bdc035874508fa2c2483086ff06aa348207ec6e90112049c09181510a223fec05180090dda0cec08c814706aa05148a484b720c61a640ee8b19160a172424280fc83bb07745628aa913361a2492e825701d20a2438d8f4f1c1a2be20eed0630cce0b9c0ee8f4f221240840078fc11b6e0966242848715e1077642181dc828b2ae40d08ab3028a2b14581899b16221a2492e80df09c20a2c994414585ce4c540a285c9090a131c40190590da6443c2fa867501fa4b0c9eb86a50712107c82784d108d103f664480fd1b99051e08c8ffb0dda02242888009015217bc98880a904be30aa08cc14706aa3fec3768089024e048c0a885110146002419d825908324184225822907620464831866f1a41046619d8ab905aa2b144cd8b110d12497406f84e10516046216ac33b05ce0bdc1768a9718fe4e4454742598342127c25b90630fd61a3c3378d21089a10740df825915e6121c035874484b311fc3a280fd00d639a46a741dd8d86200c0ee899524ba2afa0eec47f0ffa1d140588d4083432ae4559837d04ad051e7fd86ed0112049c09181510a22028c004833b0dfe02a4173845b0d06051c9028b5120c6096434c81d8828f02a412f80ad16222c2c06f847f1b1102b6053899d161a2c4c050847f27b64d5c2778802814f12c423f80ac81131ba405180a70dda022417688a6811300247fd8089014e028c0a386ed20620cec1aa851508e604442508cbf08ce20e498a81bd10ea200c40690590f2a293488786d3097a13242fa8a97151e45240ee91ff03410776544806b07e6161441e41bd85da2a2a0d0c47b0bf631f20a3c0091ff602a404486ed028e2c0404a80a9262217bc662414780123fec05180a70dda051c825851508ce4fbc2398a690c6d029e0448ffb01460024376833b014e0d540d08b151602266456185090dd22c5c92e868910060a2c59d41a18dd2029c0448ffb0146002437681bd23fe3fec1aa80a300120cec0d08b19158a2be440d899a8343002405182e71ff60d5419d83730d06068457d8b05157201ac2e48d8305ee302434c8a05045207720d0c00901463fec1b98355067606840dc85c901d22af4578925d05aa1a220d0cffb0dda1a0c28a835501460b9c004833b0b7e08a496e919d117a23b41219391170a1a940d08667129a27b46ec86c2917b1a0c1738ab3117a360c17b91090d32160461f48bd8d060b9c1ac8ab31b060bdc37990a3187d0dce1aa8c1a837b0d5419d83730d0622f41aa833b0fb20df40de884395ae06e42e4845d15f91f6698a8b05133a2b1c5868509021e13020dec3550a2a126c19d837d093e450c2df9051037a46722dfccc5181202f46fe4373997e119c2df8373037116fe65f9315111a16fc63e42eb85d62a4a1b9c5c9160a2af41b98a8a814f00247fd80a901121bb419d93110bde029c58a8b010dd22c5c263880d0f42210c58491ff0fb22bda053cffb0dda002404480a691173a045444173829e2a3c2848e81132d029e2f780a92622029a094c5fb145621d2053d1d5015102267fd80a300121bb43c386e926ba05cc0448b09014e) (ReplayFast.packedGroup 6 0x3b620a3c0e9024b01ac7c140a785de03ac1ad934c81132c645818ac5162a2c4458581471335012602a8fd680131ba418f86ef061e1bb4004820f1f520224074812500920cec0fb85090b92121405393150d8e200c406872306620da48ff910900ee03641f98e0d0d0603f21b4d31502661f6492e80a286630c3c0fb850906760c7c2e486ef0092029c98a86c7101a1e844018fe7090a0224004820f1f5203a409981250246049c2508e8f096e418c1d883fb0d361a3c21b8fdb09e2105c860813506b222342e9809928ee1f9440940a7863e0c3c0fb85c9041e1bbc37681250092045c1aa9149014e02a20fbc08901d2049418780490dde00240318b050d5a07dc55e93bb0bf107de09286ef00920c7c10786ed022e0d548a480a92622097c6fe86ed00920494377835501524c441079205022e452446c88db063e00247d48511024e07dc74784b720c60b9c0de83fb0d1e47e47ed847f102618dc57e431f811203a409286ed061e0124377800900c62c5c5808509063e2b0c952925d097a1c6c40193fe863f1bb4377831f00920494580820f022e0d548a480a9262251ea18fc30f0092049437686ef1602142458b86ad011200241078fa9093e0cec0918127190612dc8318803101a0ec434d868f24ba3eb43d083f31586228c03a835506ee02a48519311012a0c7c711843e841f022409286ed061e0124377833b04aa05140b385c901ea0d5405485ef014f029ca3d40f5a62a2ae43638803101a49743db816b1581029e02486ef015217bc2df40898dd202240048fa9093e049418780490dde029c07a882d1056264c4ce8e5b132a083c4c0836912e21a0c1f9807721aa18dc409420f867601243778089014e03d44ce830f024a264c0dc84c710161fd440687a11cb6265424280091f521bb408b8355229202a4198825f28c649348ff84150bea01dc89e89ee81eb1bbc18786ed00120494024815102220df428a91ff229210141ff8c8b0d361a3c7ed80f5095a083c87389531609083e24f80490dde0d5443e80a9240a083a256c467037a396c23d40a78dde0c3c3768089024a0124004833b162e266458086ad02a20df4284851523fe11cc20283ff1612322c20b86670d1e491459d8fdb0152200c07a835520b2028c85a88a281131ba418781250dda01243778009067615440a2815106fa14548ff847302ce022405380a906aa2a5a053c0a709de2c320b3c167162d0cc602486ef133216fc4c942558a0e34ba092c6ef00120cc437484e7093e3ea494c84ad00ee44f400c801b00a60fcc402868f0d0619f420d9063024a276c760911726560952273c6e900120cc4376830f00921bbc031833b0aa203a42738b0f162616c4356897f158217e691d810f24ba4a94394871b097a1dac8bf44e786761bbc024830f0aa203a427380088b630cec3778049061e0d5438080ad015115462a8899c89cf018c7c144ad8fd6049c3c3430f8dde01241878b030dda2c540048063090a1ba458c85f90a2a12b45888fa909ce266c074825723fe442457c807701b238341f9871b0d063eb4549425793362c6458582570bf650346bd835527f1139e37780490dd22c64242800906fa16c48ff840507fe139c5858c8b0bf61a3ca298fdb0fde03d44598cbf0cd30d5405444ad8bf2012437786ed061e1ba458c8b03162a002403184e10a0a037c2d8899b01d2040438d871d1fce42742c888e3095a2c2c8ff8af88b631bbc0248b1900120df48ff8b0b0b6202a41aa9031197d17e602486ef0dda0c3c3748b19162a2c0c24288e911d60024031851102a2048c093899b0bf22c447d48e8f229212dc83185bf07f61a3c0548fdb06aa32fc554881304ae18de05287e48bf303a406f907f195e1c6c04a925d01520d5456245bf8a220e022d8c4170bf61fe21c6c47f16810c3e00483310dda01243778063133603a41c6878715f21ba458c851526ba0c3c52d8b0b0e364fbc297907f0d0603641698b10871b012437780090662266c07486ed00c6049c3748b19061e1c6c83f8b11071a0b4a187c0490dde2c547f3909d24ba238c562830f161514e67378fe905150cc60a8878706f90c66a4a89c080931ba402441699f5205a2187c3550e010b4e7d487eb02d30fcc03b40498dda0124377800906760cc418782d306ae07ec174831900c6218c17a94950f0e4d040b4877b1f52364403b80ff07e603641c6c68f20c50c66024830f05a61bb419886ef06ae07ec33482e885a7002403180490dda0c3c08b8355071a0cc428a847306320cec29c8725145225b453282f5292a099c27180e925ae0b4c53845398012018c02486ed061e045c1aa838d0662219c18cc31914e90e3618786ed066201242888127071a21ec19886ed071a049c2888117061e01242fc438d86aa045c3768331009200240318a7505ea52545ad8b5103ed0c3e18783310a7200240a8837d0dda14541ff840508e61e1c0888049067622148a484b719161a6c34786f31fb603d417a838d0f46385421a8cba861f0cc4377853906ae07ec0a8800906fa1e1c3768049061d14e602486ed06620544004837d0f0e0f8c1aa8a290a2a11cc2f7825b27264a72198c049066248a419886ed009200240a8837d23fe2d7c4258b5686631bb4024800900c60cec08b835516be25ac17a93410ef6364407f80df06622d720b4cb5b15d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2419d868314ee249c03e832316ce2f7418f82290c8e06dc61186a7192209842a393f318610c8e6ad8a0a863f32145ee843519250c6e18e86b1063640fc5398ab105ea4ad487b8a9a8637489418d431d95a2419c573431b84fe269c8bd89be836f07ec30e85c7045218fc9388c4f1e5a06dc73643138012144c2488517024e048ca21809b06760d54189849f240a418c43e8667063225ac2848b3b1fda203c3c0831b14e62194430870312b50c6e3f493f700fd0c6612d8cce862700244e6833b06261ab481f82d3093a0d9418c8d5b145d0c6653b837700fa01fc0348c80862700244b582d3812a096c689429f812a4bfa144d2732331095e21a8f12828b002404d8145029e145c12b851308e6510c0939063096e35a433783b125ea0a248849021001e0b4c14f8b23104a01ac17a83551d4e4cbc53242d381360024578806b17ba308c5f8829318b63f04a2c83551876081c054429f8012145c093809b0a2612dc1d890630cce510c23986ad06760b4c9f8829f09620d5433542d386ca504c28f877909d2498a14fc2f512c64fc44cf88ad252d0a260048517024e418c33394430a26026c24c8289160a20945a482f506aa1da453242898012144c24684990a2e049c83186672886026c19d82891602264c57e929f01421ff470442898d5a026c00485170246144c24c9149091a510c239833b05120c7417a9041073213243bb909d20b20c6c37088b9244a26aa144c0090a2e048ca21849f01360cec1aa887d062a48145308c2d108d095e004809b0a2611cc19d8b031696510c4d882f506ca03a44e5839909e61ddc1b990ff00d62cf42468b20828f264c0a38af0828b0cec004809b04ae129c0a294431c4a1c144d9425796062d2ca218d971361083e28280df076642a487241f785ea0d9431a41a187a6455c43687ab099a206488740f38152025403583b317ba448469e40dd926242b204dcffb0135036e51387b102d5032e5948b2f144e037c38d90a6818f043c45240ad85ea4cfa053c5070cda224c7ad880f06b21e047a89170813f0e14307409b8012145c093851309160b7414f809b05122fec19d809f00d6029c33f80ad01d212b446e8b0b1f062c1c25b906305a611246498c4f0c46214464a40ad8cfe01ac16e882b13361e444c086af26ae265c94c906305a6183c1c28971285609b462d40a780122fec144809b053e144c2458517024e027c035812308e60cec12b80a7015a068424f8369096e418c1d8844925aa16f40638b0d158e350c7cf8538818f03a403584e3018e2afc92e80cb20e5031e6a180a10bf63e7c55b40ad8012145c091861d06760d5405485cb015a0da49028b5106463b82053c4e3132a26742a883d30bf612dc83183b10cce0fbc3c6820f0f1d027e004851308e6264457c8af30142027c57d867f144e200c3c88abb1cde1cb43d58893205a2bd454490630cce419427288df08b1027e050845d0bf61ff41b587ef15761b2c334409b863e0a2404f80c70676139c03580090a2e049c289848b08e6109c19d80c906ae07ec053809b05ea52549a089b50ef612dc1d88ea6813701ac289847304ce0bd4a4a93410ef61df46c88ea70e2a0ea41d8809b096e20fa053c2dd04ce21244dc898d014e25f4a20931705fa17d40798956819300243c840c78676139c03580090a2e049c289848b08e6099c19d80c9018e036c18c84b705ea0ec4456934081b701ac35682f509624d0422a835f0eee13344c39059225d032600485130916145c093812308e60cec1aa85b104ce271c4dc8ef10bf60bd44be80f308aa1a0c4ab80e7249d031e4e389b9284e263204fc289063e07dc33f80090a26122c239826717f60cec04f82450f222b2c51391d2813f002428b81270a26122c16e847304ce2fec213833b105e20cc41889a713420bd49a087790ef61df42c8900f1b221c540b589a325320da483190750d561adc81a8667130607ec36284e9062625cc04d827f05fa222204dc0ff018e032406e80db013e026c37841f78012144c245826717f60cec0fb824509de16fc23289328b7f00245fd85130916099c0fb84ef0a2e049c091833b06aa16c62fb831586aa187419d83150efd13be59b8faf165107de30e833b1352269c4d094170bf625cc0fb83151305139e07482f508ab01ac27190b726810da600485130a2e048c09389db088612da18fc28900120544487428980122fec14f828906d20c7c57b899908aa2c245c38d4305ce16145c54455801247c218fc36905120a7c0048513091619fc5fd879108aa0c7c256922515bd12b65c38ff71a850c7e0048bfb0a26122c19d879108aa01ac16e9069024e11cc42282f5063e52544de9299096e0ec4753877b07320d643074455934a4894567443f9b0a02cc7974369801238ba198ca3724010a260048513091645e414f8bfb0512271458b8b3508422d52144c0090a26122c2399179053e2fec19d833125660da457b8ac313322c243448b87051214ba1b4c33b126e1ce492e86b1134a01ac25843318012145c09381230a26122c16e847322f20a7c5fd833b06aa0cc44728af7162a26645848167170e350c24f929905ce161488b86a686630c7c356935705ea2a041b289a5137a25a403584b7252e0ec4456431f93862ccc2108b52861f4014446429f8012510a107d09d201e0a7c22a41f786be) (ReplayFast.packedGroup 6 0x97433f86a705ba512c11488c5267a247a139c06f0cfe0024834812720c6367404d867f0d4e512c11492251169077e037867f00121a9c1739069024e418c3338d9d05ba032ca21833b03be0974422822883bf01bc834812720c619fc00486a70136367416e9443106e08a2079c2670b923caa053c0a701d20374004934305ba026c03780cb0676512c09a82f5283e09cc0ef825d117e199c0794273969a2b9209ac0e9283e053a053c0dd00124d0c16e809b00de032c289847328860ceca2580a7026a199c13982f504b909ce4c589bd1ff25254451806912690976133929b2515029e4d7814f130a20dc13380a6826b245c89f80f30b0a0b9c41b81351089095e6ce84b720c6100c1fb82290d4d03760049343019601bc83481270a2619fc19d80dd1b3a12dc831840307ee095c33f86a705ce0b74a2582291272248c4668267229d095e037867f00121a9c834812720c6367416e9443109208a633f88510c1e29443f683751b76160a06ec0dd00124d0c037851308e6026c16e867f289603d411480f30cce0bd412b825d169e25ec570425d81d2105c050886f0d56458426087af11761cac28285f509921d9457393171f662ac212bc0e909d2043c89a8ae6845324bc4bd88cc81eb053c4bd8ad881bb00249a182dd00de144c239944301360cec4d889b9137e03741aa898d05ea138406f8505082e212407986671fd6469c25f84cb0f6225f484e8d65262d03ce48b913f0b3a45cc2d4837481bb0024037879106ad032e0379069024e00242898473288619fc04d931f139a0b740658229263e037407a867f01d2095c256806b01e5095e57a80db15e503d60a3899101ea266a065c06f263e0b7400489cd20d2049ca21867f0136032c114c49f1b3a12dc83191091d1e19bc0058011001e1fec30086a706460dd2065c009013601bc289944320d22734065931f08e619fc17a80fd045203a4a0f8257095a1cbc38d8fe707fa432456e4257964a105c99e80a11e762b32114d31f05ba08a48338841275e245c30493ed22de3b8a114c9a3292a460c13f8a7312e503f60a79495283e03a49f840cba63e11cc33f82f50452083c06580fd095a2d3a065cb2f09c2032a114c9b1167a12b459040f580d603d20a3cb03028e053a107c9a720ce26fa104d42b20c507f668982571e5506de1ae89e682cf1abc4c04145847a08ba064c0c900dd04ee9e3839e826b099c2e49369268101be7fd806e82470bdc8de4119812a17340628719087503f6271820e81f701ac1e980a1245e115c56040f589c648cc4ca899726fe3fbc0b540f39f062c1a06ec99b15f22c2c5c384ad0d064fba037c14500de002428b81270246510c289809b06760374079835501ea2c5c58c8ab90b921f6425b8d692292123497a892515f503d623980fd0a121ab407a9063096e35a48a4866707624bd43628803101a3f9c3d081190b92396c6a48dcf086e324c278806b016203ec09a89912686265208cc99924ba2b0a07ac5090aa2059c2e480f481fb327c554899b158a03f426684bd0d62497491d810f091a1c6c3948af90ed65022079c0a90bde4c4499340dd80de0024a21809b067603cc06e81fb06aa0ba4431922881bb002428b81270a2611cca21809b067617bc08c92d7053e373c17480df05ea0374538411992d62d7c04a8d1681e701bc0048517024e144c239944301360cec07981190a121ab409d90630cce1b14407878105ea037495983988277356c09d8365244a3924572413b937a26241af8e48823311cc12e839700d60bd413982ad1c7e12344d340f38012145c09381232886144c04d833b06aa17bc079849f20c612dc6b492050cce4bd408c8509053e2cec407878105ea4d043c24119813617bc004896b012a352466d8bdd0b9a08240358cfd1666123443e40f381360d542f780090a2e049ca21833b01e60a7c24e8365023204ec3c2411986aa002428b812328860cec18a8a8081e725ac04a8cb11a92037c5ce406f80de002428984912886026c08c8b1901e61f6208cc0090a2612444e68517024e11cca21809b023248a428481b7093e418c25b8d691d1e442433383b10016003c19181fd05ea48946838ae283fb26a44c7827f05ea41947538808836f06dc074941f0fa106de4e090671351046600485130922273428b81232886026c1aa8119093e481443e831912da29742108a6c823300244e682d314e2419c52e406f80de00242898491139a145c093944301360cec0798119093e418c25b8d691d1e442433790210016003c141832324e62fc4611829318b5046607e85091566154407a85c7023229cc6ad8d52823349cc03e8229063e0e2c341892681fb327c4cd8b0b158a132491740f38012144c24889cd0a2e049c091944301360cec1aa80a9012a2de4144887d14e633f407992051d1e442466d800b001a07f40578d6681e702a40db85090aa2174407e80f3023106de58880f315f101be00485130922273428b812708e6510c04d833b062606dc24f9063096e35a474791090cce002c006800f015e0c8c18d85091676200c6b38261066201bc035827f21fe2822198cbe917b90c8e8108a730b4a075c07c8f330d2609c218dcd6704c2255c91289f4836f0d5c248800906760c6c0db838b200a34dc78580b3017a35d41988c80845301f41918c80836f07ec248861d0136)) (q (ReplayFast.packedGroup 6 0x12f4954437d82a225ac004837d0dda27344b0806b10bd0df60a88823104225ac356800912d2099c768895b0d060bd41a5890b268204dc3bc900f10ea258c094896100d642ac824420992d60d2c004813114520f8c4b580a90d5a0024272903f171223f44ad8fb10d06323a054c96b01520824521834106fa4a8c12282ef04ce1fa451a8a7714e90df6054800912da0e1c51483e300d60df45ff420981520024104838723c908260548209026e0bd44b5834b01d2151c52e8b870e5e29b46c8877b2682513453a4547822e02a443f8881096a29949e780a912d629d45a892d7090a077a104c0e9283e25aa054c6e91ff602a48348151041204dca25896b05ea4d648dc895c8413144c239867f1ff641a40a880a91b3a512c75182f50a8e208404f895d12d600244ad89d113a608222a3cffb015225ac07492a310d621a4307835907321ddc3bd8a271b2228ec3979343147109161a082448a1f0bbc393405fa23e017a277c5c70b92449c4b1438782a225b209bc13714de13bc889849114cd04de822896b06964114273896712d60e1c53886ad04ce3b445179099147a03a41b2936b175204dc3bc84e9201e0ddc363862101e913be2738967208a0e1c53893cf14ae45e4758814e89cf0544272c00923b90e1e822896b0012512c51e834109ca259c0a88111145204ac1c384e301b23eac51744e592d6512c51e887925460b9c1778d790dd2027c51744bf897e130223ec47f08fa2bda0c9c1932615132e78e8f2d1f3618c47ca428385063c5478f86211e410a0e141862b0c4a3c9a141c2831e2d130660886290c5e3e5a25fc6270c623e42258c4b1016602ec68e44b19ad6030464e44af83fe329c2548cf0893b085c1058da109523b0a23ac41b089911c61118f2a88cb32e465e821119650b0616088a288bf11dc12a85fb0fde18ca22cc66f0a7d0a16007802501a2163a0c5c5970315059e6d8816705360a146c9437b98a20a3460b42a3854635dc1bd4457a6da4efa22ac0e92301023604689da87ef3eec70643ef8142372a1d6d25d10060eb21f6c66d01be12ba1d6c34510e90cc66b38331016e02f465243a38a1e4c7491d43978c563bea067c009019e452411843858882274c15f437b9e6e370a1b9cb430d4d0da606684dc84f70eb41d5840a83e7047c7e7811d004e0ccc13d81f2824f049c33890d6855b121c156435781d211e487f886d0e3612ec0824355a1ea4f0218ecf07060a3ba20d7c4ff089506660cc831d035e1a3219dc3d707b6126a191cf0b190202f469b4199863a308c0cc8c30863b313c0d78e6c84bb112411a411f823e007412e431ba6964f7401f822a8633352435f8d4c862b3a1c1498f3886272ffc60686bf18110ba610d8ef885a716d430d42ad84ca45da144caa324a20fb2143c1d50d321102141c61f1e3109fe34090e284e7303c70180bd199509760f8832e84af408492d425588ee527a037c47700dd06b60d181ac8453134c727420fa5ea2e520efc009250906260048e0e82cf0a64143414781ee06220a2c21b171904d633e8b98824f19f439d40fd89a6445a015c34b005503d60048e1881ab2e5c06a40e780124a2206dc009250d032e52586a481931aec8b140c5a36a4bb410f409f813e037416e40a795362ab423a8aa48137121c9d540099ff60022037c25f012a028420b80c511a61c442748fe48013026c00480e7014e510c06d81470a26032c24d806f20d20cec07a825501fa03a409385c9019204d4560902d01ba2a3a09ac16b0cda3e0c3da806b1012501c55d412799a6049458740fd84aa26640dc8167132d03d657c899b162203ce03580e901be3f5483f40e78012026c28980cb014e126c037857d20d2049c33f849f1b3a12dc831910908be0eac810866f00220d5c3068a510dc61fb427e83db028a11c206ec619262d036e06e80db00de0024053809b019615f407380f301d2002403782f5283e2cb4397871b1fce0ff43c88ae481cf037406d809b0269037606d80a7019601bc004809b067603740738267048a1e4418e40e79666419c5ac40dd8f2203d206dc09b0012510c05380db00de032c2be80fd01e6269483389bc81b7083c4d840a780de41a4093833b0012026c289847301964d0c053944301ba077c06d90630cfe12dc20186a707ee3f6c07386671b3a0b7412b850904e6172412e88dd045109ce19d8009013601bca21851308e641a40659343014e037433f81df01b6049c25b83f708061a9c8318d9d05ba2394114425780de19fc19d80090136144c239906901964d0c053944301ba077c06d8127096e0fdc20186a720c6367416e88d90451036e33f825504ae0b7433f80e901b6172413985a904fe028420b886f0d561adca089399098109fe583812313f909ce074867f122e1a9c33382e704ba46f4583425d8142289c20b880310de1aac36440db961e036c584425795fa036c0a741df8676002404d806f2886144c239906901964d0c05380dd05ba049c33f89991056264c0dc850902ce095c4cb416782d6460c33687b512e220241bd81670d91037616e867f11d22c0c4cd8b0b01d2028420b886f0d561adca4c8ac505ce043c91787af099217d41d186e3070a2a4a053c009268601bc83481270a26037405384b708060fdc037867f00121a9c1739069024e418c3338d9d05ba032c19d81df04e6) (q (ReplayFast.packedGroup 6 0x79633786c6806b021401a870d0e16400c80b8fa50a360792165c65d2835094618082cb04a11bbe2ec86ef0db920be6fc8cc101663552416c0bd19590b2e165824e904f1ddc3bc8fe720b2403c8238b62904b413c2af85f08bdf17bc831417388fe05cc43b40d781ae009a1e2c0e30789208e71e8ca301623422260cf291e3618ac79144bf8ac207ea141c283097e18b426048218d5e3f6a40dc5830a51204e0f680928e8f2c2c3368b0689870bdc50041fb83f61d1a1c2c1fb09850b6e0fd838480ff0b6c03f40c583f603120f9c1f300fd049e093807e901f472c03f40cf819e01fa18dc31b00fd097612e807e823f047c03f425784ae01fa402c1fb26ed1dbe0fd876e8fff07ec90247fd921a01fa3fdd35300fd1b26364807e8d8f1b1c03f44df83f6137a3fcc9ad00fd1fb60fd8e548fd307eca2b47e583f640e23ecc1fb173d1f460fd92ec8f7707eca54468d8d1a01fa3d6c1fb203105d60fd81748f474ae403f47a183f646ba3c8c1fb22311e369a5807e8f0f4aec03f4785a74e01fa3c1d32d00fd1e060fd92fa8eff07ec93b476983f648e23a5d22300fd020e0fd80828e8b07ec8d8451983f6146239dc1fb200d1ce60fd8b688bbf177c03f416d82da01fa396c1fb204d089e113807e83df07bc03f41ed83da01fa2eec5dd00fd17962f2807e8be307ec2f841f983f607e211ac23500fd179e2f3807e82df05bc03f45e38bc601fa115c22b00fd17ae0fd85ea83e307c403f45ed8bda3b2403f47258d620e8a38cc06b16651c5e30590628e1f4d2403f4705869a021a380c37725991bfe35786a4895f077c18744a999720864662449d893a33fc0ff8cea893b085c1058ebe85c733dc1718f0113e608046d184a91da50b8e24e84af1489032e341860105c5004e00980ca8413004c10441f3802607ca093c013024d033e00980ce8253004c09446fd80262f8a162c01305890ede00983b68de3004c87646ef802636ea370c01322711b4e00987ec8d97004c8ac46c98026434a363c013211112d600984b481fb004c07e46c58026456a35bc01322a1178600985e08d5f004c402460f8026183a346c0130e951a260098a6a8cd7004c8b946698026444231bc013155d18d600993ae8c33004ca08460d802641e2305c0132519180600988128bf3004c52545f7802645c20a5c013029509d600982748bdf004c3ff45d98026275a2e9c01320e916fe00990148b57004c3d6453d80263f3a299c0131fa114a6009853c804f004c01343858a524dca0d4cf891d7a06a47aa42bf9e3e3bec1118d0a8237002422082bf070a3e9c35c821f212614cc2d5811b0edd16ae26d923e8a670afc08e800b2365087e11a821e83d707ac03f411d8a66047410f4533823a4ed41c242a18a660a84744453385320a7474a448f91462a4c2e48a8a864b0bdc676411d80260eac1c282bf088203447d386b901ca047408b89db191614cc296852509b213541e7915d0be24b0c1158325012207cc847848f00a218ec208453b87c616aa08ec01309aa015c08e8fdd004d14d61a783491405149e2ae94028987004c9bb85eb0a6e16d43f6408f811e04b2250c5332835077625b81dd221108be117807e836f0bd419e81b6887f0cf485d43af9cf21a6c6dc43ab80120b720b3c1670f750b760b0815d25d646d403f427ba4f601fa0efc00902a247420d9c77b1b221ddc82c8fe72182440485340ad802605848c5409f985e3ad40d98e5080ef47d430a4025869a077a00dc43f1a99004e009944d05b9004e16e80250036027c16e80130222054453484a0802701dc1d582dd00264cd47fd85350a4e02b446b806b090e1f2424588db0bd223ac2e4814d9812144464940ad80ee004c05640dd8d5a4922056c3af04ce0eac16e93350a6a149c239848b015a14442f48bf900d6465452f88f0815b099c056883500d6313a056c26701d202b4550809905ea427c482836517dd02b613385f501ba02b448240dd8bea0bd40748267267e1cbc48c87210fea44344a2409f8cfe41a4374927502a2037407c407780263fec47383af05ba122c48a83ab266a23ec035853b0a4e09ec03b89410cfe0534374809f293509ee16e848b122a0eac99a906711f501de1d5892d127a322c2df85090cce130c38e401385ba004c00d807500ee12342d4827a8b9b037ca5645bf875612dc06c94ac8b631ab476845918482151a2c7c0090259154693e807e843f087c03f43af875e002416e85350a4e2aac6d3860b048217a42a3cc63046308c403f43af85ba0eac1d78a828a3f37a492f8df289df13fc249844a846708cc72c807e81970bf4065438785fa4e4215ec15702b60af21bec0eb22f9032e29f80ca84130ddc2ec904c80ff01fc82241378012479206dc617217902a61a580e680ff01fc054836512d61ab417a834b2826242c28f90970ef204dc2748be680ff25ac05486ad001208240a8837d00fe257408b80db0dda27344b0807d025e29dc06c895b1d0a417482b40db841205444b5896904ce0e1c239834b01b50e1e104815112d602a4356896904ce3b444ad868306fa208c410838705ea0d2c4859341026e1de409484ef201e131c4b1438792d225ac004896100fa121c17e834b05ea3d1203fc0a9041205441be806312d61ab41a0835f207e3b3c4ad807f14ee25a49b587770ef641646c8910f099a) (ReplayFast.packedGroup 6 0x8ce374833080ef1ba41da83ab094619fc03b421d8dd219fc8fa80a70709056e0ad8a07042e08745c74225847e1bfa069d13f122e0eac05386e90cfe00241498225039a165c2cf82fd0cd61b4c11985f92896128c800827d01a6005c1f0823f23e20ac2119c5c10b6a08ca158c57d0465089600486e9014e245c149822506ea44fa112c6e310e2089410f4293814e245c2ce859507561ba433586d3047e2fec2be81418012151a053d44b014d04e65da8b9305262e0a053c6e90a260eac31a89170cce17fc173931b1ff6510c8bc931f0cfe00249f68609202205041ba86b30d6a50ac1ac864d23ea17c49eb86ef058a05a41e881d7260e059411380d9049e0264053813905620acc3ac875f1fce1c8ca1a89811d0a260a158c26d01da0ac41a586de85632b844368ad884db51bc4c0413984da0ac43ac8fe7285204e41a2833d133504e67728d15017a314a053d3ed0d564044437863705661d643ae8fe7213a2024053857f09d2142409c897490df29ec53f8b8712dd18de1a2833d152515fe304857f0c6e18d4883470989f61f8c2d5442f8b821932216c42f16e62ddc2168b748c5718ac3168631178518ae5d7862b176106ee0dd870890d721ac1308265161d21ae4ff8267143921a627d886110cf00240974861894a127c96d42ab855621845b881ff16dd218610582011755056e4308a0682af055c0ac815b1d41127624e8d1490cb219466e486390c633e23d2ccf50f4a34a2432ccdf03fe3382431cd0f03fe34b2430cb6f04222daa42fc85f1cf6087410b8e6090bf340468c821119a1213e77c821d1ccd1c1e76a8bb71df1034e26e82c701a5147e383851e906b0f74055846a906716ec2f548278fc601d240bc03f02611fb6098812d007216aa3dfc5bb0ac217c23d2c1ff1a151c1e383821729051c1e6f3820b197111c678184711a251c1602784648bff1b9c33f91130c6a1a9a2e7c5c90b5e173c3df85fe8dff1ba452846d586ee4b121b8ca910739077e17c839d0eee41643bd8d910e0a1334887806301fe03641b886d501be077a36ac2f9073a1ddc82c877b00c6364407f80d90e0a133436a910f032e472406f86fe8e0b018c17c80ff01b2065c08284bd09c2443c382807d03bf1c1c0d081df13791c1e25b84050a261bb462a89c28e0b12f436a910f09c2472437fc5f500fa1bfc0ef807d137e26e49af92d11f8d1bfe202848d096e2d3a1e9c0e906ca0e747ff87770ef613cc82c8d9125621b42103c0ed07a500d61038034819751dc065452387561bfa250c52309410a1600e82848e03121c868411984be04620f3c4e303cd1b5ea16850c8a1f03dc380437d89c20df2196c8330fd908be331832c80ff029403f4221844208ba286d1b5045513d61bb93850a7a0ccc06482770a5113b62d5812c82c7058c32e85288233121408c44eb869a213a09ec36b0279133e7be93be877f0d7c35882f501be0cf484b41a1899e0efc0d086ed139a51144d3806b09c6513453b89b912fa19ec07582ef020a1c6c82c89d909d6415a267c4cf077e068437689cd22f2513453b8aad15363ac455244cf83421bb44e69179099e12ec289849121862c84a3a8b28899f03b433d82ef28e2143a1e9c3d309da13ac95743d38a1a19ec26789d4877f0684a2283bf12ae1bb44e6807d10bd0efe1b2944d077e02849df8fe70eee0f4c17c935087a70d94a2683bf03421bb44e686d7141d0efe37689cd034201f442f8a1a83431bb44e68009289a13d441a83bf06ca068403590c307a601f442f8c79190227941a0837713e10f4e37689cd09ea0efc861883506ca0684284944d14ee226c44f8826877f1bb44e684f5289a511400483bf07a625dc1b182ef149a03ac531881687a700243769445139a0efc27a84e300d61c1441a8509222611cc35683d310c216941d5886305ce1e942fa864d0b8e1c1c36491670d811c1e271806b1006203440490590e461e54753870701fe28cc1d880d9096e25e23d2c3d3082e1e94a2984cd1481218e1d585a500124fac3548eab024e0dcc364816f043d218603e885f16ca36cc4a443bf94e60d2c1df48358dda273427a944d22f220d437689cd288a45e44308a7727c225d2430c07d10be254241ac36521861b5c54f8a7300fa217c50946d789c603a425683d3014219d436b44238a7a108c294470386961c0a27ad44522f20024376944d222620d41a593e109ea25ca41ac36508e620d487f8898906b0d9458d88f311ea20d242fc2612141211e1b2884690a303640ef405f801a0044007805e909739745e9404988320122423d41305ea06ca421c1f5004d20e61428026865b0cb4995482f98f2325c35f8c928e1b12c46808d5f016a3bba056c04f015902ee41780bb193203046a840bb817647ca28dc51b005220e438648358a12209e356802b869600ac41394128e1b1c345f0423582da08d2385c51b0f921c3441a8be08a371c2c28d44659f6204ba190c84308ca085c190484388ca37cc10e8dd4908315542f8427981160584056860104f120fe3e882269077350410c8d08907320d471e8028906f090419848359c7a2f32419c1cb201120c670e8cc1043a377216ac3e30832122c824804985aa013c024482385161c447f3909d1c8501ee1f1807a8ba7174c372470d817602d45e8470b8172208a28dcca30186326a01ac0310069)))) (q (q (ReplayFast.packedGroup 6 0x3712199c3331b320a3c7394333854a0e9202ec3df09ba01742c142dd80120b7473e829b1d110b7600482a514a504be00493b3025d078e0048e5f0b76210400491eb0bc9068e00481e31d2104ae004812a80f3002403c8f730b22002416e407980123bf403c8f65018234aa03cc0091dfa01e463980bd1a5501e6004854700123bf410f8d2b06663ae403c8ba703450cce0048d2b1dfa02cc11c8d6e80f300246958efd00f2068e0598d6e80f3002410f833306ea15243a78efd1e9200ec0d185f5009e08f47ae839104d21acc0e7807886eb002477e856f1e92068c79a920f1eba08f46b743338012087c01d8efd0ed23db42b583330396070c7a48eb906ea35bc2148f7516fe1f4c2a48f3521bd10a610f803b0f410dd6004821f156a1d0c3e18b7f0f423dd2199d009043d068e00481a305bb35bc77e80b31a55068e00482dd18e63bf40d1854685bb087c0cb8428850f1a0c26e421d8aae058a0d1c009034608e475c42118f7e45e437b4191801208448f641719ff600243a2850d0b7615742f8879123d619240ad82dd0dce1a3c0b881f5043a06442f0421d8012045c34d885f0a1a14b432d865d09ea0ccc91e8237050e0874506421180120dd4108821719a916b61d585288323064430593d68323064430c454389a6170228cc0091c3d12760048440892316943d6821e803f002400f4471801211c223ec1cb17750ed62ec83b487970a247cd8f990c463c92171c50b0d5e478c29442899f3e3cac30f862d1e59089601f8d58819f3be458e8efe804b0ca4012401380120ddc407870f0cc607ac08b80c90d060eac0c182fd002617e428786d503b645ac097870500e6033c9f241f98dd650941ce41c98796228a0bac683002505c60fc92d50e721dca030c0610dda025600491ea80c31bb47fd80610f5a05d40b240618dda1ffc0e485a50dba02542b08655092219340b886a109b6521c0e0832d291608948bc8ffb0012151c120806105c6036424e828908fa1d8a144c349069e2c2c581828915f112761168349069e2c42171c3ab052f00242df40958dda16943ff81c90dba1a840e08197291645e47fd83ab0012146439686af001e16b4a42842f0b7633dc33582e302ae150c0a78095052e219424e825b0cb2238436f85b510c51b7e2b791230de910be21785468dbb1ffc8bc8009109a1d143d085650be200342a3906b03f107262d283730aca184a096c131039204b2369d1a1138d14e6035853888e311f423846cb97da20b46d546b5842e2f6a317c21904462f42106cec5041a3be21cbc6b50c5e0e5a35acf630c5a3be2359cefd1eda189c7b9467f9d8a082c684466b8f4a395c7354635830a18d231bc12d23ca045441f44a9895238846fe8217198912a631b8223095118de6f9821b197918d691a81da8c33191431e930b0bc1087e004821e8c2b19bc831460f86b24b3a2e2c03b0b89118623080ae8c1307b430545ff8d3638022fbd0db015d175e07090628b831344251881a8b3f4c543588ac48b1b2b0c58a91b9161d0a5e67f8d11052e32a22bfd21f129506760ce8c668afb045c36545538ab221ca21ac6fb0b52407a019c0330a9610d42eb447d88fa352410c8535801234c223ec21b042e00247bb445f85864842218c28f0ecd0fde35685c908bd0f861a4834f162900be1f485450b1a00ba1dac7750db90e5611c919c86ff07049c142958b6e1af2148c3ab0cde19c441083df0a510a361468c1918420a4460a428d851a31641538c52851b0a3414a8c7686eb213c684434388fa2c242438af286771a0c07b92ef25ee3f6a07dc94d13f227ec07d89fc85d70dfc97242c595fa02844c942b395e211e4579427d983a2c62136cb6d025d08ce74d82a71f41034e1a480d2844b12649e2421d86920d3c175853483630d8c1b0895882cf01f493987c882cb1a8421886a8818f031c1a28ac1027346f4a1980e900d62642063cb11158a031c4cd40d3869e0d0a053c1671b61024e09c809317020a945c84093851e0a345be407780ee002410f86e90a2601dc06983ab014e19fc004856501261a9c0b286ff0da613f428086b30d6a19cc5d281c1058a0cec22784b3025d059606986e90aca01dc00487750a8d024e06985650dd201dc1d580090126165c369874d0a8d024e06985650dd20eac03b8009174a05d4118852d0e9a1b4a03bc0770dd2029c8f8857c80ef059403b86e90cfe47d41d583750c1d01de37480a70756034c03b8009043a024c115857d17f6059434e85bb0cfe47d43ba86ef0dfe4c1c0eb87e31f610596004821d012608ac374867f07561a9c2fb823d02ca08fc37e859700fa08ca0b2c3ab0bee19fc37486a70c320892049c6e90cfe034c1d5800901261a9c0b286b30d6a17e49c1930682cb0eac04985f70cfe1ba435385130dfe06c412483308127034c212869d05ce087411381650dd219fc8fa83ab014e144c13e866f23ce15f45d2842717f61b1c2248445038212dc45080d901a619bc00490691ff6199c1d586e90cfe024c04c944b0c1e0d6413682b30aa61d643af875b1fce1c8c3bc93bf01fe01ac05e8395132109b6158838528de09b41a2899a870b03a41fb93be85630a4c57c834515750a4e1a5833d15a1024e07081210126009c1ef86150b0509f637480d3084a087433f91f50756029c2be93d70bbe14b43698e070492) (ReplayFast.packedGroup 6 0xbc0b2823103de07ac0c985930d3a087410f81791746003c151426f8df6087a0c9c0c7046220dc3264165805e049c0b283ab0b32164c320823103de07b435785290946064c107d443289a06fa0c9cffb0946164c2d1802f00ee510ca2684970d460c040c993f304a60b34477800b21b6356443c41939ff6117c9c041658ca208c4120870b018f00bc063807d0b46049c3e3821e824f3fec0b240c787561b2406386470d4e3fec063863f0c8e178c1d586c90bca00bc093868d2122083ca0d909b03260c02093c0c7005e191c09a85e308fa0eac364826f0d41031e2f185dd07561b2401781270c76142c09a80c708fa1a8409a826f8a4e0bec43940c78d52149c3e380c6824f194c2d1802f00f9031e1d583b721ba029a017c2a5043e3fec2d28655075600bc301812705fa0b9c03b81cb22f2510c24c8061046a05bc28586af026a1a8432d826f028203940f58241047e12bc365822d116a031a06bc5ab01ad049e01786070b4a0eac30982a505c6049c193856506e50c9e0ea823b04410b8e2d282e302820cb411d81da85c733ec11042a5805e023631f8512805f16941d5864d005e273c030841f27d500be2d2864d011a00ba138c2a7054a37420abce9f0ebe0aa46cf408d875619f434086c90bc2151c3df8094805f510c0308ffb005e169432691f50d420bf4329807704520234a0181570016003c0b680f9045607ac187838b062a00e40eb944d093209c20abc5a50c9a1a84017808d27ae14b48fa9403045217743fe86530756055c0e08185072207b4013826fa89a36320abcffb05fa01dc1d58157074e09345b685330715055e17e85a503ae1f8c2ee944d28be363492a408d8b4a19342ee87fd23ea0eac09a852905c60dd41ef818709b20f5c6c6808d03ae3ec47d481dc811b0eac8f383a70b56009c046824e805f169432691f50d42065c03b83ab0c3a13e4280865b0b6e4f5c29486bd05c6129c2b4805d06ea061c18183d708ca075c8f387ff074e1ff43d1824f0f060c9c0df808102ae09bc05e8457005e338c678832b1a75115e67a8d4506563392137cc9104de078461d426f8e921d4c2c485451909055e0ab8457189a30cc6248c25187a31142d9942f07521514137912488af115c0f087490e82214c756832b1e41214e01787db1d51115e763802f1d8510be08b8532883f1b2421786ae863707ac18d43259ff60c9217fc9e9117e3fec17f89df117a228c133807713d6214c0748faf048a0d9427589e513ba418420c81170bce177c30680db87b6036a17fcffb13be22f4451826700ee27ac4f185c928aa12144f288c10bea139c4a48365118a4d0c2468fc921d2026420f845700c60bfc94748c59ff622f445189df04ce01dc4f584e712922784035832507a523067fd89df117a228c133807713d644343f784c5117f139c4a448bd9ff6277c0d0807713d522ee7fd8300917303a439748b586960cf49ce48b386960cf403b8aef01d206841b2931315d521fe9f3887e915b0eac00a800d235a0a5a260c4ff10cd082e1058eca819f13047c6862d1f25002600480ce914f00249864637801218da1cbc009072d0836004820c89530024254442f801210ba096c0090259229600491de84db002413648a18012385a431c00910c519ae004866a8127002404941ab801206aa146c0090519056e004815a8e0f002438342ab80120aaa276c00909d9227e004906a85d7002417547ed80121fb2418c00910610c860048320846b002411a482f801220ba27ac00909e911960048464902f002440b489d801246d2186c0090619226e0049278823b002408e489980123fd21d7c009075d082600482088543002415042a380120a8a449c00926e9031600480c4911b002470541f3801207ca407c009101d0c6e004831a84bb002412e431380120c4a08fc009023d095e004825681930024064488580122832116c0090459220600488c88de3002437842038012080a118c00904611fe600487f88bdb00242f6487f801233ba197c009065d1b5e00486d685e70024179420580120812344c0090d1121f6004949290f70024a3c4879801236e2439c0091cf121c6004941c90df0024983478580121e12432c0092709029e00480a68f0700243c1485f80123b7a427c00919ad21360048d86829700240a54533801214ca420c00919c120ee0048d28905b0024692481b801231b23d6c0091ded1e960048e1a8f4300247b34775801231d23b9c0091edd1d8e0048f788ebf0024748475d801230623acc0091b8d1d360048bb882630024098422b801208aa19ac00906691d160048c6a8e8700247b1473b801231c2396c0091df51c160048ea48dff002477c46fd8012349a377c00917a91ba60048cbc8dc7002461446df801237ca36ec00917fd1b560048d028d670024620433780120cda331c009186919660048eec8c33002462e45f180123dc22e0c0091d7516fe0048f4c8b23002463c457f80123dea2b5c0091ae1155e0048f028a8f0024666408f8012023c3e8451f80d2255a220c1c50e750ba63178c4a84471104004822305d2349a111c2231075110603c8f17042e350215fc0091a52086c15f41718012029c0b884408a1b1074984445b8012253a214cc3f241a15fa1d2c0091c390e46004850c86eb0f6c22d43338012147a043c009010d0c560048333062a)) (q (ReplayFast.packedGroup 6 0xc467fd8a0086033fec4a642fb9ff6280a171cffb14090b367fd89ec85673fec53c42b19ff62af2157cffb11550ab67fd8b18854b3fec4cc42a39ff625c2149cffb132d0a367fd898084ff3fec4cd42599ff60e2a128cffb161d08be7fd8b1682e33fec563415b9ff62b1202ecffb1585005600a84fb0a0209c4a458391022e1fa200ad48b04e209fc12c889d0c8a213c22481910dce08bc0b883af0d3601743e88015235a0eec01283eb08ca0a3202ec27f04e2157c2ed83ab04b22274373822f02e20ebc020869b0d5e19140ad863d0a7a01741288259045e0ebc02083ab108509fea45809484e3522c10f4259843e056c1e74251819a09fc2eb83cc83c719140f1420f8256213408981171f81080e1898649180907860f6814083670d3403c4193882600920b2c2390721055e3f58024829b1444648413b953237d209ac41901db43a401240a58e260ab2003c17f18f60c140034049891601240bf4065826a1f22030c141072215842f4402580ee053409d80a5004a48945694025804a04ec0308077166901860308025027600342a88b34804b01dc076806501b21e3409d80a504ce05340128a9d01d60bbc9488ad280cb029409d814d004a2a741b080eb05de03b448188ff04ce0e741b892911ffe1ddc033806515a6042c0868fe70df207ac9c6874901620784674414d82760532076c13b166e04ec076814d89ce26a2076c0a5027600940768a9c804b029403b813b166e053456981170c3a511c4d480e904ce00940ab84eb069a172c1ac807910e21e442f583c3283e2cc20abc13b135203a405281171202219c06c834b05ea507c1cf8b310ef21dec1bb870f101e1d6c6c886b904d60abc5a286830d8a199c508859727bd0096052813b00ee2cdc1a5861d00ee04ec59b80a5029a2b4c59185c9090a009408b807922921c3c59886ab07d9053603b813b029a42044d4414da44a029209ec241274a1bfa076c0ed06c213aa09dc13d026e053409e8515014a0594273813b0936114c0ab88f711f22b3c4d28b1f24ba0d0406e92a5100619e433b85cf098d055e09d80a502ae260c4cf835f1fbd055e0528267048a22bc4588702827704f49ae80a502760d940ab86ad027a03a444d858f021213ec09890c11f723edc06c872b0cea12f42fd8d91037e2b3c0808341040609120b2c0a515a20d7c35881650526489484b8851134d05360d080a4827b053409e80a50342054413389a4829b053405281a111ee23e43818b32829b04f413380a4827b029409e8365029a05941ce81b301b2227a09ec13d0d5a0eac107814d014a064c08b815102760bd4485834b073e268c3bc8459201e21d44cf80db0d8908c617c822b80d20f4a107c0a5041e4f844478891005605444b9420f814a04f48378a9a832702940d08151134a23e447b802b1665059617a80a4829b0544052814d13060594052835f0d620cf417a83bf284e0e6c84b89a302ae1de406c900f20c6199c4d3860525423e044cf414d829a029445888af15a200ae074836505ea00ac2748ffe829b10fc052413d82a2269a09cc2f52269035e059910c814b00347fd80d702ae139c4c880a1014a0acc03b8afb15e203a457b83ef0bf604f43d58abb15f220640a6913281af3fec03b8afb15f21ab40528af10a12139c4c8944d15ee172406b8abb11163fec57b80a504b2045c5788af90b921a0c09c414d9ff602945788af915ee172412c81170d5a19d433d8a8902730fb457a914902d201e41a7801324e605340b340d79ff602945788af9289a2bdc03b8afb09ce0eb44c840a580ee3fec57c8afb0d5a064c273899111aa454c107846d217a026405284d907b644545448139157608ac1e2860b01ae0ac457f422b9ff62be48dc8af482733fec57c84e7022e508c27a89f925320bdc09c8af4841f3fec57d8af909ce26442fa80dd041e2aea06ec7b906d60372107cffb15f62be4356917915ee064c30b86110832235408b860d25321e1457a85cb07d9064e7fd819300ee2bea0c9cffb09ce26440ab80a122f20d0c57b80e911aa17ec09e945b15761c6c3d88117113e03640c9845d0f660d641b693ad04f6032454487ab0d722be440c9133168a05ac33a89f915ea0bf40b485f921e1064e7fd84e7132245e457b81570bf6516c3f7887715f100ae3568365005504ee0ab819312e601dc4d481a1134a17ec1a58a55133e099c23f94271306356c17a89a3031204ec1e2929905fa171c2e583170ff5064e0ab807713523efc0b2c1a11349055e0ab84e71341055e0ab8acb022e05940bcc0d910cd05967fd8af3165201dc4238b2a82af3fec9128af2826b14442c840fb989e14445fc400d8dda0032063c03b043d02460068649043d020e0f5822a805f09c40ab400d805e0034048808308e1024604a800da79e0032046c557017a14d2006c165011a003401783ab018e05942f286c902f2064c2f18231026a196c1c881eb03da3fec1c88dc1288651341b9820f012208b4173830127e6140c3ef8109054603ea006cffb005e0eac0b286c902f2064c2f18dc1046204d41a88c13001a0dcc1078250846305942f183ab032605e436485e5005e1a343398bbf0d4e08c418882570636003c7e08872854722cca3742319ff60eac25b8301031e160c1ef860b043b07b41c841938756059436486a102f30594323851282cb) (q (ReplayFast.packedGroup 6 0xf0c95f8012816b0edc263834308f212d41e14049834e0124495892916b61c0c5ac4049809248945758aed1186231c3814049893e03a408b81ab009202d41d582f5253212d40128b870e5e03f438d86b7091610649f484d9264902d602481ab01d20bd405a80250e5e1c6c6c88fe70ef64efc9c7809902074fa47d685f50f0e228a05ac049035602d41a581030e363f9c9df809901422d4c9138fc882070d2c1a482f502062d4c24683d502d228845d0822a82d328c40098063114610c407f410386960d240b482f501d202841ab9475277e01a425d84c90e5628840818765051e004c16040b5809206ac05a82f5091a0f540fb83990bea1ddc6eb846e816b01240b482f5016a03f20b4c91312221c0c5a340fd96a624744908702816b51d42648f30809306ac0748b5f06960bd40248b49016a1c7c07e80d920c6199c2ee40fd81d2429c07f8b450976018c511886d22e902d6074868b0049012649f811701d24a6425a80fd004a05a40358b870e5e2d5438d80491fce1bbc05a93be83570d941b088a316be0d6443281170d060d2c17a889f01b206ac287860b0d1207d45aa8b87004a04a48a4814083570bd417e81ab1445069e4de8209034e15a2104c9c3138a4f84451868305ea0d2c3568845212e0e6482080d90ef21dec2669063201e36443338b3b0e5e14240128129135d069e08b8359138a03244e193e111460bd41a58845113e03640d3817512aa06ae13093651689069e44f80e3022e163c341849f108a19c425984f5031e069c10480cb0b7e062428784d90d321444344840b215e2c9a0d3c68305fa4af434e8955104e06aa09cc0e90fee04e41b28505169106760f58336833716a4012409f813e066c60f81a71d05066e0cd819c89331264012462f89260092304c60917ae02d45f24609817202fc65044ef9ae634cc0588c7a816f13bc30480b7017a3282304cbd701662f9224ec0f7052d104e2098dfe872f0e5c03c4413981602f466342dd85ba104c6cd82990eb1104e16e8dbe823b127408e866087d7182414b41ff8e0e19fc10b81ff19e50f965fc8e7f017e32e2186c413004a18bc1f2830d188d0f961f283eb188918be209862f004918fe36d825887d30fa4626462f9e2a31241f38f0e85d30ba4046433f867e0232174c2e90c5e1ad22fecd3917b234fc209863e841b083442f40db81b614f22eacbfb0049162e246802483df07bc1c845259b223a9c8a580fe8a3b22846ac864c8a33045c29e89db232113b603b825886cf045c19b435b86b60d9c18043e99e420fa478844df852e0784305449582ba103e40b84ec86c71bdc2a3430d9e1a0fa478a42578e7a182a10dc4f90a02137a100c40f00490236100808d040205fc109c4730a22039c05e86e8840305fc35986ef0436084c10080790eba198c3df86f70892191c3248256857f4d0c0124257892a0c3401241458dba14641f487a4809705fc32480790c8618740a0821f057e14740a2804b0f8a1cb2025c04b017a409441d4145845a1874359873b0eea15042b685af028a010c292825707c6484c11e87d30f861d142a487c10eaa406c2fe836304d114962d785410c3a109c29285d4828b1dd42a086b3028a14963f087530de90afe0bf864900f2190c2928025057e086e359821b0ddd0afe3248079057e0fa42c580bd04e220b22c5c2710f59149603c82bf0a8218741f182710a3a15b42c587d30faa15243e587db028b1acc40d86ef028a1dd228ec6e30e0a02f4420417f82fe147437f80bf0da9147606180bd0df905fe359817f01821bba108c211044d13be6218d050162358a172c21f0aba184a164c6e505ca0c3a055c23d072101f62c7851d043e02ac09880390a2a01f429282c90c2501f622484ef00f9149688e807c8157163c28e8391022a139c05586550a4a4674057944d26ba184a32ac23d2339149628e821f0aaa0e442c78117072a1f7c098852525f2157427380770852376a055c51d043e002c05582c98aba157c16440ab8b1e147427d84e7022a0e448ce80ab043e16ec328c3ab0d5e06fa320c1ef0d5d1476098881727060c5c40b85670593322c096419f8ada067c164436f8c021f320f4c3a50f4a0f9428c417d86de1dc43a0901b02fa147400181e88c7f0fa4012463d83d6050231dc49f23b5184e10f92df0721181e7a7802480e301c401246059f920092301c69b20c5178e1ea80248bc300542f241b38b9606ca2eec9cb231a0e622edc2410721175e12081408b1b3fec2c6427d9ff609f22cfcffb0b3d07267fd81c8837b3fec0de43e19ff60f82069cffb01a5173e7fd92468b473fec43541679ff6059a136cffb04d90d0e7fd8342858b3fec16244c39ff6130a2cccffb0e8d12be7fd84ae891f3fec24740899ff60222178cffb05e10c3e7fd830e88533fec21444679ff6119a2c9cffb27dd11ee7fd847a81473fec05145899ff625fa2b4cffb256506e67fd81b88acb3fec9de45459ff64c42299cffb184d149e7fd93148a173fec47444c79ff6239224bcffb105511967fd8a9488bf3fec54944539ff62c1221fcffb13f5107e7fd8afc87bf3fec4c943cf9ff62a2a1e1cffb16010efe7fd8b06876f3fec58443af9ff627f21d6cffb157d0e9e7fd899487173fec546436d9ff62c4a1a0cffb15810cb67fd8b0a864f3fec58a431b9ff62c42189cffb1605) (ReplayFast.packedGroup 6 0x4c03382b31106221c133807709ce2a1c4b7802b150902a6051917900ce29dc53e409b815229dc00980a905fa028c03b809b02b60ac429385cb01420eb416a848b0336178c0fb8fe10762069c333834109c20daa050c15b00ee05c40b980a101ad026e051809b01d62b6406981330026097c9b58777279a2b8416a935d0916178c0a8910522362632099c56509ce263204dc01304be02a417e8683069a172c03c876f0136183c1cd409b8b960bf43bc877d201e1fd436186671fc2161404d819a8153019c1598a850152004c03b84e712de0c3c07484ea8153019c051917914f9028e051806702662a140338077150e0684009848504ce02a2099c0a314ee004c133848501eb0bf4a4640eb80ee2bba051c0a30b0a16940cd801300d6120c0ad85c901d601dc293850909c61c74390900f0f261b041fa866707620ecc645834081d7028c2c2819b02b6169400980770a4e1724284848300d6019c15980eb0f1e403c360838303ce0a32075c4e307ea3d2c1d883b3020245041a040a382b61424051806b09c6019c15982fd0d06109c53b80770026149c35285c90cce1b0440687230f6e207c1a084e70ce20a34074810101b212dc2c081528147019c15982fd0d060abc21386a50cce056c28480eb00e201cc53b80770026149c24285c90d82200c051858b0bc607dc3eb829681d7142403382b30d060bf43528667084e29dc03b80130a4e12142e486c11006181c051406780ce511403b80eb051a0ad418780eb00ce1bb48bc944d07320ac41d680a1099d03ae03382ef034201dc3769445289a0e644c78b8715c5019e009806701d601dc07a82670b62139c4c740f580ce26340758077002605441338aef0a2a3efc778858b15c103ae03380d789ce0a32033c01302660ad403b830f00ce05c47d6845d0f321fbc1d680eb0b16178c0ad822f0972445427484f101323f5c23782b10bea035c8c340eb80ce04cc15a8077061e05c47d6871b04b203ac24388b91c1a0a6c07a43998932144a1c2c2f507a50df637d8bbd096d0dee0ba84dc86f300f48fb81030a26520434a83f286d7141c2554207807a081a1abd179002505360368487029a1f2203dc7e309ba01ec0b542df804e180416f43438b6a1f62160c58505810cee2f28012857b0f4487085e2846313ec43341798ef636440bc80fe83f307e41ce84bd102104362f181f68217098411840b980be07da04ec58503ed019e1b0826705de0e743bb8fe7277e02743b082bd0ef636443bc879b26de043408584f109d20424a1e906f02660ad40bc90a706e2138403380b901620cec193862f09da34ca19dc43d0872152c1d4878a864f01dc56d43198bc611ba188c49f04ad0b860cd82d98bc60092160c3b103250a9617780eb00d20984375428f804a49a40fa428585b2374a009c4e7002509e62f1846a84eb0dec30c425b8da60ab2128c3190a69008e0118284845f1b342cf422b87c60f1a104c3e30799081e1f183c8804b104401241f7881600920fac40d004907661e080248393100c01241ab880a00920d3c3bb004906961de802482eb0ffc012416b87f600920b4c3f90049059e2d3802480e701cc01241398b420092094c595004904962008024824716740124103880e009206fc4090049036e1ec802480bf0f5c012405d8d0e09e2024c36b0e49004e03b80130206270a009c1030092138402e805f094e004c03180690e32288424985a91462442c26c83d1040e228c39b818305fa07649f382e080270124009805f06ca036c5a980a1277e1cac6c885cc81b70174024801300be036c06f848881b70d94012842116a6036c04c846d01bf17d4262871b0b99036e01280df0709017e0818b5e80bb0174451804923060df44e190f516bd017602f806b004a0174009804901b6040c4e190a50271040e00980490a0e507c0b5866d01d21ed44e2880920bd036e02480df0026255451188471441017e00982f50026012406d812300be096c27080e906ca041438d8fe707fa4efc04c949502062baa091c0130246012206dc0130092036c091d49516bd036e009804907a6017a02ec01300d2012402e805fa92a270a02ec01304c201a417c805d07a62d7a02ec013009201a4a4a401380920a9419380e90026048c1884013845e012402e8013092616a419386ad098e129c0e4858d07da1a0c17e85c700be22b413a401380920c9c25381c902d61ed440480130b1902d625c810910cd01761528327009203a40928024809301241528251045e02d41888069093e131c26180fd00ba045c0949299096a00945c383b701b6420a094c31100d203f402e8117229204a48cd9143062e1fec1f0854500f104a61e1831100d203f402e84c3098e009429981670a4a126c4ea88a306761a2207ed2a5097a115205ac049045e0c9c35682a501d2094426380b500ba15a4087923b24ba4a9488187290e3619d425e84c911461dac22a8ff100c6009409485a907863d3c43683b6816b045c024822f064e1ab415280e904a2131c05a88a3034a12e44ea8767222a13a46c8826b01320284740872f076e009425a8fc50a8a13f40ce40b580920a94128811706ee032407484c70d061164a1182fd0bf205d426c90a30ce2058c8f183750bea0edc05a940b0e36200c00983c5025209d40128379003d004e08b83770192131c0ba8667064e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7410b8001044e2fdc042815902da030405281cd038a2b245fa83930006104c2b785b3242a1d243a081812036001415a82b70066300c07786570cba3fcc2a78c0c81df1b747d3829b17d500ce22490fc8007191c8ce8463049216d408388ed0d9a0c1c15c817c8003303c604814117f203048ce80010482192c209862300250006604814117f21b745e7821702da05bc0608473014a301c2a0862d0026190c1ca841317ea076c2b78033094e40ec36e82170696246c0bd83b90fba300c2a481532406109c00080030f7900ce2d7862d00261b7410b80ef123605ec10487dd18061524468803281df1a6c1014047980e2fe436e8bcf042e0304052822717ee303c042856d042e46741d586490026189c2098463049223b418380210f9e50bc3a482b50e82047c9018047004e03bc05740c38dba0a9c45b40c181d6030406183e481e313640fb40eb9c7602ac6ee83a5054e0a6471c869b1c2502ee1838020815737e4075807d014a02ac6f583a501e2330405d8e7f010a092412381cf0396389c6f28e331c260c1c15c934e81e338dc6fc80eb00fa02ac6f583a5198239fc04281cf039648547198e13202e0e4c3a78b60815702ac6fc80bb1cfe01f4075824101e102ae4188ddd19820e940528df9017639fc055807d0bb608e471381331c6e37941c787330e6a15bc2a487511e6a09a4709862726b504ce1d288a91c660a640e88e1281e3089c0e7809681d70c8407880eb00fa12a419986f702ce00542e2819281e312a4190876d066503ae07583a5042e3302075c32101d6522c078821903d21da404640f19c6a38c43b483e7181103ae19086370665034e19e834505f5032e1b38309004103065e78bf901823012054c395028102960cb807c812f0a0c327801280ff0bf40c54067825202e2010c097004201a442b885500fe01dc4fb806712961c0c4fa40678042025c03480670147420417f40978042019c04b82ff210201fc010809700ee27dc0d0801304ce0e144a5409780fe098417c8097073a1ddc7f384e700ee028c0bc81092182263c0ef946f0b21028e03f826105f2025c1ce877b1b22173405480d909ce01dc01086ed0026028c1be9063041e1a6c28882dd090a121c0ab8adb07a6261204bc0a901b201fc17c826109ce01dc0108359095e1a0c0068013012e0294131877b1b22173405184b720c6185434d80f10c320634877409780ee01fc17c82610756139c00680130152036425786830042144c05282630b7e1d342c8817917361c2401d809702ea068c16885c0815301fc17c826109ce01dc07f8d910ef60e7c052d46f07a60d2c57740a395d20f4c4c4409b973602842f180390462137203fc07f05620084166806900ce0acc341807702e2026c28a911302a2004c0ad828d090a09940749455075a1f240508fa91f060d02050cb9b0bc64b4403a846b09ee1f8a04dc021059a01a404d944d0b16004c5cd85870142053460340a18042019c15982cd0136162ca26801321020a3407484e301420ec4380879707425002050c0210136162c5cd807f05620b3403480a107660d0464584b706fa1a7437982f704e9028601082cd00d2026c2c58b9b18061444642409b80ee05c403f82b100420b341d6809b0932004c132945502b5026e1d6807f00ce0acc34181770dda5114256828c80ff0084166806922f2004c13284e7051a03a403f862f0916208c1d6407f89ce0a3401082cd22f2004c132807702e201a403382b30d060e341d68419089601fc26c84d10bc60f6c2a98b9b090e161c643407f813601dc0b8917900260084166826509ce0a340348513071a0eb420c844b0762019c15990bd1fae469404c807f09c60294380407f848e106422581a525a2009434f807f0195026e8bc801301420eb416a84190916178c234848b083245e41a190608043034c17e86830152004c04d80a3075603ac13382b10706060c1468021026605cc317848b03ce0eb42c28d4282e7034c05480130136144c0b9819b0d3201ac24381c7039e0a820b9c7f9030601dc17e86831fc245ac0ed92d502da1f8c0f286f0826702a400980eb04ce034c1c1828d01d20bf40c1802101460ac40ad83ab0d0646f41a083c5026605cc05e818909621f2439e86f12902182c0d390ae831318bc2458b87075905ce92c8d228267121c06086310336347a075c0d305fa06240b980eb0266232a0b9c8cf02670d2c17a865881d7062406982fd014603ac1938ad902661c0c2398c55130903ae069818901d60bf4341809b02e6079e0c181db004207543f1816d290105ce04d818901d605cc1d580d300ee0bf4341862f03061fe40ed802125aa1f8c378807303cb143441c418982e6062404d80a30562139c146807702e2034c17e80a9002607940f383ad03064e5c1c641e78c5e0eac341841920c2178c22585e71fae00948d281a5034e370439e86f1115a0b7a0f2c1730312026c05182b109ce0a3407480d302b60eac34180a9002601ac4118f83075a0d04830837503c9062605182b109ce0a342c2819b0d32350c8f883ac82e70eac069807705fa1a0c05480130136028c352819b00d6121c09984e701d6056c0b8828d01d20e347c183ad06821064245883500fe1c5a075c0d305fa02a4009819b090e139c03582f501ae03ac1e9898c82670ac456c80d785ea0d2c0c440d38152) (ReplayFast.packedGroup 6 0x135c2ba80130a7621bc3728487070e001c1878c651e0902ee04881bb010a060c129824d03da052402187a31b9207bc05d886f20c6219c27f81c5015e11a426c84d70aea058c1648314838b015c14840bb893e02ec30541a384560824882800b015d05260a48183810a071402181ef0306010c1c88161012206ec01e91f70412150c0b586af0e12068c26e41c5830600f4021821d03de0eac0708027075602440dd81c18d5e0fca0c3c6af0e11060e0488043072208f43854085808602440b98183010905ce01e815b872208e4385408582b6057c0488043072208e4042829700a61c2a042c043072208e410f8091037608740af81c1030e061430580270b56030c10492ad019a111c042816b02e613720e0c043072208e404892430109060e11b839082b70d640a48183031e061c17f835b02b600820c1c35902be02440dd804303de07040e2818301060c3a0e2c359085214f413d41c18bb2174a0ddc55f0ab2025a0adc55102b506c613e894304b506b62af815881ef03dc1434093894a4f440728092834750ec4334189850221e20b3c1d701a6012a0adc1b10b9d056624f91a90461011e2af80468123010c12e821f0abe184c021809082af010c10f4147843e157c309414382b6002431886290ee5046e2658012808702ac08d8043226e1bea08dc1430236010c2b380ab14921bec43481470156159c02181530dda0e620a3c76d02ba47ec82885ab0242061431a9063049e1a4c39e4143815629242b3804302a61bec0ae889b029604c428a851700e217cc8ce805902ad038600b80e1052d046e08d80ab0ace010c0a986fb0282050c06d8167002606248ce851b028e17cc28883cb0476272403b86a10fae07ac11f81588313159c434815d0c821cf20b3c167093200920a1c14101562924021815d07d5046e0558a490ace010c0a986fb02ba01c426f40ab8df6010c2b3815d028602ac038805500a208240c48fda8157046c05584490a3502ae055811b0262219c27f844d031b14441984159895e02da08dc0ab10ce050c2b380430df621a40ae80590e7a046c10490630d221a4c0ed411b8c5e43142ef86ae8157159c021811b015611242c7800102ba1c240a0815d0c8102ae0a1811b21b6069c8bc8013090e02aa08dd1790026050c86d81a7090e048425985670df621a40ae81590a26046c0c681a302e61cf428d41a38286159c434815d08361abc39e870a831b05740e7847d07e605cc20d852282e711340dd850282b304840a190db22f2004c2b386fb10d2057422484430a22140c0ac81cf07e60f2c32f818c82b305740a085c306621cf432f85d903d64caa0a1c5670086057414b81590412182c0a185e503c1050e021815903465204009848702e504fe09f8142834705740218567052e0564104860b089207820acc62f0086057414b81a7287605642ef81a3115a06b20ddc65f0d8d06b6021815d052e12540d3943b0a36050c057843505b1050e0a18dbc8347159c434815d03450566021856702ba0a5c0d3943b0df621a4226841b02b2068e0b586af09b905660cd815883431cf419840cf819e0e5c14e8e40831b16f42bc85288317161c0368c570e760c2461c41898ff21aba0c0c3f109760fd20bdc84b18c205ec634417d885e00820bdc51117f905c632f932a829304440b88151029105e62af85ea82eb057416d822082e336f409f84e482cb3b9c1828f0482b700243a186270f41055e1d5849f0c16095c038869703b5046e0b8852102ae0594295811b0a46069c071815b06a2072c0b9c06b0051056e0ab81650bc201dc0b88515024218ec3f3852b0a4217ac1d5817302b5046e0ab81650bc21a0429585210bd605c4071852d075615d42fc869f06a2145403b8fdb024218ec3f3811b0c0205ce0f8839082e312cc0b2d0af0756056e305849f0d021f8c188870a82af14b429081570ce6431422884b310cd055e0ad852d02ae0eac29585f882b7087c0ab852b0a42148c0e581598282025c120851a82af09bc22840b198c202c46b5414d88ee105c21b88010f360f443f88db5004904ce2a88020823f00e4a4040ef83d60082061c4a509ee13ec40980268183191c2bb853a815308fc11040858c1213ba019c05f0049000e1a783490659000606180c1014a000400180850152104c01980ef1bfa378c30e82730c961f146fd40ef814a01f4254816d0c3a02f46628cb5035a1474325811e818700cc07780c08067004c0548413000601f400080c108e609cc1098033042220f409981cd0d32053494940338152104c042800300fa000406180bd0066073434c8ac9053a33220a6c29d159104ce05e86231989030e19980a50185047e3e28cc281df192413940c39bce378c5278cb88153000c054919d0ac216d41d5849510d202ee357873c8153175c8ce4085a33a091c139919d00fa000c0e280010182104c05482390ac21924199801302da00cc36f8de7233a01641d58243030e060c47681f30175011e2248152806702f43138cc2800b0f2c3268012800746741c8823900fa000c6ea81d304e61b7c15385fe800701f40e98001017a1ba46598273054e1a6c664400180fa000400181d317e6030c1394003a33a01f40b2800197f21b745e78217233a05b4000822717ee02140018c07008e2fd412381c108262b2431392150eae06ea001cbcf17f2)) (q (ReplayFast.packedGroup 6 0x20fa0f3c4230041079630e84be83c3116c01041db8c3a0ca20ebc70f0041074e30e848e83a318740fd41c5913200820e0c80f0041032606480208113187418180888377187440241a586060c3a0d1d447004106861818588832f18743b741958c3a151206ac30301a9063e30e9148831b18742f64137826e00820c5c61d0fc9061e30e87d8830b187482841838a7e00820bfc61d0f7505e630e838882e721c40104171a84600820b7c78d004105b6306802082d31e1c010416790ca0082097c61d25b9046e30e92e2822f008430e92e8820f187496140f98c3a3f4a069c27b00410316181873881831aec01040b78c3a186a053c6450025023e19a802081030cdc010407f822e0082036c2770041015e1bb8020806b36542f8401980321abc3f1401f839e087a008c0190022520200ec01d011e02441d587f9003e14442c7887b0262179c0b4401f811e18bc00e8b9b0ff20eac24584e7003e45e4062803502820e442f3803b039e072ca40805d0c6a17642bc82d2806b18bc00e8b9b011e122c273801f018a1fe41d59179006a087c11a81cf02de0174002823f0af2381a01ac08f03d618bc00e848b09ce007c06287f9075611142f38057006a14041da405b8026073c37b8d7f0c5a360202bc08f0122007431783ab0ff2122c273801f018a07ac2278785006a145c09081130a02089c35780570a5a03143c4887280af18bc24584e7003a007c5cd808f018a1f8c28b87f922f2186ca2f84dd01f2016c87c40358c5e219c843803900ba17640b8401f809e431ca40401da2f218bc047801d003e015c03f806d00d6139c213807718462f7401a8c3b047a07ac214832280db004c0368265189d01fe02b833080b70b5c16790870242029a02bc4e70916023c04885110b1e21ec09b8131113613ec2f385df004203643288881068a0cf40b3832c808b0c3c12c80b6803f139c245808f01220eac00f851110f6226c43e85e70bbe1abc0df919c803f0eac00e84e70916023c10f83910bce177c357801f0662022c18885f6803f023c00e821f0bbe179c3578077091645e40488231008a0a5c1c3818525a61cf4136810704a50076047809102ba015c288801d025e08c42f385df003e05b414b86af0341007e0478091003a04bc11385e70462007c02b851109ce122c317917900fe14ec060805b0a5a15d45d290930dae22ec00582cf266501fe0478091003a04bc2ef85e702ba1abc3c68021044e007c02b851122f2004c273848b0c5e42cc350800b059602bc0c580d30459007602b85110916023c048801d089e13dc20d807f0ab6089401f815d0d5e1a8c9c185f90cde50ec86d811a80ff00740a080570a2245e400988370795007601f801d06a1016e2b9853a803b139c245805b002e0074057818d00ad016e02b8121011e21848438197044e177c2f3803f0a2205748bc80130c5e02440728c8b0cb61b1c03b88890bf21abc03f829506fe0cbc19882570492020402d83e9142a3124756832b1d8d016e02d862728e5016e64880bd08ad015e0ae808f0122163c43d8131102e16ac2f385df233a015c02d814682d300e40c340c596f22dec0598bb2811f023c10f8141018a13fc08a81170a9a1dfa062c08f0b1e1444238408fa2f2004c12f83ab02e61444317848b09ce163c09b8169022a023c3f680c5097e48d20b9c363012905a60468021067e0d1c13f85390659059e31784e70a5e09fa0b2c5e50291058e3f281790325057e105886282b7064437b81fe82a713dc225414982ae11420a3c82121b5046e3578597033620a426e40e184e21142066c30328de0d1413f40158c8a00549fa40bb82860c740b286251dd60c147844015802a055a04fc019007a0704104407b8bbe11d202ec7e32901014e44f8020800f024402180070096014c01e81730fbd014e048804b0376010c0f7805300ba0eac2a1405d8122010c0f7805d03760eac357405d80ba001c066819700f50176021804b000e014c0da80cd012206ec0cb81ef09b2136c0288583117616b4167839100ba094a029c091019a06ec003804301c214b40c78391032e027c029930302be02ea070c0910376001c0cb80cd008607bc0af86af01c2014c29481950946137410e860081c31364268807a819b024402580070086056c3ef40bb8e96033414b409f808612943a583908097001c04881bb008607bc025821f072207ac04f81a5015b00342f4409f813e444c0a3409f832e45e4289853b0d3e1a64296888c8097024402181ef0376001c0cb83ab0d5e01dc04f815304120e448bc8513093e07b429d86990ae60dbc334860120c6012c39e91b2813f05a402181ef012206ec003819707561abc0948529094613740068013020601dc1c8851303da07ac34f86e106de180404f8e4d04b20c3c3148e648097094c12781ed03d6180412c40078122001c02580858ca6046a025c04303de02440dd80850306372412681ed000e025c2a181490f46008412981630bca059c02092ad01c202ec056804a82cf010c0f786af00421cf414b803d02cd058e0098143012e00841298dc9037602ec06981d7007a013c15d820902d642f405740bb81a607540eb869b009e1c5a003c08503061e8c0038091020605fc010819b01a5001e021821f029202140c187a3004209340f68253012206ec05d822b23ee08240d185e50082) (q (ReplayFast.packedGroup 6 0x2cf45a585150bc605444d8810b142e066c02a407b80060034242802b03b606541898059869e01e2028c003001a076c0d9402b80ee003400180510756121c23f848508e60544015841f08a60f7c18980e900f610fc034808100b24a9492e80dd097a1c6c2fa810101da0364260408180060034242843f062611fc20f848708e60f3c17883551c9612e4881876709c20264084826b029e0c640e0837d031e02a203dc003001a121c23f84850056107c2f1831300a205441ef845308e60eac0cd82d903ee01cc021804b079e392c881809901de09e408d8220805700340018473090e01440a883ab08fe1214133802b167e2d2c4d985e3048a03a403f807b03360b640fb806300e6012c55382ef06c21bac1b884e101b2001c0a786170bdd01ee0068003090a00ac02881511366099c23984870a262d2c122847f167e0eac50c82f900d201645538361054a0dc427080d9029e180c83184b703b2020434780a080b3014c001800d0d0601fc24385e308e601640fa82d90ab201043eb8159025213740c181e70c01016601c80a08097000c34182fd00963f82015c00d0006099c239848700a205441d5847f090a00ac4d889ab0b62178c4ba868300b225440cd82fd05b207dc7f0807300971f5c025849d03b901660068003090a099c2d889750d06121c23f89ab0bc61ab417c806903f20d7c0eb801d29560b1c179402b801a000c13384850216016450b885d10b600aa02cc00d0006099c239848708fe12140cd805900f61a0c17e86a50fae07dc2f18b3d1212241c015407b800641bc5528897112a00aa02cd22500a5015601280630709014623985148097000c2b1403f800617441a7882500f100a626e8fdb094a0394118402380062d2a00ec057038100561a7808c8027000c0ff81910eda088a004cb9b00ea036c0fb400386ae000c009801d0012010c00a8487004600a418680bd0bf9008e00a8009003a000c02188a7007e11442f3815300f6014200ac00909ce00740018043114e00fc22885e715aa054c0d79083215e05d40ae807b002617540c980f10d5e0064328804b08fa182c0e1802327b2092c10c819c80130074001807b0722058400a8009000e00f42ed81490bce1abc384886700aa05ac04a805901860da204ac00900aa069c0018015007a00741c881490bce058403d86af0e12436c4334055803a002400a803d000605242f3807b013e5202004c0150006007403d845102a6229c2f380390012014600c94808013014400e844b083213fc0a98357001201dc0f8405189ce00742258419002a229c01c8003072211442f3815315aa03bc0f6816100f60d5c009814300a2175405c86af0032194402586c700b2034406686650d3607548b5870d00ee08dc0d280bb2476099c398846708f620746ef4051803a000c1c88451002a229c01c85e702c201eca40805500a2051a00ac3570006004c00e8095000e00540c94095803a176c385404b803a000c03d81530096229a011c02324da009a001c00306ad0026009801d03ed000e12f8013003a00240ad8003072219ac0f2862502be050a001c01d0006002600e80e08007056c243847f0376004c10185bb0abe058c0c390af114e00e420c80c5000601540fb40038756097c009801d004e034400181c5016e0022047cf2f0aae1afc795408185f201a40bd4059843a009a025c039003201d200ac01d2091004e00980150102155402582350316074400e8391049e11048af4013802a020402582350556020400a85550096085c11a81d10b8e004c2c2801d02fe14340888059026a121c0ad4059815e013c02c824d067e02341ac834704fe0cb423f90ff1671012e0408555003a01ec1d586af00960e4405581af215e054c56a88a70b1e420c053808f0a35012e05f801d012a112c02582410e1502fe00e809508960ec404085c7002a16140318103090e060485c87f30c6617d40034095810215541d5801d00f61abc27b841d0832224c2608095014f00e4357805d003204943058a3e812b0074385808f827e06fa040c01d0292004c00e8141018a113200ac013002a059c00e822d017e0cec85781e90a8d004e040801d0026020404780a70411023e03f8095011e11c20b3c01d08e2004a05fc1e30675023e3c08866810302042b880bf011e121c00e8197083218442f191a502ce01fc3c2816c832f02fc0cb808103d615c400e807b016d02060cb80bf003a001c22880810721065e05f80ee82eb0074021822708a102fe0478175046a121c00e8451034e47dc12f801d043e0ba428d80bf048234343108d0e82eb05d40a08555032e06ec1558212811f0074047825f175e08f4102820d02ba156c0cb81bb042508f6047801d044608d62aa8202811f08d4041808182de01fc00e815d044e02ac01f815315aa42bc04780812832034428d8027050a1cf211ac01d08a2010c0778220845f036c100405b8c3a016a022c3030089059630e82d28027059400941638c3a058a0adc61d02b5005600a801282ef18740bb40218c7a0082006c00d002505d630e8174833b0674010422d8bc2004a10dc61d05c90866181863e842f187410d42138afa0082107c61d0c25082e28c802080c31874030408381060082104c4910025078e0f180128407187441941fb8c3a168a0f9c303052907c630e857a83d70bac01041e98606) (ReplayFast.packedGroup 6 0x46f40618183028100d603b80db0376004e0158683005e004c01a81d701de03040304035868a497406e80e7100605b2009c6670cda0024061849f1916418c35280e30286004a019c1a5053d006e03f813701de1444030814100562ebc827401580361a5c004805102aa0054645804302fd0056019801510fa04c401d8029006a0dea01dc01b001201441a58033002a1a7c098809100760514100403ba1b6226c43e84d909ce11844404035807250ea019c01b0a220056004834b0056049437f400f9916418c0718091008e0162004c15500361a5c004800f09ce01dc06d86ad05ce02fc07491bd0056030c24f8c8b20c6038c06c801305fa02ec88a89d5035e36442c5805501fd004e068882700d2005404881c6801f002403b80db02aa0b9c27184e7017e03a445c91bd0e361c840618fad0f26322c05d83b105fa065c068400980361a5c004800f0a2a21f42c58029002a024400940298fc6047c09840138012003c28a858b00361a7c09b83450289003e0048155003602ac070869f0a22004c019810d001e049c014400f82aa006c07080ab0a2200c408380130d2e00a45cd82fd006a003c01c8188806b024c02e403382c200c42af81d100ad00c603c80311f25004e0708155093e322c0199062801302ac07081550012127c645906300261454019c121030600fc03c8f93008600c61538e92802705dc04881ab0029002600d80130262055400d8013015601dc34b869f0a2200c40048015032600940198043000e134443c80a901f2035403f4009803614440aa80ab01c21a5c34f83ab006a002401d887910ce014c7f18345020e01e2004c8270012000c5e1403580e601c414b403182aa00a45cd82fd039621e49e8805d001e031c0838280805301ac0e3401389ce02ac03b86970d3e46b486d80af00621444009811f0e15004e09090db006a50ec0728029094a069c0408075002622140e583450105020600a8007032500d60208039032500c68d684e721b602bc096803911020d1409b402f834a03c402c401b8202006c0d28058803700d40808155003608cc03c401b806a0e440aa802f017a067c00d8085006202dc74b8081048235f2018c02b1f1d006e0aa802f006a023c01a839102aa067c09a801b19b6352c01882411949006e0aa8035033e04d405981ad00363574153856a835b055401a839104823e8c3b182a71d39067e2ab8f2f054e39b205ec55f0122051c042408f9f3a17c41538e98806b00bc0aa808f006a3c942b0847d1a8e02f4648408f82aa00bc0478561028e11f40cf85571e5e2ecc0008087055236ba0cfc1351a9602f464a412783962e6a047c251011e049c0e580bd105d040601781550b8e00d4080808e805f055401785c7043e023ca0c882f017a0942043c12102f100be0aa80871f4215fc097810702b615542dd85b7005d021e0aa819f025e041c0ad85550b7616dc043802f87560d140be81e105863e9c140802f001e073418b419f80f20a9c1548e9b044a373a0ccc58b01d905563498155034a1a6c34e855d028e021404881158aba02b408393d71b820eac25080e302f204540908709062246720aac21f1aae109434d869d0d2600142899443066205040458463037d046e2ae80ac811b060c08393d6809b073c1b940378a2e08544ed402d9cda162c23983910116510c05782390482013c7578f2d189e066490d873f0e6a00b479281c91e2600dc0aa81a5253900b60de81a5005900c60d2809101020234018823b1d5d00c601881a5009902360d280911a2602060d28129016634f40aa87330a922ad411d8ce680f70a9c78d404d809a067a02dc7e300ea00e402940578abe046c0a380ec8047008c273807a804701dc02b812520de008a02bc081011a015a006c05b001905960b2800c8007000c0d640cf819e00320a6c14d001905de006800302ed074e001820683a3000c11541c580060a3a0e1c00d0006086a0e0c00d0006083a030c00300c200320dec289001906ee00181bc837307ec00641b787ee00320d9c62b001906be00182c4834f07c400641a58006076c00641a3801a000c0e9419d87de00320cbc7010019046608c800c832b26dc006419184aa0032044c00d00060222037c06f0019063e1c0800c831b4bcc006418b851600320c3c003037200320c2c00d000606520c1c00d0006063a0c0ce5b001905fe0068003031905e60068003030905d67df800c82db51ac006416b9f5e00320b3d13b0019058e403800c82c3000c524415f88ba00320adc00302f200320acd455001900de01b800c82a73e7c006414f8f520032097c00d000604ba0a4c8d30019046e08d800c822f000c08b800c820f000c083800c81f303e40064147801a000c9044143800644da09fc0030fad04d6313800c82530994006412584ce0032088c5fb0019040e30f800c820318b400640f18b960032070c5c9001902b600180ac81b7000c22940d1800610fa062c003083d030e001814e817f000c1ef40bb80060f3a05cc481001902de318800c8157121400640a9816e0032053c6330019027e0018312812b18e4006408d801a000c1339081036e26c202bc00300ee015c01182f5011a068c4d8408d800600ac1b2810b142e0bf476d408180062a9203dc00313610156031806b05c100ae006800308e6121423f84870056097c03b807b00a2)))) (q (q (ReplayFast.packedGroup 6 0xd695290591f5a1b3c368838b0bea0d6423484fd01a500ce00986ad0a12171c33386c11006497403f808c8063004c3568509025e171c7f086670236157436085b90b76200c92e820b02f9008e0d2801d00062e6c011868322d63f840218114804700040a8827f01d2000c22f8fad0e36164c39740098026007400080031736138c055815105ce055400a82fd024e09fc22f876710b21c9a001c01d0002054436680090046066c0398071006200cc00181f7021a135c1d585ab02f215747a9801505fa00d2018c01d004601c4039819b001200040a886cd0a22162c2cd8031139e005401ac27f065a06c40af4031815a08a429b85ab02f1008e004812f0b8e007400086cd004614442c581ab02ca00fc01886ad006a004c3568509003a018c00080ab02a204440ac94531f0e04a40dc871b10060c0427086c101d2251a018c013003a018c00080ab02a209fc17d832d025204446bd40238026002405586cd0a2600cc01181230d2a056c0a385b901da00ec018832d02222f1201dc01300021b3400480330046048c0a3815b0b7203b42c2803f0b8e1ab40db803587da0efa019c12f034a015c0b280068047004c004800300460074000815103ee043426b805b00660c041d3812902b100ce00e806301f9000e268800303ed008e000815104fe002400e86cd0076135c33a81f7254a01fc08b40098026007400080ab02a21b340118511001200cc01a8bc3003200f417d803b0d021a0c34b922b035100f6009801d00e2002428580730b56000405580230a2200d45e180330d9a00f404b8067021a03e201ac0330012000400e850b004614443668185006a01cc03885ab012e00f403381f7021a134407c403d800200740a8827f0a16010c025822108be440c0774035830a054413f851105f600d401d84d70d021a0c34b81f72456010c0da403b904e016c7d4803d021a022201ac01305f604a403180ab09aa134c5e0809b020635ec19640338026002400080230a2200740cd869506f210b4018c00102a209fc00e806301fa016a004c0130002008c28880ab01c201e4004869f0d32009e7aa829d1f25002600080230a2200242fa80968033063c0094009802600c401380e9000202ac011851101c22f0c00e80630d9a03747c8807f01f2069c2de85210a62019c00c83b1007a01d40048015082e3d54025847a8063004c01380e9000202ac07080230a2201e400e80630bc604341d880970bea00cc004c0130d5a1424070843700121e743cf86cf1b22202c33a84bd020a433c36040278026142400080230a22009c2f1810d006217d42348319082a02640a480068063004c00080230a22009c08683b10bc602ac0708079006200ce20a846b0132046400a8043205e3d52018c0130d5a1424070801d00c602ac21b80090f3a1b3c6c884cd097a4152013c0130002054407086ad074e060401d40238026007400080ab02a21b34289858b01be008c13f8187074e14243568bc917963e6420b8111030205643d3815302120d4c07c40238026144c2c58023065a065403780208047004c00e85130356162c0708bc91f0a008c0098509032a4974024842b004d008e0098033004100760098001003a01ac055924b0026000400e806b0a262d9c0188091190a008c1d980e1192600fc0288179006a01fa028c015139d00fe25b8121030500c60d281851925008e0098b67190a0ecc18d84b7191619c4043831e803b004c00e80010a2200c4019809101c2162c01f80ab0046011c2c2819b02460ebc0948069012a2d9c64987ef02f2497403f40478402521c0aa91288063004c00e858b0002144401f80e901560544366832d082e04440af819d28161ebc0d887ab0e3613cc40c86cf097a500417d819b0b35007600980ab00620074303819b242e0bea00ec0130a161b34000803f01560544196815f032a01bc3e48359036201fc00e8069019201b417d85f905fa43c2018c0130a2600fc05580e10a121ab402880310f9201a41d7819b002a064c01284d909ae1a94333813f0d8202d4401838b24ba05c2018c0130156178c30381f503361a6402b86fb006100fe00980010156054413f81870d5a00fc0238051074e178c30381f50336015c18080691911014600985090222053416081b6808f14442c58023074d00fe0098151030e09fc055806b00ca033403f83ed0f920a4c2888183192500d6358800102a20a4c0d080e90f72043c394872b02ce1dac6c883bf1fe2162a004c013102a20643cd87f5086e029c1d8809c8003139c0048000804f004c356850901c202ac3cc880308761b041d8866719161662000c89b075604c42c7800100fa044c01c8071004d008e00986ad0a12038420b81b7032216143cc8803086e1b041d88667290e0802004c00902ee1452007c013074e04440b181810525002601a827f030e008c28a8517001200fc149849f114a0174347800e807f09fc356818707d9002613f86ad004601ac0c3800900770fb41494009892e09fc24f800902f6052c17683dd01ee0a8a01ac02301d200d406c8e0d0e36497409b403580d6138c095845500fd008e2c585148027004c04f80230027005401580d70026139c05f401380ee036c3568035007617d408880c5002602ec7d691150e36026445c8604802701dc00980da807701dc06d80dd00fe00d4074802f01de) (q (ReplayFast.packedGroup 5 0x400980150bc602ac09282bf0012002c0b784c1033209e48d2813d0275002e00a8009057e178c00b800b001e181c0fa81c5027e010c24f800b01ee1a7c08e400f800e00040058015057e178c092801100e2013c050800f09a61b6407b8957138e06c40ef4017802a178c00b8039008207d200bc013000e005405582bf0022002442485e3002e07d430381c5027e015c021860b04421a7c04582a101620ce200bc015001201d400b810d00ae055a00bc1cf0272070200ac0130002001c1d580ab024a004462a806b20ce0bd43e489bf093e144c7d48525290201743bd801707ba013c1ce868501ee1b640d840118002004c09280ab002200540c780058086001468440158002004c00880ab024a069410880430dfe2eb47868d091d8a10cc215801910de005400e835d06160e8a00ec4c110de36b437f807f13b64f9c1548f1a8033004c0008125015600445d78561010e03aa00ac001002602ac0928ec50dfe032c77340118026000405581251cce1bfc0e1807a801f2e6c18c400d867a0002004c1a50031001e00980ab00020d2c000812501cd000603b800900020ab400391b906d9001e0098001055a0384004800d068a01e408381f326fa060c0a384ff000e322c01b868f02290026006807f0012163a006c00100ee00bc156400980fe0004004800d00ee0ab400a800f011a1a64289809100261a640558001055a038400a8f5905ee0b8c0cd801f00d60c7a007c0130156000415680e11f9a144400781830aaa0db40bc866d178d003e0138078801b01dc009807f00020032004c01300fe00040048133001b0ab42338465002a460c07080ab06da060c7ac40098d0601fc0008133055a0054352808d0041001600992811e2d000e01280910401000600e800100062e6c0048511001e0244002803f001a00544e7804d03810036009800100060024288800f000a024401f815104fe03cc18d40058002007400180090a22003c5cd8151003e166c00281870346440c01040059736007c0bb8d491e5600140a0821f0166118c006400f802606940c293268013004c00e8003001e144c0088023001202ac063805d0d1e033a011c013015606cc5e04011803e2e6a007c01d00062e6c00881a5020e003c2fc81cf03dd003e00985c70006138c00e8063000202ac0a88009004614243568031001e00cc15186831fc2199c08d86c10b6a16e440684690f2a134415e805d1f520a4a019c023034a007400180630066416485a8a4d00fe0d64077817300c100ce271871b225500c6009800900461ab428481a50b8e0074001801109c603a401880330d4a135c33a814f006a1c6c40193d50e5d) (ReplayFast.packedGroup 4 0xc0318037007a062c0068711213a004c25d801f0209003601b800b00121c6c3908fe70e2a00ec0c58133004d001e0048031002e00f403b80208007002c00381ef001a000c0ad822100ae03ba006c00b000e08740f780370056002426b84d100be01dc054801b210206fc073800d02d1006e03b84d109ae00b40058007043a00dc00484e7003606fc022402d800e144c01b802d0661001e01b802b0016010c0038051008e066c029832524fd014e0cd800b008600dc7e69383096e21fa028c007006e155c003800b0086011c112800d00a5001e005804300aa00dc01580e70016014403b8043006e00ac93f80070a220c3434c829d2525001e01b8009014a2fe40188021007a00fc051800680a3010c0cd805080af00ac01b800d01cd015634f805182ba064c1178511081d0016002821e80274d1c009400182160002027c0f50001001e003851e809b077c000404b83fa004a024d06f000101067788000807f05d4000403d82d6000201dc3fd000100e61d98012806f04940004035800e2ab2019c0b9002500c60038a1a805f001c5584027800e2d5a012c00716b9008e0038a1e8043001c512401f85ea000200ec35f0001006600389be802f001c4ab4015800e26e2008c00712f9003e00389c68013162c004400b802606940c6400989ce))) (q (ReplayFast.packedGroup 2 0x322c28a8037000603ec3478028800f14540488037000600e46fb400189ce00dc0018033003201dc0128041000200bc02780228007139c03b8007001e001c0048015007e004400180370056002c341804f002e01341ac801d01a613e402d4007806e00ac0048077001a009c0008049000e013c01a400d81d2) (q (ReplayFast.packedGroup 1 0x1f240bf81d2800300140038037000600cc0008039217d00160038003006e00cc25b812103060014288804a800f000c03585150122001c000849f0a2e) (ReplayFast.packedGroup 0 0x58003006601ac00080910086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34546 : (runProg 6 (evenMask 217) (s34546,get4 s34546 0) p34546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h87 h88 h90 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1098,Z5378,Z1098,Z1098⟩,⟨Z1873,(R Z6771 u16 16),Z1873,Z1873⟩,⟨Z2815,(R (R Z7341 u16 16) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z194,Z4368,Z194,Z194⟩,⟨(R Z1304 u90 90),Z5657,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,(R Z6862 u64 64),Z2061,Z2061⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7449,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4618,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5764,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2327 109),(R (R Z6972 u70 70) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R Z7658 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z959 u23 23),Z5258,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1614,Z6190,Z1614,Z1614⟩,⟨(R u113 Z2617 113),(R Z7169 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z7811 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5413 u126 126),Z1114,Z1114⟩,⟨(R u109 Z1931 109),Z6791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2843,(R Z7366 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z309 8),Z4488,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1322 26),Z5681,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6893 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7490,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4659,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1500,(R Z5794 u126 126),Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6997 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,(R Z7679 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z994,Z5278,Z994,Z994⟩,⟨Z1652,Z6430,Z1652,Z1652⟩,⟨Z2670,(R Z7215 u88 88),Z2670,Z2670⟩,⟨Z3677,(R Z7851 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),(R Z5462 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,(R Z6820 u88 88),Z1969,Z1969⟩,⟨Z2872,(R Z7392 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z369 8),Z4531,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,Z5711,Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R (R Z6926 u16 16) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3179 u64 64),(R Z7569 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z756,Z4720,Z756,Z756⟩,⟨Z1523,Z5824,Z1523,Z1523⟩,⟨(R u49 Z2523 49),(R Z7023 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R Z7729 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1017,Z5302,Z1017,Z1017⟩,⟨Z1772,Z6654,Z1772,Z1772⟩,⟨(R u113 Z2720 113),Z7255,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4321,Z139,Z139⟩,⟨(R u8 Z1218 8),Z5484,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2029,Z6842,Z2029,Z2029⟩,⟨(R u113 Z2934 113),(R Z7424 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4567,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,(R Z5736 u126 126),Z1410,Z1410⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6950 u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z3261 u111 111),(R Z7629 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5213,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,Z5978,Z1578,Z1578⟩,⟨(R u113 Z2555 113),(R Z7109 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,(R Z7781 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z1063 u23 23),Z5354,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1833,(R Z6736 u88 88),Z1833,Z1833⟩,⟨Z2772,(R (R Z7306 u16 16) u64 64),Z2772,Z2772⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,Z5383,Z1102,Z1102⟩,⟨Z1882,(R Z6775 u16 16),Z1882,Z1882⟩,⟨(R u87 Z2822 87),(R Z7345 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4472,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1310 26),Z5663,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,Z6870,Z2076,Z2076⟩,⟨(R u107 Z3042 107),Z7455,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,Z4623,Z618,Z618⟩,⟨Z1471,Z5770,Z1471,Z1471⟩,⟨(R u45 Z2337 45),(R (R Z6976 u70 70) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z7664 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z970,Z5262,Z970,Z970⟩,⟨(R u87 Z1618 87),(R Z6258 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2650 u60 60),(R (R Z7176 u16 16) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3639,Z7833,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨Z1139,Z5445,Z1139,Z1139⟩,⟨Z1949,Z6797,Z1949,Z1949⟩,⟨Z2850,(R Z7372 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z344,Z4512,Z344,Z344⟩,⟨(R u26 Z1326 26),Z5687,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,(R (R Z6905 u70 70) u88 88),Z2175,Z2175⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7505 u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4677,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1506,(R Z5800 u126 126),Z1506,Z1506⟩,⟨(R u113 Z2510 113),(R Z7004 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z7683 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z998,Z5284,Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6454 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2674 124),(R Z7229 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4246 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1194 87),Z5466,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1981,(R Z6824 u88 88),Z1981,Z1981⟩,⟨Z2880,Z7401,Z2880,Z2880⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4540,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1390,Z5717,Z1390,Z1390⟩,⟨(R u43 Z2222 43),(R (R Z6930 u16 16) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3183,(R Z7574 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z774 u111 111),Z5196,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u26 Z1530 26),Z5834,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2527 49),(R (R Z7033 u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3521,Z7737,Z3521,Z3521⟩⟩,⟨⟨Z1025,Z5315,Z1025,Z1025⟩,⟨Z1779,(R Z6697 u64 64),Z1779,Z1779⟩,⟨Z2748,Z7263,Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4326,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1223 u23 23),Z5490,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2043 u111 111),(R Z6847 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u26 Z2953 26),(R Z7429 u88 88),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4582 u126 126),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u26 Z1414 26),Z5742,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2301 45),(R (R Z6959 u70 70) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7638 u88 88),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨(R u26 Z901 26),Z5218,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1585,(R Z6027 u64 64),Z1585,Z1585⟩,⟨Z2575,Z7128,Z2575,Z2575⟩,⟨Z3589,Z7785,Z3589,Z3589⟩⟩,⟨⟨(R Z1068 u23 23),(R Z5361 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,(R Z6747 u64 64),Z1853,Z1853⟩,⟨(R Z2781 u126 126),(R Z7323 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,Z5389,Z1106,Z1106⟩,⟨(R Z1888 u108 108),Z6779,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u87 Z2829 87),(R Z7354 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4479,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1314 26),Z5668,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u112 Z2083 112),(R Z6877 u64 64),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨(R u124 Z3080 124),(R Z7460 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4633,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1488,(R Z5777 u126 126),Z1488,Z1488⟩,⟨(R u112 Z2481 112),(R (R Z6980 u70 70) u88 88),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3392,(R Z7670 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u87 Z981 87),Z5268,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1630,Z6306,Z1630,Z1630⟩,⟨(R Z2654 u60 60),(R (R Z7187 u16 16) u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3654,Z7837,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4218,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5450,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1959,(R Z6805 u64 64),Z1959,Z1959⟩,⟨Z2859,(R Z7379 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z354 8),Z4519,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1331 26),(R Z5696 u126 126),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2179,(R (R Z6916 u64 64) u70 70),Z2179,Z2179⟩,⟨(R u45 Z3121 45),Z7525,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),Z4689,(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨Z1514,Z5806,Z1514,Z1514⟩,⟨(R u113 Z2514 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,Z7688,Z3467,Z3467⟩⟩,⟨⟨Z1002,(R Z5290 u126 126),Z1002,Z1002⟩,⟨Z1731,(R Z6478 u88 88),Z1731,Z1731⟩,⟨(R u49 Z2688 49),Z7238,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4256,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5472,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R (R Z1995 u70 70) u110 110),Z6829,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z2890 u88 88),Z7408,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4548 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5723 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R Z6936 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),Z7593,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5200,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R Z1543 u14 14),Z5842,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u49 Z2531 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R Z7747 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z1035,Z5319,Z1035,Z1035⟩,⟨Z1784,(R (R Z6719 u70 70) u88 88),Z1784,Z1784⟩,⟨Z2754,(R Z7292 u64 64),Z2754,Z2754⟩,Z3774⟩⟩,⟨⟨⟨Z177,Z4337,Z177,Z177⟩,⟨(R u26 Z1261 26),Z5498,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2048 u111 111),Z6851,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u124 Z2986 124),Z7435,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4592,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1421 12),Z5753,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2310 45),(R Z6964 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7647 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z925,Z5248,Z925,Z925⟩,⟨(R u87 Z1600 87),(R Z6066 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2602 113),(R Z7144 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3609,(R Z7790 u64 64),Z3609,Z3609⟩⟩,⟨⟨Z1076,Z5366,Z1076,Z1076⟩,⟨Z1860,(R Z6763 u64 64),Z1860,Z1860⟩,⟨(R Z2785 u126 126),(R (R Z7333 u16 16) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,Z5396,Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z6784,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2833 87),(R Z7362 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨(R u26 Z1318 26),Z5676,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u112 Z2092 112),(R (R Z6885 u16 16) u70 70),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨(R u124 Z3089 124),(R Z7482 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4648,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1494,(R Z5788 u126 126),Z1494,Z1494⟩,⟨(R u49 Z2490 49),(R Z6992 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R Z7675 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z990,Z5273,Z990,Z990⟩,⟨(R (R Z1648 u16 16) u64 64),Z6406,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u124 Z2665 124),Z7194,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3671,(R Z7845 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),Z5455,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,Z6813,Z1965,Z1965⟩,⟨(R Z2866 u64 64),(R Z7386 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z360 8),Z4527,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1365,(R Z5707 u126 126),Z1365,Z1365⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R (R Z6920 u16 16) u70 70) u88 88),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨(R u109 Z3150 109),Z7535,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4714 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,Z5817,Z1518,Z1518⟩,⟨(R u113 Z2518 113),(R Z7016 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7697,Z3495,Z3495⟩⟩,⟨⟨Z1006,(R Z5296 u126 126),Z1006,Z1006⟩,⟨Z1756,(R Z6598 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2713 113),Z7246,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4272,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,Z5477,Z1214,Z1214⟩,⟨Z2020,Z6837,Z2020,Z2020⟩,⟨(R u49 Z2902 49),Z7414,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨Z1399,(R Z5730 u126 126),Z1399,Z1399⟩,⟨(R u107 Z2239 107),(R Z6942 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3242,Z7601,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5207,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,(R Z5858 u126 126),Z1572,Z1572⟩,⟨(R u113 Z2551 113),(R Z7065 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,(R Z7765 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z1039,(R Z5325 u126 126),Z1039,Z1039⟩,⟨(R u107 Z1819 107),(R Z6725 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2760,(R Z7298 u16 16),Z2760,Z2760⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4346,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1296,Z5653,Z1296,Z1296⟩,⟨(R u8 Z2053 8),(R Z6855 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u43 Z3016 43),(R Z7443 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z559 u76 76),Z4607,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1430 12),(R Z5759 u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2323 109),(R Z6968 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R Z7654 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z933 u90 90),Z5252,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1610,(R (R Z6098 u64 64) u70 70),Z1610,Z1610⟩,⟨(R u113 Z2612 113),Z7159,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R Z7795 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1093,Z5373,Z1093,Z1093⟩,⟨Z1866,(R (R Z6767 u16 16) u88 88),Z1866,Z1866⟩,⟨Z2793,(R (R Z7337 u16 16) u88 88),Z2793,Z2793⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1099,(R Z5380 u126 126),Z1099,Z1099⟩,⟨Z1875,(R Z6772 u16 16),Z1875,Z1875⟩,⟨(R u87 Z2817 87),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4469,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1305 u90 90),Z5659,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2062 8),Z6863,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7450,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4619,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1466,(R Z5766 u126 126),Z1466,Z1466⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z6973 u70 70) u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3327,(R (R Z7659 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u87 Z967 87),Z5259,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),Z6198,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2626,(R Z7171 u64 64),Z2626,Z2626⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5414,Z1115,Z1115⟩,⟨(R u109 Z1936 109),(R Z6792 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2844,(R Z7367 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),Z4498,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1323 26),Z5683,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6895 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7502 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4666 u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1501,Z5795,Z1501,Z1501⟩,⟨(R u113 Z2507 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3437,(R Z7680 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z995,Z5279,Z995,Z995⟩,⟨(R Z1673 u88 88),Z6434,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u124 Z2671 124),Z7218,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3679,(R Z7852 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),Z5463,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1970,(R Z6821 u88 88),Z1970,Z1970⟩,⟨Z2874,(R Z7393 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z372 8),Z4537,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1387,Z5713,Z1387,Z1387⟩,⟨(R u43 Z2217 43),(R (R Z6927 u16 16) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3180 u64 64),(R Z7571 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,(R Z4730 u126 126),Z758,Z758⟩,⟨(R u26 Z1524 26),(R Z5826 u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2524 49),(R Z7025 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7732 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1018,(R Z5308 u126 126),Z1018,Z1018⟩,⟨Z1774,Z6658,Z1774,Z1774⟩,⟨(R u113 Z2725 113),(R Z7256 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1219,(R Z5486 u126 126),Z1219,Z1219⟩,⟨Z2032,Z6843,Z2032,Z2032⟩,⟨(R u113 Z2937 113),(R Z7425 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4568,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,Z5737,Z1411,Z1411⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6952 u70 70),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3262 u111 111),(R Z7633 u88 88),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5214,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,Z6006,Z1579,Z1579⟩,⟨(R u113 Z2556 113),(R Z7110 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,Z7782,Z3574,Z3574⟩⟩,⟨⟨(R Z1064 u23 23),Z5355,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1837,Z6739,Z1837,Z1837⟩,⟨Z2773,(R (R Z7308 u16 16) u88 88),Z2773,Z2773⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z5384,Z1103,Z1103⟩,⟨(R Z1884 u108 108),(R Z6776 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u87 Z2823 87),(R Z7349 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1311 26),Z5664,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u112 Z2077 112),Z6871,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u107 Z3044 107),Z7456,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4624,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1475,(R Z5772 u126 126),Z1475,Z1475⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6977 u70 70) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,(R (R Z7666 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z971,Z5264,Z971,Z971⟩,⟨Z1621,(R Z6278 u16 16),Z1621,Z1621⟩,⟨Z2651,(R Z7177 u16 16),Z2651,Z2651⟩,⟨Z3641,Z7834,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4214,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5446,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1950,Z6800,Z1950,Z1950⟩,⟨Z2852,(R Z7373 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z345 87),Z4514,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1327 26),Z5689,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,(R Z6908 u70 70),Z2176,Z2176⟩,⟨Z3105,(R Z7506 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4679,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1507,Z5801,Z1507,Z1507⟩,⟨(R u113 Z2511 113),(R Z7005 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R (R Z7684 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z999,Z5285,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6458 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2677,(R Z7230 u88 88),Z2677,Z2677⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4248 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5467,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6825 u88 88),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2883,Z7402,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),(R Z4545 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z5718,Z1391,Z1391⟩,⟨(R u43 Z2223 43),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3184 u64 64),(R Z7575 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z775 u111 111),Z5197,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u26 Z1532 26),(R Z5837 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u49 Z2528 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3522,Z7739,Z3522,Z3522⟩⟩,⟨⟨Z1029,Z5316,Z1029,Z1029⟩,⟨Z1780,(R Z6698 u64 64),Z1780,Z1780⟩,⟨Z2749,(R Z7264 u64 64),Z2749,Z2749⟩,Z3767⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4328,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1254,(R Z5492 u126 126),Z1254,Z1254⟩,⟨(R Z2044 u111 111),Z6848,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u26 Z2964 26),(R Z7430 u88 88),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4584 u126 126),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u26 Z1415 26),(R Z5748 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2307 45),(R Z6960 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u112 Z3298 112),(R Z7640 u88 88),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z906,(R Z5220 u126 126),Z906,Z906⟩,⟨Z1588,(R Z6042 u70 70),Z1588,Z1588⟩,⟨(R u49 Z2576 49),Z7131,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R Z7786 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1070 87),Z5362,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,(R Z6748 u16 16),Z1856,Z1856⟩,⟨(R Z2782 u126 126),(R Z7326 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,Z5390,Z1107,Z1107⟩,⟨(R Z1889 u108 108),(R Z6781 u88 88),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2830,(R Z7356 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z244 u70 70),Z4480,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1315 26),(R Z5670 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u112 Z2086 112),(R Z6880 u64 64),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u124 Z3082 124),Z7475,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4635,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1489,Z5778,Z1489,Z1489⟩,⟨(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112)⟩,⟨Z3394,(R (R Z7672 u64 64) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z982,Z5269,Z982,Z982⟩,⟨Z1636,Z6314,Z1636,Z1636⟩,⟨(R u124 Z2659 124),Z7191,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3656,Z7838,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1146 u70 70),(R Z5452 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1961,(R Z6806 u88 88),Z1961,Z1961⟩,⟨(R Z2861 u64 64),(R Z7383 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z356 8),Z4520,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1333 26),Z5697,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2201,(R (R Z6917 u16 16) u70 70),Z2201,Z2201⟩,⟨(R u109 Z3143 109),Z7526,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,Z4691,Z724,Z724⟩,⟨Z1515,(R Z5812 u126 126),Z1515,Z1515⟩,⟨(R u113 Z2515 113),(R Z7010 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩,⟨⟨Z1003,Z5291,Z1003,Z1003⟩,⟨Z1742,(R (R Z6490 u64 64) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2694 49),Z7239,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5473,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1996,Z6830,Z1996,Z1996⟩,⟨(R Z2891 u88 88),(R Z7410 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5724,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R Z6937 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3235 u64 64),Z7598,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5202,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R u78 Z1548 78),(R Z5848 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2532 49),(R Z7059 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7754,Z3547,Z3547⟩⟩,⟨⟨(R Z1036 u88 88),Z5320,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z1789 43),(R Z6721 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2756,(R Z7294 u16 16),Z2756,Z2756⟩,Z3793⟩⟩,⟨⟨⟨Z183,Z4338,Z183,Z183⟩,⟨Z1280,(R Z5504 u126 126),Z1280,Z1280⟩,⟨Z2049,Z6852,Z2049,Z2049⟩,⟨(R (R Z2997 u90 90) u126 126),Z7436,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4593,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1424 26),Z5754,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2311 45),(R Z6965 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3318,(R Z7648 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),Z5249,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1604,(R Z6074 u70 70),Z1604,Z1604⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3610,Z7791,Z3610,Z3610⟩⟩,⟨⟨Z1077,Z5369,Z1077,Z1077⟩,⟨Z1862,(R Z6764 u16 16),Z1862,Z1862⟩,⟨(R Z2786 u126 126),(R (R Z7334 u16 16) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z5401 u126 126),Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z6787,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2834,(R Z7363 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z304 8),Z4485,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u26 Z1319 26),(R Z5678 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2098 u72 72),(R (R Z6889 u70 70) u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u124 Z3091 124),(R Z7485 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4652,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1496,Z5789,Z1496,Z1496⟩,⟨(R u49 Z2491 49),(R Z6993 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,(R Z7676 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z991,(R Z5275 u126 126),Z991,Z991⟩,⟨(R (R Z1649 u16 16) u64 64),Z6410,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2667,Z7196,Z2667,Z2667⟩,⟨Z3672,(R Z7847 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4226,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),Z5457,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1966,(R Z6817 u64 64),Z1966,Z1966⟩,⟨Z2867,(R (R Z7387 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z363 8),Z4528,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1371,Z5708,Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R (R Z6922 u16 16) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3151 109),(R Z7538 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4715 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1519,Z5819,Z1519,Z1519⟩,⟨(R u113 Z2520 113),(R Z7019 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩,⟨⟨Z1007,Z5297,Z1007,Z1007⟩,⟨Z1768,(R Z6599 u64 64),Z1768,Z1768⟩,⟨(R u113 Z2714 113),(R Z7247 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4281,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),(R Z5479 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2021,(R Z6838 u64 64),Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7417,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z4560,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1407,Z5731,Z1407,Z1407⟩,⟨(R u107 Z2240 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3246,Z7603,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5210,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,Z5859,Z1573,Z1573⟩,⟨(R u113 Z2552 113),(R Z7070 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩,⟨⟨(R Z1040 u88 88),Z5326,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1827 107),(R Z6727 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2763,(R Z7299 u16 16),Z2763,Z2763⟩,Z3800⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4353,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1299,Z5654,Z1299,Z1299⟩,⟨Z2055,Z6857,Z2055,Z2055⟩,⟨(R u43 Z3018 43),Z7444,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u12 Z567 12),Z4608,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1444,Z5760,Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z6969 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R Z7655 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z934 u90 90),Z5254,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1611,(R Z6166 u64 64),Z1611,Z1611⟩,⟨(R u113 Z2613 113),Z7160,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,(R Z7796 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1095,Z5374,Z1095,Z1095⟩,⟨Z1867,(R Z6768 u16 16),Z1867,Z1867⟩,⟨Z2795,(R (R Z7338 u16 16) u88 88),Z2795,Z2795⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1100,Z5381,Z1100,Z1100⟩,⟨Z1876,(R Z6773 u16 16),Z1876,Z1876⟩,⟨Z2818,(R Z7343 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z200 1),Z4470,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1308 26),(R Z5661 u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2065 8),(R Z6868 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u107 Z3037 107),Z7451,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4620,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1467,Z5767,Z1467,Z1467⟩,⟨(R u45 Z2334 45),(R (R Z6974 u70 70) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7661 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u87 Z968 87),Z5260,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1616 87),(R Z6242 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2628,(R Z7172 u64 64),Z2628,Z2628⟩,⟨Z3633,(R Z7829 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R Z5417 u126 126),Z1126,Z1126⟩,⟨Z1939,(R Z6794 u88 88),Z1939,Z1939⟩,⟨Z2846,(R (R Z7369 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),Z4500,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1324 26),(R Z5685 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6900 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7503 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4668 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1503,Z5796,Z1503,Z1503⟩,⟨(R u113 Z2508 113),(R Z7002 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,(R (R Z7681 u64 64) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z996,Z5281,Z996,Z996⟩,⟨(R Z1675 u88 88),Z6442,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u124 Z2672 124),(R Z7227 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3680⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4238,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1192 87),Z5464,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1972,(R Z6822 u88 88),Z1972,Z1972⟩,⟨Z2877,(R (R Z7397 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4538,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1388,(R Z5715 u126 126),Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R (R Z6928 u16 16) u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3181 u64 64),(R Z7572 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4732 u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u26 Z1526 26),Z5827,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u49 Z2525 49),(R Z7028 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3517,Z7735,Z3517,Z3517⟩⟩,⟨⟨Z1019,Z5309,Z1019,Z1019⟩,⟨Z1775,Z6662,Z1775,Z1775⟩,⟨(R u113 Z2726 113),Z7257,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4323,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1220 8),Z5487,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2035,Z6844,Z2035,Z2035⟩,⟨Z2942,(R Z7426 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4574,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,Z5739,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z6954 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3263 u111 111),(R Z7634 u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨Z1582,(R Z6025 u64 64),Z1582,Z1582⟩,⟨(R u113 Z2557 113),(R Z7112 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,Z7783,Z3575,Z3575⟩⟩,⟨⟨(R Z1065 u23 23),Z5356,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,Z6740,Z1849,Z1849⟩,⟨Z2776,(R Z7314 u16 16),Z2776,Z2776⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,Z5386,Z1104,Z1104⟩,⟨(R Z1885 u108 108),(R Z6777 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2827,(R (R Z7352 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1312 26),Z5665,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u112 Z2080 112),Z6872,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3045 107),Z7457,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4626,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,Z5773,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6978 u70 70) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3375,(R Z7667 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z979 87),(R Z5266 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1625,Z6298,Z1625,Z1625⟩,⟨(R Z2652 u60 60),(R Z7179 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3652,Z7835,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5447,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1955,Z6801,Z1955,Z1955⟩,⟨Z2853,(R Z7375 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z346 87),Z4516,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1329 26),(R Z5691 u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2177,(R Z6909 u70 70),Z2177,Z2177⟩,⟨(R u45 Z3108 45),(R Z7507 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),Z4680,(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1510,Z5803,Z1510,Z1510⟩,⟨(R u113 Z2512 113),(R Z7006 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R (R Z7686 u64 64) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1000,Z5286,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6469 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2681,(R Z7232 u88 88),Z2681,Z2681⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4252,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5469,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6826 u88 88),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R Z2888 u88 88),Z7405,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4546 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5719,Z1392,Z1392⟩,⟨(R u43 Z2224 43),(R Z6933 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7576 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z776 u111 111),Z5198,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1534,Z5839,Z1534,Z1534⟩,⟨(R u49 Z2529 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3525,(R Z7740 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z1030,Z5317,Z1030,Z1030⟩,⟨Z1781,(R Z6713 u70 70),Z1781,Z1781⟩,⟨Z2750,Z7279,Z2750,Z2750⟩,Z3769⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4330,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1255 26),Z5493,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2046 u111 111),Z6849,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u26 Z2965 26),(R (R Z7433 u64 64) u88 88),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u43 Z531 43),Z4586,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5749,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u45 Z2308 45),(R Z6961 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u112 Z3307 112) 124),(R Z7643 u88 88),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩,⟨⟨Z921,Z5221,Z921,Z921⟩,⟨Z1591,(R Z6050 u70 70),Z1591,Z1591⟩,⟨(R u49 Z2579 49),Z7139,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,Z7787,Z3595,Z3595⟩⟩,⟨⟨(R u87 Z1071 87),Z5363,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1858,Z6756,Z1858,Z1858⟩,⟨Z2783,(R Z7328 u16 16),Z2783,Z2783⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5391,Z1108,Z1108⟩,⟨Z1890,Z6782,Z1890,Z1890⟩,⟨(R u87 Z2831 87),(R Z7358 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z263 8),Z4481,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1316 26),Z5671,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2087,(R Z6882 u64 64),Z2087,Z2087⟩,⟨(R u124 Z3083 124),Z7477,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4636,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1490,(R Z5784 u126 126),Z1490,Z1490⟩,⟨(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R Z6983 u70 70),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112)⟩,⟨Z3395,(R Z7673 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z986,Z5270,Z986,Z986⟩,⟨(R Z1646 u16 16),Z6350,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u124 Z2662 124),Z7192,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3658,(R Z7841 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5453,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1962,Z6809,Z1962,Z1962⟩,⟨(R Z2864 u64 64),(R Z7384 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z357 8),Z4522,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,(R Z5703 u126 126),Z1360,Z1360⟩,⟨(R (R Z2202 u108 108) u110 110),(R (R Z6918 u16 16) u70 70),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u109 Z3145 109),Z7528,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1516,Z5813,Z1516,Z1516⟩,⟨(R u113 Z2516 113),(R Z7012 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7695,Z3489,Z3489⟩⟩,⟨⟨Z1004,Z5292,Z1004,Z1004⟩,⟨Z1754,Z6498,Z1754,Z1754⟩,⟨(R u113 Z2708 113),Z7240,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4269,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1200 87),Z5474,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,Z6833,Z2017,Z2017⟩,⟨(R Z2892 u88 88),(R Z7411 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4554,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5726,Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R Z6940 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3236 u64 64),Z7599,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1553 78),Z5849,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2549 113),(R Z7062 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3551,Z7755,Z3551,Z3551⟩⟩,⟨⟨(R Z1037 u88 88),Z5321,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z1815 107),(R Z6722 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2757,(R (R Z7295 u16 16) u88 88),Z2757,Z2757⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4341,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1292,Z5505,Z1292,Z1292⟩,⟨Z2050,Z6853,Z2050,Z2050⟩,⟨Z2999,Z7438,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),Z4595,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5755,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u45 Z2312 45),(R Z6966 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,(R (R Z7651 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z931 u90 90),Z5250,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1607 87),(R Z6078 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2604 113),(R Z7151 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7792,Z3613,Z3613⟩⟩,⟨⟨(R u87 Z1082 87),(R Z5371 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,(R Z6765 u16 16),Z1863,Z1863⟩,⟨Z2787,(R (R Z7335 u16 16) u88 88),Z2787,Z2787⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,Z5404,Z1112,Z1112⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2840,(R Z7364 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z305 8),Z4486,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u26 Z1320 26),Z5679,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6891 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3093 124),(R Z7487 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4657,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,Z5790,Z1497,Z1497⟩,⟨(R u49 Z2495 49),(R Z6995 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,(R (R Z7677 u64 64) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z992,Z5276,Z992,Z992⟩,⟨(R (R Z1650 u16 16) u64 64),Z6414,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u124 Z2668 124),Z7200,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3674,(R Z7848 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),Z5458,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,(R Z6818 u88 88),Z1967,Z1967⟩,⟨Z2868,(R Z7388 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z365 8),Z4529,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1381,Z5709,Z1381,Z1381⟩,⟨(R u43 Z2213 43),(R (R Z6923 u16 16) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3153 u126 126),Z7553,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z750,(R Z4716 u126 126),Z750,Z750⟩,⟨(R u26 Z1520 26),(R Z5821 u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2521 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩,⟨⟨Z1008,Z5299,Z1008,Z1008⟩,⟨Z1770,Z6630,Z1770,Z1770⟩,⟨(R u113 Z2718 113),Z7248,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4283,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,Z5480,Z1216,Z1216⟩,⟨Z2022,Z6839,Z2022,Z2022⟩,⟨(R u113 Z2928 113),Z7419,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4562,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z6946 u70 70),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R Z3258 u111 111),(R Z7604 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,(R Z5862 u126 126),Z1575,Z1575⟩,⟨(R u113 Z2553 113),(R Z7081 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z7772,Z3566,Z3566⟩⟩,⟨⟨(R Z1041 u88 88),Z5352,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z6730 u64 64) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2764,(R Z7301 u16 16),Z2764,Z2764⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4355,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),Z5655,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2056 8),Z6858,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7447,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4616 u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1448 124),Z5761,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2325 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R Z7656 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z957 u23 23),(R Z5256 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1612 87),Z6174,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2614 113),(R Z7162 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3617,Z7803,Z3617,Z3617⟩⟩,⟨⟨Z1096,Z5375,Z1096,Z1096⟩,⟨Z1869,(R Z6769 u16 16),Z1869,Z1869⟩,⟨(R Z2809 u23 23),(R (R Z7339 u16 16) u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,Z5382,Z1101,Z1101⟩,⟨Z1879,(R Z6774 u16 16),Z1879,Z1879⟩,⟨(R u87 Z2820 87),(R Z7344 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4471,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1309 26),Z5662,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2068 8),Z6869,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u107 Z3041 107),Z7453,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4621,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1468,Z5768,Z1468,Z1468⟩,⟨(R u45 Z2335 45),(R (R Z6975 u70 70) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,(R Z7662 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u87 Z969 87),Z5261,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1617,(R Z6253 u16 16),Z1617,Z1617⟩,⟨Z2647,(R Z7173 u16 16),Z2647,Z2647⟩,⟨Z3635,(R Z7831 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,Z5444,Z1128,Z1128⟩,⟨Z1943,Z6796,Z1943,Z1943⟩,⟨Z2847,(R Z7371 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),(R Z4508 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1325 26),Z5686,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,(R Z6904 u70 70),Z2155,Z2155⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7504 u88 88),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u78 Z709 78),Z4672,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1505,Z5798,Z1505,Z1505⟩,⟨(R u113 Z2509 113),(R Z7003 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7682 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z997,(R Z5283 u126 126),Z997,Z997⟩,⟨(R Z1677 u88 88),(R Z6446 u64 64),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨Z2673,(R Z7228 u88 88),Z2673,Z2673⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨(R u87 Z1193 87),Z5465,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1975,(R Z6823 u88 88),Z1975,Z1975⟩,⟨Z2878,(R Z7399 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4539,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1389,Z5716,Z1389,Z1389⟩,⟨(R u43 Z2221 43),(R (R Z6929 u16 16) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3182 u64 64),(R Z7573 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z773 u111 111),Z5193,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1528,(R Z5833 u126 126),Z1528,Z1528⟩,⟨(R u49 Z2526 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3519,Z7736,Z3519,Z3519⟩⟩,⟨⟨Z1024,(R Z5312 u126 126),Z1024,Z1024⟩,⟨Z1778,Z6666,Z1778,Z1778⟩,⟨Z2734,Z7259,Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4324,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1221 8),Z5488,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2038,Z6845,Z2038,Z2038⟩,⟨Z2946,(R Z7428 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨Z1413,(R Z5741 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3295 124),(R Z7637 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u26 Z894 26),Z5216,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1584,(R Z6026 u64 64),Z1584,Z1584⟩,⟨(R u113 Z2558 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3578,Z7784,Z3578,Z3578⟩⟩,⟨⟨Z1067,Z5359,Z1067,Z1067⟩,⟨Z1850,Z6742,Z1850,Z1850⟩,⟨Z2779,(R (R Z7320 u16 16) u88 88),Z2779,Z2779⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5388 u126 126),Z1105,Z1105⟩,⟨(R Z1887 u108 108),(R (R Z6778 u16 16) u64 64),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u87 Z2828 87),(R Z7353 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4477,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1313 26),Z5666,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2081,(R Z6873 u64 64),Z2081,Z2081⟩,⟨(R u124 Z3079 124),Z7459,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4628,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,Z5775,Z1487,Z1487⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6979 u70 70) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3378,(R Z7668 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z980 87),Z5267,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1627,(R Z6302 u88 88),Z1627,Z1627⟩,⟨(R Z2653 u60 60),(R Z7184 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3653,(R Z7836 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4217,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5448,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1956,Z6803,Z1956,Z1956⟩,⟨Z2856,(R (R Z7376 u16 16) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z348 u72 72),Z4517,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1330 26),Z5694,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2178,(R Z6911 u70 70),Z2178,Z2178⟩,⟨(R u45 Z3115 45),(R (R Z7511 u64 64) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4686 u126 126),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1513,(R Z5805 u126 126),Z1513,Z1513⟩,⟨(R u113 Z2513 113),(R Z7007 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z7687 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1001,Z5288,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6470 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4254,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5471 u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6828 u64 64) u88 88),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R Z2889 u88 88),Z7406,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4547 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5721,Z1393,Z1393⟩,⟨(R u43 Z2225 43),(R (R Z6934 u70 70) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),Z5199,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u26 Z1537 26),(R Z5841 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u49 Z2530 49),Z7047,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7742,Z3545,Z3545⟩⟩,⟨⟨Z1031,Z5318,Z1031,Z1031⟩,⟨Z1782,(R (R Z6715 u16 16) u70 70),Z1782,Z1782⟩,⟨Z2751,(R Z7289 u64 64),Z2751,Z2751⟩,Z3773⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4332,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u26 Z1258 26),Z5495,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2047 u111 111),Z6850,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u124 Z2975 124),Z7434,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1419 12),(R Z5752 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2309 45),(R Z6962 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u112 Z3309 112) 124),(R Z7646 u88 88),(R u124 (R u112 Z3309 112) 124),(R u124 (R u112 Z3309 112) 124)⟩⟩,⟨⟨Z922,Z5247,Z922,Z922⟩,⟨(R Z1594 u23 23),(R (R Z6054 u70 70) u88 88),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2588 49),Z7141,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3599,Z7788,Z3599,Z3599⟩⟩,⟨⟨(R u87 Z1072 87),Z5364,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1859,Z6758,Z1859,Z1859⟩,⟨(R Z2784 u126 126),(R (R Z7332 u16 16) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1109,(R Z5395 u126 126),Z1109,Z1109⟩,⟨(R u45 Z1892 45),Z6783,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u87 Z2832 87),(R (R Z7361 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z272 u14 14),Z4483,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1317 26),Z5672,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u112 Z2089 112),(R Z6883 u64 64),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨(R u124 Z3085 124),(R Z7478 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4644 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1493,Z5785,Z1493,Z1493⟩,⟨(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R Z6988 u70 70),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112)⟩,⟨Z3397,(R Z7674 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z989,Z5271,Z989,Z989⟩,⟨(R Z1647 u64 64),(R Z6402 u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u124 Z2663 124),Z7193,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3660,Z7843,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4222,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1185 87),Z5454,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1964,Z6812,Z1964,Z1964⟩,⟨(R Z2865 u64 64),(R Z7385 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z359 8),Z4525,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1362,Z5704,Z1362,Z1362⟩,⟨(R (R Z2203 u108 108) u110 110),(R (R Z6919 u16 16) u70 70),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u109 Z3147 109),Z7534,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4713 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1517,(R Z5816 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2517 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7696 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1005,Z5294,Z1005,Z1005⟩,⟨Z1755,(R Z6597 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2712 113),Z7242,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4271,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1213 8),Z5475,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2018,Z6834,Z2018,Z2018⟩,⟨Z2893,Z7413,Z2893,Z2893⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1398,Z5728,Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R Z6941 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3237,Z7600,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5206 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5852 u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2550 113),(R Z7064 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,Z7759,Z3559,Z3559⟩⟩,⟨⟨(R Z1038 u88 88),Z5323,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1818 107),(R Z6723 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2759,(R Z7296 u16 16),Z2759,Z2759⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4343,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1293,(R Z5508 u126 126),Z1293,Z1293⟩,⟨Z2052,Z6854,Z2052,Z2052⟩,⟨(R u43 Z3011 43),Z7442,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4605,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5757,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2322 109),(R Z6967 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z7653 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z932,Z5251,Z932,Z932⟩,⟨(R u87 Z1609 87),(R Z6086 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2605 113),(R Z7157 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R Z7793 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u87 Z1083 87),Z5372,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1864,(R Z6766 u16 16),Z1864,Z1864⟩,⟨Z2790,(R (R Z7336 u16 16) u88 88),Z2790,Z2790⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4192,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R Z5406 u126 126),Z1113,Z1113⟩,⟨(R u109 Z1930 109),Z6790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2841,(R Z7365 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z307 8),Z4487,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u26 Z1321 26),Z5680,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6892 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3096 124),(R Z7488 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4658,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1499,Z5792,Z1499,Z1499⟩,⟨(R u49 Z2505 49),(R Z6996 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,(R Z7678 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z993,Z5277,Z993,Z993⟩,⟨(R (R Z1651 u16 16) u64 64),Z6422,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u124 Z2669 124),(R Z7201 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3675,(R Z7850 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4229,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1189 87),Z5460,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1968,(R Z6819 u88 88),Z1968,Z1968⟩,⟨Z2869,(R Z7389 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z366 8),Z4530,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1382,Z5710,Z1382,Z1382⟩,⟨(R u43 Z2214 43),(R (R Z6924 u16 16) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3176,(R Z7567 u88 88),Z3176,Z3176⟩⟩,⟨⟨Z755,Z4718,Z755,Z755⟩,⟨Z1521,Z5822,Z1521,Z1521⟩,⟨Z2522,(R Z7022 u70 70),Z2522,Z2522⟩,⟨Z3500,(R Z7704 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1009,(R Z5301 u126 126),Z1009,Z1009⟩,⟨Z1771,Z6638,Z1771,Z1771⟩,⟨(R u113 Z2719 113),Z7251,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),Z5481,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2025,Z6840,Z2025,Z2025⟩,⟨(R u113 Z2930 113),(R Z7422 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4564,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1409,Z5734,Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R (R Z6947 u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3260 u111 111),Z7619,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,(R Z5871 u126 126),Z1576,Z1576⟩,⟨(R u113 Z2554 113),(R Z7108 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3569,(R Z7775 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z1042,Z5353,Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z6732 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2770,(R Z7303 u16 16),Z2770,Z2770⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4366,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1302 u90 90),Z5656,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2059 8),Z6859,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7448,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4617,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1457 124),Z5762,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),(R (R Z6971 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z7657 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z958 u23 23),Z5257,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1613 87),Z6182,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2616 113),(R Z7166 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,Z7804,Z3618,Z3618⟩⟩,⟨⟨Z1097,Z5376,Z1097,Z1097⟩,⟨Z1870,(R Z6770 u16 16),Z1870,Z1870⟩,⟨(R Z2810 u23 23),(R (R Z7340 u16 16) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34546 ok34546)
