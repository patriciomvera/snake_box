import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s40754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 855777391849996330) (lf 57349)) (node (lf 31338833174537) (lf 13825065027) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691372703) (lf 7527028273677414498334) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 792708305234821128) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 9408965512754617893054) (lf 1153055656971763762) (lf 92919001325703)) (node (lf 11879686315) (lf 927841589735833654) (lf 11879686315) (lf 11879686315)) (node (lf 8412670170696942895236) (lf 7600878308063751618604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 765693304540315668) (lf 1990851) (lf 1990851))) (node (node (lf 3691192343) (lf 3408183) (lf 3691192343) (lf 3691192343)) (node (lf 133602945163411) (lf 102265185058846) (lf 133602945163411) (lf 133602945163411)) (node (lf 15906480331) (lf 7600977402648716738632) (lf 15906480331) (lf 15906480331)) (node (lf 132506789159081) (lf 801737501433020464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10551960982613777399830) (lf 3309929) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 139651667968076) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 950357389318963242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 7010555471708161441828) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1204363) (lf 17248887001) (lf 801737494722134064) (lf 1204363)) (node (lf 128104447402149) (lf 774708756306296856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 7379535385880762466334) (lf 1581121) (lf 1581121)) (node (lf 761941) (lf 1062924286098374664) (lf 761941) (lf 761941))) (node (node (lf 5033517067) (lf 3350935) (lf 1153055657374416952) (lf 5033517067)) (node (lf 16040468647) (lf 1144016570873266234) (lf 16040468647) (lf 16040468647)) (node (lf 48933166948361) (lf 9371783759039157452854) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645))) (node (node (lf 10330573011789929414664) (lf 3178821) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852154901) (lf 116559507521576) (lf 7852154901) (lf 7852154901)) (node (lf 114912858300615) (lf 1004392885984198664) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 855785095008075832) (lf 15772246187) (lf 15772246187))) (node (node (lf 12953329817) (lf 3391859) (lf 12953329817) (lf 12953329817)) (node (lf 864792845495894168) (lf 7379409281792660979736) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 140751649767472) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 9002839860469435924516) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221568645) (lf 17114816755) (lf 8707718983484380266544) (lf 13221568645)) (node (lf 128105521160329) (lf 774708756708950046) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197744801) (lf 7600977379558972555294) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 87970460172302) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3359007) (lf 1071984262045827132) (lf 1171471)) (node (lf 1071953479747289230) (lf 1080973874818842696) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 128106595131529) (lf 7379562422871689527354) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1153055654958497812) (lf 16040927463) (lf 16040927463))) (node (node (lf 119309428072601) (lf 3244369) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 14161281084) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152620) (lf 1098982773421408318) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126004372998078634) (lf 8264916047727113371672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002143725928598) (lf 17181696060) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419117745) (lf 1153035864822644772) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208302727) (lf 14093884496544902529118) (lf 9002839868166017318962) (lf 11208302727)) (node (lf 129205167038635) (lf 1144021518340046878) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630403) (lf 7822257249148155150376) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 801728704534691860) (lf 843843) (lf 843843))) (node (node (lf 12013723795) (lf 3162411) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 16174686381) (lf 86871619387416) (lf 16174686381) (lf 16174686381)) (node (lf 15772278987) (lf 8855446063959214129210) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960348811304) (lf 91270203015206) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671579283) (lf 3318163) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841255) (lf 112163071557696) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 116009483075620) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 6789149506826970382372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 15503532199) (lf 12214255651) (lf 15503532199) (lf 15503532199)) (node (lf 35738356244535) (lf 9371810764144247308312) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 6789140484234552836104) (lf 14564270233) (lf 14564270233)) (node (lf 958579) (lf 1044926379994873894) (lf 958579) (lf 958579))))) (node (node (node (node (lf 548875) (lf 17249001717) (lf 1062942977796046890) (lf 548875)) (node (lf 26940786647049) (lf 14228676692) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117023) (lf 8855193846986918133790) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 1153018270757289992) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370117) (lf 141304358904033) (lf 1062950674377441336) (lf 110511187370117)) (node (lf 15906218155) (lf 1008913531129298998) (lf 15906218155) (lf 15906218155)) (node (lf 13893181639) (lf 7600896322462261133356) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 792714902304587796) (lf 1876069) (lf 1876069))) (node (node (lf 10268893319) (lf 3391803) (lf 10268893319) (lf 10268893319)) (node (lf 1089971177395601554) (lf 113260301500446) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 130306960629957) (lf 8855365006862502707272) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 936845490254381104) (lf 7449976939) (lf 7449976939))) (node (node (lf 105014166282391) (lf 3244397) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362543129) (lf 139651802185806) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406084) (lf 950367284923760682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 8707655926492527198244) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597587) (lf 1153056760913527000) (lf 8560118009296671146032) (lf 1597587)) (node (lf 101716168335497) (lf 837759151089598488) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738222010417) (lf 8264979101420431556638) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843421) (lf 1153025967338799112) (lf 1843421) (lf 1843421))) (node (node (lf 1663115) (lf 3227913) (lf 1062953972912341052) (lf 1663115)) (node (lf 12819194023) (lf 927848738507571264) (lf 12819194023) (lf 12819194023)) (node (lf 99135164195684672269221896) (lf 8855301946572114755638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 936830091722719252) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122774184073) (lf 3342661) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825508373) (lf 100067101294636) (lf 3825508373) (lf 3825508373)) (node (lf 131405666967695) (lf 1044957718224109576) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 1098979474886524984) (lf 7584194637) (lf 7584194637))) (node (node (lf 303139) (lf 3219847) (lf 303139) (lf 303139)) (node (lf 33539064487979) (lf 9371657641756916432920) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 1099000916571226162) (lf 1777863) (lf 1777863)) (node (lf 141303419363537) (lf 1044925280483246116) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11074183301) (lf 16846250171) (lf 8707800048277673082928) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 864780749256523806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197630113) (lf 9371873817837565493278) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348688) (lf 8707601871202370748430) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1216014782356905990) (lf 3522847) (lf 1099008059235991612) (lf 1216014782356905990)) (node (lf 1450033) (lf 1080976073842098252) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 8265006138411358617658) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 801730904363253796) (lf 16577847527) (lf 16577847527))) (node (node (lf 7969822190145161576596) (lf 3424597) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 65425170161703) (lf 123157516910646) (lf 65425170161703) (lf 65425170161703)) (node (lf 53331750395977) (lf 116012436684880) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994217999302828) (lf 140750643003460) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1026915284316102818) (lf 107212987195422) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9224227823600260169882) (lf 7379517368183718068248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 7674512142180183867400) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464107209818288) (lf 9003074047650059616292) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13355835527) (lf 115457101795695841518534718) (lf 1062947375842558002) (lf 13355835527)) (node (lf 1417261) (lf 819749701120606252) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7600923341861002149928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1044923084413141012) (lf 1892581) (lf 1892581))) (node (node (lf 1677893637) (lf 3326251) (lf 1153051260938453072) (lf 1677893637)) (node (lf 106114751766697) (lf 102264782405656) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1062940782262845478) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12550627467) (lf 3473761) (lf 12550627467) (lf 12550627467)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080978823360118984) (lf 1044957720103157796) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194343) (lf 8707610890496253411364) (lf 16175194343) (lf 16175194343))) (node (node (lf 15503646887) (lf 12483584058) (lf 15503646887) (lf 15503646887)) (node (lf 69823350956087) (lf 8855355973274968883224) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 8707601867903835865096) (lf 761883) (lf 761883)) (node (lf 16443662549) (lf 8560226090190170095654) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1138821) (lf 17249001657) (lf 8707718980185845383210) (lf 1138821)) (node (lf 57727112224777) (lf 16107462768) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325087) (lf 8855211861385427648542) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 7010591485112017682440) (lf 1663131) (lf 1663131))) (node (node (lf 900812293645844612) (lf 17248821441) (lf 1153025970560024632) (lf 900812293645844612)) (node (lf 15906218149) (lf 900822184887795747) (lf 15906218149) (lf 15906218149)) (node (lf 13893165191) (lf 8265060173910305767468) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 6789203541226405904404) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671546503) (lf 3350935) (lf 10671546503) (lf 10671546503)) (node (lf 3825623077) (lf 139648580960286) (lf 3825623077) (lf 3825623077)) (node (lf 8707854109071898132676) (lf 8855365009061525962828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 140749300826160) (lf 16040960235) (lf 16040960235))) (node (node (lf 8191210140627843104910) (lf 3211631) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 1098994318964588586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722499121) (lf 801730897652367396) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483101701) (lf 1153056760108089528) (lf 882802288551755824) (lf 2483101701)) (node (lf 97318121808009) (lf 927848735823216664) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187619047702576) (lf 7600923336363444011038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794719) (lf 8781587002582412951560) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3211535) (lf 1044942872669356092) (lf 11476885643)) (node (lf 16040583339) (lf 1144019869408149568) (lf 16040583339) (lf 16040583339)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 140747420958740) (lf 15369543845) (lf 15369543845))) (node (node (lf 101715094462601) (lf 3539273) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852236837) (lf 112161729380396) (lf 7852236837) (lf 7852236837)) (node (lf 8781650092566125297862) (lf 140752454844436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 127554087092284) (lf 7315497005) (lf 7315497005))) (node (node (lf 1351843) (lf 3441021) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550600218) (lf 7379454317788934766616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 1099000916973879352) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 140748494700580) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1006706695) (lf 1711434936395595836) (lf 8781695110963702595632) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 927848736225869854) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1153027620231053472) (lf 9371954882630858309662) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345375905) (lf 855761998687207438) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10671480967) (lf 3309861) (lf 8707800055974254477374) (lf 10671480967)) (node (lf 62126769446953) (lf 1144027568137027662) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262138234951729288) (lf 8855337977568157040698) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 882795697656070180) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 109963645616186) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396716465226540220488) (lf 130856044986478) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438324303) (lf 1062977066146562152) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1368103) (lf 13087473688) (lf 1368103) (lf 1368103)) (node (lf 4094124077) (lf 7379535382582227583000) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 87970057519112) (lf 15101272277) (lf 15101272277)) (node (lf 111830139851395719213236274) (lf 6789194543922755797030) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 7674701316454277955634) (lf 1122313)) (node (lf 33538124898341) (lf 927848737165393964) (lf 33538124898341) (lf 33538124898341)) (node (lf 125907840344261) (lf 7527172394363048755240) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 6567779561946705330196) (lf 1876131) (lf 1876131))) (node (node (lf 14295408787) (lf 3309873) (lf 14295408787) (lf 14295408787)) (node (lf 1080969475564863656) (lf 113259898847256) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100344827939109294114947140) (lf 9371864829330008408128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 828755800662409258) (lf 16175145189) (lf 16175145189))) (node (node (lf 1319061) (lf 3162467) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 140751649669156) (lf 696403) (lf 696403)) (node (lf 140203773485263) (lf 765702100633337892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1384489) (lf 12885450816) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 8855392002071987912728) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 792726996932493354) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1138823) (lf 17248985273) (lf 8781713122063677227050) (lf 1138823)) (node (lf 57728185999369) (lf 17046683715) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325175) (lf 7822239229252087496734) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 1153022668803866632) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3219847) (lf 1153035866164822072) (lf 1138699)) (node (lf 11879669903) (lf 1008908582051905594) (lf 11879669903) (lf 11879669903)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549))) (node (node (lf 1253401) (lf 3473729) (lf 1253401) (lf 1253401)) (node (lf 4094058517) (lf 105564391079976) (lf 4094058517) (lf 4094058517)) (node (lf 100948774286038799349235726) (lf 8855446074954330406990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 882803394237464626) (lf 16846282987) (lf 16846282987))) (node (node (lf 12953329823) (lf 3375473) (lf 12953329823) (lf 12953329823)) (node (lf 12416639129) (lf 6346391613663047041048) (lf 12416639129) (lf 12416639129)) (node (lf 974931) (lf 950373882396278832) (lf 974931) (lf 974931)) (node (lf 13577312604388730732592) (lf 828752495416639524) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 4630814725) (lf 1007731) (lf 1071953475719888944) (lf 4630814725)) (node (lf 128104447385737) (lf 1144003925751349272) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691389089) (lf 7527172388865490616350) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 1153049057083326472) (lf 1843423) (lf 1843423))) (node (node (lf 1417349) (lf 3375385) (lf 1062963868517138492) (lf 1417349)) (node (lf 16040386703) (lf 954873085252239432) (lf 16040386703) (lf 16040386703)) (node (lf 128107132035269) (lf 9371873831031705026614) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1153029266679037972) (lf 7047274535) (lf 7047274535))) (node (node (lf 119307280490633) (lf 3490125) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 8781650092016033906830) (lf 116010289201200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 17181179964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 6862963498122637312024) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 129757338239036) (lf 1826967) (lf 1826967)) (node (lf 132507057660081) (lf 1153025969217847332) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2617368583) (lf 2089087) (lf 1153055656837546032) (lf 2617368583)) (node (lf 12550774955) (lf 1008913529518686238) (lf 12550774955) (lf 12550774955)) (node (lf 565315) (lf 7600878305864728363048) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 738678309751390228) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1204243) (lf 3227943) (lf 1153052359242137662) (lf 1204243)) (node (lf 1369155863667154984) (lf 1144030866671910996) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 1071946882005975076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302683) (lf 3359067) (lf 1302683) (lf 1302683)) (node (lf 105015777091751) (lf 123157785346106) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 1004396186398179364) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573198) (lf 140753327358060) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 88859811120682653817520134) (lf 11274838056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532541) (lf 9371783742546483036184) (lf 532541) (lf 532541)) (node (lf 15101272265) (lf 140748226887688) (lf 15101272265) (lf 15101272265)) (node (lf 16846315699) (lf 828753594928267302) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9740205152082650513412) (lf 9445881521099734106334) (lf 8707800049377184710706) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 878307492667850806) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 7674584206371291693076) (lf 1892515) (lf 1892515))) (node (node (lf 14295408773) (lf 3424565) (lf 14295408773) (lf 14295408773)) (node (lf 7718002739) (lf 139648178307096) (lf 7718002739) (lf 7718002739)) (node (lf 12249124504285802504260) (lf 8855392024062220468288) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15638241449) (lf 1044928582776586282) (lf 15638241449) (lf 15638241449))) (node (node (lf 120957017735316) (lf 3342691) (lf 120957017735316) (lf 120957017735316)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 1044957720237375526) (lf 1990867) (lf 1990867)) (node (lf 16040911055) (lf 8707628904894762926116) (lf 16040911055) (lf 16040911055))) (node (node (lf 57727112241189) (lf 13423370312) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575611) (lf 9372026936926361485336) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 765686707470549000) (lf 1827037) (lf 1827037)) (node (lf 2089207) (lf 801734196187250730) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 90117) (lf 17114783975) (lf 882798990016872490) (lf 90117)) (node (lf 57728185999399) (lf 14227767331) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117047) (lf 7600815249972386922526) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 7674638242969750470664) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 17249067249) (lf 855785088431390776) (lf 110511187370119)) (node (lf 130304007577771) (lf 927848737836482614) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 7822239236948668891180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 8707628896098669903892) (lf 1990819) (lf 1990819))) (node (node (lf 3691241495) (lf 3424567) (lf 3691241495) (lf 3691241495)) (node (lf 133603213598867) (lf 105563719991326) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027432133) (lf 8265060189303468556360) (lf 14027432133) (lf 14027432133)) (node (lf 15638012073) (lf 828759099197292592) (lf 15638012073) (lf 15638012073))) (node (node (lf 10551960982613777399822) (lf 3342697) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 116562057658446) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 950360687853895722) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 7231916400593078714404) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1335435) (lf 17248886969) (lf 7674647272159237783600) (lf 1335435)) (node (lf 101716705222823) (lf 878296495538143256) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356260921) (lf 7527109338470707314718) (lf 35738356260921) (lf 35738356260921)) (node (lf 761933) (lf 140746615652360) (lf 761933) (lf 761933))) (node (node (lf 1171595) (lf 3547567) (lf 882809985133166652) (lf 1171595)) (node (lf 12819243151) (lf 1144021520219095098) (lf 12819243151) (lf 12819243151)) (node (lf 57729259970569) (lf 7600923349557583544374) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9002839851673342902292) (lf 15638241477) (lf 15638241477))) (node (node (lf 10330573028832560988180) (lf 3195205) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094107685) (lf 123156577386536) (lf 4094107685) (lf 4094107685)) (node (lf 131405666967755) (lf 1004393985495842824) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 882806692772347960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15100813465) (lf 3252619) (lf 15100813465) (lf 15100813465)) (node (lf 1531963) (lf 7526983234382605828120) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 140752455073840) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363561) (lf 1153022670682914852) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1220741) (lf 17114816747) (lf 8781505959779352690736) (lf 1220741)) (node (lf 6789194545579406164104) (lf 819744752982736926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 8265060166213724373022) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 1062937482520002574) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1215988393071165446) (lf 3408159) (lf 1099005860212703292) (lf 1215988393071165446)) (node (lf 1071961176731369614) (lf 927853686511222860) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128107668971721) (lf 7527136375461634375738) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 747687708834709540) (lf 16577798375) (lf 16577798375))) (node (node (lf 119309428007049) (lf 3293521) (lf 119309428007049) (lf 119309428007049)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 14966587452) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 140750240350270) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95119098552453) (lf 3506559) (lf 95119098552453) (lf 95119098552453)) (node (lf 1126004372998078618) (lf 8855211858086892765208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 1062965524495695952) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 8707908128071660404772) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13355786375) (lf 14093884496544902398014) (lf 1153022671622438962) (lf 13355786375)) (node (lf 12550758539) (lf 927848736896958504) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 9371783751342576058408) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 828750302298963988) (lf 876611) (lf 876611))) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 8781695128555888640080) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 92369177608216) (lf 12953460905) (lf 12953460905)) (node (lf 13893197963) (lf 9371954898024021098554) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960214593576) (lf 855775199403425830) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671579275) (lf 3375457) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841239) (lf 113262583201856) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353741) (lf 122606552842276) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 747687702123823140) (lf 16175194347) (lf 16175194347))) (node (node (lf 100616656707719) (lf 12215148598) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244511) (lf 7527172385566955733016) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777817) (lf 738665109706276872) (lf 1777817) (lf 1777817)) (node (lf 7852679253) (lf 1062940778772791334) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 548883) (lf 16577896681) (lf 1071950177185005610) (lf 548883)) (node (lf 57727649128485) (lf 15033720928) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325111) (lf 9371702681051725103134) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 6789203534629336137736) (lf 2056403) (lf 2056403))) (node (node (lf 110512261243017) (lf 141304358904001) (lf 1071957873766400056) (lf 110512261243017)) (node (lf 11879686309) (lf 1144014371850010678) (lf 11879686309) (lf 11879686309)) (node (lf 15503794375) (lf 8855274919476792344620) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 7674638249566820237332) (lf 7315726437) (lf 7315726437))) (node (node (lf 12282175639) (lf 3506491) (lf 12282175639) (lf 12282175639)) (node (lf 1089973376418857106) (lf 116558836432926) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832738501) (lf 8855392028460266979400) (lf 14832738501) (lf 14832738501)) (node (lf 7315742763) (lf 1044931881311469616) (lf 7315742763) (lf 7315742763))) (node (node (lf 105014166282383) (lf 3309933) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825541145) (lf 123159530176596) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 1044951123436044330) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856716849) (lf 9002803831672416895012) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 7158066364012550996100) (lf 1153056760913526968) (lf 8707691961886615994416) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 900809545872900120) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208975238779568176) (lf 8855274911780210950174) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3293449) (lf 1071961172301299772) (lf 10403045515)) (node (lf 11476983951) (lf 954870336271843392) (lf 11476983951) (lf 11476983951)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1044916484390223892) (lf 15906676901) (lf 15906676901))) (node (node (lf 101715094462613) (lf 3375433) (lf 101715094462613) (lf 101715094462613)) (node (lf 7852204069) (lf 102266124582956) (lf 7852204069) (lf 7852204069)) (node (lf 113813078204559) (lf 140752454746120) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 104464342564924) (lf 7584194605) (lf 7584194605))) (node (node (lf 319523) (lf 3375485) (lf 319523) (lf 319523)) (node (lf 34638576115755) (lf 6715371531134182948888) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 140752455090226) (lf 2023641) (lf 2023641)) (node (lf 141303419363505) (lf 1062939679261163556) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 13221666949) (lf 1144052310303654074) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 900809546275553310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 869299194036617376) (lf 8265096195010743402526) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457315920) (lf 765690006005432334) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9961593097067773902854) (lf 3178789) (lf 140753326932028) (lf 9961593097067773902854)) (node (lf 35737416605737) (lf 954876383787122766) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262142083443769540) (lf 8855301948771138011194) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 828752502127525924) (lf 16040911047) (lf 16040911047))) (node (node (lf 7969822186296669536392) (lf 3473749) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 127557510103144) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1044949473497514064) (lf 1957999) (lf 1957999))) (node (node (lf 8412490009117514285188) (lf 107214597963811) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575931) (lf 7822239225953552613400) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 738678308946083848) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464106941382832) (lf 1153051257985663012) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11208417415) (lf 141304358985975) (lf 1071954575231516722) (lf 11208417415)) (node (lf 26941055131685) (lf 878301994438541356) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 7822284270745919422504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1062937482922655764) (lf 1925349) (lf 1925349))) (node (node (lf 5704458261) (lf 3178801) (lf 1153055658985029712) (lf 5704458261)) (node (lf 132503030833321) (lf 105563317338136) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535388921925) (lf 8265042170506912530496) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257865) (lf 1098969579281874982) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805797013) (lf 3490145) (lf 10805797013) (lf 10805797013)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069898670284) (lf 1062965521542905892) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735759) (lf 1153012775078117412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15503515783) (lf 12482797626) (lf 15503515783) (lf 15503515783)) (node (lf 69823350956063) (lf 9371864807339775852568) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 1153011673687425032) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 1153035864956862502) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204357) (lf 16577798329) (lf 8707800044979138199594) (lf 1204357)) (node (lf 31339370061833) (lf 16107044931) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325179) (lf 6863008537417445982238) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 7674674271766769500168) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793297612932) (lf 141303419248833) (lf 9002893914660080746552) (lf 7379454317793297612932)) (node (lf 1062946280693907620) (lf 900822184887869498) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503777927) (lf 8855355984270085161004) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 801722101559345172) (lf 7852630117) (lf 7852630117))) (node (node (lf 12282224791) (lf 3375425) (lf 12282224791) (lf 12282224791)) (node (lf 3825623061) (lf 94569274638376) (lf 3825623061) (lf 3825623061)) (node (lf 1695823) (lf 8855446073854818779212) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 828760198708920370) (lf 16846266603) (lf 16846266603))) (node (node (lf 8191210140627843072142) (lf 3244399) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526455) (lf 139653010145376) (lf 12953526455) (lf 12953526455)) (node (lf 729159) (lf 140751649718314) (lf 729159) (lf 729159)) (node (lf 62129454063665) (lf 7010564478907416199204) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630585349) (lf 1153055660596461752) (lf 936845484885508144) (lf 4630585349)) (node (lf 128104984289445) (lf 954870333587488792) (lf 128104984289445) (lf 128104984289445)) (node (lf 1441187619047669808) (lf 8265006123018195828766) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 9002947931467330224136) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3244303) (lf 1062957271447273532) (lf 13624500363)) (node (lf 16040419471) (lf 1144021520621748288) (lf 16040419471) (lf 16040419471)) (node (lf 128107132035271) (lf 7600977392753112088630) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7674701299961603538964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520954912905) (lf 3375437) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852236821) (lf 113261241024556) (lf 7852236821) (lf 7852236821)) (node (lf 8191291231262545068174) (lf 116009483894820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 129753110380604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1368227) (lf 3473789) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 7822176175558769311768) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 116011227922492) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 7674701308757696561188) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1543577607) (lf 1711434936395464764) (lf 8781713125362212110384) (lf 1543577607)) (node (lf 10994736881380184383522) (lf 954852741804097566) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 9445602264933327044768) (lf 9372026940224896368670) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397716005191888) (lf 1062927584633257998) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13892706439) (lf 3326245) (lf 8781587032269226901566) (lf 13892706439)) (node (lf 1369129474381414440) (lf 1008922877850550356) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8560262142083443769480) (lf 9371846811632964010042) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 936838893184614436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080595987) (lf 3424599) (lf 2080595987) (lf 2080595987)) (node (lf 101717107957927) (lf 112162668904506) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 134155385176180) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834702) (lf 1099005863165591656) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10846928731713944436742) (lf 10940039198) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 499771) (lf 7822257240352062128152) (lf 499771) (lf 499771)) (node (lf 14564368585) (lf 936836692550746120) (lf 14564368585) (lf 14564368585)) (node (lf 16846332147) (lf 792724797909237798) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 22541666164743) (lf 140204578889919) (lf 8707718984583891894322) (lf 22541666164743)) (node (lf 59926403964965) (lf 1080971124496269356) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377215173) (lf 7822320299542938452008) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 6789140490831622602772) (lf 1925351) (lf 1925351))) (node (node (lf 10268876933) (lf 3326257) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493458500) (lf 8265069192104676802624) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789388489) (lf 93469226270762) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14832378005) (lf 3195235) (lf 14832378005) (lf 14832378005)) (node (lf 9076626847213796245654) (lf 123158724870216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680003) (lf 140752454975524) (lf 680003) (lf 680003)) (node (lf 17114718443) (lf 7010528450110397169700) (lf 17114718443) (lf 17114718443))) (node (node (lf 26940786663461) (lf 13087801408) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 9371900836136794882072) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 8560036922513145774088) (lf 614427) (lf 614427)) (node (lf 8523800679) (lf 8707655929791062081578) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204359) (lf 16443580633) (lf 9003074050948594499626) (lf 1204359)) (node (lf 97318121824421) (lf 17047249022) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551833759) (lf 8264961087021922041886) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 882780298319200264) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3227907) (lf 8707908139066776682552) (lf 2885804043)) (node (lf 16040468651) (lf 1008913531397734458) (lf 16040468651) (lf 16040468651)) (node (lf 40136939708425) (lf 7084387493895012302902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1153019371074240532) (lf 7852564517) (lf 7852564517))) (node (node (lf 31337759285257) (lf 3506497) (lf 31337759285257) (lf 31337759285257)) (node (lf 7852236851) (lf 109962437656616) (lf 7852236851) (lf 7852236851)) (node (lf 100949364644900102929465358) (lf 9371954912317672259668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1098976176351641650) (lf 16040943819) (lf 16040943819))) (node (node (lf 15100813471) (lf 3457393) (lf 15100813471) (lf 15100813471)) (node (lf 12953526441) (lf 6715326495137909162008) (lf 12953526441) (lf 12953526441)) (node (lf 679959) (lf 1044957720908464176) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 7674674287159932289060) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1122437) (lf 1007675) (lf 1098975073886765104) (lf 1122437)) (node (lf 101716705222793) (lf 1144021517937393688) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744825) (lf 7822320294045380313118) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 1153051256106614792) (lf 1827023) (lf 1827023))) (node (node (lf 1679493) (lf 3408153) (lf 1071971067906097212) (lf 1679493)) (node (lf 16040583311) (lf 1008916280780783688) (lf 16040583311) (lf 16040583311)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1153035863748902932) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007061) (lf 3359055) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930803) (lf 139649520484396) (lf 34638441930803) (lf 34638441930803)) (node (lf 1712209) (lf 122607358967856) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1044939577892864062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020234789) (lf 3383707) (lf 3020234789) (lf 3020234789)) (node (lf 102816351084699) (lf 7379472332187444281368) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 17180549180) (lf 2023623) (lf 2023623)) (node (lf 141303419314385) (lf 1153029267752779812) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4765048839) (lf 69827243728959) (lf 828760191998033970) (lf 4765048839)) (node (lf 11611234443) (lf 1080953531370700830) (lf 11611234443) (lf 11611234443)) (node (lf 581699) (lf 8264961092519480180776) (lf 581699) (lf 581699)) (node (lf 843877) (lf 747685509006147604) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3260711) (lf 1153055657777070142) (lf 10134659219)) (node (lf 11216124835161333661736) (lf 1080987068958376032) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5167996939) (lf 9371873833230728282170) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040680) (lf 1098968479770247204) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1269907) (lf 3391835) (lf 1269907) (lf 1269907)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 950356289404665892) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541540430) (lf 140753864228980) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10847144912192639614982) (lf 13087604776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575917) (lf 7379562404179991855128) (lf 4362575917) (lf 4362575917)) (node (lf 1843417) (lf 6125057697579801018376) (lf 1843417) (lf 1843417)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 79791760605869319544422404) (lf 9445881521099733975230) (lf 8781587025672157134898) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 900819985864507427) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 9371900844932887904296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 9002749779680795328532) (lf 1990891) (lf 1990891))) (node (node (lf 954846693886673028) (lf 3506485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031319406406267060242) (lf 92369580261406) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14027432139) (lf 9371900858127027437632) (lf 14027432139) (lf 14027432139)) (node (lf 128108474212521) (lf 1062942981286101034) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1302559) (lf 3178857) (lf 1302559) (lf 1302559)) (node (lf 4362543159) (lf 116561923440716) (lf 4362543159) (lf 4362543159)) (node (lf 1728659) (lf 140752454991910) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 1153014974101405732) (lf 17114718415) (lf 17114718415))) (node (node (lf 31339370061863) (lf 13690830915) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 6715371534432717832222) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 7674611221371986198536) (lf 1810643) (lf 1810643)) (node (lf 2023655) (lf 8707664936990316838954) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 936842186350624810) (lf 90119)) (node (lf 57727112241161) (lf 14228414548) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 7822176178857304195102) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 8560081958509419560968) (lf 2056415) (lf 2056415))) (node (node (lf 110512261111943) (lf 17249067233) (lf 936849882932019256) (lf 110512261111943)) (node (lf 11611234469) (lf 954870335600754742) (lf 11611234469) (lf 11611234469)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 6567833605142233874452) (lf 1597603) (lf 1597603))) (node (node (lf 10268893331) (lf 3506487) (lf 10268893331) (lf 10268893331)) (node (lf 837769598262853778) (lf 109961766567966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832771277) (lf 8855355999663247949896) (lf 14832771277) (lf 14832771277)) (node (lf 8855486620552901755048) (lf 96767761154096) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10551960982613777367054) (lf 3178861) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772715033) (lf 123159127523406) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 116009885728810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 7674638258362913259556) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1597579) (lf 17248755897) (lf 828759092486406192) (lf 1597579)) (node (lf 97318121824393) (lf 819744752580083736) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356260913) (lf 7600896314765679738910) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 7674701293364533772296) (lf 15101305045) (lf 15101305045))) (node (node (lf 1269899) (lf 3178761) (lf 936853181466918972) (lf 1269899)) (node (lf 16040583345) (lf 900827140743299136) (lf 16040583345) (lf 16040583345)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1153022669609173012) (lf 15638241445) (lf 15638241445))) (node (node (lf 10330573028832560988168) (lf 3227973) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094107669) (lf 131952670539816) (lf 4094107669) (lf 4094107669)) (node (lf 114912858300559) (lf 950352988990685192) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1044936279357980728) (lf 1941613) (lf 1941613))) (node (node (lf 15101075617) (lf 3449251) (lf 15101075617) (lf 15101075617)) (node (lf 34638710399027) (lf 7822131139562495524888) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 950363986925699122) (lf 1777875) (lf 1777875)) (node (lf 132507192074449) (lf 855774093315112996) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1351813) (lf 17114816699) (lf 8707746005082144538672) (lf 1351813)) (node (lf 8560118009301034123428) (lf 878301993499017246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197695665) (lf 9371864810638310735902) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 6272631653468280750094) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1216014781350232070) (lf 3473695) (lf 140753058463804) (lf 1216014781350232070)) (node (lf 1071961176731336846) (lf 1008918477656555596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 119311039013001) (lf 7600923351756606799930) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 765702107344224292) (lf 15638257863) (lf 15638257863))) (node (node (lf 6789122479188201341064) (lf 3375445) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680295) (lf 113261912113206) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843434569) (lf 116011228725310) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218401956012) (lf 1062957274937262148) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126004372998013082) (lf 6863008534118911098904) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288981) (lf 140753059438696) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014896) (lf 1153049058962374692) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 10134610055) (lf 14093884496544365527102) (lf 855781789896507442) (lf 10134610055)) (node (lf 15772115115) (lf 954870334661230632) (lf 15772115115) (lf 15772115115)) (node (lf 1613893) (lf 7379562412976084877352) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 87970862825492) (lf 942147) (lf 942147))) (node (node (lf 1220629) (lf 3244331) (lf 1153049061915164752) (lf 1220629)) (node (lf 16174686377) (lf 94568200896536) (lf 16174686377) (lf 16174686377)) (node (lf 15772246155) (lf 9372026955618059157562) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 936839992696242214) (lf 16175145191) (lf 16175145191))) (node (node (lf 12550660251) (lf 3408225) (lf 12550660251) (lf 12550660251)) (node (lf 135802505322675) (lf 116561118134336) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353737) (lf 950363985986175012) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 7674593222366639472676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 127005875314855) (lf 12214362166) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956091) (lf 7822320290746845429784) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 7674584199774221926408) (lf 761931) (lf 761931)) (node (lf 958565) (lf 140748628918310) (lf 958565) (lf 958565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896633) (lf 1098971775351881770) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911309471) (lf 6715389548831227346974) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 7674647250169005228040) (lf 1728667) (lf 1728667))) (node (node (lf 756688309476966532) (lf 17248952545) (lf 1098979471933276216) (lf 756688309476966532)) (node (lf 130304007577765) (lf 1144021519950659638) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512007) (lf 9371783753541599313964) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 8707655917696434176020) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 123155906297886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906480325) (lf 8855446071655795523656) (lf 15906480325) (lf 15906480325)) (node (lf 7449960491) (lf 1062946279820984368) (lf 7449960491) (lf 7449960491))) (node (node (lf 8191075032088930599054) (lf 3342701) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 1062965521945559082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 1153018272636338212) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1089541) (lf 1153056760913395896) (lf 1153022671488221232) (lf 1089541)) (node (lf 128104447402121) (lf 900827138058944536) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806208975238779568176) (lf 9371783745845017919518) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810645) (lf 8560226073697495678984) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3326217) (lf 1098982770468175932) (lf 11476787339)) (node (lf 16040419495) (lf 1008911880586788928) (lf 16040419495) (lf 16040419495)) (node (lf 99135754527527676485861384) (lf 7527172402059630149686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1062930883168141332) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520954929289) (lf 3408201) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852204053) (lf 105564659515436) (lf 7852204053) (lf 7852204053)) (node (lf 131405532717199) (lf 950352989795991572) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 107762877497404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 352291) (lf 3391869) (lf 352291) (lf 352291)) (node (lf 34638576050203) (lf 6862945483724127797272) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777815) (lf 950363987328352312) (lf 1777815) (lf 1777815)) (node (lf 132507191877809) (lf 1071946878650122276) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221798021) (lf 7852630077) (lf 1153035865627951152) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 900827138461597726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1153027620231119024) (lf 8855392005370522796062) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709622460577) (lf 8707628892800135020558) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10671480971) (lf 3195173) (lf 140753461166140) (lf 10671480971)) (node (lf 62125695672361) (lf 1008919579315667022) (lf 62125695672361) (lf 62125695672361)) (node (lf 7969930299079227113608) (lf 9371810782835944980538) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 90170691387428) (lf 16040911015) (lf 16040911015))) (node (node (lf 7969822190145161576584) (lf 3490133) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104703966975552176150) (lf 139650191573046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192781) (lf 129756533358700) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 1062963872007028816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1026913085091496068) (lf 10939990040) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738222026797) (lf 8264961083723387158552) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288921) (lf 765699906710355976) (lf 6510288921) (lf 6510288921)) (node (lf 9445818463007429755056) (lf 1153055656032239652) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13356032135) (lf 141304358985967) (lf 1098976173398392882) (lf 13356032135)) (node (lf 33538393350187) (lf 837764099630121004) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115943859833552900) (lf 8265006128515753967656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1098966279941685268) (lf 1990885) (lf 1990885))) (node (node (lf 10268876947) (lf 3211569) (lf 8781713156148537688168) (lf 10268876947)) (node (lf 132504104607917) (lf 109961363914776) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 140748629737510) (lf 15638257833) (lf 15638257833))) (node (node (lf 1319067) (lf 3514795) (lf 1319067) (lf 1319067)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670280) (lf 1062972118612672548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114734831) (lf 6494019616045590200356) (lf 17114734831) (lf 17114734831))) (node (node (lf 127005875298439) (lf 13087752250) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 7822347312344609701912) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 6494001586253917896712) (lf 1007699) (lf 1007699)) (node (lf 134706416615636) (lf 8707908129171172032550) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1335429) (lf 17248985321) (lf 1153035865225297962) (lf 1335429)) (node (lf 57728186064937) (lf 16107724912) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551866527) (lf 7084369466302363254814) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 8560117987306438590472) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900812294652502150) (lf 1157564758318907584) (lf 8560226100085774745656) (lf 900812294652502150)) (node (lf 11879669927) (lf 927848738104918074) (lf 11879669927) (lf 11879669927)) (node (lf 8486430125394151096454) (lf 8265096202707324796972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 7010564470111323176980) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282159239) (lf 3408193) (lf 12282159239) (lf 12282159239)) (node (lf 7852204083) (lf 100066832859176) (lf 7852204083) (lf 7852204083)) (node (lf 61028331806735) (lf 9371954907919625748556) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 97867272781874) (lf 15906726091) (lf 15906726091))) (node (node (lf 8191210140077751713934) (lf 3285391) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 139654083887216) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 116010288382000) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 9002812838871671652388) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 2483200005) (lf 2056315) (lf 1044931877553012784) (lf 2483200005)) (node (lf 101716168319113) (lf 1008895936929988632) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187618913452080) (lf 8855301933377975222302) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1040479) (lf 1153035862943596552) (lf 1040479) (lf 1040479))) (node (node (lf 1417355) (lf 3293455) (lf 140750642249788) (lf 1417355)) (node (lf 12819161231) (lf 918844288233209928) (lf 12819161231) (lf 12819161231)) (node (lf 114912455614601) (lf 8265060179407863906358) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1153025968144105492) (lf 1892455) (lf 1892455))) (node (node (lf 101715631349909) (lf 3391821) (lf 101715631349909) (lf 101715631349909)) (node (lf 7852040213) (lf 116559775957036) (lf 7852040213) (lf 7852040213)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 130852622024764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1400995) (lf 3506557) (lf 1400995) (lf 1400995)) (node (lf 138001528610995) (lf 9371702677753190219800) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 122608297689148) (lf 1827015) (lf 1827015)) (node (lf 141303419347153) (lf 8707718976887310499876) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2617319431) (lf 1711434935858593852) (lf 9003074054247129382960) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 954870333990141982) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1153027619828400288) (lf 7084369471799921393704) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8302034753247350751392) (lf 140747018305550) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13892837519) (lf 3162407) (lf 9002947961154144174142) (lf 13892837519)) (node (lf 11216124835161333661736) (lf 1080980471888609364) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8560262142083443753096) (lf 8265060181606887161914) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1044925284241702948) (lf 1908841) (lf 1908841))) (node (node (lf 2080595979) (lf 3473751) (lf 2080595979) (lf 2080595979)) (node (lf 101717107957911) (lf 113262180548666) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 1004393987374891044) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573222) (lf 140753058922600) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10847144912192706764834) (lf 10603749406) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4094124077) (lf 8264979098121896673304) (lf 4094124077) (lf 4094124077)) (node (lf 1777877) (lf 1044923083607834632) (lf 1777877) (lf 1777877)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 40134926082057) (lf 140204578824383) (lf 9002866889763781591090) (lf 40134926082057)) (node (lf 59927477723179) (lf 837769597188259894) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111478853765) (lf 9371864816135868874792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 738671706776043540) (lf 1990887) (lf 1990887))) (node (node (lf 14295441557) (lf 3227955) (lf 14295441557) (lf 14295441557)) (node (lf 3959873587) (lf 123155503644696) (lf 3959873587) (lf 3959873587)) (node (lf 12249124497688531386436) (lf 9371873836529263165504) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789388457) (lf 855777398426681386) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1810593) (lf 3228003) (lf 1810593) (lf 1810593)) (node (lf 9076653869361651826838) (lf 131954818023496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745107) (lf 950352991003951142) (lf 1745107) (lf 1745107)) (node (lf 140203773452495) (lf 7674611236765148987428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31338833174565) (lf 13422362659) (lf 31338833174565) (lf 31338833174565)) (node (lf 11732696719070832541726) (lf 8855446045267516456984) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1007643) (lf 8707610875103090622472) (lf 1007643) (lf 1007643)) (node (lf 8523800631) (lf 9002803834970951778346) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1335431) (lf 16443580601) (lf 1153051258388316202) (lf 1335431)) (node (lf 101716168335525) (lf 734173610880778264) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 794717) (lf 936823494652952584) (lf 794717) (lf 794717))) (node (node (lf 5033287691) (lf 3252619) (lf 1153049060304551992) (lf 5033287691)) (node (lf 12819243175) (lf 1080966176089964602) (lf 12819243175) (lf 12819243175)) (node (lf 57729796874309) (lf 7379535399074901999670) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 828743699323617300) (lf 6778560549) (lf 6778560549))) (node (node (lf 48929945329673) (lf 3522881) (lf 48929945329673) (lf 48929945329673)) (node (lf 3422855189) (lf 112161460944936) (lf 3422855189) (lf 3422855189)) (node (lf 100949364644900102929432590) (lf 9372026969911710318676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 140749435043890) (lf 16040943787) (lf 16040943787))) (node (node (lf 106113677910169) (lf 3482023) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526425) (lf 6862900447727854010392) (lf 12953526425) (lf 12953526425)) (node (lf 778263) (lf 1062965522348212272) (lf 778263) (lf 778263)) (node (lf 141303419363565) (lf 8560118002699601379364) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 10000343173) (lf 8523833459) (lf 140749300006960) (lf 10000343173)) (node (lf 128105521225897) (lf 756694358199435294) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691323553) (lf 8855337962174994251806) (lf 106115691323553) (lf 106115691323553)) (node (lf 2089183) (lf 1153055654153191432) (lf 2089183) (lf 2089183))) (node (node (lf 1679533) (lf 3424537) (lf 140751447654460) (lf 1679533)) (node (lf 855780697633505422) (lf 1080973869248479267) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 128107668906181) (lf 8855392018564662329398) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1153049057888632852) (lf 7986798631) (lf 7986798631))) (node (node (lf 101715631349897) (lf 3408207) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523156041) (lf 116010826072120) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 1062953976402378814) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 24741763391493) (lf 3408255) (lf 24741763391493) (lf 24741763391493)) (node (lf 138001260109995) (lf 7527046284777389129752) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 17181597756) (lf 1630359) (lf 1630359)) (node (lf 141303419314353) (lf 8560226089090658467876) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 9597689991) (lf 69827243663423) (lf 7231952437086679138354) (lf 9597689991)) (node (lf 15772000427) (lf 1080971123556745246) (lf 15772000427) (lf 15772000427)) (node (lf 614467) (lf 7084387486198430908456) (lf 614467) (lf 614467)) (node (lf 876645) (lf 765699907515662356) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 3309863) (lf 8707800059272789360708) (lf 10403094675)) (node (lf 11879686313) (lf 1144037461594194016) (lf 11879686313) (lf 11879686313)) (node (lf 13893214411) (lf 8265096210403906191418) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 140748495519780) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 3440987) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 139650460008506) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353743) (lf 1004399484933111844) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584176538450182222) (lf 6272640672762163413028) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282306727) (lf 11544059948) (lf 12282306727) (lf 12282306727)) (node (lf 499757) (lf 8265006119719660945432) (lf 499757) (lf 499757)) (node (lf 15101272217) (lf 6272631650169745866760) (lf 15101272217) (lf 15101272217)) (node (lf 2007157) (lf 8707691956389057855526) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740205152083657170950) (lf 9445881521099197104318) (lf 1153035865762168882) (lf 9740205152083657170950)) (node (lf 59927477723173) (lf 900819985864613942) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 9372026945722454507560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1153011674492731412) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 102816619585683) (lf 94568603549726) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 1098971778305130538) (lf 16175145161) (lf 16175145161))) (node (node (lf 34636696870927) (lf 3211625) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825655849) (lf 123158993305676) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 950356289807319082) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 6789194542823244169252) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26940786663433) (lf 13691805772) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117051) (lf 6862945487022662680606) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 8707628889501600137224) (lf 1810635) (lf 1810635)) (node (lf 2023607) (lf 828755793951522858) (lf 2023607) (lf 2023607)))))) (node (node (node (node (node (lf 548871) (lf 16577781943) (lf 1044928579018129450) (lf 548871)) (node (lf 31339370061861) (lf 14227767363) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114341567) (lf 8264898036627138740254) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 8707655911099364409352) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 17249067201) (lf 1044936275599523896) (lf 92919001325701)) (node (lf 130303739125925) (lf 1008906383028650038) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198343) (lf 7379535393577343860780) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 6789194534027151147028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 1089973376620322978) (lf 112160789856286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15906513101) (lf 8265069196502723313736) (lf 15906513101) (lf 15906513101)) (node (lf 1925227) (lf 855780696961564720) (lf 1925227) (lf 1925227))) (node (node (lf 86441664369572064459407374) (lf 3195245) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543145) (lf 131955220676686) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 122606955495466) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 8560081973902582349860) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335443) (lf 15638143161) (lf 7674674293757002055728) (lf 1335443)) (node (lf 128104984289447) (lf 878301993096364056) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356228145) (lf 7822257243650597011486) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 8707718961494147710984) (lf 15101305037) (lf 15101305037))) (node (node (lf 1400971) (lf 3211529) (lf 1044939574134423612) (lf 1400971)) (node (lf 16040468623) (lf 918841539252813888) (lf 16040468623) (lf 16040468623)) (node (lf 99135754527527676485877828) (lf 8265006136212335362102) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 855765297222090772) (lf 16443613413) (lf 16443613413))) (node (node (lf 10330573028832560971784) (lf 3293509) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7852236857) (lf 139649252048936) (lf 7852236857) (lf 7852236857)) (node (lf 114912858267791) (lf 1004399483054063624) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194667) (lf 1062950677867495480) (lf 7584194667) (lf 7584194667))) (node (node (lf 1008911880453079192) (lf 3187075) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 34638710399019) (lf 8264852997332330070040) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1004407182454145074) (lf 1827033) (lf 1827033)) (node (lf 132507192074417) (lf 936838887815741476) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1613957) (lf 16846315707) (lf 8560226095687728234544) (lf 1613957)) (node (lf 8560081976655523119240) (lf 837759151492251678) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197695649) (lf 8265069173412979130398) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 738668408241160206) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1216014782356905994) (lf 3490079) (lf 1071986461069115452) (lf 1216014782356905994)) (node (lf 1071961176328683662) (lf 1008918479804039244) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 128107132035209) (lf 7822284280641524072506) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 792723705108496420) (lf 15638257831) (lf 15638257831))) (node (node (lf 7969714099905612644488) (lf 3391829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192783) (lf 116011631378500) (lf 62128917192783) (lf 62128917192783)) (node (lf 1067481769849749676) (lf 1098986071956291652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774711505958748292) (lf 1335363) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1126002723126591642) (lf 7084369463003828371480) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385289) (lf 7674485120582419595272) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 8781713118765142343716) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11208351879) (lf 14093884494345342271550) (lf 1044932977064640562) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 1008898686447255592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734412161093) (lf 7527136365566029725736) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 855771900063236116) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5704425491) (lf 3309867) (lf 8781713142954398154832) (lf 5704425491)) (node (lf 16174817457) (lf 100065759117336) (lf 16174817457) (lf 16174817457)) (node (lf 8634004080183119200394) (lf 7600959383852160712768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 1044926383753330726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12550627475) (lf 3440993) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 123158187999296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322191048) (lf 1004407181514620964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192058063) (lf 8560036937906308562980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282290311) (lf 13087719478) (lf 12282290311) (lf 12282290311)) (node (lf 35738356211743) (lf 8265060162915189489688) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 8560027915313891016712) (lf 1007709) (lf 1007709)) (node (lf 958549) (lf 8707718977986822127654) (lf 958549) (lf 958549))))) (node (node (node (node (lf 1106053) (lf 17249001705) (lf 140748897353770) (lf 1106053)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551866551) (lf 6862963501421172195358) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 828737102253850632) (lf 2056395) (lf 2056395))) (node (node (lf 900803497552822404) (lf 17248952513) (lf 140749836877880) (lf 900803497552822404)) (node (lf 15906250925) (lf 864793393975787578) (lf 15906250925) (lf 15906250925)) (node (lf 15503843527) (lf 8855337969871575646252) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1153018271562596372) (lf 7047258181) (lf 7047258181))) (node (node (lf 12282159251) (lf 3277119) (lf 12282159251) (lf 12282159251)) (node (lf 4094107699) (lf 131951999451166) (lf 4094107699) (lf 4094107699)) (node (lf 15906611405) (lf 8265069198701746569292) (lf 15906611405) (lf 15906611405)) (node (lf 7181262891) (lf 1098975076840013872) (lf 7181262891) (lf 7181262891))) (node (node (lf 8191210140627843104918) (lf 3162479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719529) (lf 139652204838996) (lf 106115288719529) (lf 106115288719529)) (node (lf 9002984002601856041108) (lf 1071972721200316458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 6789203550022498926628) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1409359877) (lf 1108019664322756792) (lf 855780690384879664) (lf 1409359877)) (node (lf 101716705222821) (lf 918841536568459288) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187619047702584) (lf 7527136360068471586846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 8707800026287440527368) (lf 1810637) (lf 1810637))) (node (node (lf 13624270987) (lf 3162383) (lf 140750239547452) (lf 13624270987)) (node (lf 12819193999) (lf 1080971125838446656) (lf 12819193999) (lf 12819193999)) (node (lf 128106595147973) (lf 7822320307239519846454) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1098959680723976212) (lf 16443547813) (lf 16443547813))) (node (node (lf 101715631349911) (lf 3424585) (lf 101715631349911) (lf 101715631349911)) (node (lf 4093943829) (lf 109962706092076) (lf 4093943829) (lf 4093943829)) (node (lf 131405532684431) (lf 1099000914557960212) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 114359947362364) (lf 7315693645) (lf 7315693645))) (node (node (lf 417827) (lf 3416479) (lf 417827) (lf 417827)) (node (lf 94905178124558541550665754) (lf 7084306412609045069848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 1004407182856798264) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 1098968476816998436) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1105927) (lf 1711434936395595868) (lf 8707908134668730171440) (lf 1105927)) (node (lf 1400875) (lf 918841536971112478) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119008) (lf 8855446048566051340318) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 828740400788733966) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13892706443) (lf 3227941) (lf 140753863868476) (lf 13892706443)) (node (lf 62126769446957) (lf 1080977173353726030) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560226109437932765320) (lf 7822320309438543102010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 855774099891798052) (lf 16577781927) (lf 16577781927))) (node (node (lf 7969822190145161560200) (lf 3359063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730988573316399126) (lf 105565599039546) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 62128917192777) (lf 129757338665068) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 140751448309840) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1026915284114751620) (lf 10201096216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575931) (lf 7084387477402337886232) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 792721504474628104) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 765703200144965670) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7305658333200028598407) (lf 141304358985919) (lf 140749434224690) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 918841537910636588) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747322053) (lf 8855301938875533361192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 140748226986004) (lf 1876163) (lf 1876163))) (node (node (lf 117108257235091) (lf 3244337) (lf 1153055660595642472) (lf 117108257235091)) (node (lf 132504104607913) (lf 112160387203096) (lf 132504104607913) (lf 132504104607913)) (node (lf 59928820162629) (lf 8855355995265201438784) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 792727003643379754) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1269909) (lf 3539297) (lf 1269909) (lf 1269909)) (node (lf 9076653869361651925158) (lf 113263120072776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 1099000915631702052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194319) (lf 6789167521225479897124) (lf 16175194319) (lf 16175194319))) (node (node (lf 8486322021408760414342) (lf 12886237248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705591) (lf 9371873814539030609944) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 747672308961034248) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 6789194546121779052586) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 17248985305) (lf 8707908131370195288106) (lf 1597573)) (node (lf 57727649128457) (lf 17046986878) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525))) (node (node (lf 900812294652502148) (lf 3187075) (lf 8707800052675719594040) (lf 900812294652502148)) (node (lf 12819243179) (lf 954865386523361338) (lf 12819243179) (lf 12819243179)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8707664924895688933396) (lf 7315693605) (lf 7315693605))) (node (node (lf 6715326495144419672198) (lf 3440961) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094058533) (lf 102265856147496) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929465414) (lf 9372026965513663807564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 855781796473192498) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805829785) (lf 3342703) (lf 10805829785) (lf 10805829785)) (node (lf 12416639145) (lf 6198817661073102192664) (lf 12416639145) (lf 12416639145)) (node (lf 729111) (lf 122607358148656) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 1153019372147982372) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 4630683653) (lf 1040507) (lf 1062946276330930224) (lf 4630683653)) (node (lf 128105521160357) (lf 1080971123154092056) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 9371810767442782191646) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 8707908112678497615880) (lf 778271) (lf 778271))) (node (node (lf 1679499) (lf 3326223) (lf 1044949469739221052) (lf 1679499)) (node (lf 16040583335) (lf 927851487487967304) (lf 16040583335) (lf 16040583335)) (node (lf 128106595147913) (lf 7822347328837284118582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 9002893894868871446548) (lf 7449944167) (lf 7449944167))) (node (node (lf 101715094446217) (lf 3457357) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363716799950966112276) (lf 123156845821996) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8781650092566125265038) (lf 122606687879206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 134151156957244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1466531) (lf 3539325) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 6715389545532692463640) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 129756532932668) (lf 2023647) (lf 2023647)) (node (lf 141303419347121) (lf 9002866882067200196644) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4764803079) (lf 1711431637323710524) (lf 1153051258790969392) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 1008895937332641822) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1597507) (lf 7379517376979811090472) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 8707718964792682594318) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 927828394254614662) (lf 3211559) (lf 8781713133058793504830) (lf 927828394254614662)) (node (lf 1369155862660481064) (lf 1144030864524427348) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1062939682751217700) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3959676955) (lf 3490135) (lf 3959676955) (lf 3959676955)) (node (lf 135802102669491) (lf 116560715481146) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595533) (lf 950352990869733412) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143666995278) (lf 1099008062188847212) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10847144904496058220550) (lf 13087522846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362575917) (lf 8855274908481676066840) (lf 4362575917) (lf 4362575917)) (node (lf 14564368537) (lf 1062937482117349384) (lf 14564368537) (lf 14564368537)) (node (lf 16577880243) (lf 1153018272770555942) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9740061028098481635332) (lf 140204310388927) (lf 1153025970157371442) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 864791194952532022) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377247941) (lf 8265069178910537269288) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 7010501419716539875348) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235077) (lf 3375413) (lf 117108257235077) (lf 117108257235077)) (node (lf 7717969971) (lf 131951596797976) (lf 7717969971) (lf 7717969971)) (node (lf 12249124504285802504266) (lf 8265096213702441074752) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638241481) (lf 936842191719497770) (lf 15638241481) (lf 15638241481))) (node (node (lf 1810581) (lf 3309923) (lf 1810581) (lf 1810581)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728707) (lf 1004399485067329574) (lf 1728707) (lf 1728707)) (node (lf 17114718439) (lf 8560054952304818077732) (lf 17114718439) (lf 17114718439))) (node (node (lf 22542605918217) (lf 13422362691) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405495) (lf 9371954879332323426328) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 1153012773199069192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023667) (lf 1153018273038991402) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1597575) (lf 16443449529) (lf 6789203556619568693296) (lf 1597575)) (node (lf 92919941079177) (lf 878288798956634136) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588751548574) (lf 7084387480700872769566) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820749) (lf 1044909887320457224) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885902347) (lf 3293443) (lf 9003074058645175894072) (lf 2885902347)) (node (lf 11879637135) (lf 1080971125435793466) (lf 11879637135) (lf 11879637135)) (node (lf 44535120437257) (lf 8264979114614571089974) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7231952420594004721684) (lf 15906709733) (lf 15906709733))) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852154917) (lf 113260972589096) (lf 7852154917) (lf 7852154917)) (node (lf 100949364644899552838074382) (lf 9372026976508780085344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 101165807665208) (lf 16846250155) (lf 16846250155))) (node (node (lf 123705863954585) (lf 3506545) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416524441) (lf 7084261376612771282968) (lf 12416524441) (lf 12416524441)) (node (lf 974919) (lf 1062972119417978928) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 8707691955289546227748) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11074084997) (lf 8523833403) (lf 8560145030894435418160) (lf 11074084997)) (node (lf 128104984289417) (lf 878294296917508126) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197744817) (lf 9371846796239801221150) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826975) (lf 738678309348737038) (lf 1826975) (lf 1826975))) (node (node (lf 112161729888388) (lf 3522841) (lf 1062977062656868412) (lf 112161729888388)) (node (lf 1071961176731369638) (lf 1080973869248479299) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119310502109321) (lf 9371954895824997842998) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 9003074038853966594068) (lf 6912794663) (lf 6912794663))) (node (node (lf 119307817394313) (lf 3457359) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930791) (lf 105565330604086) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412365) (lf 122607895838776) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152652) (lf 1071961175657136190) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6778363941) (lf 3441023) (lf 6778363941) (lf 6778363941)) (node (lf 855786745484361882) (lf 7822194189957278826520) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023575) (lf 17180647484) (lf 2023575) (lf 2023575)) (node (lf 132506789224625) (lf 8707800041680603316260) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134560903) (lf 69826975227967) (lf 8707691962986127622194) (lf 10134560903)) (node (lf 102815948431499) (lf 1144003926154002462) (lf 102815948431499) (lf 102815948431499)) (node (lf 1614019) (lf 7379535391378320605224) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 792721505279934484) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3326247) (lf 1153035866970128452) (lf 12013707411)) (node (lf 12953460909) (lf 1144037463741677664) (lf 12953460909) (lf 12953460909)) (node (lf 15772262603) (lf 8855392020763685584954) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 828753601639153702) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1532059) (lf 3490139) (lf 1532059) (lf 1532059)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 1004400584444756004) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735787) (lf 6494001601647080685604) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11342766215) (lf 13087637548) (lf 11342766215) (lf 11342766215)) (node (lf 1564735) (lf 8855301930079440338968) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 6493992579054663139336) (lf 1777865) (lf 1777865)) (node (lf 7852679253) (lf 855775192826740774) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9740205152083657170948) (lf 9445881518900173848766) (lf 9003074055346641010738) (lf 9740205152083657170948)) (node (lf 97318390292645) (lf 918841538581725238) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 6863008545114027376684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 6494019607249497178132) (lf 1925283) (lf 1925283))) (node (node (lf 2080579607) (lf 3359031) (lf 2080579607) (lf 2080579607)) (node (lf 133603213631667) (lf 100066161770526) (lf 133603213631667) (lf 133603213631667)) (node (lf 13758980293) (lf 9372026958916594040896) (lf 13758980293) (lf 13758980293)) (node (lf 16175145129) (lf 140748898172970) (lf 16175145129) (lf 16175145129))) (node (node (lf 10551960965571011592206) (lf 3228009) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825655833) (lf 131955086458956) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 1004399485335765034) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 792723698397610020) (lf 1974385) (lf 1974385))) (node (node (lf 57727649128487) (lf 13825761358) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 6789194527430081380360) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 8707691958588081111082) (lf 17114783987) (lf 17114783987)))))))
set_option maxRecDepth 524288 in
private def p40754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c443a04e3182d2059c0154e2f87f20efa715c8e5113a4562712c7890db538764d189889c2746bc16c448388be14342414e0d88b21a642bf846c917f06c487a45098a1213f430a48a3824a228c45f41cd83621a940e64e038d5637ee0d881cc9be301a42e04dc988be120a4c6c06d0b8122663608704912f261c17cc9a911d90bde35781c9836207220e7c1cf036246c444c41cf912e0bdc1d181b1131a073c7098e351c1a0754719832d1c0507560d89160839f26348c7898d112e0bdc0d88e33039e383470e8e25066637ec7188dc8839f08dc716868d043a37c435c898d03e2225c17b81b105f20bd41908dc90092073c35586b11c5e38ac22c8e311bf61c2c0ea866711ae26a44b94e31a1ee225c17b83a30362029c1334e039b92012406f81cf0cda0c2a4c6c89705ee06c41428dfb131a38347018e131c3a38961d183a71c4a0d4418383050faa037c71983331b91380e4c68e0d112e0bdc1d181b11c3a0c941938dc91c66371e06f916e931b0a146fd889705ee0ea470e48a191422632470c9a711a9225e0d881ab035a06bc6f88dfb1c1a238410e8e131b8e387419283271b9238cc06f88969b8f06ac6f888e1043a384c0d78e0d0362458c6e4804922f523860d688e11bf5071e0d881c691c323648ca88e11c65071e13481c685ef0bdc0d88dc70d560a440e44dc785ee236471848e38362013435881cc91c306c470e831b066638346e4804901be07343368259061523660d886af113301140e6489784b245ba17bc8e11c1a0bdc709830f1c390bde4708e0d11b20bdc143917d1c0608dc7168e2f0f1e1a2c10e8df10d7207c48db917d1c0608dc7168e2f0f1e1a2c10e8df10d7207c41a28e25233e225c46a82af03ae01646e342f791b245e411b8e2d043a37c435c88e11c1a07c46fd919d23360bdc471889911ae075c00391b91c5e1a2c8da51b98522236602288d8a36f07548d0d1a111a923664708e0d0362073c3578e330636387244ec89d11b146d64ba870b11d225e633388a112f145e6134917d1c0606c402281cf0d5645e47174e3583620c4c18a8dc91c66012435781ce8a5f1184034852f0d961252470c1b11c6a372402488e1039e46c635586af1c6338bc7188e32a2f309ec70e4e31909a38724bac70b04a5238671a8dc901be01240f881b1236237ec8bc88e11c26087411b919d1be238b419c919b0d7243cc47188e50d021f3c3ea88471132227471988d712ea1a340eb9159000e013c6e3866700561c340b48e3105760f12470c29111c146ce39f91898e261c5430a48e1a36237ec8cd88e1112e23ac70e8e2f04d207c48be8e03064e10a471982d50f1e4624716519b84d2466a8bcd1b11c6a372406f81b122de0c147198339233a45e4709519d9bf609a40f8919ca36338d46e480df03620a1c70e8e2f04b245bc4268e32a35f23544d388eaa35b1a1c01581ed0d0e00ac40391ab822a0dd28d4c89d12fe1b6a8b1d1631c2638741998e33072e468a8d3c8e1112e469647582d6a34706c435787d5039e004c1844e35a2c638d470951a1912e467e4bd86da9c6b38741998e33103238d28cec21d046e37c471686b903aa235c44c88e32337094c38582911c5d462640a8e34a2fb06c4145916d1c2645f46e4832d1c661abc8c4519991ae465e4d488e2a32b06c40e3c045038d464e3db8740a323057c1e1518f8d5e46360d89188a31706c40e75189808a073a8c3c45f009a1ac423f518588be01343588480a30706ac0ea518183621a940e4517f934e23826e9c1711ba545f6024828b22da384c0d8917b839e1abc7199179864e38728bbc5ad06e945d62e991738c5a16328b8c9a3124945be3ea830aa2db01148b5c22f22d306c40e351678362013435881ca919f268c46751658e4202cc1335163864a38728b0c6af0faa0c2c00981cea2bf1c5c3a3515d8e66456e47089a713091d2631285d10ca91d163a2866b0e9145660d6805903ad455e4dd88c09bcb379470e832f1b91454e8ab91530a9614f45c35157a2a62dd42a08b6ea2ab06dc0ad815f0615454e5bc8b7f0a8a2db28a8c0550d72075a8a7c0b30c29193631c864f0c9a21e43078530a29b18e42ba85d10b81452e0ff81f31bcd452631c85db111a195a8a3c6390aaa1374299512782b2063284dc63b224d40ae81587930f22426a815d0290f1a40aa8a2d1390ef9450e1e391419092211c343513fa222065426ac1630055133e26a85a9099d44f622f85870d5a120a89dc1b10d62073a89cc71b0e32185289bc4e10c2a1c6429c51358bc2052a899c15b02ba00aa898c5e1029944be4b286e3935e251a370c6e30cb61b82896c9af12c916762d0859d10c544ae31d848909ba154c299512984b20b741615127891214da892c4890c7215642995123908a21f2890c6390abe189c329511f89ba144288ec63d100a2114440911b85660f1288cc8450fb20c2a88bc8c1137622e288ac3990bc605321e0c863029f231c4b689c2828b053c2d68144877f0f0430983bea2271adc3868756a22304340b08194a21f05940c7510d86f60f8417a834aa21716ec2d5808b09a1442617a83cb066d441e0cb90fea20b0f9c87e51038f0e1e0c85f51018c62171430c8646a1ff05640c750fd8206060287dc5cd0c8543e605280a90c2943de33f866b21eb01240e750f381be0c22878c1a90381) (q (ReplayFast.packedGroup 6 0x43d42e052f7907e18d41f787f510c548e691c85970b2a0f0297ac7fd073220c28dec63f083646f22c1c5710b054bce9728434a58318dc96052f1890e12aa977c8310d8a1702976c7f91059227e0068961113d483e31b920ea5d703fc09150fd8c6e0fcc87e51bf8c7a46fa974c2191bd525364b6894c927726ec49d412785a22ce208fc1270b2e047a8e3c639033e471a973c82924de477a972c123117a245a2c4c5750b1147062ba91c0a5c725bc48e8434933726744cd52e18b5a16fc41652df8ff61b9441452dd8b8220a437e8494a5b73d0c2128f38a5b3244c21952d78ab6426a8e8c63723a14b561f180ff25a710bc8e791f6a5a347e448a52cf881e059488e92caa59b0fc41e0c6350781483631a920ca59718fc089816503294b2626e8614a56718c430e883725650dbe3a78f3486db0db42df836e87830f040c052c781ea042c2eb8148a58b17fc30083c2a42718fc90952c3879e10ba8dfc40f237d4b060c091cf08654afe8e68430a2eb15d48ba490186960ebc4808909935e242295ec03b017d23fe4dd88fea43318b490c52bb8ee64ae24a7c9bb129e168a95cc7ff10061a1a460c3e71182498a8b9c57522e54ade2fa9216a41318e42b285d90ca5230646083cf241149ee18b8eca923b247c48e496b92d60f3c93d52b5938224fe4ce893ea4fb18dc1f9927ca567218c9128646a21f18fc20a910ea5631ff4085911523ba170426380f300c6024294fc63903364a7a957c32d02414ab61fb844aa557056420046438b96153c3215215a2824852954c389085d4a9e2bc8614a42b102c1e183c505fe4852952c6c70e094a8e87c802aa54318643f391eea53f044c20b90fea53b0334015529b8ffa20b294cc837242d4a5e31385630ca54a4e31f9292a4fb20dc93e90fca52b16dc2df929387f6443a948c74b05854946489891b137625b4460896b24a20602907d20f01fe25bc0c088c9923e2322947c40b06e14a3678f8f3706563b32945c3311f2d4a261a58903934a240a943c123250b259c45ec9a511794a0e3fd87f70d0d4a062ed927f8c5249928f3c42f107e055c48989bb23cd49f60a79216a3a347440c0527ba45e10ba4d6c9af135a215293cc913123626ec4b688c112d606042f48646a4170fa4905921ea39b47344dc527787b210ba883c63f020e104488352758c7e471e20891c6a4e718f420490fea47b48f4460527190862104343526f8af221043ed526d8d3e1c12935c8c7245e10c2934c63d108a1054440458d8aea18ac2c652678fce47b2932c5750b1916262378588a4c7040c8fb52618c3a18c44898963135610c4324879110a9497e34f87409e0f3c842148f06a4bb15d42c4525b92da25aa92cc0df0609445e88b8122a4af03fc8fb525587b210d2929c63d083a1db443f4097865e3a3a04ac095001e025a8efc6f123bd44f6360869f227949462cb8646a49f0bd4837524d8fd21fac925c7730eee1a1a924c6a10fd9491e41d83cf10a5491617a9064a4871d7c3b28686a483178c0a451f187b247c291fc37f069548e631a9238a47b26ec4b151e78c6a479a200c63f0802044c0c7523b87a6214a91cc64712c626ec8f3c8c11372479a8eec5e323b9481631a9204a46f068c3148178a3d317242b891e8a46b4404919c42f246325ac917c96d123548b61ec91c8a457177c37e8830a3e718e42ed91f2a4530fe42275227906e440490b922592c6488e4dd89b8a4431bf43e6521f8c6a1fd41f48862a43b258c880521b88a22064225521981ea05e290bc6350fea0fcc431521584ca1a1a909c40d0226443a8f9c1a523e548462f48852a41f1734323520d90c6482e4dc92099376244c217520787d618dc902c61d239247ac4d68595135e2594323520382ae20ec31b810305ea0fb41d78909135e230c0c052018fea0fa48f551ff81e603b401551fd8912134a8fdd12d10a547e64d789aca3db17242b8861923d947de31b83e302ae06028f6c0eb23d947d617a8336a3e718a44488656928f25344b689b510a524b64a389af125947c6429912d2201478e2f1839d23c525264d28948a3df15c42e291ed8b0a44bc88051eb8c6a20dc8e48863135a26bc4de51e98b0a048c45dc947135e22ea8f3c1810b42218a8f2c41310f50ff642287f90c7a221c1fe887aa3c706740838148a3c31b0443c512da25a26b28efc7f90c7a1b9434388430ebe21e28eec10b0291476e2ba87eb22721a1a8ebc3e723ae47661bd842ea3af18dc4898915137626bc46089ad220a17d442951d58fba214a8e9c96d118d474621791cf918247364dd8912a397042c4028370a39320dc42951c7820e443a272c4e50c291d2631c8748a38b175441641c1807207028e1c5d30c5a162a8e0c62b08de162a892c4e32249235603c86d191aa269c45246cf8da21b3c2e051bf908a46f6402887aa37746743ea80290d0d43d60d986d121e946e638b80a70512099a17cc2f9119902c60588614a36f177c2e051b58cf61d026e3c1b71b8d46c63868de48c9b16a42d5864c9bcb026c12a4dd38ffa177c381882e839f073c6e98de4a33b06dc3ea8308a33706dc3ec8308924f2584493519591c2232a8bec5010a1e18528bdc4ff0c2945e61408266a2c7123401551618ba6170289ec79b0e0943d603681ee9067012c89e482b905616ac4194e3591de25fe4d1897e9c67) (ReplayFast.packedGroup 6 0x13da9e0c4890ad54efe0308244a77b25ec4af8754a77716ec29c53b98836063a9dbc3f126114ed6023847ea7671f6487953b1a632213a9d7c63502021fd44a889c310c14eb63149148a757145c95a8860a753028c05f53a78b7e063a9b8c55b26e14e962b286290bb219529d1c1592743044c20b818ea73f24bc254539d8be2213a9cdc0471b914e5e31080eb272d4e66020808e88e7174c3f5847324b94e5e3f38570a72b03040ca53938e061be423f42f982ae0be29c8c05d011d4e3e20e938d908a21ea9c5c9bf0202254a9c4c0eb23d14e1e41b8860a70b105c8d553838be221829c0c5f510c54dfe13183c4a6fb43e405f52b7a2ae488c87ed2b721f94dee402841910f544de2e891368ec313843b0853092e31c2434586dd0e6625c44be53798c524d8a9bbc16503294dd601e808e925b24b42c0536587e64d9490b5373807602fc00c808e8a5b44e429684e6a6e31224299536f816e00aa9b6c6db12b625f29b5c04108f94da63538740a6cf137c30a511d822a44729b2c9c323a606129b1c5db111a194a9b0c76f0a6944be8978580a44b4894323535f8dc62594323535d88ce160c278935b926e252a9acd2b510c94d5e2c186e312ca1912988c61f08ce4c442c15355821a00aa9a9c83710c54d4636a882ea69f1ab423f534d89ba14c29a5c0c1090e14729a4c6290ca90be641f83ed07810b6e87882f905b54d1e26c8518a68b1a44878532f8c8a44bc2b8531d821a038a4aec89f12b94ac6351847ea35707741ba41e383c646aa93cc1dd0495494626c8516a3e349748f7c04b08fd22ee45d8582a3bf07741b651db8ffa20ba87dc48909950e161c290faa3771f7442751798126454601e80410b15452e08a913f80c6170289dc47724b944de3128652a23b043c01551098e5213c26f2c399256126ee2f184ac935f1fa48ed49a98c664cba4d3c61d23e126963189278934718c492849a18c7e44fa4cec88323bd265e30c91ee932b06dc8dd498f8c7644da4c3c0452275260e205911c92ef0dec884497586664c72093c2cb024d070634e81c092e706d48bc496d8356379248fc1fd2295192e10291508b0b06b44ba41838c6e060a0e9c1ab03a50bee318864a835f06bc17d41d78356075a0edc1ab03b509560d6825484a306b41284253835a094a12bc1ad04ad11a622c846888d71164235446d88b211b228cc6330a3115c62b885848b0315c42c046498c621922431c63510c5061e31b818682ff18dc0bf41858c6e0612432c63510c9218631a886090d318d4434451f8c66147a28ec6330a39145e31985168a3718cc28d490d923e243247ec91f11f925664b6895892a325b44a8400d93460032454c9a31151256e4d4895a924726a449148cd935223324b8c9a9130d24de4ce893692a726944a948f9934a23e23e8c9af0fa125564d78954926b26bc49a49579376255a483c9bb120d2446488899692c324444c14929922224a24a1c961128522d64b088b491572584455490f932a243a333c9a70ccd257e4d3898e915f269c45747d193421f42333c9710ccd25764bb866692b725cc33345f792ba17da4acc95f0bed255e4ac85f692ab256c2fb45a392aa168a4a9c9530b4525464ab85a2913725442d1400d91360032966c83f02ae4b320ecc1ab03b1190e3188642a687040c0c0c63703014d062e686458c62191299fc7d501c20d5418445898ba618ac2c4533d82b2065c083818e90cf18d443351058c6e44128f0c63d23c14bd62f192f4a677066493951dd8732477292cc1b724b1470e2ba91c29c1b00dc70651b1835a46c26e9c3971ba5449e31f9126a2df06dc8b751238c7a448a88cc1b7223111ee22f847a8903117c24047db8af21f6a071c57b01c5072e0d881ca83df06cc0f746598c72196232bc6390cad195631c86548ca718e432945918aea16422c5c5750b15163e2ba858e89cf118c273447d88be11f223fc45f08fd14ce31d8532892b118424a4267836a099a29ac63b0a6914c631d85308a6f18ec29b45398c7614e2440c63d110121e631e887890fb18f443e430b836e0c2a186c1b706190c260db8308860b06dc1824307836e0c1a879c1b721e544560859114832718fc0c950ff8c7e43fa0c6c63f0319063e31f818e832318fc0c8487b8c7a21ea43fc63d10fd38762ec8e1ca597103496552ab83324aaa937c7ff24dd46e60da91b8a2cb06d48b251218bb24482888c63f22214ce601591ff020a051a99bc5df0dfa20ba99ac113082e065631f8194a66703fc0758122a663122c2e0532f82fe17cc28c532d807a024c995c01b01f543ee08085cd0c62049494290faa653228c4b753278dfa20a2992c1e90da54c8e01d808ca3c3200c8f053218c7612242e0531f90b220dc44a88530dfa1f7441744ad829205142df8071105e1b54256531d865a0cd47cc51e58c7a1fe48f2531b896e170270ec6390c4e157c32a49259c3a249249cc96d12714c664a689b4a52f18e494b53178d4a1c1298ac7f911064c4e31e91e5908a4792988c92d094d4c3e083910e8c8f18c4323530d89ba4c2e31385550a214c2631b80ff03014c1e2a192f0a60b4734219530381ca4992980d1cd08594bfe4898430925f2694497522fa50a047a463c3a1211d10ae463922f08554bf603a8b2e937326ec31a89b910c523d64d188f4a5f726ec4dc92f6a5f3))) (q (ReplayFast.packedGroup 6 0x8346f94f819c2a07dc7ed4ded82e2162a56dcadb041607fc10b8dda95b72b6c10881f91bd92b6ea9d8dde826704cc0464ac195822b6c7da827b1f492b6e13b827921512b067c0904104fa40ba55acadb2a822b042a68ab4aa83153c2a48ac895b72b6c55d854515994cbe2e2932eaa7f06740c7553d8aaa194aa9dc2051ebd54e679083111d9d54de1189168aa6b1aac0e455338c4a174432b553195ee1534577552f82ca0efc14c8190aa5b1794322552b90fa21fc4019270aa531c04a4055278c361912a92c61b0a9a1912a91c2ab048d54862b3951f8f9a14a43e2551d809201342c5551b8c5a4972a2cd4590c8d54663168178a947528c4b255178c5a52eaa8ac6e90ed21f2aa89c1930c2216f429c493989b21d3c27b893910c153f618387d90fae21ea94ed4df29fa43fc0ac819101f2044494e55118bfe18041e2550f83c21b4aa86c56d238215aaa85c4e3005547062e991c0aa131c5427355078ba6134aa82c0e30055540e02180470b154ece1e293b3077d540634f824689ab537c0c9819102221352a7fd2b910fd53f631690ff29be05642d681110322162c05180470055527e022949ea9f720ec42954f9a4e24aee43d92bb10f953de2e68646a9eb1b74a79c96111a553c60ac862f02f153be41f89b8a9db183c28854eb82ca0642a74c5ad0b7a1342a1fd43f268547a6a7491e9063a0c6476654e99cc23c541978ec8a9cf1fd4959520387a6480a9afc61926bd539618d834aa9c7505c234531d82c24c72a70c10d2525537e08690fea9bb05640bc54db8dba01e4a6cc8ab1301535e294856aa9ab136428d494781d6251aa69c259077d5346307887ca6ab04449aa4e95862e3a52a67c3f908a1533630085ff08124e9ca65c40910f553263b687c4a98f1ca441d8854a98b03540c854c380e21332a2fc0eb28bd53060ad84e70c2952fe203887ea97b056c0bc54bb82be05e29adc61f08ce4d6a8f4ce65062e39624acc9591369251e31091e891f7251c2b843378ae223ec19b54b98b9218843f39397129325244d8923aa96f1cc442a54b591f647d2a59c26b04f209dc80454b184e209cc81b54af81b6045a995c00f265552b602494ab8d5e462aa54c011004203eaa3bd4770245445e07f91172611529e2f386468d871b1436185c0a94b18642b854a3926a13daa50c2f5169152560d6826b0381524613882771fed4a2ea489495251641baa4ac31b063e3ec2a48cfcd2922433a6b7cd6f2929524e3fa89b9937219126b7cd6f0636524aa4fc6ab0522462aa4ec1010245525679b94951e35526e2338582a6334c648e454998faa43caa2fc62128bd525e04d8250a92b0c5c76d549386623b226b7cd6f1e2936a62ae86589adf0c7c7664d5f9ade36a41988d5e9adf0c6c18b8d6e9b5735cc6e083171b55524618b9080a91f0fe4a46c2590789522e12c83c6a9130984343494d808603ea47dc94d11f547d61e991f4a90f176432b5485a5ee1fd41f79289137d520e8cb88eca90312242ad84d2a8ff0f9c08189a5085d51f60458395021644c28e1c15f284111d623a80f9238551ee4508732a8f30e4c3fe9444937326e44b152fda5fa2c4aa3bc8bd12ce4402a3ac5df0dfa132aa2fc1010fce517aa39d1f9118551c617f87eca537176c1c9929aa6bb171c9ae546fa3f2214a93cc2e324f151b6056802aa8d7021401554698daa0b243cc546781aa14e2a32c72909ed518e2ae876f0f955186402944ca8bf0dfc8f4545d81d6516e1bf8122a8b34adc4b154578aae14d2a2ac0612645514e1848021002602faa28c4630c29513e1c782ef089951363b6887ea8971db48915449911e0e4c173902ca88f50a45955445911e48aaa21c2e707f21132a20c6190c8950fe91e9100977f2cb40d28bbea87b1f9c91d543b880e1dec43f54398d8249c2a1bc5bf032950d60ee81e306da50ce17e802aa86321ec43f92ed285f20c442188410d821a84343542da4e221e287ec9051206474c4df90fca8572ee4a14c15707e220fc91c54278d564632a12c2e30df7077412246ef8dde1bec34354238d4e1c443434bbf977e2cd2976c88725d948ee41d923aa84321141e1541f8e0620c2a0ec2650789506e3178614977f2efc59b910112ca1b8c9cb8ae4a833100c938887aa76f055c9db502d87fe113264ac19915f92f06104902c977f2f045df85cd19292f062e485c51781505e49488d2a82b1bfc41547718eea1dc434354138d5211faa08c4950b81503e281858a85f3040c17c535b8b024d6c27c540d817e003c06b49399272270aa05c83b12ad058e0b180cd031950260819407a53250163fa8953137d500e24880d3228d24361d7890d136d500644292eca7ff496c32353fd908a22029fdc1dd04914fe6085814ca7ef1224298539d8e524e7427853f5936a496c32453f3810204249e853f18fee1f6a9f7c04708f94fb62df8148a7d7121c92853e98bc61bfc1cf8830a6af18642e2854908ce4d5a9f3c6ff073e20aa9afd35f0ae14f960ca93e3819a034401553618aae13749b053e18c5e44cc0bc511f8aae447a9efc40f11014f7644187f910614f6e3fc8878a7b30bfc3ed53d78b5216f40a553d58fea4d4a9e9c6f90d0d4f462f1839f02954f3e3588dc8a79b16fc0a653cb927e25a29e4c10702994f1e29f9250a78b0fb40ab9342a673042499c53c38be2) (q (ReplayFast.packedGroup 6 0x35da84ac1ff2aad40ae8159094928f1f9c4a354c78c46531a9b2c10326c94c462e39310934f1f9c4d34c1f87d2307a684cd011a11340e2a38d02826700f40994dff841e37fa997c619265d557638b955caac30cb4ab054b184d652c2b0fc63d2c3d487e41b921ea8ab0894a2a553d8c4e54f2a9fc1072a7d04a602f8128aa6f00fca9b529b91224a6aa00c5db28014ee608993b8a72f17249cb41c183520702b05c1072c4955962e895649b2f068c6cb5239906e0fac91c490b875e242c48491d3137a582aa85c5370a6a1244a85562982b2065c0bc56278c86153c4b4899b0f3158960ce9292a487200c3ff9271248621f28b0c57522c1588e2a184870a2d14b630a80af0a59588603184b10929587e2bb84610bc61fe42e04f07879e531a781cf0708461094781561d8b9a17245694ac99592587419383311f3d587684490c906563eaab0dd0892c330c548644ac9a13e3f2419190c89293223c22a48fb8fce23ea2b8c6190b8a1f9c4a4857094e71754a8d4a6f94de1ca43988a7294df2b243958a6eac2f1fd4b0ac7291273150449c4f818c5a3e02985c45f08c64c2ab09c5d10c4a4972976c39d0ff2221cab150e390961852870c39d0bc64bb2702c7e7276137ce87090470f0a438a56dc2310395247e56d8e05123e3d9c1048df2ac23117c23085e109a1583e2bb8461103e20342e0560d85be40b2b05c1572c130fc4b03c8632c0b16840c0560385de11521dbc3b70c2957d640295f49f03175c7c056018c3614fc26c94a32881381656d8e051f0e07dc7ea547588be1184a3a55ff84664602afec5d52bf718b42c555f98baa162aafbc5e30aee11843fe95f582161702af9c1170b810ba68c582e91bf557c65538467155525ce0538972abdf220c9ed55edaa961cfc3898878a76318849d88570a1f7156c87d55e78e961b543e255658c4a162aa17c1dd08160dd29e9c6ed27a51c6636087190d0d215e2ed88850ff2500443f942f10f5214642885e710ad555639587969b2f18a4ab24d87855a09126bfc5e70bea483a6b1c8c9138a21926aec1a1177d35666ae8d631b0e09dc6ac4d6384da358a6aecd971aba09c46bf4da387f246e26cfc00f003202fa6b6d5e71ada09dc13e8d9e9adb357413d8d6c8907011c35484829af735cc6e082771b4535e63b487630d0d353e0ee83729a7734ec6a1827b1a9d35a65ae83ed169934d66a18d4f04fa34d26aac1b7036a0f1a1a7c7f5069d34a639186869a4734ec6a182771a69192e02c9554835706ac3254d219a421ef46bd8d7303ee34aa690cd231aaa35a41028d209a4735e469181f91a5135e60fb82111af156c6030808c9a4f56c469355eba9e61b6aaf4c1b504ce19f40154d6384d6358aaf3cdb91b2e09e46b155e584561f1aaf1c5c528b157869719100abbf0abc1e355dda32a074aaedc1572611576637f8894abaf1a9411c803f039556de11695b6abab1d5c4af897aaba70f9461155d191562342ae7c23f2b9b1efc1784d3f8c7a18e43db88949a6f34d469b81f51a7d572e3038605291956c6ad88d29041235a2ad8c20b2b61572636681ee97a72f4c5ce922717b1571e26c88372795366e26380909a4f357469382111b35571636381eeab87018402e82c0ab832c44adec3e316b9568e31e863f2b4656f460f95bfab3a30daaded5a30c7a18fc60a8cab19370fc464d55bb91ca1aecadcc059113a076aadbc6c72b6b01840f755b38e160952ad8c2171a4156be8ad91b09aef56bc6bb8d2703ee3572ad7d5af03e607f469055af9a4608246aa55ad8e121ccaad5c515222556a601e8090ab4f014403c42f98fea0be2ad2c61d2851568e31f95a318270fac1f483e51825568e31e863f2b4632841f18c1cab4718f431f83e107ce30b2a45c6070c0a18f431f948b083d56866a18d3b085234fa60fc3f307de307aacfc0552afd56761f68cccab370cfc8c1559991da0b5aacbc09b04a9565602a81d8ab2723848c155918e1a0952ac7c63b0c72141c2b3558d8f12562e35b86dcab130ecc20f558780b255faac2c0610055226e02c81d28fa31f4444d558387d6318aac0c05903ad55fe35d81d6aafb026ca41557b8146035aabcc0590d72075aabbc64905f617942c98518a8831714a205575a47a0612ab9cc6d18d214fc633557180f222a4477556f83ae55b636e956b92c2237aab4c05d01ad559e58f853f163955962ee8656869f040c1f990fd069d558e2f18830aac30c941948fae9bff082c1088dfe825304a4a57555f806243c2aaec6ab050e1d1aaadd18708fe010412655598976461aa41c70d05ae520c12a555780b21ae4aaac2d7235e075aaa9c65b0cbe1ccaaa8c079125222b2748d5511d220cbc7c7555186320c5c739554f890e150c28c4d1181aa4b2a684cd091a0a150c688554d81c20d8c1844d018a9a3402681c5410a8a340a680c5470a9e3402684c53f0a923422aa5c7110e7d1d9e3b3848f0a61552631584dd0aae1ce423b851089031304351804109014d6e2e3935aaa8f1a7c353882881bb172c2a1864481570374055802aaa8b172c17d53cb8a8e1d3caa188610b2a167c32293cb0a2d550e4e089c3127e496c28b85930c8948ce9198646aa83172c2a789b8a12f010435184c108fd425684b90270f1e4252a9dc2872a693e0607a858a9bcf3e047ce8f670402379a7c0cf8103ea) (ReplayFast.packedGroup 6 0x15742fe85ff0a6216ec43c53eb8a7a4faabc4d24b2e695e1e0ee880508320dd2bc2c46f1f015e0e9959374af0316bc30a5717a38202dcb8b577f8826470a918d2312eed5df62aa8654a73f4e7c4b3571788ea5c5ca35577b8d0e1cd4bbcc4df04ca1c8abbbc61d0c8d5dd648888d2aee71db4b9a577181fe251aaaac2cf2aa95dbe3bd9734aedb2474217576b8ede1f12bb4c2d108694d1e29f9346aecf0b3cbb2ce4d16695d8e7c0964b01ea01040a24c9b87e6326aba2d7450c29252e2338cba89e725144a59223126e13cc43157618816077417282c4aa53022ca94575f900e4cc2baec2852d5d5d6e134937caeb345440a55757900a103c9fe447b8d5211eabaac10b072a052aba9c40b1c915d46085808b072a44d2ba7c2cb16455d3631183db296d5d2e31192468ab317642ac8652ae93201420c8da8ae8f491c968842eae8b21148a783c52e871c842735741a2821852b9fc3d910a1512e209944aae7b035c15e516388c2458ab9dd1f910a15ce616783d708695cde23284f4a4ff1744a81927eae6b201420c8880ae67201420c944cae6302d488e4da991125132326c8890ed615746d4864d0ca55cbe4449208ae5b11943ee9612ae571c043e3572981d623eab93c805083221fab92c26b1f615c8e41b883b199951863119460ae430fac1f38cbeae3f0b2c21a571d8c460f6c398971b885e47444d6c9150bea26b2b8cc4930da55c5e88e96f69f4342341978fa09d233a447cc905b063a3a72b8ac90d24755c4e36781eeadb319a4b6c50e38d0219f423190e289c7118c27191fe8be30574306810b2c92593c8a591fe89e717c427956cd84625b32b88c10b06e90a0e1418744ae1f0a2ca9b53cf809a4f3ab86c47d08f6461c02086a30499254e3cf88788bef254c2fb570b82a24c22b84c0491bf543f687e83f306955c1e02496b0ae0b19ac336884aae07037c18556bb8c5a16448ba96bb27695c062488568adff52b48c39612adfb432482a82771f9149fe2e8927f269e5592b7dc4bb22a211fab7cc16f0c295bde2469160adeb09dc7e556f38e2e099a8d6c3171f4113e60db82fd235913d627a85e509f15bc6b7883f107da32fab78cce307e6327ab77d0af1d6a0cbc7dc56ed8632418ab75d0250632407ab74d6df0d521854424873ea56312e495856e78d6222fab72d0f31add5b8e1cd96dcadc3057c42283c4adbf1aa438a873eadbb0b8c22556db86124a2ab6cc6730e7d5a2616f9688adaf1f4c42556d5891a021426856d383be091a6b4cd6907e20fcc59e56d180ba0232b67c83b106e318ab66c6af05160722087c36d06ea043c18556cba23a00acb64c1e706e95b1e3bd856aad8b0a04b57539b8d5a4e6a1b2c83b106e33921b1c36506c61702b61c80510fd5b061478744ad7f169c30a56bd8c7a459405386151086099ab5dc6a70d521642b5cc66d0cf61cfab5bc3d317a958e617384548c6f18dcb1c56b5891a134ab59c53f2a4d5ac6355918aad5f029c05f56ad84be0f12b55c73107ba2142b54c6af1bf55a9e3169673a2ea59cab52d00f1fee09dc7bd56a3892214e2b50c4391e715a7e3168614ad3b0964161569baa6e3ec2b4cc63b09124582b4bc259057d5a56069802aad270cbc7e053bfa77e0932b48d12d24755a3e24586d2a487490ca26546190765182b46c7370d0d45de2d59176a77f4efc047568b880e51322adc55b0f8d5a261ff844aa8c30f54a5b488b8806222ca30568785ce1142b42c15921fe06440518110a78313449e084cead0705fc0608538ad030894b3fc061012144be2a48467225e1912b3ec3bf06a60afab3dc5350a7212242b756778c2a44e4b3b514f8c7a21148a783c4acf30b7c22656778ef6139ab3ac0472c6159ce8c38590ace315245ba566f8fba58be2eb962ea4f30e3c93c566dac62011401d824cacd7186ca7b5669a5d64a14a7b56678b5616b4a175557a2a2051a48cc99b12314b3607f92cc99430f9c1f18ca09827304caab8c2caccb4b4442856639e561944852566185a22b8ab2fc95b1321595eb2b9056acbb0b441678b12acb70f2c96a565987d647442fa920cacaf3c343289048acab41cc79953c38bce4f0ab29c30b06ed51ae07880f900551bbe37785d90ab2122426584d3008251aaa34c72910a141ce865865121713fee1219469049125364a681789fe73e24a588ff29c9b104c4228e4982be52321d4ce531c9209c472643a5874a404483983a921510e96b299009074a3feab29c3ab074e41a2b28c2670cd6462ab27c4610aee1702a60c0210af65302b26c2a1053a2202b25cf810bae4d3cb1753398b5a4ce2822c297052a0dd2818c10501c53e0e8188f8304fa41129f6c5ab27d959260db81b306e5591e2d8857906160dcab22d031207615fc7445643891a01baaabc3e32aad590626984cd0d463722b19c62d0bae58cab1fc05d2c7b00ec048563ba02a41f41d490bc925b15342a08b84894f26f448483ae80ff24b4253407d80fa000403f563982ae502a8d5c419100a042c1ca91aa948b290c522802aac6f0f8c1f38b3cac6b04240418146ac673e04b1786ad2a0611fab18c26304b202fab17c0f522e558b620894ea8fff20143ff8308ac5717642ac8654a52303049485625ac4a2d741f48b3ca937187ca4d41118222036c015562587c20f945a6555787c20f9460e4d219a42)))) (q (q (ReplayFast.packedGroup 6 0x246c4d2922324b6529c2ce447788ee05ec3208421034d3aa641b83d917df0dec905447788ee05ec32081a688ef05c423b4bbf8dae589a5ddc3dd303511de23b8bef017a2eec7548bbead271fec4184ea98c3a5a4c4b291f91d522fcc5fc96ef8fce5e2ab49d10115e53aa641b83dd239221543f3872b17e12eee31780bb017a4704afc859108be14347548af917765bbc5734bbb8c3a11042248ae707e6516456085cb17752fbe0b88beea47b18742e288fa9cf3258c3244d31a47a19225f7c477017a02ec5f78bbf07ba223c7588d311f620cd4194831d219e39e483790cb0faa1ce43f64d31a95645a4867839b065a423a5f7c62f02be02ec05e888f0afa57e422f85032d2634c4ba08bee9a6302f431780bb111e16442ea96ef15ce0fdc1c987fd289e5ebc41886e51a615bbe1f983f92ddd60de014801701f560d600b8686afc34f4c12657818dd620c2a19d28502413e6e35387ec9cf339e422184472f0240f273cd08f1f32112413c90248b2352ac2c8918a997b1f74bc5447782e211da65bc84f064e215227cc2ff09f111de0bd8641034e1734bbb89650dc64e5c65b80bd08ee2efc1ee8b8f0b9a5ddc4b291f90c3a20dc65e88551d521cac56a4cbd8b9a5ddc4b291f90c3a607c41b981b1979320641b885488ef18bc0af817b0c82069c1fc97af0b9a5ddc4b286e3272e47e44b192230c3a15d473c95f908be140c27f84771d52320431d861522821de4247934c9d530fe4bd783930ffa50ca73cd1c10c5e05ec32081a7017602f42e6977712ca1b8c9cb85132a1a57e42c6845f295660d4ba09693088e112440a93bf012a073c73c811b2fc20cbc7cd4e798b9a59a475483231cf160d63ee817b0c82069c05d80bd0b9a5ddc4b291f90c3a47241ee983508925a4c2a38b38b06b1f742e6977712ca47e430e91c907ba607c0bd8641034e02ec05e94ab07f21b8c9cb98352cd20cbcc1b9693089a0e4cbea583787f25ebc22388091f3650ccbea5835a9560de41c5844d162620549df58338b1a1f748e498319562552467a52afa55e0492698c57502be18bc0b880bb22d257e422f84ff08ee450430a8d731a620cbc6e056939d7642f4b498333295643aa65bc17b0c82069cc098cb6af0309e47d84cb78b9a5ddc4b286e3272e47e44b192230c3a18bc0af817b0c82069c1fc97af05ce5e04c188c8182e202f464092991711320665c8cb7190216341ee87dd239160c62e6977712ca1b8c9cb8963244605ec32081a70c5e60c41bf92992cd2039405e80bb111e510c1cd91692e825a4c28195f9171d5d062a19741171d60c62e6977712ca1b8c9cb862f02f619040d38171017a02ec447944306f20e6cb3491692faa5a4c28195f9168d5f562a197d5168d60be2bd857906115a4eb4990bcaf8b0f6cbe2582d8fba265ac15d25b2eed60a62e6838328fd609e89582a72a5960961e2861505320a6c2d78538b0471374b515821a4b6474ca7b85e92611607e2e680ff07e61fd4a2c8d7f0bd20f02c0ec7f50781606e3958854a63f48ac2ef931e8b1b17542c658198dfa133ac0bc5cd2cd150ce05b80bb223a0dd41b881e728650e1603a8384b02b1bdc4175813911e0e4ca21580f81fe0612bc0c76f301e5e02c08c5cd2eed603e3078557269a1d9c23091410e72144435187c6af0318ec26e85572f024d32c03c08b300d5f6e20597db2429603613b8fc0b01716f41ba46f38a9a4f0a373c6f30dcd6026022975cb00f1784a74814ab00b0de41b846e78dce1a1ac01c547170551462bb9450b003187442a4bef947255245f757f9aff22d7abffd0c9201a09bc81d57fd8a862d8a4a9c7b512a55fee08583951a9d5fe62a78b68afef18748e457f5872a50babf9c2fd20615fc61ee80bd16595fbe0419134afdb137429a57eb90765fa630e97772fcf44b442a57e58c321602bf1c4dd2f0214e2bcac83b0e565e52a2bc4dd28ad55262ba863b09ba155c3b39548a59318ec96457e1a17a111c84257df8a0e14042985695819e5a52beecaf928522ba2aa8d55108d15f6e0f482c4afb31b7423497d7924625f2bead1c116815f4e3bd952d89ba154c9fb48c5918a455c49f89632a5a1462ba0d1c116ed5526aa49740a54f1a1c8a092a6a73f1864a7b4fe985fa038a7dec543273e0372716ce2d1f7a07dc7f452a38b66042495157d183a21d2c16057cf891e17029e6c5ab27994dfe718937f00555f363548dc89aab057c6aa559d9936567465557cb84e63bcabe4c07104954f7e40293deaf8f0f34be2c2cf08615f0e2a782faaf83244446f57bf8216107aac1c3e32b053c062148f00a69f162c9a79264a78f121caa2896312764f1abdec74b2d3b102cb4e57bba7fe246abdcc04922d15ede0db81b306ed32861f58ca099a70f8c1f58cd2af6b07f4acf57b38846109c7825175a8d645d2bd8cf031e555ebe0db81b5077d5eb602496a8af5717fc43d57a986a60b12bd3c4870a7a12a2bd2c41322455e8e161806703dd5e8635486a724b95e7ea398854af3b084476e579b87da483abccc6730e815e5e31088faaf170f74bc5579587aa2152b94c6212e51483e30e920eacd31874b34539d8c464e72bc9d19904ad5e46337802a8b2311dc2c8578f908a5dcab2ed73b12c9049e093965d16495e3687c84e6af171cac428572d89e25cb4427526ba4d60602326c64d0ed6) (q (ReplayFast.packedGroup 6 0x2fac4ec6ad2769626e2ef85db0add62663c984a516e926661fc899898130f4c91e4c0198121ca460055d1aba20702a51c6232945625e4718dfb0d4a1342a51c4d90a7e1ca4a518648a3ab4754940589584a246648c15273833a041c93940ab8bc60e740a6814900ba00f4055579183625e446fd55578bae03dcaab58938faa0c1ab42c1712d09624634586b9094a1e3436e588f8d1e06acc46c4693117248c46b5889827a0232c30c69d12466182c43cecd04d63bca88dc165108a446c93458358ba6540aacdc1fb2b3546b638f8266a0c346b47ca906d064641828d6d1ad1f5e0c4484651ad861e46b2174c1b1306a0ba2c42c63f02b25142c02c96312de241c48e83af085e0bccc02542f8ffa0e5ca17451b9276488c28d588387d620dc432814f261162061c48946b0ff06841c892c6b0fb176c3148652b0f71c5c38983c4b0f3178c4165877abf21fb2c3ac03f039961ce04983a10ffa20948a5587180c2087c049586f9efa3e740ff8f60b0db05640c8586b8d9e50424cfc2e11af21f124ccc2df089517963e997050fd9164e4cc899f1276496c32482fb0bca164c28b58698aea15e43f6586782b20feca7094bb129a03e4b42451d900a220228dc51d0a36167c9c15865833643fac31c84510f16186075846ab0bf19ec185585d894611a2c2dc2872d61616603280690b8204ec2ea932aac070e6cb014e739d3a3a8c1988e72a5870f8496158578bb6221432b51eb8ff2220c9f448fb91f616548f5585587b20fac954585381ca52ea0c1c3eb03055a0e07e85bd2d0561460699822b097042c3fe984ab09f44aca9682b905760dd2c26c8870ff250eac25c3992c91600ec019440af1349c4bc44cf58dee1bac9384183a446455c0c14cdb99b60fc41f18cf499b733141f58cdab09333343a78ccab08f4bd441686a12c115fce30e8648afcb1874bca513b8fd6175489d4ca18712596a609cca1182552962e294a482cf059cbf956df8b8a5f929ecc80127b113f627e96dea937171ca4d56358bc258d296ed2df25b937962f18de4a86b102ca1a52398c3a48e2a04c6352811506640294189e0f188c783583d8542043ab45c7f9110e5a2a9ddd3bb10fd60ce2478538a98711bc23a91c10ba602dc07280f122c6530c090581d89be1c8ac01c96523f250f2b48c61d2d225ddab04c7d50fd949e61ff82e30df649e40f1803f011d577e30e85cd12ce22f44b291f9109e215465b833325d540b61c9902ca7bf055c9119157107e58229a8c9650dc64e5a8ecc3eb0e9e219a652c10330392a06aef83c28f2b1924880980288f325a44cd896f123a25948fc8b83166a151c9a844778f2a11dc23c840f07321fe40858375108a32e49ef47958f2a11e423b8ca50ff255d43fc8845082622048ec874b0c3a18bc0af863d108a5144726877730661924880854715022e0ac19c96312de25a48ab893b123a266cc1983e7220a5f142f985f51666588c5979785134e2cd2c19cb45307e2ca28ecc61d170e2d2c7268b3907b660cc1f3896f123a4762c19d10101ba2e34bc28b748f2b11e423b87f9108a1e54ba0c10b081e4f7c1cc83751973057c15683c48f2b11dc0d08ca516d2187423c87f90c5e057c59f81030f2a2d8c3bd88450c7a4ff41ef8cb88f2b18743fc85e3108a151c324896512d247e44cd8e4d08262cb4440872b0e961e543cb86d5059a2c641cf8cbd105d32e696485af2fc64d34060853b197155d63bd9840997355d43244ca5a62a11e2540d62f0fba26bcc1e8a8088f311dc0d08cb90bc63294320889508f211dc0d08b6b2e822d345c79831a202258c8ab91050bea269aba0c61d2c5e1f74c234ca987b210c2652cca50bc6190444a8479106e32a41f59741134e20dc30e8b47171a2e0c3fa93652a8203048958b70995332a459f922716c932a641b861d2f0a02f4bfc8b2d0c92258c4b292b723f22eec6545741ac5e55263ee9830a51f4adc73c447982161ff41cc92f5105a1a8423c928e994b3294320889525ea0e642f187fd105a1a840859549251d11e60858478994b20dc30e9741194a48e42f993cb1696489c5c64ca5ae823292947d471251d5d062be962f01ea5e143ee9740afab1bc44174183830606142fa859c99735f5465c57f181ca4a82beac47702e20e643fe810b2c92178c0af97f302965f542b09475010602249b757d5817633eaaa4c3990ffa042c2f184799f0203d4bc28479029633ee205942f06ea079c0484cb988ee068465c8cfa994b02f46524cb98c3a057c317962f1f0203d4bc287dd08be5fc4bea9831307a2a2caa48cb8b0630f6490357d582be18bcc2498310c3a057c31792b713565f54c19584994ee552465157f18afa5d06bea974099f702f465283d92fe22e3c67d9100afe320dc75489a7168d329659683dd2fe2258c6528cfb8fce6122652ccfb256e3292bf8d10116c95f561ec97f0ae831874c2497770c9203742cb85952faa5d045af837b2cb1612630e896523f247245b59847b07a2d32a07c48b099526a6317940e918b258c462893b135161161bd947eb08717542e0584188264ff2c1fc5472aa94d46167872b2f165ce43cc87dd06f24d42c1ec3d923ad60ee8e8842f28df17d4a378914b0731db4af7581b8dfe20c223bc4770c8205ec1fe81a690cf455c911886510ce17d4b0256278d5e1fb2a53c3eb1226) (ReplayFast.packedGroup 6 0x2e3c0398b8b0c3a0faca5398548f2b11e45c78073171618743ca8af30b9a191c4b7891d17060de48e38b8306f211e45c78073171618743ca8af30b9a191c4b19223243e2d1c089841702b2065406880cd12de24744b291f9106e0f6442a84350e4a0b241cb8b2105962cd412c83bf05260bf405c9790a38f2d5c1e783e5085d2e0e3ca8af308f22e3c0398b8b0c3a173432389632446487c5a3841702261ff41ba81dd16420e344b291f917062e3421083d9263e636c04a8e0ea20b11e4b9a4795a67a065c9d1841131c911e68828b8d00e62e2c30e91c716ae11e441d83cf100a10643ca896f123a473c585811328322c84b8ac3972f0d473e4b1915702ae0f8c8fb80fd30091e5632486430f2a15345b8877b2a5a2dea8e3d105171a01cc5c5971515e61734bbb896f123a393459a83db059e0e2421a51058eda639a503c1dd058101ce8e38b0b00e6055c5038b472ece473c8824a07940e2e3cc0a8b2131f246ac57958f9940e2e3c03983cf238e2c2c5048a0525aa0de4b8e581580e60f3c8e38b0b302a2bcc1c692d4b02b281cb8a8b8e9e43042cbfd947d01020c2c33a85790fb2170430a85210929281e03998150ffa0f3c41d91c716160f8c0ab890b27be0bcc489842f30aa0e1c57997fb1641280e2ae936280e7641c5c798f916ae641c5c791c716160fac20583d900e60e5ca17810b15e603a61c4908280e72d5c1ec840b1642641c5c78837238e2c2c1f58a03140e0e1c217920d1226245448b85a10b2a1fcc3f8886723f222f48e885e902aa054c64091c90e121a4c7908af302460494074807312b93c860d183991e41641e5ab93138ff222149895367a6ce1a1ac81c5552fd9471ec818b57238e2d1cc7dc19b2425471e1ec98fb171e20dcc818b572416471c5795905911a63f2c81d29f302964061168090b1ff176cc7ec6290336195ac7dd8fb083663c2c7dc7f9110a4e3cc7258e79106637c20c88830ff2618cc72d81516ad62ee4ce88412bdd60565a383e1302a2e3c9ea89c5123a5d9ac0ac3cf168e11e4c7b862915e6615c1c192d503362c2abb3cb4725870dec9614479968e2e2cbb2847915e55d9630e85cd2f7662ea23ccb4708f25cd67548b8eae3b106442b5715a39611e45b25419870e5da28e5ca09140a4bb444390e10d42472c5a394190cea1fb28e5d27316160ff45ab90e1073a282450291cb1716101c42b51cb8c3a0fb40ab87dd223320ec17a83d32e291dc69e2883b079e455c9304479b1ee2e2caa48b0b08f22d1cc7298e708ee2dec1f3810306f65c74bb24479873263dc5c585e30ff21dc41ef83e323962d5c17e91192e6a3934bb9877b0c3a2e3423c87948ee30e64c7b8b8b0bc6282450287f931f62d5c8df9757081e220c8e58b8d0c3a0f6417f97670862245448d89a323f2496c2fa88530c861e543ee8b71302a1dc2c7dc15707960e64085861d134610bc1c397871641639e5858ea9171e63dc5c583d931cd63de4428d96b1cf0f9c081837b085e4744a3f8913123617a42e5915724b619245b8818501823ce44418b8d0f2a15348958b7ab1cb2c2c1f3810306f62d5c969c3cb25a5552620e933ca69317749a44b83b1f22e0c5ab83e531cd2e0e5c5861d08422e0caa498f697070fac58592cb1a2203045c187950e9e151c28d8962aa936394aa458f99d522d1aaa4c7fd084221643bf88951716639c5ab98f731e60e64c3c9549161563de42c877f112a20dc5c58af30b9a5ddc4b1922310ca1d3c5c1840b1a2263d60d38f42b1cf2e2c30e883728520f3c58598e724c1529e48994a71346488c9c0c595270163ce206933cb1e3044cc3258e587be0facc7258e7a446639c43258b7882e62dac77c405267944c60848083226163b69558b0aa4170e0c90558eba1963ec4c74c273201d639e3a78417316e2e0ac72d33d161550dea1b88808ecf0fac43392fe8ec3155c88f87610ece5ece39c86869f7b172c2438fbcaf631a7c4154f03af623c0cbd98f1eb1c70fe41334e2b9c5625b2c70c061098e0254ad49241021656dac6fc7f910fd34a62bb85790c12182c6944e6d9cda399479b832d1e3d39b6c6f8e63064e39b2c6fc32506663ca2c6ecaf331b72c8403a8b70b1b31c2cacb58d789de127c23445518f0614542a858d58b5a0d74c6858d389924c6ac68d0f503de01ac2e058cf8d7607cc32558cd8a7215a27cac0190022024274ccf95319a633c19883171d313e56c688f951f5e0c847c84f9586320ccc7ca58d19ce239d418d8e7ab19f6334749831f1d5d633619a832f063a41b2c65c01900220232c64c7852b59631e3c195ac9d7300d401c8eb8b18b0d7cadb58c3ada2017499e80d6b183050c2648094aba300ccae88078b17f026c8d880c5116a239a86cc8df11d2434e0eb800504a93cfe8698f3f0ca24362c5ec1130a3a184c0ca58bb87064b0aa4ec3832939531620294c4b1731dbc3e4416182c20632c5bc11301aa62d60ac8194b16758bc7c086ad01ea18b42eb81a3028a5bec3a4546f8bd251bac58c4172679545e07a81a12a2d43f63fa90fcb15f0d4418258adb15a0ca418e9062b15b3a941888e9a9faf07dc1048fd6b157626cc54d3c10add5286a508b58b14f629cc548e7d06323e5ac54c32f062e3a6ac53cfb11d620c7483758a59c46128c85a58a389161342c50c025002e02fac4fc023002a))) (q (ReplayFast.packedGroup 6 0x175c0a559218bc60e7c0a652e78ff24b9ac8fc5e3323b1fe444198bb1051646e316991981ea58a2c8bc3cf246210c2c8ac7fd06e5644e0cb810701aa449ab11c3e707da332a9c1d3832c454fae4a2893b27d56446442990f8ff24e32a68c7f9271d4eeea6893bab1b71c0cc6d590d8ff222149c746c38d861c128e7c407073a178c8e7590b820e5df4151933cb2130e2488bc0eb222d1c6e38d84e6a5c7187497194f6b16758bc40c98b2b20f03f41ef93e4b1f348ec4d589b522ae496c8fb85972eed63b60ab920eb1cf19a436087ed105163962ef9320a6734ce40a658db8bbe134ac33c6af2e120efca8887d511c661dabd5c7f92f56615ac2ec1b703660db2c23c68f30b960560b28845082a0f12869c6bb0e1a434ac02c8e122fe456432f896caf3316d42d485bd0b5e1b0c11f84b70e093d9611e87049c5b5e647b282051c595e660dc82111c595df60cb9126a34346840eb57679dde3c141388ec6ae6b1a7c39f56ddb1761f0ab5cc41d01aa220430786130a7216f40ca56ada38a576441756878ffa0e642f19846ad0b4f8c15794dea45f48bc32340b1a2ca1c5c0588266acef15ac2c4856cabeb15e4185554182b24ee288cc3ed2231549e03095a8a96f1f9c88c4127824e2cb458c82cd16d1410e06b82c0a08318f443690f9236e185281fd03f20861e0482054b1abe22a92a42c6d71e15513e31e95f4a877042489f5431af1a1852367c1ef02621b3a9ffc6692f314cee25a806309294c7e0d981b505814a8e08292a2a58b18f44369676a36f44e429184e6a1831c143fe91b6a16f430488190b70f0242e2860d0bb21821e348634ff1a58a52cca588ff0a58b3dfc7d5826f1ee14a6e8478fb103ea3f927d0c3d3249d39ce10682011ec525d673989751f413e3e1988f8ea52b0c6c8305251a4a20c541958f90a4a33e6418f905aa453037c87983f7061502260418089005638c4b5651cb8bc60e7ca0f50918f4a62ea5c7c22b2b892e36017868d094615fc2358b8bafae1b7a5bdc141025e17025b2c13716c92dc60189595232a43c25b2c03d04765b425a3c93b244649442cf8860966b05e4590c0432d092c2e2e692b295e7042c1b84a098c4e5df2502c39103424ab2088d091215e0c8c1928fb92e123ad2055c07316ca02ac0888af32c162c2c1ce85e307fa2e3c5048a0503422c840a491dd028a52ec082805f168e00ec30b862f005620dc94c8b7b016a26f459a91f907ba52da590c07316ca044457981a10156057c1ce85e3141228140798b7107ee1ff408592ad222a113c1b88375111e0bfc0308225171a02445908b8b242a0b7c37b8b3522d220bc1ee872b03761a9c7d54b8b8cd21b1c5c1c7ed105d2dc60398b6502222bcc0d080ab073a48a45a3807316ca02ac1fe8b8f02222bcc0d0960b16160fcc9ea89bd23f238445c5861d106e1fd41ce8a09140a223c5c6954117762dc459a9131016a47fa088ce11171601cc5b280ab1412281408c85cd17062d1c1bf91cb01ca52a40af931f2cd22c2c31f83fb30ce063ca709295276617ec31792c502220c245bd919d009200f433a929b111e2e34b5c872915920e6c411844531aa247c590529b815601cc5b283fb30da0a6422851cb815601cc5b28e1117162e0c5a3931f297617fc0af85cd23964a6c1ee948f16694a6e7088b8b0c3a01cc5b280ab07fa2e3c41b929b10a94c7e7088b8b00e62d9405583fd171e0664c0f8b0aa53702ac0398b65297618bc5bd8729171a223c79c51cb9c222e2c882d82b13692e0e0398b6531da4a6c072910512ce22f407f8e1117161ff40398b650726173408c80ab07fa2e3c41b95df1706472c23b8b2116f60e2c3948125171a5114c6e4b83815601cc5b2839307ee52ec227862f111e2e0a94dd10512ce22f44b291f901fe38445c585cd00e62d9405583fd171e048c1c58b21106e187465b91cb00e62d941c980ab24f30fdcb6e51cb80e62d9405583f71c222e2c23b8b7b0e522e34447944ea20b3844c088b8a9c2301cc8f98b6497072dec3948b8c96af1014b434401880a0664225419da25a549a055cb57170638441e9807316ca472c5c7810b0ffa0e4c5048a0507fe0dc4179890b1616067420080ab0325242e41f815707e2242a708caf3220a2e0c3fe807316ca0e4c5ab8a09140a0ffc70881dd06ea043c1b685ad02261f548e78b0b25362e3c0ab9279171538460398b6507fe2bcc3fe83931412281470885df255647cc5858b8b02ae473c5c7927987e2483a8e7c887286138465798b21071601cc5b283ff0726636c04a8e1116e22e343fe807316ca4aac8f98b0b17160fc42a78b8f039e221ca1d856ca20b01cc5b28b8307262d5c44794792d160ffc1738b8f08a6473c57991051642636c04a819907162c2c1f88e10a39f1ff408585e330f24fa41ba837122de371c0f38013238f02440a55105a8f21ff41c986ff24f1129e41f83ef094d2e0e5c19105161601ccc778b64a20b2e0c5a38b5707da055c5ab807316ca472c5c7883f094e0f4c5ab4b8396ae2e0c5859203168d2e0e5a38af302020dfc5ab82f5170652145c74b8382b201cc5b281992676043444394cd1299129e17a84a725ed1e56bdd843088f316549ff407387b22e0c5798795161611e45c78073171618741f594a728522d5c882842f168e042ca17838716412e0e3ca8b0b08f2) (q (ReplayFast.packedGroup 6 0x269a6a9c63f02ca5142697c6390bb6593a531d35f150648fc56586810cde1fb43f38a63306e57dc0d08d5294c748fc56587e70cde1a043f6935f15061ff41c98a631462178cafb810b105e34bc6d8814b2ac22ade11c987494c74d7c541866f0d0248fc3f68acb0fce0e4c22f801701d63a8c75b838b14c6374c55b8467158659a473d80bd231559a69af8a83072648fc56587e70cde1a043f680eb1d460c8c757535fa6be47cc566535fa47e2b2c9af945f14614d7e9af8ad1247e1a0433787ed21c14d7e91f8acb0b8a59a451887e7244e4d7c52880e523c559a656585c528ef03ac080837f28ed3bee77d994ea47f117c7c080290d02679c1848a8323e62b3422f923f152a28c41bf85cd0c5a29ccafc80e52cd22944a97c3fb033254bc90d59e7a3e62b3491f8a9507fa2b4441b861d0baa19f40128677003e1ff4cf28a5130262b3c3be924f146253dcaef80d70e5629c416f969ca49f117c7c0523fa3e62b342ea924f15a25694528923f150660f63fe99e4a47f117c1f7923f1f0228c2927c0290d020e8c18583d3110e60f49278a82b07b221c3408393080660f422659e58c7e044cb2759e38c1618142e053078b964c1a3adc1dd05e11d663ac865f0eb5189e3138652ad1b1cecb4659e1922223a2cefd18924bd67762ed88851051676e157844cb3b309fc56d5027846a5aa2811c50308f91d76386875c9d17409c819830f064a408cb818e8ab0071874c0159d781ca516e080945aa94b1f9ca5259d5aeee16549a959d3a4b2624c8b959d18b9a539ace7c74f168d246697b89bf12060fbc48c523fa5ee26fc48189198fea48fa3cbc9190f2d625635c9894b39b452c8a8808cb39707d4814537f9aaa4dface4c61509f64df2c0dc7fd072e606ace3c7fd0dfe0e5c418464d9112193291fc10105ea48face2c197261d670e3fc93fca7f30e449fc521da6924872c29c62f30a567062cb91f6b37f220cb99581b8bb62234c0d52ffa7be4bfacd8d9b12b3d114e1c98452b37b17548b95539aa723c5acddd1f3165966e62a08729106e32043a78b47135525664ac94c6aefb041cbbe59b38c461ca426c874f168e66ca9d2d3a5165d66d606a962ca74b4e948f999b4b36f0a9c152986cb36b176431486550a7658aca438e1d16622ccc59699b527462ca44428b2d1d522ceacdac4d90c461ca43148afd30ae2cec8ec99b3926613da95fd2bf10c966c68ca955ea74b4e9459c538582261ff49c2533387124ccacd7c41b2d8566b62338b30b0d75474a5552b1803a008c06b931e931b2634c35407f8b8e119c29e848700fd12e689b92812c261a8c02592b10972158c38259ab9662152459759a9898e15bacd3c7f730f124060818900b34b0fe42294ee79dce083c76154238ff61b9441851358ff61fdca11510b8b7e442c04588332269508e3e694230f95668e31d85c0a21b23fc886527b9e2649ec78f59a186160dc2ccfc6a1287166761bf8f12b08f00ccc23599b803e00a408b964ea96b1f9c075939706fe52d2cccc5d510613f6e3fc85df19ea20c27e8cfdb04163f42ccbce731bdd50e63fc98df287221eaccac7f93176558a8e7c7f9239d664e2bd85750c1a2532cc8c419080e0e82cc7c03d01f5663609b883309a1662e0cc8450b3130664202929c92030bd40ab83d31201661e09d812b0b81532e0c981910b7e184ca65598585ce533ac9bc35d06be64da922c3e1248964262e49908b307159489b5981a50a5272cbfc69f0f361d02cbec05922b2030c45a88dcaf971c443d087429d8b1c94be58ec5329d65ee28192b0b07b5b0c402983ca2d71a8c9da4ec5a2d63b1413a8269130e3cb2cbcc11b005e01eacbbc5c106be5c4acbac6b932e9650635b86dd328225eacbac6dd2ad645628bdc04722f64df2cb9c26932d165c64af8756b2df204ca1d596b8bae4972396c2050e5955b601d80a32c7e0a9ccae952d017d45ae762826f04ea5f2c392994f1e0a45ac0f882310466086c6e88f311dc21cb635c84a300661a54c4781ab0e5a55b28b5c7252f96071cca74ef184d245a2762d7cb04d23b14cb58ef11de6011413d916b1ddd65aebe58ec532a265ac779596d84d2261acb5c3271df965a6352918cb2cf09a4cb2c03f22d1658e1349536b2c307e4ca5595f80be04c4046595d8546630acadc8130b8155be0fc86b900b255ba240c481047e1304b178094b2b312ec23e808eb2af1ae402c91a0b2ab089c95259538d7201548d0595184d2463aca7cec51dae09d4766594d8afe3d2277dcefb2f9709f4be54efb9df609c4799586192fa2604c3088ab00f5652e35c91a095b700fc56d59498082504aca3c5bb1051651641487fd0fee0c22ca1c6df29b201eaca0c8e103552e2e35c8b8ab27f5f5c370593d8cf61d1ac43d93d2ecf64fcbb3826d310d64fec9e8eef1d8a09dc779593da93e64e6c9c993d1df609b4799593d84f609bc779593b8fb20c2ac9cceef1e1a09d4782593783ce61aab31d663215d64d62ea9264b26720ec1e799318b925ca2bfac10b2fe964261f1815732114d261f5886688fb592c23e459b83464d221e0c59b0b320f022cec9bd118620fc2ce91f6a83f177c3fe8397283d64be34e846b282f505c0e052d987d6219c96c592d8b2a0492c95c5d3012964a601d808ea7d74faca4d5927a6aa1702c92c3eb27be0f3c97f592381ea) (ReplayFast.packedGroup 6 0x58e2143c9c90ea2272c513839d074600a43408339061a0a1c55b82f514590a1e33e86771392162c3a889cb144e43843be81a1073a0e8c014868106720c342f1866f27920bd451682e9050d28b68308a2d1f1e4942143c01f004a035c00b86810cde462c6fd822111f20b042b6828714ca2ad450a8e8b20f61e1483c4a2da0c20c9c9284a2788be3e04340866f0fd9287e40a98a69397007c01289c931de035c0d0867d25da19dc3a889cb0efa0e7419c83a3143e112c16f82e304ce07bc1634a1f939263bc4eb89c907be4bb43a8845f1f02162c0ab833905f22a324e5c45f1f020e74340866f111e1fb441549c982d627ca3a8c16b0ea227ca4dcc54716e923e604587032c211d461d1875111f2279a47ec88731bd23e61ce86810052042c3fe99a08ea30ffc4f34617854a21ea2cec4052a7d162e0b58457a3e627ca0b5c16b13a2115c2c586392bee279a2c5c4570c2e16740ab83e308be3e042c58e1088af115c507461788ae185c50746938fce480230bc3a30bb618fc2bb862902b263f444290e28b3f0e04168842c8b3b158c22b8a5902d6287c2548a5d003e009400b80290c7257dc52283e108420e8c33e86770b3663dc29d8a610efa107c3a78f3e8b171884a5b44a9911a365a22bc45710760f3c30e89d707c6055c4d1858b085e165cbbb896312ca241c254458b8c3a0f3c41d83e302ae47448fb88c3121212a68fc83af062a491a22bc16b0ac6115c1e0863f0c3a12a4513811326be28cc2c5896523f2298c2ce8a36895318741e087f9095228cc2c5896523f216745288a368b3b5f947838a23017a28ba2c5c0dd288228b429d854728ea28da254c45f0baa29cc31687dd0b160394923897711fa26da22bc16b0746158c33e868110761874425845714760f940ac98850c5a18bc5198a2f0b8a14fc26c96b3292626e44b18a270b3e105c49d8acc88af187441d863f0bc6041cb27845712c6259491191f915524bdc927943d15b1115e880863f2bee117c7c08a851d522b621e0c1072c3d0dbe2b2947482d723e42b186170d260f940b5836f02ae483c541436f86de0e341bc883b079e482c4e583e508ae272452c8a3f0b9a5ddc959920512c6259c4b785a10fe61fc43ee9223125e22f448e8dd310ca2ae42188a4d0ea2297416484a903ba1bfcbe4436f87ca0f3c41d965b085e483452c891b0b2a60aa0b5c577074623e431c85630c52438c0a886170d2620ec319816b09b2188c4eb83e50b3a0f044aa416b8aee0e8c47c86390ac618a487185db0c2e1a4c1e7845f0cfa19dcc998ca1149e2954479858b0efa29740b5836e9397005c0148025003e2a5452287ef259923ce2ed888d252d1a4e6508a608c2f23e450d856311f21a041d1867d1096621431686290c5e0f3c41d845f07ca185c5698ac724162a24c1e85df1576119c20b90a28c2f0f9434083a30cfa212cc42862d0c5258743178617079e20ec22b97772eca4acc902896312ca25bc3f987f1244647e448e88651572215421784310ea21a4c1c68acf139629fc4bc946111e60b5a567c96f123a10bc1c6896f123a10bc1bc938513b52b3628c8113272912a62438543260e0494254868f071a4db2565c101280a4bda561c39727092ae641f874f10c92a3656f8ad9287e2a32554c7ef0ffa2a341f2886291f332843fc88f908be2aa452c8d2f0c52615c07e988114aa05c4ab24aa99076117c2e6861d2eee25948fc92470fba29cc5388a54952b046400b8029004a007c08b8d2f152a2914bb28a58952b0f3c1f1815725aa483c1c18a889507328452c4a6588be118c317851094c71fe452848f98ac664cc47c4a519106494a518c5db110a63f247cca3131fe28c447c8ad32c3a1fe4bb29777150a258c08999e5237a106c49d85df0c265b0c55c81950e96150c9a54a3191f21fe4441888515aa2b4cb0e83cf2eca5ddc542896f33ca2474412938514ca26c61c6976891f3175451889b1110a1fe42ea99e50c7a593c07e845f08c615dc07288f8936318f43fc85d52c9e03f4cf28a3101ca175422f84630aee63f447cc15914e618b430a87dd106a23e454485cd07124a1cbbb48f9879e0e0c1f091f505ea23dc47c8907136248441d74a3188be57ea2b1cea30ac62b4456688850c72176c3fc923f152a28c45318aa931fa3284528456394c62aa47518a31106e158c5658a718b920f64b944563906e2b345318aa908be118c31296130fba0f64541885310a2188c3928ac30a2202f42b18a712f162b3a541cacd0ba23a8c5188a63155226ac4db9223123a487c54187fd33ca6154528535f8baa1ff4b274acda6be2b445318aa91d4628c456685cd2eee258c911921f150625bc48e89650dc64e5cc2a8acb14a21754c1e535f959a59a47518a3114a203fc9af8a95108a18f45318aa902be51443169881159559a6566935f152a21143fc8d53271e105493488830e962b3c7518a310b9a298c55486170c8e25a44cd8e490c5e29c4561854d2aa94d7e3fc8ea31462298c55485cd26be294441d83cf2eca2a0ccf285d52e522b2a9afcea31462298c6508aa8a47f46fc9c7999a9d6f057c20f4ea39d462a0c75b8ad114c63aa45544ea39d462b3431c95f69d6f3a8cc7b8acc9d47117c7c08acb14c62aa42bb84610bc63a8c568961f289e041c541983114a13a8e22f8f811596298c5548db1906e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc4a054938dfe2c7aa43c6bb2b0e5f043ab547580b21454a1fd58711ba22d4062543da30e5eb492e54218d6e00c410884a529ea43c29d8c5c92761506e1ec9204a827171c1ec9796a80b15d4b4f52958306258a8e6c5e1011647f243bc5bb10ee14c2295c63b0b5e14ac30a50eba13242f419390eaa0c310cc8e6886492eb25d473d95611cea0cac7574a2d945a49448304a2da52a28b273dc9752ac20c8c1938e7aa7b3074c8cc8584876f0ee41db4941a686127c8b889410aa14f2624e8f5ea78f18a4a4353bb82ca50829cac7b32d814e3e59c872916614e163d694d6a7070faca53536d8b7e635288dc41522354d7e019988e9ebf00e47af407f8c3e01fa9aec40929954d2e01c992ea6871a54c6b5341911e580a2c5c61b0b1547d62bd91f4a1c71a74871531f84de6362985c7f933b94c1e388997ea5e32214bd552ed8482630296ec03f30e1409e01f9026a52f0a2caff5287852254d2059c0b32e8544ee315913aa4ff4c2c039524f80e64b7291fd31f2fb517c630385f0a443102cb3e45918c561642907c63b2fc543f608190fca29f05a48a751f58b66591a8ecc61f26b946be310943ca25f172cbe151178b9a4baa887c62524fd326e1f58c9aa1c700e423650e1848a04f412350dd87fe56da851c6690cea1fec37699990fd941ee2b0888f244141e60d0839108953f560f483749fa32064b174f8f908e4f627b3c11b00f53726317862d1b913d7e34e94e303813cfe00280032bba43c2751c04709061434a8394129d171a5c8784e799d1639e4c3781fb04063e1a745ce8b1fa2081c1078fd49d173d847af82151ecd39e60f981f9339538a633598690c29384629f8b869aa719ec33587ec9a6354c457a4ad58d2e557a551c2d5235e460a435d10f0b7e49a2349c77b2d71164e20e877b01aa4eecb5c886b286d158e2a38593307d05ae2bb90e280e705ac03989d686df0f64711416b86de05ac4f9436fa3e62b520b5c16b13da0dbc5518a1a86df05ac4f6856315aa1a4c1f586392bee005c00f8a1513a222341b7981b011e27e44ed8075081638a22b1cad50d2618e4afb856313a2476448998548d271a4c4f34aa3a6262b52349cad500e605ac3498d3115460f9c31c8577243e270c8e9862921c605449a14d318bb618e43fc88851b2e666a349cad526263aa450d44578c420f64349407380e6283c0cd84570bb660f40b5856313da279cc868a1b1a624eb450a4d31a43e27044cd874f1a6227f431480bd0caa277c29d95549a631ca431187f5106e24e222bc45715a92d5e2ed990495ab01cc507451b8182146c73c4677842a083c6ef407380e619da569c7f91106618a568c2e12d392ad630d84d92a862d1c43089630b2a191252ac5df09a119de0b589fd13da295450a8ab5111e19dc1fd82e7331519de4fe85630a7e186c69889fd14aa285455a85630a7e05ac4f683fd1436275c447861b0cee1d2c56889e70fea0fcc9a185f5288621a41ce89c313a2496c9a04ad18a7e51e49e389f88cef0b9c0b589ed07f2007c01280d7058a223c33b801f2886604c1cd81ee956b158c29f816b13da009400f89f3156a275c06b97f312c625948fc8ad10bea5d344ef8e4d05c2286c95b93492f7a279a568d239262a286a55ac16b13da158c5428a1b13e614fc30d864912c6488c55a8ac79b6202aa55ac5d5307a487c4f34a558ac627f429f816b13da190422f867d0cde1dfc2b5873f0e5243741e08a1b07fa21144f98a5501563d3455a862d1aa52ad67c081a694ab117c230944108ce25a44fc899b0bbe132c36a87030f320b444ed43c18c36571a039c073158e158c52a89d7156a279c1e08ad0956b27cc4eb857708c21ff42058ab50bc657dc1cc97f5289e276c50d83eb070e36ba55ac9f30c3a275c4e894f712de247455a931530aa286a55ac61d13a253dc4b18a1523b22b4252ac07313ae2b1c2b1867d0cee0ff450d83c113ce0e4c52a877d142a1d3c23b89991e6a0f744ef4a55911e510a1e0c61d08be0fcc94c89c324b6608406e89d113f22ad47c08a55288202aa039cac708be0f044e885cd00e627ccbbb89650dc64e5c05585d50c564974546983d293254ba039c3c113a21734bbb896312ca488c371807313ce487c568ca83143501ce31f811326be4e5c03943c18c7e0f04b0595f7143627cc75489e6959f223c5ab4aa98fea2aa2566c2e7111e6692563c16b13d92aee3a787f510c12ad62b0947495531d3c9c14a958dae4bc2546c62b2bf12a163fc8883271d2a0e422863d08c615dc0af941a94ff0b2c2194a658afe3ab2530c40508a129760cc8b5694ab151c50a4a518ba6546a527c5e1289d256641f83e50e9e4afa319c83b0c6613644ac4a4d822662d251fd00f207a09bc8654a3baaca52b4b094a37883662f24e4d2ab1695162e2e2912e850f1d3c855416b939205ac143858b13a2283c50d85cd0c7a1fe451b83790726279c51d89d73336055c1f685d5222e02aa51dc88708120664c6f99b708a128de4e4816b1436162c14389d10ac60c344ef8a0f0b9a5a2c50a8a338a8e0bec4b291f92fc90c36443830c945f462c77d475187a6531a0b5c16b0ea227ca4e5c9632d651d464e58751144f279c95589d68ea324643a849cb8ea2162c50783f131d91d4614389d0861b101cb3c42e98ff2221ca5f4287939206841ce8287111e) (q (ReplayFast.packedGroup 6 0x4082742ce89061e3a123edc68310021f6c015430186020dda3edc3010fb5594e33a88072ca5437686e8372acfb0b9c229c3ff08a559a601f96b0ac9f029caf45647a7c61352b1cc54b08ce13d2b0fc03f2bae52ac4155611807e087c8b4527bb0d649728d0c7fd25c20dd27a2d8ad234239f2792c7fd06e93c6e17a90769dcf3d447a2849d1e993b260af83c490071ddc40198409ccb39947738ede9ccb399479281f51da939960fc82031d95398ea998d9701f539861938e611db6371c9464e61ac220c9e7318e651e2a398419183271d925eb478d4e6586220c5418783131e6e3b34bd68e649cc73c7c789927b06320c6c73197ad1e5139867898f15064a3982b0ec6710d061fb28cdcb250e522c7263ec3bf23360f1263acc750e5231f28ccd4972332226a79fcf3f31294a3672c8f1f1d9a0ca47324e599cb23b2c1978e629cb30c8c1928e589db74a3476d8331064e3b2a76dcf2906463b6ab0dcb250a9a2c72b08d6051cda45bc00996a8ac0b0124b81866d1bf5580e8418fa52c060cac19490ad1b8e3a9ab01d0831f4a0c4483255fb8ff221ea32cc6290cb157d608497eea05318ac2ea925c9f3b3e7410682131f0d3e7681482091f3957762ed8654a7eb1874783854d27e9571e1f794e68b1f11fc2c755ad820e065c0a343c9908a0f22ad4c4311226246cabcd22324b66752ab0c311062a3f32aaac15707c6268c21753278bbe1fe44419326aa7f044c20b93e485df223ca0a82ef226a20c29ddc415277554063c095ac92e31e044b854ff91021eac43d46d180ee1b44acf54f98d2208448785485b0d220a2266c5df0999509603994f90ef9504e02a81ab094a00bc46a53f384de469c98f53bd9082210c92594fea74b586c834536f8d7238aa9b5d0af20de0eac80751a19f460c4c7cb419d8a9a0674a634def8d721a448d04ca9af5a32a20cfc19f1bdd4d6e0f28374a60b4c1451652758baa49d43f58828a60b04d474c4d8b86fe362a1c7c38f28494c060ab979aa25b44b44274de58b5a379497052758d461a8492e51f5802602428b6c3e1215d3d9e3458709277a1b6a790c7f90bb650046f2c6a11061364e1898eb0833f067c7f0410f8d0e07a40874d91a49a2064b614d8f8b920cda6c4c82f156e25d267dc2b91fc932a647186af30ed320e02481cc93bf1aaca80419f84223d8a0c7c57b2be9021ec7b8b3b031e1f742f1885919062c4c1cf81a30952166c6cb93a50a7627744ef819f1652363c9f98149028a0414043936f31664e3c598935b0155067e0cf91dc992f4f544e2891d1951320e254842103e20bc4093818f1906068c6cb93a5102a325ca428b4a992f068c9d284971b2e206440a91dd222a0bdcad481e71aad320e21081f1024e0e041f4930527a9063e0c798f72c5e362459d49bba6024f520c7c18f0c72178c4dd81a331ee166c07993a5092e320c08587fd073244544178cfb1bca63848fa4c89ac0a4d4a0c7cc89031e26ee59481a323b9063e644818f15fa0f9c1cf93f3250250044ee8b3b13be02ac9ea81a30b3626fc92093a5028a14ec49781050b8e021c4dd936f335932260d1839f2802322407a8ea9192e0dec3f38f289b1f2cec07a8d8988ae02aa644d3a5033e320e0728c85106e03d4a098c82833f0e7c08587fd03ba5fd41b980df222a1ff41cf86390bc617c43148f210b35063e1cf94011b12041c0cf8ac332420204083924124ea05640c6818f0576033406a807324b2322453491fe99130f641bd8d8d1912422c645874f191936361bd83cf1b170bd482d4d89911a50526c2c41127c911e641f83e5085e483423c891a9b071f1c44a4d81827a02526bec4bb26d535d60ff95789aaf091473c8b129a5b1c449b44d298aea16bc2d297cd08f601042694d258d6e1a3410a8e2497db15e42ba9626976700fc11a9888971b249c4c589812aa61b72551d7d70db90d866c2860d0c1615e42bd8bb3078a0f1c184833906c20d446ba8b8d1afa360c21481fb1b26355ca4f8d8d04f62fb455b8d8b0f1e1ae45514bed9b26355c0228d830aea15ec5f680fb064a34b25f6c5b30b4a052c0b8814c976715e42bd830b1b0236146c98d570aea011418783191766360c5f68d2c97e308dc0e64bed873e03ea5d9cd931aae0c6418d8d2d2f5a36425c6cd931aae0a2c6c98d57171a0bdca9f8d251b26355c5c694ad1a5a00bc0f8821b045e08cc6ba8d831b16015435c8bb31b12128c7b388a511c2076419c833d234636025d9cd93130e355a5c6d53f1b26355c6c88b8d176607c410d822f046635d46c18d8b0d1a5b9c6c586b91a4a01546c4803309461b7c4bd898111c222ac0ec837f00f52ece6c997b91aad2e366c98d57171a45b46c14b8daa7e3494696802f1b26355c2ba85b30b4a0de408d814b176607c410d82331aea362c02a86b90d1a2e346c49185092e650a5d9d53f1a4a046c6c98d570362182c30485750b5e16c48b38d890afe2ecc10082191aea362c352829f0d8e0a84b268d291b1e14e45f98bf10e9e2fb2aa1c6af105d54fe6c98d572a6e364c1458d56aa5f1ed439f550780825f32a7ac69103f21ae436e4d298f661e9c69454e38f4a535a6c9cd9306623612a5fc137331d4d7e251935e9b273644a5f8d831032364aa65d5530db552fe1918d84a96f52dc6b582751aad52de13e82711b19529e2d296be9283) (ReplayFast.packedGroup 6 0x6676176888f089963fe2ca98ff135525261768948b32b2adc7115993887610fc812535b900e4d6ab4cd11d2d315c9617097249b0b05946c2598d8e1a0154cbec6bb03ae5f043aa542784d209aca138ecc9dbf3b7c0fb8ecab2f74fbc86f4ff383c23fcaa44d48907892ad629f8ab4a047011c81159418c4666e2480c3ed12014a8e44192a2af2f5e5c79558c18d761d5a5b8c1f716e117c630485f0827304dc09c550b9ef2542abbcc8492ef11f963fe87e4aa031a2ca80494180662502ad5c7872b5517ee2fd9992a6db16cc9b65891840a62429dec461277953e601894f89a5b1e746964de58b7e3792790c8851e414d0e01993428ecb011ccbd475f8eca1d7c3b580730d0d0226bd78088b04b18ecc125861816a1d123b0c4dd0ec15f86c6097e0aef700d4c3056dd840a650209dc13b33194b9e4419994920320ec48052a39ef25b728dbc88325cd16e62dc92a28be317f48db4139827217c2b42c09b32f955be348956e9af306d4b4249718d6e25c25ecd1411af25dea5d4cbd907c62ea2c0ec2e12d2d5f5628a94869c5b261c51d4ab99c5a073a0a7c14f15715cae402869281df03bc0b354678a4e17029dec66f0d02519a99bc46108c65caa95dd3bd257547c61f1926a8b1f16342c7511789620242391c389222d09863fe97d50baa3e3c41793370dca1e8c3d791410d0e0984391981d0bfa47c493257d58baa1facbea57a384b25e8a0aac0ff02a9666620f8c13215d5fee17997fab31f1fa43f5924b3081662e4419884b30b15d4ce6540fa29602322c4c7f90d25157e2ed91210abe11bc2c487e9102a503c315597fa4162d22ca7d25924de492a9b3c76b2bdd18ae2ba913b0c5645049b357cfa59221248a092832f9d5ab63fe85d5072e5ab2ca3c83724194b961c4920da41a10bc2d0859525c95c7e1c6971eb28715d4bd091b2870b15241c259338a6601cac97c6e50f953ef603a8fbcb24309cc8655905a3121d02c7fd22326a5638615790a8aa531784a9452ff87d64bfac5cd68d133d15762ae98b8b1b71fec3fb968cae9b0fa41f58c1aa21716ec37f974d221563661bd838718b5519e743846328ce01ca03ec6e129b201f287dc5ad0b7e20a2789c6fd0bbe43ea780cf011e252bce3fe8af2af8f0f94be350eb870643aac6bc7fd2fe952360b28411291963563518704b18306cc0d8824286e31ff408583992d0e0dc2bd1d7a32d2d4c46243853d2621591e8578427211d53fe4028845081e53fa96dd2db1e21064e20e819329be01ccb234193883a1a4c06a85bf03254dde93484150b7e4dda4cec39900e6178c44187f90c7a1bf440e899d25ce15e4a088304b17b13ec2828614b16704f479c58adaac20a4aa08c01b020a5042c4ac8d90525623e1bd8bcca3f747ecbbb524b8ef601cc9255889a4e24f6ac16d1ab1695443682d8fd9068a420a7e9d025205e0cfc7e9497785a22c8a47bc0e530590cde17a8977066e23dc2cb85952219621631e92f5309657dc20c999f2f654ee615b93daa37b46f430993b8b0eb5e5496897c6b0e31b2c36685c1104a0dd2328c7c70ca21f1295fc83f257d53562a094d4952b26ac6404931952a01d4451c8a3126161be39493aab06f04240a6490d921a531a8ddc9ab237560c63fc982baa8e57b2bf7c54d2fe55f963078611078551962a69464afc720ac3fb87ecafb70e4cb0657c98d8220c2bcbc4412f2d5f0e8478eb11b260cb48b790ceaf7b0f94bddc3cf25515ece1cc87fd30f15eae4388f3495b32b6456b802aaf37111c7955797889240babb4c7352f655d362b0808b31b5550e3529542ae5b1d2cb4b572b8a7201cab94c5612e555c9639e87c4ae071fe444054e581aa0b0a978d03d088e3c12875c3e90b9a10bc978920aa133223ccc24ebba1d642f484c8323064a3f04bd68ebaa5e3179cbdd434fa6ca0d3c06081d105790bbe37f82eea55f066c978495d832e3ce23f2c10b073241123f0c9632eed05561c491d082a703fc1f5883730aa1f843f283891226245448b920d23a2455c9a491f9117a16543f9815302aa603c64092af25d61c24028802f12b94aa62e6977712de247495453af81660eda9d5c8370fea040c1f99217137a26fc8fc8903109e215465b94e48bd74eac2f593aeadd71d3c41b86230e5213645a3893313565cb255cc3f115712a562e78075152950f6a8e943d2d5259caa0bd41721c538be0da81b71c5d5a961848e98aac301140e65451836e06c474c522f83f23f62850ce231f6208448625081a1020e241bd8baaa10331541bf8baea0c717349174f9780e618eca284e9ba142418c7cb832b2101364e74d830f1b253a6e83783251d353c7676e8f1d31264964a6dcf5b066a39ba850d5611f460c7c85054b380aa1ae4a6d54919c6a0b627f9ce87057d2f065e08fa31f1a084c6f54bc1978238641038e08978308345e04ff18cb619743ab4f89ad4a3e24b92903c9f1352441368f8c9ef31184231853100e53db67f88ff31eda09b413d8f789edb3e2413a8f6c9fe73fc4a59827d1fe55b9e11b9180ad875bc460d8c2907de3142b5fc2f533395ae60538266ad6716a4ca34d879b0e1f12b4fc0a731c55a7674387c49fdf3fbc7cc8ffd04d640927f7d69d1fde09dc7b7569d84e209b47be50218f921b043e64e878ede01cc6bc4e85a0423a147435021add63a1674283250626))) (q (ReplayFast.packedGroup 6 0x14f45b94c258e1a22cc458889d232e55fc12a81f1184709a41784be9b14a4312229c28308a62d1e0cd8f388a97340c683854b1a1d114e3268453050523062a58b7c88a7162422980d52efa62dc4608a9f95ea2d645c9883f32fd230606a977d316e1d566648ca717ba246467e464d972215ac85e892d16f9114e0cc8f3885070a0c229864c8ca30e0cb2d464d918218a46cb92090ca219343aa8b47303602547118633215e2a7c6508bd796a201d458b4a9f95d22be45718a9f25fd2d1e31492091b2e606c5a38aea8eab18a49048d97303602547118ae1160a01d457d46518c9a66645f48bd68c9b230431492091b2e3ce43bf88590c9a1db403990cd0bb6637c1ef8c23184a1d5495898bb323a4f7432887dd06f21c94b32842e984b308c3b698df07be433442c877f15d62d1c0f886ff218a4c2c35b8f670fba2d3caed973b1185308e3b698df07be176c3268b03160201cc3b689d3160e188cc5d991d27ba1f741bc9746968f0254ccf8e22953f1ff454f908f2456084c0fd820725b92306c2485e3161a23045a397b3338e308c5918399070e423a611c7dd19da332467e93df1356188c8e448c1b0926214611984916b247ac460920318b523065a4838111811d561ef82c905460a5c14e84311caa403c7f2891300b2026c38686bb22ae1d544c98991113a465c0ed93c504ad308ec2498851992480c6534b47b3322fa46194a9f86b2308c7f24453984a0a0c22982e71e72068481691f32de24fe45a38a9f05f22d22275c20b1f61114e8f98c2918a20b9c22981a1174e30b422683ff09d530b61c996a107de306a229c45308aa306c1ce8919174d3096b458282984707fc0f981fd218a66547d84c0196e601d45914be9883e56748574be182ae47c25ebcc37083e305460f90ae97530e248474b4797aa0dfc64f4a9f97ee0dfc65f44eb9232306a1d6c2a11fc90a0e1d682831b2e2df45c887292196178cc1843ad8506365ccee8b9085073ce414183ad034a2c32141c3ad050613ac79c4a958e8a324486544eb834a2e445ac8dbb16fa188c39494c7219626ac31b87f92bda551c354989b216a13ac85e474d9e0e51cc92b43ad850661243a68a95161e2c1c1d69848952b2a543148b4707be0f8c54f8bd7153a03fc3fc885725760de493a894719bd2d1e5ad90af24062d1a54ac3ad15292d1e20c8b4a952b2a541f18b52952b42bc5a98aef25aa0e0c20c8b428e9b61245b083ad16d117c68a9856921790eb639490cb0ff2176cc154283b3d6672c1418f3886cb0f945804283850640f41d690cb06ca17c45d14365875a42bc20f874d168e2c3c54a8d1717f23394aed83650c465e7a54ad0cb0c5236f46e08ba9152a2f5c39385db0ffa26acaa391572e1646ca5d4cbe91942335a5a3ccef19fe332c54a8c348e9b0eb486582830be240f2393c62319010eb61d68c2317450eb6141903d215e107c1d68b0f16d21c9c68b8bf919ca4b54aed83791186176c3fe882d23f21f74ba5472796b6242c9ef82f3122610bc0b88d92875b107c19c8785219a0aec15b82b11caa3f948078059263e239444e81d303b60b4435e8b0316d62d3c9668aea85071c9c865874504d21d341418ba3215d0a0e8658283201e1d1413486291b760b743a690af075a025471186338c662d1c58083e516212d1eccf8b9e8c6718ccac18cd307d601d45d44633b33e2f841f88bce875b15645a38b031802188c6128c49185a0eb43194c25b2820f946124c01aba631125a3cc0119b613645a38c2b87d656f25a3c6232e4621544d58637168e3332393c72718562e8c85782970e9a403c13499a504e60bc47d8817126e608bc7588e230236423a615c72b0e9a42bc611cc230e522c1a611c729180367b467883e319b11c9e3938ba3215e107c3a68269283e0bc25d1cc0117462e52600cc3518a60f946154ba387d60fc466547278c521564cf787268e9b107c14b82a505460a7419c900f219a39547f295bb23611c9e178826905921ca4393874d184630046208c2f188a2e8c41d874f071a0f94830474d970267b4857841f054a0a8c14e95970672433472a8fe511ca1d34adc5597852e0a8c80795971ca967bea0f841f215e0b74609979b165967b61f583f119854b767118fb125ba3f92cf5d9cb33d3069479c59cbb092672c3a287251e720b7c81e85f133d167765ac8b93161a67745be45f18e8a36f46e080b502ea05b48d997050d3e185486287890f2643342f890bcb3d3347c6898ce1189e2a5631193df1529672ece590cab3cf0a8494d59e5989e1ca462159cb96fa1ca45c85849834e3ce264cc78f0d16652a648d9cb19321ca464851b58cda46d238fc71f1095331663791df16952d1e6658cc5309215045a359dda98e4f7c4d559d59d8a3ccace6c03b277d672e39587311a256416bd09904b26320dcc9859b983fa3daacb2d96522d201240a259ada19e4674837593d8cda64f2c35c5d7130e61accb54fd5900e3f52cd2c72b0e622fa2cd0cfab062241a2bcdc72b0e6233ba9fcd3f92d435e6c21d96a0a7f33c7c8478441210532961f98ca4a1bb0e7408587fd27f20dc4b4390dd25e953563a794d4b33f2c6403a8b5eb0936124662579baf3642baa44d14129115cb622284431e7117ae2a285cf0fea17aab75c5412dd517ae3a784870bd507460e8972caa271014a6280d52a25) (q (ReplayFast.packedGroup 6 0x1384865879f219a1adc386825311ca25fc71286910d1e3ec48c390b489c329744dd445381960a0c22981a505c6533a229c45309c23ce416e82591b2e18a41d185592196057c6de8dc1231240f4807826903e22a7cb7491b32e6a125c85a81c5218a3ec4c52949501724e44047806111963954c028fe48ab30b7481e900f04d207c42c2917f11d60b4a270cb2d0e8a5e6c86544539e72138481e845308160e5cb23445389c240f45a386290ab242bcb2385f108a6125c52b83a304b229745c24453968e138481e8559215e17c4b238d970c52114c52bc745271e432a2f8c2cf16960f9c58744538be2144c0af83a31b7a370413482591c9229741df88492196114cb748a9f2e6a034c86280b9011e62922acc4e1207a07c431483a31b7a370452b84970ab24ebc8078703218a30043a290cb147e29ba600d00f207a07c431483a304d229bc5c2d0cb153f09a40f8815f1b7a3704b7491b3216a07143538a959f62433c9a581710afe3ac2537c5850f1e23944bf86e094af138481e81f10c5217c428985db14ae1d148658977147e4e3a4bbc2af05623954866878512ed295e1d1825914ae2974865815f1b7a37048d981c50d4e3ec48678171066a3ac252ed00f04d21c942c2829311ca087411b8235113a3f9486281ab1c45295e12c815f074636f46e089bb21964624b9a91b30d4e20aa4ddd08f201e09a4392829302e207148c38eb1137620ac41887f730ed26ee8c390b5006e161447288a903e2088411c8fe51c46015408d807692ef0ac4154895da19a3f94384948689c307c431483a3137613842f8941f1b8236f40af895d0be242bc16e8745219607c438190c512ee433414d9145077e19d4a2949778f021adc5a583e91ecd2576422974489c35ebc16e8745219629bc0af84e103ba2574a1791a12146379490a495d83ba3f9419c823d045e08ec4bb90c51f62388c3968273216a59d480744e185ba1d1486581f10c52176cc3e84e1044608f4117823b1fca43147d88e230d1606ac02a994b11ae1e0446690cd29f20a6cc7444e1af5e42bc16e8745219629bc0af908f09c23954292829f054e60947f290cd108e212419f93d316961e0486244e1a11e5ebc16e815f01821384c12884710924f4c41885bb0a720a6ca2983be89c3144cbd781f10c1e138429197e5078a433414a87091fca521c3c090c504664f4c7d8830312b926ee15182a5053a0a5c72a90cd1fca403c386958701365e4a326c1a5073611521c0c23104662fa2065c38101960a0c0af864d31e6103408992cb25565ebc9de8b671376300452b8a5d207a5d3c59b4a5daf5e0ce41d18dbd1b820a7c14c8fe5201e1ff437e85df10524314baf82f7242a3ec434486a703f2648479f4a57881a5ebc9de92cb04b20efc17e80b927c526ee688840d06721dfc0f881dd1fca26ec52b84970e02431435c918311be2584a7a86dd1f621a3c52cc9872169295e2b38b85217926ee17297af277a523412c9697108e1da4743968d186919361c080cb050629745b38411215e512c5c983e916910e060658283070234443264977847608bc11e82231c463ec48628fe50d221ae45b843818506032c54a864d02be104406a8259222231f2065c2830702032a4a5c389311d1afe2e4933280b71afc02d81d68ebb35d47f2475582a6472496898548703057c6e0897730920e0420597af0732178c97a95f728461bc490a438192ee61243aa8381073e4f9c9f4908f221658ccb8690b50eba0dec65a894b19610e064bb8b0d28962d245c98b671646040c3fa83812cb125dea2583f9215e2c34c098b4907e62e4a3aac15f1b7a3704a2582e7309225dc52b90af2f5e1d5408587e50ffa0e642f192f52bee26ea52bc2e10efe0e8c15182a5052e0a7472a90cd201e3f9404d870d0d76095c47489110eae14545be8b37217a1ee439890ca92ef0b9cc2482e52896057c6de8dc114b2295c6198c51180e25dc205810b0fca1ff41cc85e325ea26ee1e292ef0de245024bbc2c918365d341c089ba92bb0cac18899ac8ebb33b467b846719d5032e1418a951c9a032c81e875d309225745868977215e635c3aa49778506102c81e895d16922d9c1cf837b211d25765c8897716cd1d7606583f9089a0e6c54a97db0c9a0e8c54a82690a2609641fc844d077e114c22881a1207a02e4b688e230eba0ae47f281fd16451d7612c97a30cd25b646fd829288a7403c72a82c3057a026ca4b835311ca239c46788b508a657245c78229043a431471194f91f61114e02780c481972a5472682df3092114c85780cb053e1d743aa810b07323c923aed9e5051e432a065ca9508a639243078259077e42bc16f82dd201e3934326851304d20e8c72a967b0136525c150877911ca239c7f2889d116a01640658755067246640ed86b9218a1d74b1983708ebb042c6de8dc1091217842e090c106ae1a9494d4755ae4233f41f98ca688a72a5416f8259201e1934289826902be0e8c15182a5053a3954866967b1fca026ca4b86bb0e1a183c02c8c2511ca23a471583c70196227448882f303b61d741be90fc85070a0c5a3828308a630bc52e8755082e42bc5b38b5907ca2e4a3aacc2f0506257454f8f3903321d524aec95d0505310613480be98032bd404a8c011c4530de01d96d0986b07141494c2f8506298c2294c2d85661f125c2cb7d170a) (ReplayFast.packedGroup 6 0x144c866870900ae3f941108dfa80af5ed4be098c080a7388c86580cb1f6200c434b8053207a082413c8ad511a2234c455896100ae125cad38e55097a43143c7958d29ea176225ec27904122b5446688ed097a138685e879105ad12f6018827904122b5446888ab092e569c72a88cb22fe19046dd8dbf0a761d9485a8f5f2696186c276944112c6538c86684bd201e564404f940b0b0912f6018827904122b5446888ab092e569c72a88cb11c212bebda846b85563f9202bce230196014c7d8903d0412432c13c8ad511a2249c02b903d04f2082456a88cd11da032c320856f0efe0b5a02bd03d219642f49a190b522d643143e6989880a73ec471190cb095e09cc807805303ee015a029d0cb1f6212bc139900f1c46014c24b8273201e0a6c8668031053239540288079114a2384ac38057852a3f92029d0cb053643343848697006206a43208dbb1b7e138485e96c50ade159c02180470efe1efc2898eb1216a431422c84bd09461adc4bd897d2ef6199c4af892300a6015c3a9833508d61fc441e831d0b8a1f42270c29b09c242d4351c0472d89138632690cd21961e0c29d84ef268631c468289290f8622b4b6286a300863ac2257cfb10d2e388c32084af217a30cc56a84e11196234c3b2804712be258486296c5201e30d424b8c2f219a4e1472a9805075930d685e86410ade159c3bf87ad0a26444c8664c339f62388c6de8dc103e242840fb820d0f7e3f94847856b0ade1b1c413936d0912656a617c7812b151a8e113823d1fca423c02a997889c342d485e86411c461a5c0e088d312c212f42b7849709c2574225ec77f0f7e1eb486290cd0946562a257cfb11c46370429d8c33216a011c35181f1214207dc106916b097a12bc7f2908f2c821b1c9b6881322c11a8e34b8e2300622b5446888d31156258461a86a3218a12943c698910dba3f9435b8c2e986b388c9da849700f21386028805509c130ce7d886971c46127c27793431ebe249c0fb898b1fca631c617c2a12199309601f985a95b71aac1468ada980f1e7ca6b4c01a70a0a8472a8fe503f2601446581c0970b0acc8664b47ab22403a54fc29f1ca92a5613496b094df12742344a5d807e0174a8f82390121295e1558e548ebb1d742a6967092ef0a9c72a489f85ca2c6a44dc2690e891d765bf854f16d9156685e90cb0f9a13bc2ac46f58d524ed2326c4a5093e43142acd16b216913ae3a187171f11138672a829f1fc9114e40998d08507125c11f8225097643147f290bd0f1a53d2128c33f1135032e0658d970c520a0c22984e10efe482404a8e2304a2156481e86f5162619349438f891b2e025471186f52c62010c023910f216a13acc6e46f58412084c10b8fb1211e5b9c862464da19640f41d18b1314ba25da2acc5590f7261f22acc2511b2e18a490480951c460e8c86585590c9a3f9414f829d05420a5472a90cd201e014404d8709035a095c47388e911421bd48b39867216a28ec86784590066637444f857f01b2011407d8eb08deb1dfc7d890a10d2e09cc3df916b0e6642f427790b48c9b07dc1028fb1252e43122accb130ab2403c1398fb12302459c86298a50e6231c22acc77f052a0a6414d8fe51caa433435d87092b0e521c46f851512c242f43df90c50d161b6a128cd970c52482404a8e2307460b8412c903d201e15641288209250e3ec2128c2690efe4694470917f292e09441298e55000a197c38681d70bb333ec8664559a01e40f41348d970c52482404a8e230efe0e8c865858522fe23ac32682d689d72c742338b1a89c31384cf482f1024e40f2270c62902be36f46e084e1207a15648c485d9092e4f1cb9a91b30dea431435584ea8deb09a40af8dbd1b825ba48d990b50d4e1aac54a45d98ab240f46cb80951c46176410481fd042e3ec47f290c50d564a922ecc5591b2e0254314815f1b7a37048c497352dd246cc86290b50d4e6294867961318e615fc75881711e71156681e8259201e09a46cb86290746432c14985850172239444e85590bb2194c8cd86f51c465b4404684c71caa01843ae90c48deb096481e864d842e62b486245599b2e0254711919b03fa085c7f290c50d8e4c5a270c25907460b7c147900f04d2365c6de8dc12196161447288cf09c217649e3828b1f6202e40b88eb1006a0cd47458329314e433c847881d074242841ab940e89c309a404a8e2305163ec456a90a103ee08347f2908f103a0e841a9928a88a7032c314828302be36f46e0845305ca19342708559165a1bd451f8f892312295a37ac2e5207a19345968a5d219618a413292091b2e4dcc3a39631008e1bd486298a516bd297613c8fb1008a58c22acc2830196114c27082e5207a2d1c0f8862902be0e8c6de8dc10ab2462452e900f0e8e1bd435486ab28c642d47d88f89292a232c8bf949704a2395404c940c94bb18a40af8dbd1b82462452b862902be36f46e0918905ca1d1c37a86a728c602cc30a83bd2515295e35587468ab3032c141845305ca40f431492090efe07c41d190cb12ee1564b238a571f62461c11a821d046e42d47118fe5218a1a54ca94a57874607c43bf82e512ee432c81e82792c6200b474589bb919a56624bbd0cb207a403c51f91a70b0917c60518e548ab336f46e093af0a2625da270cf3904b2403c13482e5207a18a490481f10746176cc3e86ff218a)))) (q (q (ReplayFast.packedGroup 6 0x1864a20917f12ca095449a870f09ed130e24690c50d22082c26184970976563485a897d119a5252261c48d218a1e2410585673292144c85a91132eea5252246c7b1335101ee03d828f091a011494392970d5607c410d90c52f96433425790bd0f0e43347f280452eba02fc80780a30e1a12cebea8e54895f0a3c3dc9861017d123625790c52142123485e8e2300f60a3c6de8dc10966133c02386a91b924df438987468967129444f875c895f4e5403d448d80f61ee4b60407ba93e01ea0d6c0330d1e024ead394d92b1901ee711903d1f6208240188dbd1b8201ec85e8093218a1e4c252869129663f940d981ad099e117c02384830d523a8c316848b0912123489991890d0e1d1c05a916322ea1f4ca6041ada18a388c85e84a50eba2db43e5853f0ede2dba049d03d1f621a7c04981ad0d3e12bcaa590bd095e1a7c6de8dc1219a1e2c27693f70bfa18448d944af892e0824018877f0f361c048668b130512403ca4182d7000a55c2049c69f207a42f47d8875d22d619343cd90b5219a024c0d6c26922be3e22049c69d0412557cae88b2f11960014144917f168d01ee711903d1f62190403d90c50126125c0d694f904d23e24c4f96af3142029c38b96f30026010c0af8eb1314e0ca419a908f219e467435387d506a60d5c3a1921505073a1cb4741ad8d22082401888d111a622ac4b095a72b1a395460390cc81273ec43488e23207a0824018856f0f3e433437a90b5314a56344bd897d1302238446688ab0382569c7c484af1ca901ee7d8903d0d3e1ec403d826909d501ee3b290b50d3a19043d8856f092e14ec10480310e4a557c9a58f5f1196234430c944111c245fc45589652b4e24d472a84f7180e136c86695912f6a11ac80740538196014c03d970f0076432c6de8dc11f6206b40f88093218a083c0fc908f1fca657ca2a8061026e050cb898353314d024e3208fb1012642f40f8803b2d8a403c13986970e1636f484b90b5007213bc1418497099211a4493898b318e1ccc866854733ce2de4caf881326410a0e84b90b509de00ecb62900f0e161d74b1f877f0f4e395439995af2199024e0f8803b1b7a370404990c5041e07e48478fe532be5154030814301225c4c25a81d986be17020d6d0cb00765b1480782730c82156485e84b3218a06b40ec8b1305c2586a0ecc559217a00ecb62900f04e6125c30d90b50e1608ec11282830116423c7f2897b12fa1ae447088cd09863a2c698800106fe07620d6d0c5217a432c01d96c5201e1c2ccd5875d05d61f0cb1f82a1035a3952259d097216a186c24b84b28ab300ecb62900f04e61a5c3858093218a156424b84bb216a30040e090cd11a6258461745598126431401d96c5201e15bc3d690cd0d6e130cb1f80911caa01847158fe4898700ecb62900f044a0bac7f280bf1c5617c2049c7bf335101ee02980cb207a01ec0498ab7218a07fc10a8fe5211e01845d98f38806f11a401b8eb085ab657c04884b5098a65da049d0cb207a190404990bd0f2200ecbae900f147e1c2c16a8497098643143e6868b097a586c10f8fe4898742f48659097047242d42778b1c85ab190404990bd0eba1f342ac82391639024e81e803b2196556485a86952eba403c51f8093092e131c26190c51caa1e3c98f997511ca45fc7f2897f11d6018479c958d05aa2ecc86682b72c8d024e865856f0ace144c52e8e552ed61dfc11c85d90f4a01844ae407ba07a014c6de8dc11f6201ec0f88207041607cc84790c51fca0184adb98c506a60d74c69803b012604dcc5345d98076366a03dd0cb207a3ec413c8053019601ec24b85d9217a1e4430d90b5212e1f3459c90cb1f6240f413c807b092e42f430d90b5212e1f3486287910526199c72a909509da3f94156909a8ccf40f413c90bd0c3642d484b90c50f222dfc29f8b850d2e1c2435b95d52b19186e2778f5e8bb3125c13c84bb098e42d486281c10f1e234c4b086e080f7432c03d90bd09661f343ae44b3a12e42d42778b1d0dfe1d7203dd0cb207a3ec401d86410ade159c289976b0efe09e484b87a5216a43340e087091196257cc608fe500c26402029c053008a01ec14584b30ba707c48b444b39c46432c94b90c505160114b6280bf201e028c3858e550966174c7f2872d14b1174e1458045043645a2259cb13043606b69b78fe480f7014c0228e23019640f403d81f1042e0734862407b808a01ec13496af147d01ee81e8e232196190403d90c50f1e12cc85e87cd035a133c9e785d323fa13b67088b7e8967432c862868b207a1e3c25984970986395484a93f31fca403c15690cd2b1a38d416b44c3a1964314345903d0f1e011405180bf050a403c38584bd1fca0ae486687c52b1a1adc2b5897b0a2665c225ec6b90dba258486c44b3a07a432c2ec95210add01ee71190cb00f642f40d690bd09661c0cb0d44b3a17a1f243808b1d0a7e1dbc58f41ada30e193485a84ef16d901ee81e80451c4619043b290b5006612f424b807b1caa569c452917f263e13b203dc6411c4612f426184b3092e1d9485a80330d2a116402280a329c602fc8668285201e01ec7f28221312d01ee0d687090f0a0154bda86bb331a235c46e88df11c225e48cb88ab11d61fc42c2807b05aa0f9458544bd897a176672a80450ade1dfc9f984edaeba403a25ec6a5008a15bc2b394e30efe) (q (ReplayFast.packedGroup 6 0xac46ba88df11c2258447586dd05b21274b2390b5046a459a19ec46b08d9032e865903d05723954156900f147e0cf204fc4ab006e1f3485e903d219643143c7805b00ae43347bc8709013e09a451f80a72c223f940ff97d51caa017406582af046a2ecc22881268197423c01f81b1207a0174ced82af005642bcb23833f1696331417e9650813f432c01b84ab0f9a40f4862878f013d00de255805b00ae014c86590c50d1640f43c784e90a0a140c01b80cb147e0ab41598fe51caa07fccab43438d5e3a1a065c5050d1640f43c784e901963f940ff86b90686403c142835f046a2c4a1afc28505620282065c03f036236f46e08061043e572415c86cd0122023408585610aa612d42628a4f056e01cc2e09145215e26841af8e31174658340504037a16a432c862868b207a1e3c01f90cd0f8a00dc7f280cb04d228fc257823522d112be81e8fe5218a07fc01f81b1095e655c72a44afa11e029c81e8dbd1b82017415799db215e591c557833f226600ac5a58cc533920bf48d640cb83fe1adc345878f0196540201bc03f219640f4030821f0122023424b8ef10d1625c4a8082151312423c8b88137006d12ae02d84a1956e015a24dc05d012111b672a82b3201e0d0e385947b21b1032e8d4898880b7432c81e805b217a1e440298fb104f21a5c27480cb1fca07cc1a190cd08d63954159900f0e161ccc4c2898922fe233cad980031d1511ae3c8864b05ae225caa9434383e609e434b98c7130a262447088cf2afe000474540cba19640f402d90bd0f223ec413c869700a613a406582b9055a3954807833d8e16457498f40cba19640f402d90bd0f223ec413c87c9013f014c05e8b3880b7432c81e8fb104f21a5c02b805309d2140c85a803900b643143c7820b1d16234c45089612995016e7d88039219640f413c86971b7636fc36a809d1fca07cc7458f5f282e232c46985c711c245fc45098c9219a032c8078293162656cc02d8241000a027c84740cb8a7601c46dd8dbf0566395402c958100b6074c35e84ab1256253c1a382b1215d0276030822d0bb1015e81e80531c46027402b80cb04d201ec85e84e90a1a4a1c85a81f1093e0cf48628793068364fcc23433d806607c4b738221211e3f9402a8079114a229c470892308d2196c34c9595219e0ce419e91a320dd032e02b80cb01390b6e89582b72849032e711807b217a014c274850d05224a1c85a849f0196133c59740cb806607c41108fe500aa01e445288a711c2248c234865b03ad01ee283805280af432c04e8e23207a032c1348a3f068242f402b82ad1fca65a486281ab2ad6624202bce23068242f43c8805309d2433438482db22ce07c402b90c50d161294617897b130223844a197b50aa201ea02bc1f12dce08847f297b500ae238428a88eb1caa0b6415796468683388c02984e90a0642d416d90cd055a3f949af996921890b6e85a86951c46014c2749969218a085c129d8a5308e5f5c61740cba19640f412990bd0f22032c59c87cd32d20272129d0cb013a388c81e805309d2140c85a8695019665a4862878f042e62945c69846814340f4b23844d1659027e34a88cb11a223848bf892703a656cc2c2846d06860d0404f80a10c4220ec2fb42438442558204ece2300a6027481e8fb1041200c427485070a1a42f485a869d093e3d7c2348f89125222b4ad380791caa0154235409da07a432c7d882791c4600c41048e8b119a23b4270805309d240f48658fb10d2e09e4711803104123a2c46988a13192433446688ed11a2249c46588af22fe23846dd8dbf0a76140c85a84690942126c06582431caa014498f900f055a3f94158958103a60b4c85786bd068e0f9c2d180c3019224fc04e851684873ec481e82791c46082458980311d16232c8bf88e105660ae48078fe504861c2c02a839b04a6074c59682bb22d9032e05e8052815356ac54f407b94ae3f92029c0cb00a601ec05482db15b63ec216dc0a9051e01ec01d80bf095e431405196c5201e0b6c26187a12d81130e34890bd1caa43343c385150e1a444c4c9897f098607c410798cb3166423a261c6b7290e1b747f28497044a3e52257c7b330c10b6e054807b007612ba054d49f0151095681e900f1f1255f2054c07b04aa42f401d82db2d5e02fc7c480a3015266ac598853f0a9a2ccc9b88b3885b701ec12a90bd1f6240f401d864104d20a2405a900f098643143c9820b0d2213ac38884f7092e136c85a845f09061aa46e485f11fca0b6c39f45f18416156216dc26903660184366913300565a34a3591750faa3ac40bc9031263a00d40d3842105b5156634886b929ea25ec4be88e1119a075c00090f089b7136c81e44f784161e4cca484db216913be3b58b7689d74314348903d041642f486687cb0eba125cac6897b12fa45fc4669591000643c2261c289201e09a401d8dbd1b82425c85a84c3219a1e6c3ae84b7099213ac3ae8497212e42d47af854d09b5130e01d8dbd1b821e2c26184b70992136c275c1f1040e07cc8478fe5318a657c2e044db93765252261c03b091a07c40f9809100c23f92246d495119623848bf90d323623f9472a822d2c7d09567d8903d0076190412a96af201e130c866879f0e890956320848d218a082c29d872504d20a2480784c3219a1e7ca6b856f1caa125c25d809b216a52549a58f5f1196) (ReplayFast.packedGroup 6 0x1ee36087a7219613a494b8fb10536403c3858273015207c4cf381f71c460a9c72a8059013625b4472809900f642d204cc0390131039e976820681534a5c7d8829b201e09cc36087a7054e3954c0288cb15aa070471190b5047e01ee26098d480b7015c150803680af00dc02990cd00b6015c56d8e2300f643140548fe5040a1adc71184e90a0e143485e90b5314a1e1c3478aa3308d02a601b805b00ae086c943407b806e016c02b828d2bfd015e02d90cd00a63ec403d90c500ae3f94283850d013e42f485a89270f0e12744c094f4813f1a4427485070a1a42f485a803914dd015e866807b218a3ec4348805b006e014c2748057201e141c28690bd216a00e424e84691242257c054407b9f6201ec02d90cd006e014c27487b30d3e06ac7f2809f0a0e143485e90b5037a388cbcc823f269a039c94d956d1caa145458f41bd8d3a00e40fb8055093e6234abf41ab8d3e1ecc86684e91b7a370414f82270d8e655472a8497052a403c04d85070a1a42f485a851500721a742348921115e06ac71197992b6e515408590c08357014406240e785e255b421b82c6813f00dc02d87b300f61c5c92f4099a2e206a422c90e3001a15f406c80e7297e3ac203dc05b051e00da02dd0cd006e014c865805b04d2026403d900f04e65a6a03dc2692a6e432c7d8869705320a5472a8fe500b201ec862878132c101ee7d88269052a3f9435d82991caa016414b90af0d2e1c242748dbb1b7e027c0de929b00f642f43c185150eae264c4c8889d22e2076c1a38349068a06ac85a881d090106ae0d4845921c611a44ad85c70fbe126441c87d0813f016434b870909d255fc46b809f216a075c28187832179027e49186bb035206aa04cc05b04d24334865803700a613a4711809f008a4a5c862868b0f02094c2e9809884a74a5c86291670a06086c85e8fe501971294b6e409f9c46016c86690cb0e1200dc02984e91f621a5c139900f013e3f940fb80cb218a1e0404c81d78a060a6425990bc8197433435d81f72196016c139900f0e12014c0658e552b0e235c0eb90b50a0642f43c197d483af248c865869703521c2427481ab88b2438c4ad857d0fc61f3c92490ce81970a6401b409fa196016c7d8827300ae403a04cce2304a642d202dd0cd21961c2401b805309d2016c86286b70f0254044c2898922fe257c8b8809f0196388c118803f0356403c8d895910eae395404c851332b906ae11899d904fe1abc35890cf216a3834bdc8eb08197027c866805309d254044c49171130a2384c2390b5019606ac7f240cb806e086c1459166813f433402984e92a0226148bf88e1006e3ec404f900f2362395414f8fe503f2434a04fc05309d254044c488cf1f6253e4711897f130a23843c081b500ae3f940fc94f51d16561c0e08497006a395485a80a71d62017422f91ff2731016e02d9297006d016e86590cd006e014c02d8e23047e3ec434b870909d236f46e0809f201e032c7f286bb03ae39548d88e2b11d24a6c45092ed318e42f4103c4c70bb265bc04a41d78d2e0174b1f85d9092e130485e90b5318e00e4492846881970a7c04e8e55217a46c48ad98c6813f08fc7d886970e1213a41408b1305320a5472a8fe525361aec03d90bd0f06631c28a9971130901ee11f84c72b9a0e7404a405b9f621a5c866803700a601ec807805b0d2e13a414f8e552362239447488cf22e2228456a98c7041a42f48478503216a438c3f3881d219d01ee34b805700b73f940fb99b080af0a5401bc05b217a027c862807b006e015c029903d0f2613a42869287216a07c410f868f093a3f94000c6b90dba25ec4be88e11246075c0008468813f128403dc07b00b642f401b903d00a63ec404f90c50f26032c7c482ad056614347f28e55216a1274ab740cb9f6240f404f90c50416016c85e803700a613a4065409f9f6200dc03d809f014309a4983409f80a6015c01b807b013e403c81e80a11fca07cc274850d216a07047af88cb119a125cc0288ed227a395412082bb2c8e0b4a050c79b0d821a7c38881b3045a44f415c82da813f01ec01b805700a606d43cd86c10d3e1c446de8dc10a02143c8dc8289076e0acca1280a12256090489e407b80b642f401b805700a63de403d82692cd209a4866903d09d236f46e08fb11f12143485a80390d3a027c862820b093a11a4beb958c813f143c28091b9076e1c5c0da80a70076143434f809f058a0174718917d254e211c362925f0ec21ba4c61409f8d3e06d403095b70556027a03dc05b217a40f4866878b006e015c029807b09424314103900f0e1a143494390b503e2087c24e868f097a3f92103c07b006e309402b407b80b642f401b903d00a613a47d8807b218a082c065c50d279242d203dcfb100b642f481e90cd0f1601ec72a80cb319e3f92065c05b217a40f47d8807b1caa00dc34f90cd0f16015cadb80cb04aa0b0c1038359211d032e02b80610366016c7bc8037013f00ec8dc8e31247d01ee81e90cd006e015c02984e900f63f940f9850d013e42d48078f5f092e123204fc28916260abc12080a080f7016c7bc803700ae014c6de8dc1045a56dc36381b30d3e00ec051963f223a12dc26490c10b821cd440086e680b701ec01bc037217a432c25590c50d1640f43c7805b00ae014c274809f01963f940ff86b9067a09a451f82b31caa))) (q (ReplayFast.packedGroup 6 0x1bc45ec4385988a30fc1c28c1c99e717140554cf1935655e44da4ce7911e59f2672c43119bf244c9c19157244617a42f3960699b30ebc2cb83151995335e30c872b2fce4402669c61d23f5332e30e8cca999b17544144c7198e232d40394ccba20a53ea659c41b267932b665685431965293620d8a4c998b0b94b944cbf883a4e9c929451d8e22147265ac77b2e4d187e30f80aa9963066c8de4c91b1264a023cbc797086922ee6488af691470e3403a88a28b03188c2c048a38b9e228cbd3461f8b9e187c075846711764cca2c0c4670b8e1f9c98c8580995739bcca68f5a994f1ff4085839906e5327e3fe97fa99370e2496c4c9196b664245874c7188324aea5c5cc131715316e1f292be98a718840554c49819e44921a3d6492b0a0d1a61ac6392e2d30be2e89151185e023a619c91d258530c63bc950e985f017c031914c984b46ac59f4c1f89624582565c6351595305631087e71b1d301e6e78f0b04223b1a600c62327552f86aa1918c97bf2c0c055977115d52e2e5c595bf19552ece52b8b6a974715d4c824a5794ae2c0a5c5cc9b17152e3615994ea829f053c9db4b8b983e30525c2c9b707c25db24d6c72b059e5f1493585e913590d961f58364968f5ce4968978a965f0fac3aa4ad58e521c9a557c1a322292a8e1ef80d530d929be3948a6f13792a7ea638b0694df47e43934a5d902a092a3aac7550bd205521e4c4130791296607f8be094af0fc45a74a4f8c6a1fd49c5921e937729c405549a181ca47e48ea49938a9a2d824c8c01300865a92339c0b5226605c4a82435d8cd219ca0ecc35d03b11b3e03092f50bc607bc334942325be61a4367498b91424a0c91544ed89da2e42490c92119d919ce33987468d9f01842f186ce924324842a4853f19cd26262d485bb2a8d261614489268a7b34246868d130a7a34624c0d0031d0215fc806497f81c20c122a5cd010a9525f601f8dfa92f3025499185df00c6132a0b0c5d50fd220a2086c10d02c125de0ac8eb692e31184231993292bb0abcc6f494380b237ba495c525016524a61db82c4924f029c95e49258dfe1bf404848778a6221dc247942c924333ac29e8cf2851b4ae414648ad802a009c07d425584aa1b4a450c6a72f610b4e01e82d2913f02dc8ff93e091332fc40078b8e912f0aa4c6f41bd837a3dfc7008211206921e611084c7007e59fa3efc2730fbd20f6384997c9073384cbda434189460d023f1c2a321511f7ec0288cb15a91f4602f913e8f5b00fcb5447a79026209ccaf931b04fd1d862ea85df2309185e3fc861727b51d4e2b698230add1d0e150829d31bd1cce35288988e1f00ecb3f46e99ffa42241398f988dcf1b9cccb8fd88dcf1b9c0fb8e731f311b9e6f181f51c1d10f621e8efa8d1705c477d45f78bee1a2c84381f51f511b367d6827320151b2636490b1094a386a364c49d093e387a333c667217d1b0609b95628d7b378c71082731bf11ac634c8f91062639d234cc31106523a4a34bc7fd0c0a182c04680950bbe452a345c68b0bed168e2d190b88d2b40047d2827321511a2e10181f91f31192e2f183a0833f192c0cf46679f5209cc803464b8c9607e41028de28cb7391c1398e4a8c9b1a4410895eb29f1192e7d48e1f03ee3f8230dc575308517de7f08f63041e3f622f8ca550acd174e0fb97d48b4740141398fa68b0b09cc7e744e18d4a13821afc62930ae011405e835f10ea215cb7394ab261515460b6913908d513de35c86da89d704fc09685c089c31dec03981b5056250e226dc7e923890d0e0d88342898719d436498e6898304d40d34499a14620aa026c5df093201342ef98a3007e1262259cb3f28be2baa257ccdb186112ae0b8817530d261dc3e9805a894318fcc934499ad524b7a246d355224d1206ad18db488db3b347208f312ade3b820cad355032911ae0ba978d00b5114ea9983ad82e2443a1c0d9cd04990d7e02280bd02da67221a4c03f2b610d1e88e8372868b011405e9168867b1ff41d042f181ae01946f842db99f2517c5ef42d58b62182c43c42d3a6560232146c6d3285909fe04880950bc650ea032c06501ad09562d4882884a745fc86942278d8e209c229420784f242fa0ebc06100760b520dec1bd1bc6085c7d441bd8416082470f41ad9d9a09e479941ab8d6e1aec7f040a9827a3cca04fd4f30381026625181ac80f7125c24f916b2165016e0ba816d0c29015e0da91412359014e834831d1d5900de01b805700b601ec56d828d1c4657fc8628053040a0eb2029c03700b601ec0298adb1c4613a42869297250e42d4862821b07021a3cc238b8b1fc901ee02b803700b61e846de8dc11f6201ec0f899e70132388c1508fe503f2431434f9799227a132440985c10076657a04ccfb103ee0eb203dc05b00ae00dc0298099201e0a847f28fb1051e0a9c72a9307218a1ae404f988b22b1016e02b803700a6432c02d90c500f63ec4022828b0ba601ec7d8829b201e1c2c27480a91c460a847f286b9051608c48b390b52d9a433c1508fe50536403cab682a51caa026c8ac88d7232e248c12b8e0d07464dacb028eb0815301ec7d8828b09d20a847f281ab015242f20d5c4e90a064d7c85a40a9b12225f4491984714b101ee1508fe503f20a847f286b90536403c139870b1c5625da02dc057006e014c02d807b1fc9026601b829b00ad) (q (ReplayFast.packedGroup 6 0x2a1e447845107be47cc1ce839306f25a2c60d8779950e2e4c5ac877916912a1ec768ae916ba674459e499581ea11d44ca49bf910e533221dc43b017a0d2c4df8c0723e60e741c98a8713922f4c5fa89191a3d2a1e8f9839315362b7c5438a892972662465d4adf97a647cc48c94b515be2b74cc48d1a953706648f9839d07265adc6988a9b17ce531c5e689ab25f62fda603c9bf069647cc5ac49bf817a0e4c1a589bf16962cf454d83d30b9a06745a14a9b87260e7457349bf887602f41c9834b153626fc2e68c0717a6571c5ca4c0797a6173448c83d3033a2e025e9c409110e53f47d049bf817a0e748f98d31153618740cc839306960de45e68bd317f21fd497b83ef05ea53bc4df859725112f4e20280bd033261b46df8af8979b1024443935d29fa23f422882b3270a58ea54dc0bd06962a6c2e6890313d227b44b286e3272e66240554a9b873a0d2c574443b887610e422391f307260d2c6038a9b179a2cf254dcbcd16b62a6c5ac8b01303e2d7254dc7f92bf617fc63a8a9b15322f4c93a92ba98eb20d42e697771602577c39480bd16a5301e1ce839315ce0e741c98c1929fa3e845744bcd87a600da5e5c9051f412eae6278ce105f2347a5d2c919162110ee8f9839d07260d2c5d58c07183610ec5a4861d0b9a191c4b1915715fe2f3459e443b86960e4c1ce91f30876306c1cd8379174a18b44828bcb1f422d625e5c62d120a2f2c07295fd11c6629a5d2c34b06f202f45d24c1b95ce30665708ae905f22be2603c40717570d2c05e82df23e60e6c1ce839306f2486c2288887104a2eac316925d120a238c6b74bcbb02e2c4448c8b009757314c5d28bcb180e2eac07f8c1a980f173459e864712c6455c5e694b918312f360ab8d6926112e966298ba502022f3463a891917a7517c66e4bcd815652d4580922716b92e966988ba5174e2f5417c8bf6974b2f4cc01920317492f2e6988bcb179a600c5e24995ac6a44ca482d259297a0c12481cb5b2a4a2d4a480d06f24b23ac23bcc7f512010e169429776869b301c6ea8dcb042e3b5212fc34d04be3f5ccdc43578916123c2b4434b87f209641df951105be38bc1a5839b034a057c0bc80bd1c92037c05c860b276663c41c8835506ae0d4c3bc894d057a01a48a6434d84be37ac0f98df684bf38247eb8f8c82d305a4010825e86970d2c1fd81992f5e5384a7580b919c90d2e1c983f904b254441df82f31c92211c41a860b02be212472682df2b960e141bc90f3017a52ec0d080b9061203841a585d522e64d3c6f2899486972c3412c8dfb01fe2eac6298c7507e61fd41a589051206474c4df834d030937ee5e690fd17ed31d668d87e727112eae4a38cba932b1fac4ca438587f2096472483bf2a22211c1c292ab033243cca5d438587260e123bcc259057a028ca8895cb00563b84bc8866f23660a4a1c2c3f904b254441df82f31c92211c41a860b02be212472682df1c5e0e6c87980bd2976068422380b9016a2eac63e801b005203849918379070a173412c977712c623fc911877903de19a46fd82930e4a31d40e895df17f531d6aef8c0a8ef3258c91188ff04b20e8c1349697057a3b84a6b961b1fd640540e780550ef207445fd93d92bbd1de66058c752bbd0e161bc85cd04b25444ae5977712c623fc91187792e2607bc2ef86691bf60a4c392838503a23adeaef8afe870b1734bbb861d2bbe0e123bcc5cd2eee258c91182592d2e0af4770874b0182035c3bc86871d6e21843f785a124ea251c0554eb78b9a5ddc4b2893512c6455c30e8b1101fe05fc5ca85f328ca2e025d5c3f904b254447248847077e43cc05a94bb088e06840af80bd05e620d43058e4d05be572c1cd837918fa006c07093231d6e2e5c5d590fd17693b8612c9697057a1dbc06b4eb79dc25c4c2e1977712c6488c75b4ee184b25a5c15e80d70ede14a4698904d039e07f47f54eb795c22b9c90b8af890d30394c0b41d182021fd40e8434da52221a20e8c34d03a22182749c5030d653756603820b04123752745cfa5063a4192600c729180139d61848a2c9ce7173407f932929ed39be2e680ff286653da725cdc722de38d40a54e419faa5e2271ac01b23e938ae1fc96789c4b1ca49e14e1fb326423a70dc40d2f5d33fe8e58cff27cd384e9f595e7262138463ee80e51b12052a706d7fd16bd37e6411891e9be3203c98d4def8f02412a6f2c7fb2661373e3f5948884bf097c63e4dbf95de03541e08af09b772064c534b8dae5a4bc2435c86b171a60526cdc541339d295e1b28a5681971e1c06541d78452075a2acc1f90ab1089e11582269a130104cac44998dda1262683c5b11a111f7e35b8d068d335bec6be454b83ee1f7a29ec54b0a790c8e191869892bb220c4ae4099842e0262387c2250e1d05863fb81608693087c1a44af387322bca26dc7f709b51bd628686f49b231a149de4d8f8c765f3a4cec6e51339054e1ec81528abf18e42af4d198ff661c219bc3cb066d24c62e789309a2f10646c84d13901644d2177c39b05dd343e2bd94109a1b0814a594d098b4a5212683c7811ecd340e3fd92ee9a0302dcc304cff873e442a3edc6810fb533f6102941299f70f2c9224cf9a7a620ba672c0d500e64f8a424c8492839337e78f9797067e3b82622c3eb19c930fe1f58cde983b489497b4bd98bc6508cc3c882b0fee) (ReplayFast.packedGroup 6 0x3e8492c8c9098373004596965b165530669898b36980347cc59b4bf99bf2097a5fbd7ab1e712fd641f83cb17dd2fce0ab911897d7042c1c88f2497cf0f3c52c4bd58826610414d96e097a7112c1718e60978b45cc5d5c7dd24592e9e3c59882973b18741e79554944711d48b191609443288c510998897371d2428195648f071e0cb314b8d8c52615a435c41510d52c2e489891b1276496cabb4a9f905e576458948c5890e150c2e580ff118a5512513c2c9144e1e4225fca3f04da09ec80e44b1896212fc2e044f7840613da54ed8eb153a3f2c13a8f7a953b09c413e901c94df3fb40fb8e3683db07b4b8c4a6194c2411c827878320a12986530878d0f0e414a530cdef20911e466f9878b0f2243b2513c7890f26439a490ce0d1241281613a8e44835b111422381ad1333266413b827d1e192666763827b1dad23de94688f71db503de2eb80f6835b06b45c6451d8c7a2e8cbd086130a3a1d024c3c98724f5252614d8299266d03de07b97589273173430e8e6f1ce60c941968cd291831fa47c744f389e6526a3aec75d16e623045c8490d8dda092a191ce9106460c941878e708faf1fecbe446479c160c5c6f0443b941e279c50d89d7015610ecaf1434baf86364c6df430d8a76530a176c5d711c65474b54996a83a305440bc419d85da07440ce81a52d110b7e2ee8cdd23fd07460ce81d105da0ffccce41d185be06749558b0d033a0b7c19c8a27033a0b7c9558b0f033a1ff405e82ed07fe0d2c0e885cd0c3a191c4b291f9061a0b7c9558b0716222a7c58041d185be067495582ed03a22b823bcc62d017205c49a7475181725cc227cc4752d31043ec2e810e85bf0b7c0ce82ed061a2e4c27c8b5907fe66745c893df135602f43a88b7c89f30b7c0ce87fd141e0bb41fb834a880317540b8917286976174a6982fd017202d4b6542df861a18740ce82ed06961734a7b82df07fe667405e8779106e50a453095de85bf0d2c0ce82ed07ee057c16f968904b2534c4248e49106a544430e94f712ca1b8c3fe93972bbe02ac39285d52a060a4c05a81712a8657e422f84f8869718740ce82ed06961004b444779972a2e046fd8b5c88030684bee434b8c3a067417683f7017a667416f96891c92281441a8aef15ee54c439497f312ca24d48fc884f0fce02ac0b8834a83a30684b4440af815e50120ced1f31c5607440ce8b48869f1f9c07593b0869718b4200419d83a20c3430e834b033a223c5e98aff28522cf20cec19d069e2d2a200d7372bf10d3e2e69777106e02f45a187291d6d067630e82ed033a2d2c447894917a606845cd9429178906761768aff15ce068405e8999168635a459e83d315aa63fc0ce434b83a20c345a641d19c5607441a5888f17a631d21a5c34b03a20c3405e87790fea20dc1a78c43189e188c39489191852057c5e983f9291e0964a6985ff0c164ecc63e945f0026038462585d524ca24e49a788092642311a1a7c2df106e10041fc825929a60bcc1a7477983a20c345c9434b9c56074418682ed0696223c4a481a117ee2e9c5e982f917a90d2e0e8830d05da0d2c05e8779174e313c62181a113325b0c61493d507a629ba3bcc83705da10041fc899929a60684179927d256e2f9c5fa90fd0bd226ac3948cb688032eac17c8c0119a90d2e0e8830d05da31445fb8d1f0342266405e96c319c6243468a41d18ef207443eb84011c560d2c58048ff8baa674a3ebc1d10ef20bb447f8a9d111e66744a483df03420664a738b9d0b861f5a54ece2b11fe07443bc8a9c932b265490c4a9f87a62b5254ecb01161e0f4c97b89bd23f202f454f48ff83a21de41868b1115f22d74c8d91e310760f4c42ac0ab01ca48f20e8c401106e1fd442a85cd16165ddc1ef896311fe488c16f94d305e60dfc0e844018ef20c3417682df08022c4242ac77905da0b7c200899903422b823bcc855061a2a7408c8d6906fe1de254ec15f017a38bc1fc948f04b2534c9d995cb0bfe182c4238c7d002600a4070945f01561754932934f1bca373a481c7292bbd215642a817b061a0bb448189490342306a481c855061a18740bd82ed183235a40d080bd17d620dc9ea89bd23f22fcc48185c5015658bc7c092192ec61f7422f97f7109e26541e987291539240e5f593d51386496c17c890297e70be45a94beb97022d745ca890d90760f4c17a81571219215618682ed02be02f44cc8bd307f2523c0d0888f0bfe20d46988259017a057c30e97f3251e25945f58bf923f21ca442a884f0fba4ecc3f38e7b2ce62fca3ebc7d71f4138ae17682df08013826394912d2a4937ee1e9819c970719d437687fb17051f5e18398930fae20b26fbca2d24b225d26eac6ed2d2536feb768ea49a375f8c4184ce1810a5ad20b4c169228238c401583c30606522266ec081306d32ee26d87eb317131d65a48b0d24062d62603c56501292f4e1768e2a979b177c6f24adf8ff6177cbc0430d85da0c3254dc095306a5b42544cfc5213a083471c4a6196b61ca45a946c39be21b0a21dc61901550d2e48c8afe85db10ec176834b0332223c5304a8781ca54621a5ca87087210ec447839d07260d2c5448b0115c22bfc1e982f520de2464a7e8b10951347cc1ce839308760d2c1bc968b183635a43bc4a878876223c1ce839305da0d2c5438b0115c22bfc1e982f5296a41bc055862d1209)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c1cc81670816052c01d937e80970bd40af81250232012c043864116764b3c1fe8afd034e2cb41d3c0ff07126204c0b8a8701550bd604385cd2eee2594371838f024a0bd459681d10c5a222c4028403110e17541c988fd309a49d43eb985d0ee6509217acb2b05ea5eec043439192d65dda17ac2f507c62caa17acb2b15fa04940258b3b337e049404398b716660f7c08998b501822ce42a38b0b15862c4c1e589b085d3247492a412585d22cb45948391024a0bd41f383e1181d0bd61748b2907220494596808705ea0e0c08092d3165504960e887f903a221140af8413078a021c32082e902320e440d38b2d16520e0c08085cd271a4ff4156829b1e065ddc4118967117a527409280e500e205e43179809069a091c58943919652021c2e682e9165a5ddc4b388bd293a03944b286e30722074420e97af100605642c980730c7a1fe488d9269316a16b41c7862d135e45ca1c8c2e9165a2ca4043976516550d9e1ec982885eb5d9460742e98722012c17482f5190a30345358a6902b210244df8b3485eb0e441b382f508a218b41d34451810e173422842f5810e173417a8451a8ee02aa1fbc10128b90bd60258367191a0e4431685d5120a261c17a8d6f2d7e206478e42e986ce012c04382e907ee4c0464643f7925e02ac316839106ce0e9e44385d507ee3ce2174c39106ce012c0438c8518fe221c79c87ef015644044b191572bb60f7c1d382e908a20a6c77f47ef80963214443862d0baa0fde4c38edd062e3c721c8c367192a2ca4043930116550e3e9cb80aa86cf0ff40e8cb3b0097021c1c880ab0c5a0d9c02585d5130e0e3c3ee926501ca074447b87ef1db507461c880ab0c5a17541c787dd03a2261c1b383931db50e3e1c783f691ef07441c880ab0c5a17544c3804b06ce23dc1bc839d176e0be41f990fd17724fe418b83f91d9d23de0e88391015618b42ea898700960d9c9468edb01ea52645db82f907e62ee41fc953887ef07441c880ab0c5a17544c3836715ca03d41ce928c871f07441c880ab0c5a17544c3804b06ce021c2e6981f16520e4c41b977719a65a444b38e59165622f476d80e507ee4bac227838b102a0e3c58941d18096021c5968c3f30aa2cb4572804b06ce0e44055862d010e03d40e89238888301148c785912d4d10e661f83eb085d012e0258afc86cf012c57e8391015618b40b89935010e1874a148b2b010e23dc5968171087211dc1b34439872257f40554367b142627c8c7816d072202ac3568047313a5abc05f80210fd20d9c1df91430872110456f436782da0e44055857506120e4c1fb83c50c0a45045e68adf0dd60d9c2248d5691ef021c30e804b072202ac320842107d6069c67888f693931f74b5647ef86f2605a025c7ef165a012c1c880ab0c5a288452099191391290651087ef165a012c208933d1d522eda510c04b31622b924e4cbb717ea2ee23f7c04b072202acc8d8a2080970e44055804b13920fecbd787ee9393012c9558391015627243f7c19902b25314039998880971fbc59680870b9a1874bbb896523f22eac1c880ab0baa2cb40ac862d14e6499422f804b01ca03c4520811316561034bd793e49483021c2e6977712c6488c90f8967117a0564534838907b24aa4c8381228fdf2cb404385cd072202ac42c8641107e0f942ea83d90c3a4acc66984790fde1f741bc8387153e20b24e4ca6d123229a247bcbab2c5d19167c7966719f112b62058fd524290e461c88b2d1b62021a1c8c57d084235744e484ad0722290404386192852321c1fb96e30726339c47b8c8f125e5ee4cb28b36872327245548391021617843228148955327243fe8393288a24bc5e18aa901ca2cde52080870c3220dc3f38acd177a18bca5d942a959b171430c8e0895534a840434a4193924aac57e49c99652021c2e2861928b22bf459487f51392258c91193870e96544c5998acf0e9e2ce24e4d101010d24be9a8939f010d12b64e4892f095a2ca404386190c86258c91192f7165527260438619095a190c4b192231276057c4e4929915522bf4a628b3293932ca4497c92f13920b244eec393255927264e48b13010e1864256864312ca1b8c4978bbf0e522cc4c2994a4939324bc1cd9278925f4aac57e80870c32511a256c497095a24bc4479341012a2b9497e8dd8925f12b44978ce716520e7456682f9165524bec778afc895b12b4322d7f1010d12b604385c50c32272464993570a92119c2c586450fba259c49780eb1786178c1ce84ac9393021c2e286190c5e52ec64589dd182230744e449dd8c5e52ec6459429010f2cdc04399ba93431ca41ec9654810f268459b808715c926864ee8b3714820fac41b838907b261545388155241a245405585e913412e66895952d01821d2c6b1980e971b0f6484749dd966e27740cd8afc93bb2cdc31489dd02f2056457e49dd971a2bf40218a4113ba2e645e5d4df19ca61b25ccd3a308222b94594891916552e360438b3694832cec59b8885166e63dc3148a41171a2ee46008b991962066c5e58bb698032cdcc7b8a41171a2ee46008b2d07b20f8c857920308322eda5c6cc01165a2cdcc7b8a4107b246fcc868bb717320f9c20990ae948330045968b37171a066c52080ab26260e24bb894b9181d290659b87f918022e340cd8b2d0c5249d460c8389183629046388c0f181a) (q (ReplayFast.packedGroup 6 0x12c0da81b7086e0f7433f81b10ce216741e8859307564dac7c8827323260e922cec19d009606d40d88f89036a06c40ce804b1eda19c433f888f0e8110de0ce804b0cfe06d40d886710b3a3db43a0888f033a10dc025459d833a012c21f843787ba067402581b5036206dc7d8906f201e3e24188826b086e387a1e8c1b5036e0efc4f443ab8b26067402583d1036a06dc1df81b10756580c22290ae8b27067402583d1036a06c40db8ff91ee20c447fe844526d5129e05a804a88bf0424404881928760532228ce4900950c3e314819b29b9061648b88bd1226488c8ab930927024baa0b5c5ff29d9045e00b81b528d901ce0ce804b00e605442ce407387a2129a00fc5550b35005e00f801700e600a4507401f802e007c228816b13e6045c6c889d682d7286c00b801f08a201cc34086850cde220c9b3875f108a637c1ef89f313da5d94c7689e7335e275a08bc5cd07d660846bf89c310ca1d2c7bc93370a76030494a82fa805318a45014017802e007e18789d0802f0c3c0398029003e005c3148117002e18a4039863b030a05640cd99b502d5061622889f31436275c0398017142a0fac07f81850aaa27f429d867d0cde1cfc4d0418592e23de4060874b030a0e3e41b8d62822f1fe4c2b88851a5e066c65a811685d325bc1c482e8802f0e3c00b8a15141e173405e89fd0b265494055896523f21ca422f45938b9a11444f9910112ce22f435f83f713ae60f44f3445f88a227cc22f8a730fba5cfa1c7c5df13f22854507912f12ca1b8c2ea838e802f19f43378741002d0096c5b81a6802f6284228830f002e19bc8c5927f0096191403987ef004a069c0b685930c4d1fbe33e866f0e82012c32298a11df6009633e866f0e8249fc02580170052009400f95e912922a0c44a8577a0ae40f4230c27d1f191146228819d002e19bc23082e30395118e0cc94c488c311440ce98a10c5e11844a4866f0cfa1d040258efb08922a72230c07308be118488f87a12fbd11460ce8017004a02fc228819d009601cc31d801708c619f434085770052009400f87d7110e1fbcaf4884b00b664e23f7c7ef13ba1fbc0af8073298a1fbc0af87d708be18bc1878029100640a44a647ef8c5e1f5c22f8451033a012c00b866f02e2111cafc918b0fdd200e039863b102e2024ccd47ef8c5e057c7cb86810cde3db41de87ed14591f5e0ce804b07ba00da228c19d0cfa19bc3a384510e811dce31087e702cd13ce726804a88772e2c7a1430f80e618ecafb868100520c24187845109e601cc2f1843b017a012c317845f1f02005c33e86810cde1dcc0af8a8323161fb43a087ef02f21f5c14d82a5077d1f5e7b682ad0fad1fbe18780bd08a201cc3b984f30c5e2a0c2f1843b266e19bc340845f1f021fb40af81790fde0a6415183be8fdf19f43378741002e462c0258f6d05561f5e516839f073a04dc4ed889504bd1dce18780bd002e007c014964f09e6012c33e866f0e82005c51744f380e60c3c22f8f810c7657dc2794645942a0b3c4f944bf897e28fc7fb827520ad189e44a8a9c89e705c405e80170cde462c3408029061219bc3f68e988877068c504430f88be3e04340866f0fda1a04039863b2bee00a418485e30aee1184337843b061e0e7c09597090b822044945430f887601cc31d81710d0257dc0148309004a005c05f819d08be3e0400f8a2d05165e4447c87d7061e52c221dc68100e618ecafb80290612189c2798f79004a005c22f8f81003e3a64bc888f9073e19140d1856f23d610ea322c5e30ee5189e00b80290d0a3394bbe44f3804a005c039876f0c7657dc3408029003e0c24313897109e60e7cbc886451d3201cc31d845f1032583c40e8d97026262aa322c5e300e618ec22f857708c204ac09b85c11022204c6cb98aa89e7189c4b8853b0d0201cc31d95f700520c243bd876f004a005c05f819d08be3e0433e866f003e19140af825929a61fb439f83df054a0a4cbc888f90ade068c91b80e5061e2acc53c8aab154a2a9c3fa86212be213ca187c30f1e023c52187c30f1e3e0c6c794430f861e0c5479b47d79e323c8c18a8f468c8b01cc3bd845f1f02178c31d86810cde191431481a302d61fb40b78773828a4fb46c44645804a005c05f80730ef6067431d95f7083e2e2c31389710d0200a4184876f0ade23e40128029003e005cbc89603064605c473046278d0201cc31d95f700520c243bd876f004a005c05f819d08be3e0433e866f054e14a415d82b30b3622543f6873f0ee63a6c3138b8b0c891dce00b8029004a007c1cf97910525191634080730c7657dc0148309002e009400f8a2d2f2223e43ae90d5214a0c6c8384627850a0efa228c0730aae1dbc7bc44098a0e189a17accc71982119c66141d19d8a3ccc77994271e09059e1f3983a810f0e5c322404b83a2059c055862d0096646417a808715f90bd67c0862d0aea18f40af884522f5021e17a8b2d02ce02ac025962f0fba021c2018b2a85eb059c055804b01ea18b4c3f81a1120a0bd2025c04b15c9100e30e98f882cf012c57280872202259437181d10806059c0cb81a115fa2cb4043910112ca47e42e287e72d220f64595984508ee2ca4598978f28d22ce20b3c0870b8a07443f3969116564c3c57e808723ba0ff459481671659100e04380e529490bd6c3591e882cf0f64c2241258bc6) (ReplayFast.packedGroup 6 0x275e00b93d290af005c42b49d1802e38c226ac01709a926fe00b929c935f005ca1a49a3802e4f824d0c01723fd25c600b89ae92d7005c95c4949802e49c2497c017226524b600b91409237005c8a14687802e1a1a015c017005523f649a963891f326f490b4327864e3b6ca4c928c91ef37747ae82011edd22b613e88ad1c2e07d46fa48ad841a07dc7ee488b91163f0c1389016911709f413a8f7690a7214c107922e90a73d8c1018f9890272a24409820f04223862409d2e91f45081e4098fa9040e40d2409c81304ee09f482748139f8609ec7c34803833a5a7a3f7cd2731a11d7e7d78fc904f63e2a39fd5c50f89096612c804a8d6342041be838707162f1a21ec293033a10f402546858d4e5822340d7f916cd19f62f1882e8c8b02dc05d859f802e4d5487f459d833a012c276cf391dba09c477f44378cf657f43f643d187a210dc82f8321213d10de1e8832d062641fa20dca7301f50f4675f8e97062a3a821d5c5d52bfa307c9a740bf831e02fc9be802132750746276892d03a2151c5be41d1925a2de200ac3ab002a27ba091c5cd071248ca05ec8830ff2513200ec7fd06ed00562ce8015003a074434181b10ce206dc2cf841b017a065c07a87ed1add02f60e8801d002a16742cf841b01ca048c0da81b1036e0f4435880bd1472220c1f78fa114490f461ec81b1036e173466587dd086d048e1ec868114521734bbb896712de22f448e8123293a10bc07e8a7507be0f422cfc0e5036206dc34292a10d022a5cc0b80f51451106e1ec81b1036e291c41d841b143a1734bde8cd314be1f74441928a8b3b06c40db86270b39106e41d80e501ea3024529401583a20054bd783df036a06c405ec3d9017900566aa88350bfe19bcbd783df002a297c70d8a8b06f6005452f83d9134e10bc56b891b3232496cc088a38802b0f6400a89a706f20e243228ad701ea28e21e4d62f015502f6678861d190256a439282c90525009e05e804a804718744d682cf0b2e1e5200ec41b13d2167c0af83c9142d005630e8027002a008c00e842f246a245448d89a315b247e4c1085f510a659bc51c459f87560744320815f079222541ec859f087219f41ec861d004e0054011801d2f5e102c52290eb08ae480450e966f14a519f60da81b708220efa2cfc3d903a21a0c0d88671036e0de41c4837b1d363d143ee87ed0b0e481c7c0867d14390f260da81b70791106e2cf81d108361cfcaa489cc8e7f0eac0e88641036e22547d0859f03a2106c4e6859f3162278a358c3df07c20f94358933d14711ac61f795491449106e1e7861d0b9a0e2423c8391142e0fbc20d459f83a206c40db859f0d0b2e741bc83cf24a2100a2cfc1d107b2296c2cf8a1d07121734bb297770722290c4b783df30ba24741cb94191479167e34281b3036e167c1ef83e11486201408583768b3f296c1ec8027002a008c0db801d0d62612c5228d8d003a008c01380153096291440c839f2c5e28f4529859f25a246ba358c027002a008c0db801d30963e8452246858746074432083ab004e005401181b7003a225434286b114be5ef450e984b148a107c78d46b183a2285c0ab92388d0b0f8c1f28a5e8d030e24514984b06f629d233ec1b3036e2894089991488370f844f141d183a2282a1f7c805036606dc20d811306ed07460e8888507dd19be4228d5487df06c40db98a703a263dc1f781712a6516760d881b70b3907460e885928b3b19147484593875627ba21bc1711add0fbe34186710b2507460e88a0b07de285c21b89d3142e0fbc0e882c90b3a0e240d881b7086606140728e991b763a422cec1d114160fbc50b843705920eac0d881b70cde365c0d1984b0cfa1a040af859c8d03325c53a467d87460f2c20f90651f4a580c18f8819215919be164866f324a28a2337d7af1d52102c51242dd85ba012a21bc66f061e0394314843732324a7c512838907b2651a21bc027033600541878e630cde1d2431499190aea056431c867f0cfa206421b84112dae672416e8e608cfb00543a483ab067206c401181b7145a29cc1d0850305ba02fa337c02703360564314990b1299167690c961d1add0fbe50583ab036a06dc1ef83bf07de2ac45508cfb07c62a2cc788a5e87df06d40db8a0b07be0efc1d5859d151e0fbc1f88a77253e29222cec1b5036e0f7c1df83eb07d20f94523929f14e90f463fe97b683a3167456e83ab155a0f641e88379036a06c40db82930e4a07445628727136e247493b83df07ca0efc54c41d1836206d4149867f0ce202f43a081b1036a0a4c1d5859d155a0f64337873d03a2012a337c17107a206c40db8627b14e206474c459d87a206d40d88629052616740b894510d0619fc33887ed30ee206428686f5226e159439f459d8c521a0c338859d0bba17442c9c7ed0cdd0f460da81b107a20a4c3138fef009619fc3388629017a1cfc2c991488cdf22b4a284593836206dc2c9459d8cfe19c432a859d0cad189e1e881b1036a0a4c0db8a2d0c8a05c40b786268c8b06c40db832386461ac21e8c3ab155a0f6434181b10ce206dc1e88e9b1e8a1fb407a8ba914690f460da81b103660f4444a8e790f5e0a4a313c6290cfe009c00a867102f2398cb0e87490b3b141ca97429385263db4025459382e23a4221bc1b703660dec1ec910c87a306c40d98a67112a1bfc12243ab833a))) (q (ReplayFast.packedGroup 6 0x54b44c98cee99db33d45b44cc9972233b4a968cf497bb332467b94b917b925ae4b5984096f72dec0d34cf9a9722d6267acb670a8e2d8a4a0ced91da238fc6e589411da5339e1678b0e8d87063c2f1916f06161b0cc3c435986b20b02672c7b70f664bd2671c03f2a862b62543c913122a455c91191f924223222361c67d0cda1b0a2c6d1890d521d1a087c8431082201400a913b24962a1c522810f03d2290441186d30b1a16f4078965292e317544b8917299ab1c5c3a34cc387c6479a65dc6212391136626c91d90e4a384a517c76d145d038e071802a996f59bc0554cb18e3a099a63ac2fd0055298613381650329289e3558c748f232984513878f0f21325e35287c6992b1b4c3434c93b2da1442648c68f093a1adcbec4c8f8d1e128c6864c8daf421d1a511ca211445322e88087e72cb92a26544830e87f706641fd8644990f0e5416f4c85a4b2371cbd94aa182160e64256426984d22a8263fc2692d7131d61348e328ea309a4c9e444184d2110205fc269017d012e3a8804a8ef31de4025451d84d214724c3c269130d05a60b4804a951f2a3c0254c51a9a6012a627c26932c906760ce804a86bb09a41ae4c4b84d24ea25f0c26917c1311e13493fe974709a45d146738ce6012a621c2691b3d249e1348926986b09a48da405784d2015a614c2691c5929b6536804a983f5c940254ad195a2012a60dd81d00950986130804a94d729ac0254c19a91a012a608d8ad0095303ec4a804a947709a451d4c0d84d25842604c2692c3d02c613480b0980309a492f4bf584d234b2093c269024d2fae13499de947b28f4025475b84d21d6a5ecc2692f712f4e13499c8978b09a4ab64bc384d245ea17bc26905ed2efe134918c811302240254bbd84d2638a5dcc2692359267e4cf804a976f5a5c0254bab84d2627a2c8c2690b212ea613494aa973709a49b44b7984d25c1a59dc2692dfd2ce613496ae966f09a4b5e4b3584d25942599c2692bad2cc613495ce965b09a48c04b2ba916012a594c2692a692c8613494ac962709a4a294afd84d2459a572c26922c9075613481d495bf44a40254add84d243da148c2910095070e0e1804a95b309a48c54285850a012a145c28b00950a3e147804a85130a2402540b98172012a140c2810095097612e804a84b7096c02541c984d207220e5c26903951cde39b804a85d70bac02542e185c2012a39ec73d00951d1e134874684cf09a413341c5838a012a39dc73b00951d06134874095af044cbaf4ac591f62e44559c0b515662e545628b4b1d522da2562cb6915ee0e242ed98fb161e0fac07f8ac5122624540c2915723f203940758181015617a45e24ac596d263ecc2a8b0e95672e545b48b5b107e0f3c5598b4b016a482c57b4ab395662bdc05ac0b51b2d2ace5b48ca1253e2c3a544c41113cd23ee8f98b90917f178c86e48038c5a10642ea95f922e61ab452087e915111dce672848c8bcb5d4c025442b87c610ac8fb443d88165b2205ac43d002a2ac45b481a3132a18e42f185e516961ff455791dd07b202d23a2c6210fce0fac41b88fa816b3504a1d89a1113e02d4053804b0e8a67522f2d8f707b20dec0818ea90ee6347221ec43d073a06849f685e3033a2f84946443d83420e74443819d0bc603cc07a8015156610fc1fc83ff087a22fc8b495432e0a33742d885b7134205dc87c443d833a37dc2f2843d236a3e6a21ec19d009610f46b6816f02ee200c8b28e2895670684559839d17a52ace00a81a1073a0674025844b2dc665945598beb03ce1f9444f87451df52ace0af81a101e603b4b71819d073a659422580150bc64eccb628263113e28a4084913100c61c141e18a2d1012678a382d19d061219b433a87f70e0a19f2558cb0f267a10145878ab12a922252558caa9161d2ab601d892e913f02ec44f4aab81e603b46724aa9aefa0c3c06680d1002a26824cad62f1f0203d44ca8b9b31392a9e52f882e94cb0f3497f426b86c22994136826b1ac129966ca82711ab52606b22898104de29948594aa593323c1476391b904e23bba550c04302de45f49be473fab921cfa129c8e104a52a7e0bb96f8953342e47d38279206526664cc8f331d9a09e47824a97855a08ac3e241258ffa276c1ba4017802e0492043c017010d12b600b84ac85bf005c16f44f9802e13e24cac01713291d4600b8750821f005c0874169802e05a2547c01719752a2e00b96949513005c7204a87802e5e22541c01717b10d1e00b834694f3005c61a4673802e19ca146c0170519262e00b898a90ef005c43b489f802e227a1afc01706bd29de00b952a80af005c02b44a1802e1282246c0170919065600b819494eb005cc444a6d802e5222130c01704c129ae00b98da8abf005c2af462b802e18aa534c0171b1d0bbe00b82ee94cf005cbb44a5f802e4a0a52dc0172a7d294e00b93e49493005c6c24a47802e490a522c0172575290e00b971c9483005c68b4a3f802e344a51ec0172d1928e600b8fda946b005ca1c4a2f802e4b9a514c0172671289600b924c9443005c9aa4a1d802e35e250dc017323d285600b91b6941f005c8e74089802e02222dcc0170b71282e00b98ba9407005c848499f802e267a4fec01719e927e600b971693e7005cbf049ed802e4a9a4f3c0171641277600b946a8ddf005c37749db802e447238cc0170e31) (q (ReplayFast.packedGroup 6 0x111422482e705c605141938891040614ec10084cd1cca2bf456d84ce899b06741738327028a0b8c21f8449088a0284600880f0e2e1c4c1638b290bbe609c29d8d370a1e2f1428680a3099a16bc13494f105e1080e387889b04033c9c7748203040207d45998ed68a9f153c591470fac362c8a193c2e3033a0c9c594832708921114387832705ce067472487418e2e1d02724c449064e0b9c0ce8e2f1c8b141c44d4e4185c60b9c0ce8c4724d938be77b8f2f04e23b4a193ce2f064d38f63e8808c91f7190447d420384063c9a100cf271dd208046eb42039dd2080c7a84d0197b20bdc7364327828a0b8c21f8449088a34040538327251a010c0924e399da63d3413e8f2e9c6f2ee430a4de78b6616bc2bd8de69c2f3b2c793827d1e3d2816898889e91ef3b0c1008dca8d2b3834b62465b9c2e1a521d4c3a90cb609f450248ad8dd21b9c4568ddd11ee080413a8f689c6707442d1c5a31c6609d413e8f749c67404c1388fbe9a0311246804ddd9bba09d46f44a05940a0ea20a2c449028a0a540ce8e2f1df5340677d819c992300e41078c90828b111422482e3250e4a340ce8449052a0b8c0a282e7087e1114021816f188e226c73083bf276629dc06f913b01f505162228449028a44c40d982e7113e5b02387c6a71db505162248445033a0b8c38781451c6606cc1738d011342079c1934e338d5601240e54e319df209c49438ed49c5f0b8c6044e2d878625ca715d019218e09c47e34e2991363bea445c9e7061d199e44586669c3f1c5c35587469c371c5c54340218042004c6204e1984ea3d7225fc4bf1f11385e70b827504e23ed270bcf7304fa4042709c50f2975383601d80430289382e6ed8d5a954b1a9c2868d1e9283250476b44ed9df62a943db84ec9b9b37341388dca991b175464644bfa93e12fa60dc40b15a2306c0f3957a8ab71bf42ad4c8f991e24b2704c5cd33026042703cf391eb209f476e4e01855a0a4a6fdc62d0c0a009c3e886992bfa129c4ee40b3816654241494b35966a26626fcc3db09e537be44187f90c52176c9b18a03106126260bc8043167121de206935b14d91cbe39487090e5e597c3ab4531a6ce183c441876b254614c44c488769b2722149ed4c7584b231d2693c3e11a4d36164f589d513ca34445004ce398864c8a2fac0ff07d610cc9608913122e17d491188bd325a218a2f6c1030bd930be3128c2e993307fc64c4ce190863612648c787192132966c98ce284ab1fec12a4779804e1de2092d85d02492a9e00a8aa68b1f17542c744378cd610da4c8c04513210136375804c991f19e467045c98066323a21ec11508790fde2e483f69813071c0ce4bbd9b263022595c19d16551c7e3ec871e80cf06cc0334a87977a067253bc40b2f5e24b41e1884905fe1a1a0dbc1b70faa1a1a1afc1b106bd15460ba8550897b07fc25e499d802a26724d6c3db135919ce05c86728f4f09043d3487790ee29da536d7af14d90cde1bd8336926315144984a3f901228fa31ac3e5107e0e2407583cb241917b631a85ef0bda329231ac635280d1b561eb82e086df18a44469209150e176c5ab8d970daa2b847548aff338e2bec04a807506dd1b5644685db1b2e1b546f78df39d522b9a6f7c3eb338e2b8c1c383d9215e330c2058ae88dab18a44469209106e23cc22989ba80ff18a42ed920911e620b441887dd0daa01fc22980aa990f068c64344e5925a13943434d27879e598a597c3d9165d2a1e5ab88f3111a365c58283eb16da2bb44fa89f7150d26560d189949677129c0538b3b052506161f5818499c319d433482e51fe51c063808ce11a4e47020c2d855071206126f3c06f005537960b889749bc7057c63e4c758816617421e8c75077d319662f83cf18c9132e1eb8dde8267133c26580630265377eccf8aea8dd31ba46ef8f6f04fa3ffa6efc27104ea3e7a38fc3bd0e3d35ae6ed8d5b1ac335ac13d8d609bb7376c13b827d1b39376e6db82791b2909cea5b83611b6e09cc6b04dcf899e132c99185bb0fa136fe572805a909b388c71e884d1c7536ee5b58b0321fa2cfa6d7d09b1c6a542a543c623106e054e1ec8153150e61526d6cdad2091214e6f388531b5e22b410282191ec136be4568de71bc2080c6ed4da79b5e36ec6d38dde9b7709e413d8de29b5f381c6f482771c4136b613e8f849b4f09f470043018d3e1d1a056c0ad036a045c4ed8300992f1aac64b4da595b22a5464b4d9f8e1a026c12b40678146019c01548d580aa2354bda49d193a20f1a1bfcb4b06fe2bda6c9c23532cd36461ed971e9b1f1ff433e4d8d8a461c6a6b3c059287d0c466b38da7062236ba6b2cda51b5a0c446b24d89af5a1eb40a54d858c7a44e49ed4d798ff2663a6b4c7d91095192e415864b1051358e0558b5f08ce2d826aec52f09412b5e31f8ad69aaf3f1475e833521dd35567c68e8f066a4162698d92900c6017c30d4d159f3a34541088f7c9a5f03cc4d0943b145134b624985c1021201ac12383a09a4f02dc4ee4d1f8faa61da68ecb8b083e435475983351f65301609e81a686b30d64161403d807a02325fec819103e60c25cbcc0517fa52e45cb4d17900a0dda18fd0db1f720c7c83b4d15842e3e72689cb8b1a1b436c7dc83351d6933eea6d8edc99ef177c2b34cef8ede5392664c54d19921a022a6cb670a9a2da2664ccc919da) (ReplayFast.packedGroup 6 0x22dc48888b1232e22cc47a80c1140201cc278981f13ca216432086310cca198c330800b08b215cc22e896312ca4f7c49a89eb035e095c205861d106e25540be88670e961d5c3bf818313f60804884418382be18bc23b920f1e2e1c7c77a417f80e613c4c0f89e501fe15cc22d839108ae118c4b1896522ae060c43391f902fe27c442d85e9033a51245dd8a1288c76044278445781fe17343188951129e270c4b188610bce53da1c8c07309e21734318857308b60e443f0430d80e603fc27885cd08b618c42b9830d129e4f7c4f5915708ae0304c0f89e508b2118c42f874b0e9e26949848a130bd25d8456889d91f7a27dca3c89f1071a29fa186c4f10b9a258c18682fb0a8627da231c07309e2607c4f2845b08ba24ec9a4851713e2151ca248a1288af13c403985cd0c6215cc22d845d118a27dc186893b0722147a186c07301fe13c42e689c71172258cb35910105f627ec18680aa872303fc8ab894f10be603a039c4f10ae6116c22e89d508c6280403989f10c3a11d450c88372796284c1c889eb08ae273c2e69811149e258c4b2896f13ca24ec8fc891d259603049a3954f0a3e27ec4fb874b004e0f6c6c8980113b21c946624457872227ac88389d4872301cc4f884f10c3a0e444e78457127a47e427ad247235e32da1c8c07313e20f3c23a8a1907ca13c44ea85cd21d60e444f2838d1586276222bc475143201cc4f88463140213c44ea845b08ba5df406093472a9e27ec4fb9785015662c422b89e488eb275423a9549139d11d603989f108c628044ea84f108b61174c088963127611d450985470a2e14643a580c126ee28dc4f5976513c911d603989f109e260444b388bd12ca47e437189631276173430e8463140227544e3845908b6117427a80c1268e1464aa789fb0a7627dc99387dd2dbe491c05589eb2986470423a80fd01e2292227ac07313e213c44ea8a8513d65d9452689e480e713d44f589d509e206640ce8463140205640398a1924e6221c4e78cbf0b9a28cc509407389e24aac4f2857308b601cc4e785cd159513d64ea84f1255627940cc8463140218c44e3857308b60ff4b0583fb252628644e789fb01fa1fd42e6894f139501ce95589e52c1601cc4f5446393aa056427a846313e113d64ea85891432144c4ea84f10ae6116cc8989cf0b9a13d452783e51b0913d62789913139e173450c94e7316e2792278c9c708b228346cc89f10c52228c50984f113aa066c18789e730ae57741ef8a190a7620dc6d08a010aaa27ec39484f5126624dc91189b327aa3c1c6c244f19146284c5068d9913e2367450c883707d613c4500874f1b42219429d89c50b362474c2a89ce89e336644f88d9d14320fac4518a13141a13c42cd89cf01fe26b401389fb0c461ca46ad83892e3513c66ce8a191146284c6cc89f1141a116422e853b0aaa27ec311872909e224dc4d983d91901368622d845d0e9e4d6428b4d9d9b3227c450689c731ee22144e791e513d6596c1bc83831e4231c44f248a3941a36644f88629138e1164479836f111a12a4014920916ae27ec50c89cf140227dc4ea8def01fe228c4ec83971ae227926ccd1f3141935c66ad837b1ae228347548a192626480c4f54d7187ce040c30e923502ce60a405587dd2c5e273a6adc3dd07b206744f843618f6e0d8264cc055193134de69b878f0f26370a69bcd990f1a3672649c22116590f16306860b0af215ec1e283c7081a0c2261ac23310612fae4ba80df1459115622a819d05ce226a2cec30b1d31115622a81710086067459c9886812f09dc04b44558b3a1c5c22a949f033a1d443a386a71d3206741c98b1291ef35c413b8da08b3b527c0ce859d08aa111c7c4459d88aa06741cd92872ecd11560ce889b08aa167405088f72aba368c66f48f78b3a1154a4f88f68b3b1674a2191b88b3b527c22a897502e216724bfc80730161b4a22ac6a7033a226c3a387170e2a1c4c4bf8171008605bc0bb94a7111e0d84bad84550b6e4e5441843618b4a16c46de8361106209b413887b30dfe4a1c6ad497f8d4e06743a3871311361d443f69869086e18b42ea9503276a51142db975a86ab209c2e0835512fd19de1ea8b4e8a9f2a546494219843219da134c88f04d11336050819d02da621a134c4cd11ee02840ce8b9b0e2609ac6ac854f04d2226c2868c350d4e61da56dc54f02de2faa47bc0a1033a09ac6ac84cd11ee2b6c66fcde508952b6e0ce8975145a05dc13487d9245123de22388918142621c0ce454f8a1e226a266c0a1052511267668f3519223cb2222ce311e6110fe05b802a864f1edc77d420d8ad638ca101cd4d1a6609f46a04145802a227a050c19d05ce0b8c193889101420a6c14c8201038e0512100c53b03a2426c3ae414585ce080c1008b4b028a111421f80a1014e02ec0924201833a1114224820d1c2e051417382e304062c94100843f0592337c13e8ecf067e3b0a106c0a105ce0b8c1018b25028a1124222819d0e2e30042a740a185ce0b8c1018b25028a10fc2248445033a3b14100854f099a08345e280a1058d08363738dcd1dbe083447b454f8a9e0672101c19d0e56080a266c2e316520672101c19d088a11241718145064e224410184cd040239042a7cb291cc913362a78b1a84070674222844905ce0b8c0a283271122080cc1384cd163e151c59144cd833a)))) (q (q (ReplayFast.packedGroup 6 0x176c30b85ff0ca6061c61180270ad21dec087887e84c35004985823d030e00540c888850ff2176c51a8f6523c21b142ff99e330ae04bccc841af81ba2d6c5a88b1712622d520c3d30b002a22144fe861703224c2c37b86eb002a221451a8a7505621c0c2ed91213062061c1494191910a61f400a8a03261637bc314972f1b2e23cc3fc98390eda36a4cc8884105ca1f142298f9a830f2364ab0930a821f107420c888501ba20ec1d18ca114e22bfc05588ff1f4103a606e810f030e1ff4074888526f618a441a83cf215e0f8c4e98a4524ea26ea099c629110a5d243fe8a11148a22ec09940e9830e043c320819116220dbc56283e5079e0374b3181af15f60e5c07441af87ca42bc1c682d12106316c4118787214d06460c380dd10760f3c0ab83e324ae230c48483af05e6190485796632cb629644468379071a2b148ef878b31062c9a0c3c0dd021e10841d1818718260f3c0c88b4d15fe0dbc0ab92ff15662e9cb3141918ca22e920c3c10f110a61f429d8885079e349c85783e315fd043e957929f084218e4314815916ae066c187986503222acc4f385b301aa19e44f18a1713fe45141e783e1050d03760c38aeb01ba2be40d7810f262a298c4418ae9034e0f3c79c410f821e2b9c57b818715d606bc57a80dd15f21fe41308ae910760f3c1f0926122ae498c570869315e2151cbf98c3312dd098657b818715d606bc57a80dd15f21fe42098260821f2bdc0c38aeb035e2bd406e8af90ff210640878ae904c313ccce195750e96158c578410f830e2bac06e8af9035e2bd457b93f515de20ec1d184190ff2269c055810f11025dbc3a58af10ac6009a0d7c18715d6037457c88852626176cc3e8ae931fa14ec1e78ae107c6480c57384192cc5061e0c380dd15f20ff457480dd15f2101c0ce89cd0ff2221cc26968b10f629145788af70bfe28cc93a8cf2826749d405540dd83022bac0ce83dd03022bac0ce80dd0e621cac5778af711e62bd409981af15c211dc84c41af939a0fea099c18115d6067406e873115de27340998ae1080a0664322413383022bac0ce80dd0e562bdc3988aef11e62bd4ad28ae881bb06bc4d580dd15d2488c97b8ae703022bac9ef92ab15c103760d780dd15e20d9457a861d136a496c4d5922303022bac41b97770c9216542e5886115da1d2ca9684552a620b9c2ad40dd83022bac1fc81af136a496c4d5922303022bac4e6836515ea187406e8aed0bbe09846458649015614ec2a3853f15ee2bbc23791c10dfa0bbc099426183022bac41b826107262b9c55d921715ee2b3c5704365830247cc57541af83022bac41b9801030f47cc57a4181906e21640398af506de18a431c8af7030e3aa457381af15c20fac1ec836507222ba40af840b215e36cc1ce8af10e9e219485589bd138645148fc91d31a32320407e85e903010e761f583d921521554852839d135626dc9a4891d0f1610c21cec851049e1f74055850d14e50e461b28ea915ce06bc57083d927be242c66189ab062a21421b2c07315ea0dbc57b8187061b1cac013424f8fce32ea0c3c30d00e62bd41b78af715de1ca431c862907b22b54ca089ab15e2488cb15921f15da2b9c2c081af01562b842ea83eb030e057c20599432151061e0398af506de2bdc5778ad51356488c41b921f15ce06bc57083eb10ca1d2c9a985990b421ff4314830d32822bc4b158aed136e24744d9899b120e455caee853b0e52188c574815707620ebc31b8187049e0bcc26b80c10a7216f41b28799085a1b5c1bc8d4f15c50d961648a072cc10c360398af506de2bdc57787290c46066c57083eb27560f645738ad5135626dc9ef8867123a2ba4218840b0f16598a130c44f0142112a0d7c073253e2bd20c1c05d005501ce03981af0305080630687d1125d06be41b83d917de36c40be80150156506c903962f06ca2bfc3f5815f1541060e039861d106e10843208859139a069c57083eb285230fc57483d917de36c4a0d842f1e722b9c05587dd06f2225413096ad1a023b6a039c0731be620dcc8d89a7015501ce30e88370842190442c83d91b620054055818300e62ba41f28479240a0e1c3ee96ad15c5060e08987fd0c7e186c9658069081a05942ea818301f203c452941838c5a3fa40519503005505f63ee87e7079101ce0cb839923ba4b1c42a400b871624c2003c17d13e2002c50c800700e6060c055987f13ca0be4a8b89ea830705f44f8800b1432001c03984f10c6211642b9845d0c3217140d0818313d6055c41f895712aa25144de858325ee03948ee89e4830705f44f8800709e215f40d085c5073a002c50c80730ae6116ca0489e5117e0284956417d89e2002c50c8073000e11640c180ab0c3217140be945913c9060e039800b14320fac278800702ff58bc3ee941a82fb1ff41cc810b0bc618642e2910112ca1b8cb6f8e110b05002e00589f102fa27ac42287f900e6001c6b8974113c905f6039800b13e213c42b9845d02ae18c430e86371076258c4aa977711866702005c007138e283a003c00713e2273c039800b194227aa005c073000e27c40bd84f10c82069c4e7815f074d00264348178800f001c50c84f100e6273c2e6857308ba1874bbb89630c6e0ff44f5400789e2273c1868a0102fe0304003966b13f64d848958a13225e27da003c9cf061a0024003817f018a) (q (ReplayFast.packedGroup 6 0x257c3ab85151c8e0a7c1518f631f4a0fa48c14205953a0b820d7c299053e199c0d782051c31110e1e68dde885b0a5c14c98b488133e9c3e08fb082cf0b9c172840907420b840e483fd02ce10b4139c2e705ca2c620b3c27305c20b940e4840907fa059a218c2e105ce3ec47d287ab0f6e1ef414b82a3083e3eb47d48f7107520e8cad599e11b3d059e17382e507420b840b384a9164610b60dd817d1f6220647d7416785c20b9421880ab1fa23ec40dd8b15085a1874c85817d0b2e059c57d44318b8a10b40dd8fb110321f9c7d7442d962a51fcc858afa88130b8417281c904e610241ee81bf85c23e640dd81bf08561ba43db908e88571dfc14d8299052a422c7278fd900b25f54ca58709210e1ecc844440985c20ec43e0908f07fb0f7417043b187ba4212139c2e105ce0b941bc83b1039209cc14b829d05460a941fe85a30f822a721fec1c907ba101c1d486b1002a0de429d851508120ff4a2b853525ae310c271963312ea5824191440986f20e1c456837d007636bc65144078d9a38aa1fecc6906f63162139c2e505ce0b8435885e303920ff4139842b0d620de405d840702de03d4204442b84e60a6c1fe82e505ce1ac42f182e1039200541bc83b11bee5de454187bd154d1026a4c87ed0cf61f4c716440792ea0c8cb04919d2382006c07091c684e70de41d882e505ce0b841fe81c9153a1ef43d5865b002a1ac451785e332162e2cbbc815f077e3b2452f8aa718fa4ecc0db860501c209cc0a543fd802a0de417282e70d6228bc17081c907620ff432d80213216378c5c543fd802a0de417282e70d620b840e48c430d2a5b1405389a102ea011c4ba8d1f06450fee58c8b2300e62c9a139c2730fa22f34b1e43c98f7e1f0441543b1802a1ecc3db82e105ce0b9435888a10bc6558c1d88d1b0b7e16dc38987350e2a5014c918c4315590ec63588a5f2ac50ebe1f483e716210e9e58a839d87d20f9c6054391834e385a1b2c92106bf02546ef81ce867b20a419e882a86af005452f83990c950a1e1bc86b102263c920d7cf691f8608146f441918b0a3f8a0c3c0a7052e21f48918bb882670e6c604410fa3e60d7c0878015110a176c31e862930fa615c099953d030e3c8442b986905460e44291887500b5061e2ed87f9110a0d7c6cb8133196a0e841b282870ef60e9c43f413386be043c00a88850ff2176c0d7835709860ebcaa38f210d5e04cc4428d9707420de40d785db06ae63f41af810f0fba064498982a505360b7432d818717be2d1c5a5962307c2517c6134187830e2d1c57b41338c520d7c0878885073a0e5c30b8841195204ca1cec015148504ce442835f1b2e06441bc83970c2e308c05c869706ae0d7c14d88850e86176cc7e987d054e1d2c0d7853b1b2e0b240998bdf07b2403c3cb8e551c463ec42a58fe482670d5c442835f0c2e21d40d785db31fa365c5ef8885237e176cc7e8d9702650d5e0d788851b2e0d7c0878d9310821fb4b138f9b1e421fe443f8297073a66420d7c629110a176cc7e8d9706be0b24087801503221fe431e857524ea1fa41d8887f30c6364c53a8357147220c46ea8d03185e1b1c65480fd2a9a5c9c35881af1632377c32386e6835f06bc1e580dd1b1610ac3738bfa8763043c00a8a2486af22140c8835f1b2e043c1d88223103a18a4c2b987d0bb61fe41ab817113510ec61d087772e4d0ebe4a48616874f0a5c1ceca9d05b90c8e1918e9086cb08bc61a435f8c52221400a810f06ca0d7c1d38a250526029c8f982b12bf6215cc888bb931ee207405c839d055a07c448f869707410e762ed87f9110a20c41d3836506be0a4c329985723e6130c15895fb322205c4c7e877b055a0ebc1d8839707390ec61bc8b9707620f24b2d8bde8793251c63043b1975e2eb41f192d2875f03f4cf1933b048e2e5c07f80dc874f615c1af88850ff2618cb938171073b043cc498885314d0d5e1ab86d28723364c3078015032222143fc85db1e4220c451c8a750d8a63321afc8850bb6194c087801503221fe4357839d10620d7c6c98a751082210c3f68ca918520874146802706ad0d7e3bd810f110a1abc1c89857002a0d7c31e8a4510ea15421afc391110a176c329863d06bd0e7608786af0722615c44285db0ca600540c8863d073a1bb43818a750eca0e9c1af8568874f148c255439d821e1abc442801506ca32a417b8c110cea138453a439397ae2ba21c8c10f17da221416a83650526182c15895fa86cb064444285db06c90a1e44285db032254f4c18426187b20f4c660410181ba03fc0808afe830f2e7c5e39203179d043ea00930b002a064444287f90bb618f40c3810f04c208dc37686f9072e28d453a82ef13ae4c4c2bc926f060a0d5400d8495056254f414342ef8e3a1c441494287b0620a4a130d8f7021e061c98582ef110a176c4228261030e06441438365881260c2143c095050d0986087818726160bbcc7b826085df064444295fb1b2644f439982b10525098644281912616061c08783a30bfe182c30985db0ca60984cc8940084c3637c89e873305262cdc3bd80270ad1043e0c39401261622143fc85db047a0984aa3810f0c2e17fcc7b9857012a110c6ef884c821f4c2ca00823d110a09842ed87f92a8e061c30b85ff108a615c6c098f7021e0a1e5748bd71099043e44287f928024c2c11e81910842) (ReplayFast.packedGroup 6 0x13b20cfc19f0a1a1ee43d9801d05ce06e405281a71e720b846e684cf035d067e17282e705c206e400e80a5034e1ecc3dc819f1e722eac6218ce31b9a06bc2678d291d46011c2da892f1b9216320d7c2e105ce0b94265419f9c5e111479c87390d52338c6e684cf094a5e7458d4191803a0b9c0dc80a5034e3ce417082e502ce06fc3b697a5030e3bec3d987b90e721aa46718dcd099e110c1c940a5876205641708113085a007454e863f0226105c17381b9085a62d405293a102ea05c417282e1178a0a9c14f98b7003a1ecc3dc81910ffa0ddc0d79189033e20a412a85df03de1f643438a670d120d941eb90cd217a3f9486280cb1c4507be0ba918922fa11aa0cfc81f033d06be1e2818e833f1a9c0ba81710c7e46240db8ad70dea347a0c8c7b312ea25fc1b686a706c246240db40a5803a5ccc170867f0d062eacbd797b70b622a74425917c803b06e417380a5035e069c2619335053e06e417381af034e0074261841706720b9417087ab0f821edc3de82710b46199c2528071050e0f7417086670efe067c20386e1081206ac4bd9593032106be00e832705c100760d7804705ce0b840dc87b704e2029403881b5052e0a6414a80a72d8a379c0ca862f034e138469a81bf1786276c5dc83bd003906be052827100e21ef43db87c10f5606e417082e705ca1dfc0d781ef036a0a5c14c8295014e06540d383c883df06bc13882e705ca01c43e087bd099e377c17081b90f6e029477d81a709864cd420b829f1896196c0b58ec92ee60e4c1e683e5033e2c9a0d7c27100e21f043de84cf05ca0b843db800f08da07bc14c829f0b46199c2528b1b042206bc0cf44c3910606fa0f7c1b905ce069c17282e10f56029499a8167037e19a420e81ef0a960b1a236c2e10f6e3bec14c829505ca0b843d587c10f6e1ef413880710efe0f262678e391282135c28c827d1dcd0296052861304e201c43de87b70f821eac17082e705ca1dfc0b6815f02b205bc77d81b5052e0a6414a8c7f0cd61c1c0b39773079218cc2618f2a8793133c0238c411346276cb2142718f7a1edc3e087ab05c20b9c172877f1106148c13885550c2205b40af81590a6a0f2471c8efb28aa025414b849708da146476c8ecf1c7e1454257455585ca0b843db827105ce06e444181bf266a069c1018d3507924c8c04a805f0aaa1ff4258455585ca1ef43e0897884e30a6413844e18f6e0b8477d8203052e18f43de87b70f560b840bc8b37108a0f0c27094ff17865264359454b814e05b40d3943726ee2ee2291c1bf0f6e0b84172852302b2044c99a842d04e32f1413845238f7a1edc0dc82e105ce0b943bf81a71df60a6414a83c9012a125c36a846c8a3309f47218ee92ade3d421e4cdcb1ba209f46eb41b9911a043c17282e111e60f2462193230c520b9c90493790f7206e413884f19bbe0dbc238c46316ed09c635e8ddd04fa09c46fe4463964e01d406e41b9a6f21efc3dc88f305c218a4904845327de043c17283c918864c8c173829508c611c46ef836f164e06e40cf44719c4609f471d445d8b5616a499243c98b361f046cb43b194c606fe1fe83c908560b8417382e507421ac484787c1037e0ec21e4d90b079110c62f18bd932ce051a1e4c3c908570b940e382e0879310c40b3866d0cd20b8417283c90f421a9c39c8c4303de264459c8c4b058d0f260b383c90d5a1a8421582e105ce0b943bf83a1103213c40dd83dd08e237043678bc508b913c61ee8fb088e30f7454e829508dd0f2621583c90862059c336866905c20b9c17284f10cb614643458b8b02be17fc74c8179034e04f437886b30cce31f45898503003611c42d181ef07fa067c35e8b19094a0e7462b44f1885610c40b386710cd60b8417382e505320a544b980a702be13c402383a1167218bc23885231b024c146f3871f178634841ee8b19074e36d2291c15f02ce19b4b72817889e31bc4359442b82ce19b4215845797d639d2215c2e108561f0454e87c1052a0a640b386a105c21dfc1ee85f708ba3ec2215c1670d5a1a841e484310ce219ac33482e105ce0b943bf84f102d6146414d8299052a25cc3e193610a3e205c40484570036004c31789a30a22069c3018d0f092e10ac1ee8523214e3f7c728956f1f4910ae0b3868907fa10aa291c3dd0bee2c64c6c839d08ee2fea28fd49902de0f0a28cc65b1d922e2a278c02108ae010c0b78b3927662e2c32d4457a33a0c8a215c295210a17dc21543c9911a61f41e487c105ce0b946cb83a087931f043df87b911e610c40b382e105ce0b941e486af09e20a54493885305ca0b9c17083dd11e6059c3368d9716261ac422b910d18a913c635786e91b2e1ac2271c17517a510c60b3866d05c210c43db86a70d561ce401096da88630b8417281c705460a7414b83df02ce1a24170877f0752138c3338a9d0f82168c1fe84310376655c0c844e38f7a2a72270c41302be21244b544d7833e1b2458d44c39d9e09f486b8fe71cae389c2e990d088eb140c351446fa196431485a8fe50e5a388a231cfc51f763dac6f5872d1f95117672a90c512863f9222dcce30a1a25e20dcc27d03720a54537821103f237d20dcc27d04e206e433382111bf9115e08782e506de2c9a227c56530311026139877f1f3210247d48fb110321eac3db8faf1f5a3eac34686b70e121f7c36d897b11c2))) (q (ReplayFast.packedGroup 6 0x2c5b3807f01ba173400f80ab0baa18b42ba8b6b13de4994afc87dd0fd61fa4a8188372eee5a446698963169e0f74911815f004e52ec253847f034e18fc5108bcd14da0f7c20693d5167d01fe00f80ab0baa18b40058b6716d6646c07a8f8116061874a148b4f02be486423b950308fa01fc1cf808b27265d449eb84d3167e14ec947407f803e02ac7c085d50c5a03d40058b6732362c0c5b5861d28522d3c0af9503243211dc23e8b612c5e1f744f78b1905da033c03f84a72d560f7439881bb19e23eac1ef987b1919033e0058b67003e02acc8d8b0316d61874a148b4f02be03d40779031167e0bcc1be8dba80ff00acafa8399233a189a00fc00b16ce44044b286e3050e002c5b385c50c3206e45a7910112ca47e4371857d16d620dc950824f0fce0c6419283dd2dbe009c2328d6316c22b345b48f1316c62ad43a59107183636ea005c00b00522da400f8b610c521ca403f80ab019e2cfc0f3819b2c5606fc5af88fd1379033e03f80ab001600a45b4801f16c21ca45b58837253e053c102407f801600a45b4801f02ba066c0f38b3f0ffa27bc03f8c4909f101fe00f83ad02b9002e5b1800b003e2d8c06780ab02ba066c58189ef132a03742ba85db16c218a431c8b6b111a48245af84870b9e17b400e8b3f0ffa606c03f8c2f163250f4c9b8bf8819f007c5b08629001622349b184a9241214ec06e8b5f003a03ac26c401f91e6007c0058b62803f23cc5b4862916d627bc00f80dd0bb628240cd883702a22c0c0f38b3f04e64c245cc88c311921b8c8fc89c510ca1d2cc289903019e0a1c05580bb227627742c78cbd004d0a1e9cb80dc84e72dac41b89ef14ae09cc0558287069d09ce0af827282a323cc5b4800b16c6176c504819b03ce2cfc581801f01ba18a45b5883713de05440ab8287169e0d3c05582738aea02ec89d8a69016e276a0f3c14f01ba2c0c5b5883724fa0fcc9b285ef0182079c5cc914716be12142e7940883cf2c0c5b5927d0bd261bc5b0414f960618a45b5883713de068c4ca801f2c5602ac5b08b5f0e52079c47e88f9167d002e5b4814f16320c3414e82e5160609cc59f85db0ffa002c0d182e680172c0c5b589ef01ba03fc005838b16be2f7cb758a7916c10c365b58b690e9e0b840a7cb6b16d21d3c4f7814f16060a74187819b05ca279c19384110cee3cd2172cb6916d620dc0cd8027253e2d840ae8c532c2e2cfa0a7c29d04e62cfc1868b6b053a09cc59f8b690e560d840d180dd029e2d3c1728b6111360f742a0907286c32da43958b6b053a09cc59f83970bb618a44f795dd06c20b945a7814f01ba337444f43618a262da45b5883716c215a43118d9b2376374a193c9ef061e066c4f38043336e0aec158848d310e129a139cb6b106e2da455d89bd23f249f42f48bbb16d649f40a8883705f22d3c0bd83390a2627bc2ed827305ce02ac0d196eb01ba2d842f5855f16bd0c3614e8b6916d627bc94f8b03061a2d3c0a780dd034647742538c86861b27bc025942e853b2dac5b48b6707820a745b042e78c522dac41b8655004e14eccd98b6085cb144c5b5829d0816057c4248b690e9e1cac1ee82e105ca1df486390cd1e6a2e6c600864f072e476a172cb6b16d21d3c17083dd0e560a7431c89ef0cd2311c40396551e66432c2a2864f16be0e5c4fc8b8285c30f745b4872b1632049c61181bb206e40e45138f7e853b2dac41b8b690a262d9c67a861d0c9225948fc802717762da2143c30d16d109ce59f8b0316d64a644e0893f24fa17cc2f485db0fea2d8c13981a3096509ce5b5874f106e18a432a853b0a2e121c5af8e1d2c2a2d82138c62d001e03e40d7425582160e64079924083cf2d843948b6b106e057405581e723ba08161a780dc83cf171c5b5883701ca38120dfcb6b25324f545518b0282bb18a48a48b6916c21ca43118b6b106e27bc4ca96eb01ba2d8cb15815d167e24649d58b4f037e2c0a0aec9950c52176c32a853b229218e43fe8115185e06bc4ee815d094e650c4c38bbb167626cc611875b13360e5c7fd41bfa4262cfc5b5962d336a03045b194d5256a2aea0dccb6b16ce50a460e8b0331622cfa0d7c1792a0624ba08ac7fd022a5bdcb80861a833f2c6c2a48b22811b570c046401d885600720c8c15914b5059e20996e0814b0114625401d82ce1ef400e85e3110606fc3fe8399105e0b843db80a50dd2612c08586670f82168c3d582e705ca1dfc1fe84070d6e064414f829d03d2079c1d4865b15e614543ea990b22aa067c1d18ec9095a183ccf186890a6a125424b86d912f645fc4af8d9f0eae1c24804419f9c964b5c2578cdb070e300a0c8c2e102ce1eac3db80a5003a1f042d183fd080e1ef42f18883037e1ff41cc882f0fba042c0dc82e5194e0dd42fb83df0546102c13983a91c96145496b8c77283631e20c3ca572b822eca0b3c167030e339400e4167830e1e8400e8167037e19c43538a1a830f0814052c01d0fca0b8414d81bf1106061a00ec1b905c20b9c00e80a5034e381c00e82e7037202940d38f3905c20b943d987a10f72064414c91b9033e06bc59c815f008e262426785fd0a6a0f5c1b241af8322067c14a87b3003a0b9c0dc80a5034e13a42868f491eaa37649af8eec833f1ee43d982e105ca116a0c8c7a103220b9c0dc80a5034e0b8417282c9033e51545e282c70816) (q (ReplayFast.packedGroup 6 0x5bc0bb85fb002a338409584a7072e2074406881f0c7a60e43b694c90f961f4c353949f1f361a1c4ee8dfb1a5904ae59b9886824301b400e82dd045e20648f2861710862e6c0b88973024101b640f863d002a5eb4087880d103220748f281bb003a185c3a185ff0c16183c42187d3037e04dc09580f501da03cc01b99e31f361fb44b986ad027226848b19859092201b4288853d1572073c632997b0946439209ccc23094d01b607a8135025601b409c41bf903206ec3a191e51b8e203400a83a1332229041bb94a90086276a0ddc81923ca371cbd6801503760e84cc88c7114825c9c35394a905260ab402181be8377207440c880d2f5a207c09b812b310a06ec48f90f533c64ee4afd41bb81e603b407a812b026e20648f2881d101a043cbd6881f002a06ec2ff860b0c261f4ccf18f9b0fda0a4ca6486ad166e029c013916331561d74874904d21ca1e3c59241bb903260e40dd8293097e009c5fe41e58d4e46e41448bf512d506fe4ed8d1683772064afd82b127b5043650e810c83730074b4e41a380ba018415e8cb1058906467888f591eaa3bb464c8dd882bb07447a74151803a308a0a7c14f1f6e0c6c7c9414f86620c5c83a4139802a03cc07694bf134201bc0138138829b0b3c00f410985a2007a05fc1b1036a0a4a05ac71f0c2901b61cf84311c8a308c1494065955263dc00f80bf31ee0e640328977246e04ac07981a3083e365c408839f0c52452400a80b50b36177431c806d021226840a6802704b204e41e3982f0b81053616783db17a6308c6ca4109817e48dc09581a3073e18a48a48639094e029c87c8431184609aa036c0bf31ee0e644bb92370256068c6cb88191022208c1cf86292292166c2ee99e3077201b425380b70862308c44d829280db03b407980151342458c2498139204624b41a285070d65019605f80151b2e20440a8882307320e7cc7b86290346452405a859b0bba01b40a68179028e028c309815f021216e40328b8b113e02e4294889b059e308c81f414d80da365c05f8811002a18e407980ed15160534c2c957a829b01b405f8399034663dc305860d305e2a045c58d4480db365c05f881107320e7c00a8629034645242ee98f70c72053491b812b029e4ecc13189a100da182cc179190829f02fc0a692370256068c6cb881107320e7c31491490bba63dc31c8b8b029e3514036c5c1092201b42499145058e0b146118280829f48dc09580ed01e6068c1cf80150c52452444f802b094e029c218889b0cb5053605f80151b2e20440a88399073e63dc31481a32292057c5c5814d113e24bc02280b91136308c560414d83461774084816f028d02fec7b801f0372068c0a785dd03220534040859b017e310c6278507133102fe0d181b91e0638340ae80ed002a053c00c87730bba06440a68083010205bcc7b8629229202d46cb859b0a7618e401380bf0e0a107cb1883c70c16117c516949f037606fc0f2838723350796794901f063640920dfc2d1233506ee7998f270852595a0dcc59b002a053c00c81a30bba06440a68083204638340ae80ed0ee60174031808102de18a48a48d9731ee18e4611828f05020a2c01380bf0ad21c140dc87d108be263c40786b314bd06e6304860b0a720f1c1528b8b1ac9053e0d18e0d02ba03b400a8629113e00ac25391491136029c2ee9887029e3bea0c8c1a31c1a057400a86292292177431c85b30b7e0424697889f094e029c5f08e2882bb00540d1862902f24904084892e82a3068c2ee86290c7204dc01d820102f104e600d849122c615a205fc1a323ba03b41cc87fd155e042c12a80150c52452431c80bf094e31d416f86c3068d02fe0d18aaf23ba1ff409c862904aa45242ee86391312226c652829318461d6cc6b80bf194d053e5f099632799048677d82dc81df3cac79e827d1d9d033e54c8dad04f609dc7df407f803e043c03f80cf096602aa067c0cf169e007c5b3807f01ba173459f89ef2eee259c45e945b01ca35e4cde40cf967e01fc06e8b67296a02ac1e985cd19965ddc3ee8967337a22f4ceb407f967e01fc5a7817d16ce187400f8bf32a922c0a03fc17d16ce057c0679219015601fc5b480ef12ca24d48fc96ef004e2d844c98e25159903be5b48b6702be486405585c50c3a27bc321952528822d7c5b08cc9140a009c3a5839f05c1033e00f817d16ce065c581847716c24c545b3801f16d25fbc4b291f92d5613ca03fd315003f002c5b3807f01ba173406780e5003e2cfc1c2945a803f002c5b3807f01ba173400f80ab0baa2dac41b861d01de5ab43ee87eb2d22334c5a783dd02be04840388a77072e07946ea890d05d62252090c00b16ce01fc06e85cd003e02ac30e80ef2d5a1f74b488b4f02be2dac41b8cd307ba1fa43f583972eee259c45e80cf01ca24e40908b0301fa21da077c0ef019e039403f80dd00162d9c58c8ddf0716418a077c01f0156033c07c80f101ca002c5b3807f01ba17345b589ef0c3a5ddc4b388bd28b62cfc0778b4f2852064458140ef803e02ac03f80dd00162d9c2e680cf01ca5ddc4b388bd28b62cfc07c80f113de057c0778a5b160503be00f80ab00fe03740058b670b9a033c072977712ce22f4a2d8b3f1182057c5b588370c5a11cc07c80f10baa15d44f78939302e01c41c58b192d5a1c0c2c38a55314616d42729162819f) (ReplayFast.packedGroup 6 0x158444a408580ba018c03080a7124e068c1628265010a1404283879d0a66311c3be863d05da17ec54f408593322de44938d3b010a0c9499540c9863634e2042c92700ba018416280c9046a3c0c0428133069e1db400f434f826622543fc8d312655051617688948193659c09989991a46141c3ce81271a722b6c22d40c7818e00140644081810205121a3c89311f50cd6bf28ae486431eec2b6427584f609d473f430786420c1a136ce8304da3a32193d037217e1e2486343258e92140c51d4307affe0c1c82a4321affe09ec136901a86232604864430784ea3fd2173c721153d04ce050819d11220b9c1888999008a029c099844b150e19ac56c42e7912202840ce830716420b9c4cc4307912202841908307293e35ba190c0a70642112c0ce899907362f62190c19d1c362a1c56e89988637353413d8d40862346e47098454860f527c0d642698f5e1e74b8c8a6684031e343c99036835b06b4183817502e20804552845484030c1c0b881ad0142005c0ce80a11ad60c1c0ba816d1ada09a40e783bd178606940d689270142067440a888f102e0802183c0a1033a06b4134899901420b9e6d1921a835b09a4173819d035a02c422a862f01be05e4223897485cf06740d680b1060e115431782e7129a111c6f24307835a11541839028861b46e41de917c860f143422a42e7835a0b9c22a80a1033a09a46d191b9077a0c1c8be81a11a450c1e0509079305d0b9e0ce84cd0163184c303860d0c020eec058427d84fa5bf20d6c19d035a0b9a176c84517710bae19983351f5509f63af827d04f240ea173c0a105260b9c1d98cde85cf028414980a7033a35ac6b68ae518fe2ee433d830707fe016c22542e599d203ac5ed42e18c76519a0c7ce67066a3d0205ac18f01690126cb680df1642012420d42df976a31eca5c8c6285b703c4cde42c78e1612f214ec5af0af23252147c5090b190a1e03f838901b909ce013856e84ab35e4b174147821615d407a862d1f024b1c2eb944f2aae0e540a38063222d093e70a8dff1bc108661cc8d8e840f08ec0a842058c7a18fcad1841f0621079e3de823d1845006600c801b30be099a083c1072f7d064e8498e9f06424172092c52f316903861a89588819f0a6cb8140b38732049200bc7d522aa009c3178aa532a235ac6b6829302f2073c1de8bc32bf2005c3349608802f1f548aa80270c5e2a94ca88d6d1012205c6b5881902f20a4c0e780b7017602cc07085c105fa006c40a83bd317a4b241d98ac1092a005c83d87c730720acc1569111048a39e404bc3a71631005e3ea9155004e18bcca88aa5102a081c40c8d6b1ada0a4c0bc81cf077a62f404b810f0326005a04bc62f0faa4554552802732a202ec0bc8815103202dc04b82931ada005c10380cf110e1c7c0c98d6b3179064e3c88d3725924512067d9511ada0a4c3ea91551012205440c8895032631fc05982fd108a6104aba857b317a0ab4067902b048a39e458f8cf50a8e636204bc027014218bc05d8ba910320c8c3ea915502f2054440b8815016e005404b81e70a0615b4c0396d5034e00ac31f8ac30af662f418388451129079e01380a10faa45540a888171012205440c80bb175202dc3178015112a18f40c986870d5a14440b586092c9a09243e8802b01c25e1c5ea8306832718f442184df280a354a059c015005646743fe843c812f05c44ba87d5014220540a8809722de0c1c00d802101c24fecc1397873252019444a409782e225d440b8809102a00540ba816d2aea025c05b80bb135e60bc8ce80e1112a29a4356930c812f05c44ba87d5002a05b40108c431626102c68897f527f621240d3992900761bbc6259124802f064c0b8832312ea1f540ba816d052635b470581cf077a016c05984dd012e205440488172aea2f0c4938c431626344400b81e7034a0806c5493c10eba033a0f3cab3034d025e0b8903d012e3e32059cd6d0326382c0b883230526073c1de805b0766029c0b680b3317a033c0f3987d089a40f41eb8cec83cf064c6b68e0b02e20c8c14981cf077a016c05380b309fe3e0c2748975102a081c0f38da70682086468a41e782e225d440b8809102a05d419181cf077a016c05380b309fe57e40b698bd01760ecc3e882010342079c6e7808e840325d440b8809102a0c8c00a87d1178600acafc80e11fd22d2c1008fd3048a39e41eb8c6e84032d2c40488170fa25c4c4c6808b06fe0b6c1eb9024832705c419189750faa00540ba816d0592064c1498d6d014e073c10083b3077a09940938ac113e6275c12286fb0076249c15682ab169646745e184e325922a340ca80e1019e08144048817110226345ca808b07d20b6a102d90f30fa0ebc664420182e20c8c1de817502be25d43ee81a503422f0c5c88af72bf247b405541e782e20fe422681a115ee06945c8819912ea1f7440a91ed2cda11dc62641cf814e2b945dc805a837f05b41e18dbe8377288452941939bb635820aed77f166d04e63be879082571dd44b8412181d60372036c06d072e20648f2881d101a043c090839f103e0054021817102de05dc2fd81930256009c419813917fa06ec0ae9027043a4f043ae81cf1e123d347a58c991dc905761cb810f0c7a0a4c0ae8247055a225a0aec1290fa264a4990815c837762ac2b5856f0252639209cc06d073e048440c91e502e2))))) (q (q (q (ReplayFast.packedGroup 6 0x45dc66e400d80e20f247108fab0062394c02890cb07fe101c0a881f1001a036402882951fc6561c46e88ab116a01dc063811902f6069c79940d980620144289851521721f0423a856d0ad642cc24b84e901b100360f88fab0062394c0289009041a13a400685130a2a42e43e085030ada42cc24b80d98d3a5542006c09b03e2001c7d5803100a206a46b380c51fc622cc4588223001a465c84480d9081108367299009013607c40288021041a359c0628fe31162088c8cb90890813367ccd08ac9074645ba106c5130a2a08343e090b8880f0a040139009317e144c28a90b90f8215aa1ffc05107fe05441409009317e1454b2a43ff80ca0374799817120e63ab408d9089047a088c85f8cfd1fc50ff60a883c98142432a1e3d0891046432a1e2d5871fc50f0e59682848783208c84443bb9696129403e86e1070652421dcc5130ef90ec686482eb075f05c475643a98d4206da1d3c2d905ad07f60fe805580aa1b421cac217041242fc5968faa872308a47f1435d8f76432a16cd0bf0b9265b4859426b80ee229445588e1115e257c4789587018e1d6416c8fe307d60aa48544269812a118c71041eb85563f8a0c7c05d3251036e0c78b2101b6226c5cd8d5904d614043898a9e83cb15e413581b50e2e1a1a0c7c18f1642036c7c4418f9642036c6ac826b03d6063c0f241eb8e261c5454f41e59642036c1358d590d4e1d1c2808a9f0fa60054343418f8f6a19e41ae8a3f016e07aa06dc1b50e2e1a9c0c787470a0e140428780db03ca029c63f816f02e204cc40c8a3f03d627b4ad0801e83d719d40f589dd1f35036e06d8769325d036e0b880a71642015c06d41eb83d609a21c2d0b5207a395486290cd0132388a1bec79f3066159a177c3dd08dd067e0cf8b1c845f0114ca88ef132e6430c177822f210e3cc40b8832d1d550bbea4f9973217e011481a826f200e029cca890c318820bbc0b88f3085df65b485885911d5615fc055427d888e04ca04bc27d003a0df43e6888f04fa0074149838506fa1f1c3b787cd111a220c0538cb10ed20e440b88e990e3e0eec14982b11582029c65882ad05de0acc6b58d6d017e05d42a88bc301761acc5308a77034e438409e891f012d0e4600e8998870b00741c2897484fb007414982ed14e609f43f380aa86fb00741be438b839e26621bec6ff165a0e2c1be882307ba355413ccfb104f2432a1c5c6ff165a0e160b8899886fb1bfc00a8b2d12ea2fac1be880f10421ef46b682931ad60e14053816f02ee05c4697894c870b1b9437880a700ae1bfc5968975008600545f5802b0dfa28b400c83bb280a29cc27f916a86fb1bfc596837d238a136c3fe845686fb1bfc596897500862fac1be97b301f50df637f8b2d12ea010c5f5897508ae669c07d402387b6008a090c121015506362d68827031a0ad4151824686ef006c182424f9a2a093a1bac01d2991060e01d80a303050d8611a897c869f13ec6c643259d0e297ca8786868323069c0c8431b803a1f22176c503008e2ce214ec0a702da016cc5e9742810f1ff40434265a3e60192101c3250406223447991f305da029c02182650cda19d42bc867b0ea2015c63f829d0aba0c6c19a89751f1e01941d043358faa287a18dc88d11e618e43e285512759099619282ed008e00ec2278203021e47cc132829d1b4e01942784265864a09942be888d11e6176c38b8f9b06361d1a192c2650afa080c47982930ea23e6c19a4265911a0994192848333061bd2192c8f304ca1d44101888d0bb60c9419a8f9b0c4a37b4a994335866a0d3c0b893ac869f22342ed8e9912ea0c24ca2859d06a21ec4a889362866b23cc010432591e609943a8888d0bb61c5c3a386a70637551c3fe899105d90996101829305da010c023826485db23cc59c426584060a748f9956504c90a76149888d11e61bfc6c38a97052f249c1234265852623cc4938da7089e0194c6e4203838e2234cb68c2911e6176c0d7822f32a22efc3559809275a05c4055830707ba26020d7c6ff1a361abca0a41a3894e27740d7418f8d4e1d020aec5db1a35051620f973c824b4c743b940ef831e3b3a042c1250b81017e01d80a7124e18bc02f817902be04cc042829723722cd2042c03b014e249c317817902be06d44d181a302a208c411d928c80bf249c274813302de02140a8829b046208ec11f829700be1edc69f850d0a0e03bc6a88d4b1a7a351c6998c911a9103be8dc85070c5e04cc18691c32bba225202fc0a7007606d4099816f010a0a5c2cf8151047e08ec118829b124e18bc02f839101de00740a282031a6a13a4c5e8bc31c72332421184491e6103265728e3680bf029c0b789270c72387402f8ae517725014bc1405f8076249c70e808f00c6017c042813302de0a5c0a8823f047608c4112829b0c5e06d413280c902ba57742ed850333c6297c40486b282bb387431c98bd0e925e0a064c265036a16942d8860b0caa411414e851f1d250216042815d1a762664599808502ba00ec0b7892701923874192932b011d03264938133019218bc05382b104ee2b9427d84131b0509de1db8e3682bb249c28091b90772527c06dcd23153e34cc69c82771a81021601d80a702de249c31781b502660214047802b1c3a15ec06d80df066a057417691b9152a46446918847112a2f3453342ed9c3a18bc09989990a9e) (q (ReplayFast.packedGroup 6 0x1c3405188d7119a008401a90b308b21a744ad87cf002a0f240208ac902a2422412499a106521a84756804321e6371c8aa89db1faa29da020cfab00623884006829f1fc6567c46b88cd002e008401a88df12c21aec86590b30142079c85f86910073128c36f40358a06011c6254031801a00c41e48017001a3eac6db8db916ca08ec1038ead006a0a7c14c8fe32012094c07388cb268a42fa00bc00d1f561d2c85c80171c42017401c805500e20f245b2823b00be081c75690bf216e00d434886b7268a234c4b086dd092e12740488041216501c600680171c4200e40388391001a42e400b8e2100721d2c02a90370f160a4c03d8fab217e1a4405f81830076028c02e8db71b7202a49c884970ab2310449784e92a5a18bc06482af000255a485989e7263a0ef45e1407b848201c60548c3680ab3eac02a9037052607cc0f540559f56017c85f81f900a9017e6db8db900761e9a02bd03700ab0a7c7f14039801a005c7108031a1123eaccd08329002a3ab406f8182802f00347d58017206e00c402a829f00723f8c84486bb00ae1a2434e869b21664324cd083290faa3ab46e390f30b0e51c202bcb71067e1f8a02ad0b90e9642fc85b8691284100e60188017206e00347d5829f1fc600e414c9008807307dc12988cb2abe1a6c40e90c88063005c81b80391f56003414f8fe303ee00c402a8097211208f41fe4039802e40dc7d590b9217e1a441e4815101963f8c11190890652017a00bc071217200347d5874b05921e2c1048293002e1f1ca918b24802f0034164829303d63eac01881fd012e0f1a006cfab1ca6003481b8293002e38840188209007242e428a878b009e0b5c47788eb119e257c7f8955e809f40dc85c878b1ca6029c3a58db71b72013c04b908900ae3f8c46a97d5094a127c38390bf2166099c03d850b09fe24a202bd03721721e2c72985150e9636dc6dc80570a6e14d4bf684910bfa183c3088989055206fc5e1835321662e3c04c90be80af2e1caf28b1e809f42e43c5851500a209aa01cce53001a40dc00b8e211f56082401880510526029c6db8db9007204640fe80771fc6229c466802105da013c859908901320cac85f90c933420ca436386a11d5a0ea402b82e68073394c0069037002e38847d582090062014414980a70e9636dc6dc80dd00720bb48598099217e025c844804f1fc655fc46a88d7092e248c04e8043188205dc0b784fb04ee0b1204ed0b31d5a03ac05590e32aca13a486587bb0add025e08d805f9d5a05c4799404f801a40dc72980171c420a4c17690b3013242fc7d582090456013c1ae8b24809f1dfc093827d219500e629d9037041200c401088d1119a22ac47695a705ae125c3bf965504e50086a7c81c1217e1d948594017801a40dc7d5874b0072005c02780611fc607ccabf88d7119a008402f81c121663ccc28184bb313a0ec202fc03b0526029c6db8db91882141427d82c5219609dc0b6805e80433eac0069037002e01847f181f3009e55fc46b88cd007200843bf803b0526029c041902321661a740e08c410a0a23cc88f90cb0642652c85f40178072008401d800d0526394c81b8fab0e960d7485f87c50d6e025c00b808e812f082c34884970ac212ecac68927013e42ca00bc0bf007624bc81b8fab04160a4c053802b13423ab48188035013a4d1404b8017188102766db8db911962384ac08fe30652014e0eb90888073008401d800d0e961f1c4928e53001a40dc85c874b1f560a4c01087c700725fb428a80611fc607cca4940398efe249c01c8061319e3f8a01cc03b1249008601d800d206e394c3a58021217214543c58b87213614dcbf6875d0922166c04740218076003481b8fab0e9614ec01081f100a608b40308229217e0c9c8448691013a009c68490b30382234c4b0958d092e00e204ec293014e02fc6db8db9188224bc31782a903ba62f406490a916960ef419d906880a700840f8803b001a0a4c0538e531f561d2c6db8db91fc60164abf88d7119a027462082ed0c5e13ec85982c50d3a09dc1db80c702de056cc578052813b14ec0e090b30a0612ec01cd6550add008601d800d206e394c7d580211fc601640f9957f11ae233401c81c1216612ec811809480733eac00690371fc607cc72980592afe235c4918293014e02fc3a58db71b72310409382ed09d218bc27d90b3058a00e434e827708d224bc24b91f30ea5008601d800d0526029c05f8db71b720184b3f93230056131425a81052e261ff42e0400d9ca63eac6db8db9001a388401d8021050240248d888e5119e227406c90b9041a07d47f1809d2d02075c85f84bb21121a44859820f007243c2106c1f1044a0f120facdb71b72561c0fa81f92112039c85f40d9801a388401082812012394c8d888e9122256ac85f88e5113a00ec7d58db71b72432c06c95b72d02515408584c91be103667298fe32b0e07d41e040218e96003471083c91ca63eac0a8802103e2089411f90b71fc6250c85f4021801a38847298fab03522cc40a88207217e07c411290890d221adc7f1958711ae465c06389270042310c8048d090e1a367c85983a308b2256c3e7830b3341031e0f88e531fc6561c46b8923211200ec7d58db71b7213a405b850309f642cc01c846921c6125c2be8ac90652668400a8ead01be1f54185919d02e22a7cbc1802b076a) (ReplayFast.packedGroup 6 0x5b40ba90411129005e1289088801b066c799400580ca2bda001c7ab219500060018005001a000410d83fc8003000400b90368003000c0028001001a1d2c64987c6802f000485c878b000600640068b25043e087411081dd1c4242241dd90be8007001400090b9003200347f18017206e1e2c016802f1c4220e400190a9084e422411b82d88007000c00090b91fc6005c81b878b003200bc710883908420014006874b055e4024cc68859219600c45628641112900c60228da4800700bc7108fe3002e000485c90370f16001400c8e532faa51d43868003009e4022017cfe3002e00b481b8005001a00fc5998235217e422401780411ca500be02e874b000200140068b330f8e00fc85c90370f16028c052862f00722da421390a91e66062c06b84dd0a9d00b6006800515fa42cc00090b9002e40dc3c580190e962c943e38c971666072c710802d093e235200bc00507fa001400680171c42000485c823322060b6200bc005006a0032002c00121720064006828b050a40dc804878b000a55f47294005801a0a2c81b82852012000485c878b008a00643a580051c42005c3e3802f043e3f8c12991a4805f5b44013859b0e1d005e006823900610016006828b206e0a14804800121721e2c00c948305ae000c00288ef11d622a412980791fc6129412190be80033ccc02980011c42005c81b8019001a017c84480331632109c85481711d5a00bc08d80dd03fa3f8c15a8e5300a2178c03b814b114a0aa42df917f2012550c0e491b08067014c00b874b00e200cc00f832716d2220c3e2403380660032038c017001a1d2c0388033064d01c60068071006708847f1805f21123ccc0008e21002e40dc3b2817121663ab4019811b03f901c600b903700be422421390a90002388400c800d217e092c15a8e53013242cc28198092012026ccb6948280bf00047108017206e0064006874b00be08dc10e83271fc65ed447088eb074d017e799853b20e600640298b1906f23ccc0008e21002e40dc29d874b21962c8c02f81a701ba05ec0ac85cd05f625944b791f9123a10bc1ef807106724cd403d8fe32f6a236c48797eb07ea2174c00407b86a60aac91083a5162d01c658c8b1507d20f844088b2724d22c5a02fc01900a62c641bc8f330002388400b90371b6e36e408c812f026a05040cb8ead15f600bc21c81fd164e3f8c3fc839925f1014e79990cb04fa422402b80011c42037408d83ae8003005c81b800d007e00040ce8b33217e014c729805706923f8c865827d0082422202bc1a10266432a029c74b001a000401cc19d007e06c405180a5007254b4ab484050332167a01cd63f272206840404001801a00fc00b80190e9600e4804805300ae3f8c35d805f047242fc19380012722408c859868f00e2094c8cf4071801a06c400b803900a6060c01f8001272204143a58057014601746db8db9014a24bc03280ed0a0a227c5e990cb2c5204fcab482e1057e155c43988948003005c3a5800d00be08e419390bf00ae3f8c0299037007240243868019092e12ec000405f80ae3f8c029805d002e40dc01c90090e1a003401f80190e96126c2ec8497097642fc1938001a1661a3c00084bd09d2029202bc00d0362005c01c80530306017401f9037003236dc6dc821f069259fc0eb85e1020a12d484497130b820ad41b490a9077e0e942138c5c80a7005c01c9009001a00fc81b80191ca6026cbe88fe3043e59fc43c8497097642fc859868f2b1a25ec8bf8c0d2b2100e60068285001a00fc00b9037166642fc35b8039046a087c8448fe30082394c02990c91a4a25ec470959b31c1014e006803f175101060068d7511be25846928ba9219100e6cb3800c806b08c41fe40178032003400b82310466086c71090bf1fc606ac01a959f11be258402090b30d1e00e2020d96d0019005e1e48017001900d6145800c8033003401a81f1003100d60f8800d206e00d47108217072a42fc1428c10806b0034022903703e21d2c01a83491fc607fc85f83c3011900d600681f1006a071c1424035808242240a181f1001a0114caf9037006a1d2c6db8db900a642fc0ff8fe300c20d64b8940538082422400680451b6e36e43d34041801a011481b803503e21d2c6db8db9042a084c0fd90bf1c423f8c1e183492b6e59fc16185e1021612dc1b585c0806b003401a8e2103e2010400c9036808307c410b9561217d00d600681f1003240dc05181b1030600d401890be806b07c401f96d1020a017404885e11b6e36e410a81ff21123f8c15a813d2e26537c0ec84892ad100c6ab0800c80330f2400bc151051500367d5800d002e00640188e2100ba07c46db8db90bb242fc0fc820f00a63f8a018c20903ee015a010c13d211100666dc8db7001a005c018829301463ccc00c8e21017e060c010805d055e42a401a8fe30d7640dc7d580271a1242cc34e81c11196234c47089612b36422409e818f092e131cac690be804300ec0b8892702da073c27183bd263a40c4ab48553031d006601a8fe31e6600340188293002e3eac6db8db9004205c4756831d20d2006402f80d50082073a02fc2931b6e36e4abd852500ab016c1de81ce8033034c00c8041877a0a7201ac00d00620aac1494021806240dc00b8fab2f6a465401040319f5600c47108017001a06a414f829905463f8c80486bb2b3e))) (q (ReplayFast.packedGroup 6 0x847c491b90e2e06d40538d7b0066012434f86c703ca1a1c01682ff0faa089c01f897480933e2415582ad00661f2c49382ed07ba0e12020cbe91caa388c86290cd012640f2010cf89006601043d8829700663e2438b802103ba1d1c3368b12808300cc7c480a70e2e008401f951500820ab43e5822b075225d2020cf890066335449389de807f010c62040338e7a3e248dc85011af6143c01f87390e6a06d42838032807f1cf47c48d7b007200b4058830c80675454019403991ee36f2019c15f13d900bec06904c805b2ca4010d28b01b6629a00cd1f3111a043c314920900ca03745ab88f3003e0dbc5bb8b811622187c47986292412114a00bc5d7325500363bf80010eda00741499839002e257442c82c510de40f47d88fe503e6003200bc01d05260aa405e400da19a39547f280591079002e20a819480071db418d40018032000444690ca8003006408791f3004242a40058641158a019406e80010006053481b81512196005c3b383e7169a0e5c1c490888007003400c810f23e6008485481872f5e0e8c0058641158a000c00090c704b2314422890090fb2595401682a705420b747298fe3073a4662016c001218e0a4c10090bf0d4a1c62010c00d003247cc087800b0c822b142ed80030002431c6db8db90042107c19c87fd054a0aec15b82b1017e40dc7298fe320120b3c02c809b0096074c2e088d711ba1b2c8cb88b512da031438383b8804300648f9810f001619045628629000600048638db71b720e8c0af9139054a0aec15b82b1206e394c7f19009059e525c02c809b11ca239c44e88b52b02031435a83b8801b003400c40038032190400090c700060674010810f158a042481b82a5215200b40c3819b336d00b600090c700321904010810f158a000c0ce8109206e0a9c72982a11fc6016414d900901360a94854806501ba00b41c690890746525c47288e72196227445a8823018642fc1f386b903b500b600c8003033a043c00f40218032008444490ca8043000c0ce81f10032002c1b780650c523ccc010920904d22dda001c001218e00b40178003206d00be019802d0efe006400090c70596007c02b8347034a196401787a5217d00ce01680010eda431a016c0190c8200b4018c10f158900b60f88019059a40dc8f981508033432c00c827d211200b40d699a0805b432c00c827d00ae0674cb6802d164201249d2402d8032015c75695fd024100667998001218e00640169037006200cc00f8b030eda049c561807e806700c401690370032432c00090c7059e00cc438876d2152049c5c88ab119ce109c06e908910322b0c41290c916963824175812132da546a019c019005a40dc01880332e9e2c345c9819703022e4c561883732fd00ce00c802d206e0b2c01880bf2196000486388950f521dbc85c80350232069c0198b2717122b0c2a1853f169a2ddc5c08e090bbe1c0409040338b9a00ca01ac0dd00e6065c5884033906e5fa2018c001218e432c0bd81a7006242a44388019005a40dc0a688950f4642fc3d490b905760adc1588e531fc6402404d81711d5a00cc19c8cfd1aea107c71088d711be0e8c09e919712c2095c844865d09ed00ce00090c7006242a415d8e530562402404d8019005a40dc8658871003e0adc7f180590596074c46e88b5018a144c0bd81711d5a069c3d487a3217242fc67e8e2100662c545a4841f011614fc23b8cac806704b409e8001218e1da4158817105260adc20580330b7658841b98f8103aa0c440554033827a422409f8001218e36dc6dc84eb06c6200483483432c3100c60bd81a7005a40dc00c90cb0002431c0198031004200d421383eb21121db4260813d02822c9cbaa8b4c806b220c00f403386720f9c03f4031824e00c416783eb305a2e52016c0192196000486387ab02a20a94854829b002e05ec0d3802d006222548d596e12c6d00c6612801e805b0fb41f983e7169e059c5b540178002431c1538e530536402404d82a11fc601640a881f12d0a030c35c88b3217e22740f3801680330004863802d02f6006481b82a5054e0a8414d90a91ca63f8c80480590136030c45988b1113a465c4b694970cbe076c19c83e100fd00660168197003207c48658027005e42fc40a80311c42084c1e04031a192025484b90b314a202ac2bf83ae805f082c10b81ff005d008600090c70f561e8c81b90bf042e07fc1058021005f38847f183491f5500b600c90cb0002431c0d3802d0f561e8c81b8021217d00b68658895004e0004863802d21721dec0e8402d8002431c01396c68033000486390cb004e00b485c87a91b6e0062016c02d034e009c29d802f0eba1c3c0e88703239900be01681a7004e432c00090c70f4642fc01780b908fa592c85980ab1ac612745828b6d16e6580490e84ef16dd00be00090c721961e8c85f877f034e046424b802f006600c45914033892e0464ab38031811601f4710402f834e04643b5952907f500b60cb8027219600048638175094e00b4018802f21721ea444a403182b200048638db7258900be7298001218e056425380b9219600bc05f9037032a22543bf87a3217e425415b8fe2805f1eac16e870e805b0004863802d054e40da016cdb72196009c00090c71b7205d40ac852d10da062c854801f084e42240b88ead103266f40904021842e08540108e208033) (q (ReplayFast.packedGroup 6 0x159a01fd4150dfe0074ca88d87052500be00a802d0ec61bfc00e898b007e0074a4f8380805b1bfc00e87c5005a00bc01fc49911421bfc00a85e319fe4fa468d87f71f02299caad4039808a2e2c20f8076805f505437f8015293e0934122803b00c24efc497922b131616dc3fb87130e2a50147cd402d808a1bfc00e87cb0f8a000c00a8397007200bc2d485db0bbe207ca87802d183e28f401f85fd0bfe4fc4a4f80b902ee05d42b3853901aa2a2c1818b8b083e03ba01fc045002a1bfc00e87c50f960e7c01c802f0b52543c2d285a70baa176c0168a3d0e7600fc0af825900da246c1818b7b129900fe022801d0dfe1f143e58397073e00e401785df0baa000c2ed881f005a307c23d81f10ace0a24a4f803f05860b044bb841f045206340b88d5700a23ae4348804106620cbc76040519f9a3ec41998e7c807f011406a81a7120a35ba016c507003a00b201cc01d002a1fdc3fd8a6b14ce00b625f8e1f005900be1cf83970dfe00743e587c5000600544149547005e18fc0ac8051183e1cdc683806d31265b5c01f803900f21854253807b01aa14e42de8491224e05cc98e802b0386629a03dc01d0f96307c3e2873700f2129c0ac863f002a02e40f78a9f024901e60ac863f0bfa50c42fe81590c7e00542538521094217040098189129900e637f8829003a1f14aa3802f00a21cdc001801500da5b5c683828902b218fc00e82bf19de02e40f7803880db104412c8c8f1831014637f801d0f961f14283801d0dfe1f143a38717097d00be00e839f005e014437f87c51052036caa383970f96000c683806d02be141c3a887471f3610dc38b862d130e3564147406d808a2e2c20f83dd215d014605c8045003a1bfc3e28829073e00bc01f8f9b0cea551cb048d070e6e307c1cb87cb00060054be68051043a077c03682590552096c5c5802b00ee18e43148029298101de02298f480db011400e89d11716107c01982c3295e0b84abd4051808a0e5c00e8003002a0144c2d82bf12ee246c20f4051808a0e7c1cb86ff003a091c02885f90c521f4460291e90252170425a808e80a30074028806d0fa1014639b801d00da0144789992880a34cec028406d965646448dc82be80a35304af9403f803a1bfc3e28737183e551c00a862d02c21a1c192803f092607842de85b509165304028824726ea45441d540518c5a0054a8e985b125e00ac05782c0805f007437f87c52a8e20a400a85ff0c1618143e987131f361a1c192802f03c2122cc948247130e0a42001c045021e1fe4441800300a21bfc8f588291062494cc1c806d0bfe184c0d3817880a3011403c8051337e0e82028c079003a000c44187f9002a014450d8829142a1dac378879b00ee28d2028d98b00f2007400a800311061fe431e881d0eda2b4caf782d50f8a1f2cc4985ff0c262104aa38f9b00a23e0490c80f513521634097867280f3005400193dd0eda282a03bc99d07660a4c0e38c1080e3057c48d406b808a0f64ab94067808a1ac4463400d87b23ce2001ca630006178c441810f008a0f64c2440039106479408785d50bc6000c1ee85c3001a1c940228bdd008a5fac6458cc680bf01141728ce9198215c4675400d808a177c2f188830efe00340008761177a42d47118ddf03e21bfc86287310681000e441806700be1cf4001405f808a005403385310bbe043c490805e80cf005450185df0b52220c3fc810f00ce1cec39e89530f3e1cdc5238949051a183c15a837c80cf220c1ba405f808a177c2ea93ef110642f486f83d305e901762bc86750fde247a02dc4671e5901661eb8c4480af129c0cd80d50172123202ac6c12659014e07980ed094e2a2cb5189a080a31fe431e802f14e9011e0168048808b01143eb81ad026609f402340498aee09e402496f4808f05c41914045981201141fc8046808b0114171839b08990116023819d32a2527c099827d014205c402283bf3012477c74283d104f601448368eaf06264232028c19d026606840cc91f304fa0284447817108826544a4f996d1d0a0f4413d822f0f1e2e441bf847703263a742bf8c4c808b223c0ce813302e21104ca8949f034206640af8bbf0cda19ac334997332da47cc443804504fa02840d8805700b2021cc1783091626006c0298be10b6e01541de949f32a20c1c0b8805080ab05d496484e30271014e2ef808f0496014c0b58cb90f21014e2d3982f02e213ec02a805280b32e4457b85cd05f6259c45e808716262d2c23b83f71899015e8f9813302ea06640af80a1033a14ec02b982f162605ac964877d0f2201645c8405784fa0bf43fe91db03c610fc02b4059962611dc5874057911e177c3ae4047833a1f5c050827d0266011ca4f8171177e65443358c7f00a70c1c028c05107ba0cb40298000808f09f4050819d035a011c1498d6b1ada0e2a028c05100023a041378e8880a73ff4137902480a309d4136404f8e560002024c27b08c1011e19180db145900fe2478c308073537c0d9806709a900ce0198e8b1d4d00ce0198e7706323e4a019c32f1d2900be24985c100d61b4a016cf89237200fc01680211af600cc22a89851672097c023804300921a9cb5d8e9907660ef4017879f058a24ac01c805b25b632ac635402f9f122ce4023802f099e00640cf40499f121c5c0198746807f3e2438b8033060100be01790bc805b) (ReplayFast.packedGroup 6 0x10940194039a9524cacb84928b0fb202e43ed403387ca0e4c711402d80261cec39e80150dfa1b9451e802d0baa1fa48b991ef2a3500be0228c6d18ce31ac62e805f0a92600a016c02d103a000c022801f01561f9c1ec90ce805b007437e80130f621cf4c3e801b00423aecab08bc1033d004e010801d005e303c12e8259005a1b9440e83a9002600740108015003600bc607825904b600b412e86e50de21a1c019881d09b6206c19a80b902e205dc07d8657021a00e2019cc0f002a207440d83c301720cd40b88a28802707346418013069500b6022801d004200bc607825b04b20974016801b002a000c3e2876f05660ac4156803f00aa00f4020977d06e22e2cc498027050a159c01994e92c86268202ac0150d5a140c4cf816127350106022801d0042006c016802f181e097412c825b0f8a1dbc15982b1055a00fc02094e9316a064201fc0032dae303c00a8639275a02e46f3829c805f0114010802f007e01942ed8054807f00bc00e87c50ede00b400d80210006011401f90fb2d660054030825904b60acc15882ad00de009c2b385df09a2015447197b31342344a030c29311c60d142f8403f9056018415d933d004e33dc02a402f805a0054010801d0dfa1bc437287a51822097412c825b14be1a1c2bc802f007e018c06a804080c7011400e80211822096c00a86f104ba297c37286870af2000c01687a504b200bc01f82ab055e1bf4020863b01a6149cab080b9022e02b45f58b8b06aa0c7a01fc6390bb663f401482f0805f01142bc86e50dfa008400e8003007e18e403285db31fa00a425c882d074200bcc9b82c506b6493c007932b17e23a6201fc04500420074001803f00c2018cbd98b8b083e42bc16288990e7e0ddc0a74063808a01841d081a7005e55846b74061808a5df40ac9335074100fec3c803902b24cd4ab08df6807301140d38e60805f011407097a8805b006c00a8021003a000c3e690210f921bf437887630ede297c016804518220ac4159825b04b20ab4c3e8015005e209cab080b9004e4ed4539807700720dc45c590af029e32141828d1d1a1e35dc0354039808a0d940d392da805f61e48d092e1316a00e2016c045003a1f2401087cd18220ac4159825b04b2005437882ad0ec64084001881d07520db40888b8b017201da00dc045002a008400e802d00361f343e486fd0de2304455b87631d0e09641588a5f0af200ec01393b504fe025471a8f8106e20c141028481103a357a00dc045004200bc016801d0efe006c2f1803f2c5e5ecc96f95b500c21f1441587630ede04dc09e8357004e1a242b38d7d092e1accc048f3900c60ccc7358e5d1cd2397c1638e5a80c73d5c77e8f0f1dd60b1c7a940618bc6007400a86fd0de2304455b825d04b237dc52f8687004e176409885790ace018ccd1403f80360084017802d003a303c12c803b004e00fc37e86f11016159cc34863b04fd00fe022801d00421eb4053802f000600543e292f5185a1dbc15898932efa159c5c58083134200ca00dc021005e00b400e8015012a1bf42ef84bb0f8a632c01e82d300aa303c15993230076006c01f4055808a0cf201fc045002a1eb46078259056245bc03b8323180a47a201ec16114e61fac0dc402f808a01943148c0726c500b639b801514d6008401787b1007a20c42ea802c807b0114017879f0f621cec00a8a6b0e7a008401f8a3d00923e6c40f862d0d3261dc7c0803d03da0e82024c04525be1174325403f808a00bc3cf87b10e761cdc00a8a6b004200740b080490d8204c41ab82890076129c34295c3007d01263d881610e760d8400a8a6b012a177c02a8828805f1cec39b801514d6008401780490f363a1c97a8161005a0d8403088290bbe0252030c16100ab1a1416998a6805b20ac34287ad0059012639b801514d6008400e87cb0dfa1b9455b8a3d00920e64bd9810b07520cd4a93837280931bf40108094805f008400e802f0f961bf4adb82892c7e0b02017c0450e761cdc00a8a6b00421e6c743864b02c21a143d6802d074204dc09e91e8805b00544c580550645008602280490dfe00540168769000600bc1cb839f0f3e61f40108a3d02c21cf40309507046a08a439d8d070ede1d8c00e8079094e05c40d3871b0c7e01b425585511ad23a6203cc015051200ec253807905762f2cab44079808a058400a82bd091a25dc20f891b06061f54a5f8cfa80c30114010873b0ed2007400a80612da6091c15b82b90172129c4978169032a069c21d406185220086a4f801d004101260178397005a1dbc37f801d002a1f340308293055a0acc05382b1048e0d3c01d807700920114001877f004e09645c580790ace301424b8ee31d9e156479d4079800618e431493ad02e205b405a803280c3007437f8015005a1d8c3b780610c7223cc2ed93ad040607147438a5f1a0e20a43e9846a80c3007437f87cd002a00b43b1876f00f201ec0e28a5f00c220a203dc6ff005e087411a996d05dd01e6ca8802d06861fa43e987630ed21abc0db802f17da207c11a801d0dfe1f343b780150172129c0138567279e5b54a7484d1125e00fc2da8177286101de0ac8194807f24bc071402f805a1da437f801d002a5054017803f151e01e4357815d00ed01e6700824480ef00b43b48015282a1bfc017803f151e00743e6876f035e01862ef8041804e)))) (q (q (ReplayFast.packedGroup 6 0x3cac20f897702f203c43b984a7014e621a028c03907d20f9464e4049806600e41b78b7307b20124028804700510146022803906de2dcc1bc8439072e00842fd80150baa09c479c8f051a8620644119873337a546c7988dd111c6085c6b78bff06a2279a024c045006600e41b78b730042216478183df008e00a473089c92835011e01c836f16e636c401c403380720f6400a8021006647741cc87fd021603b473086ff1b1e45bc6a740338bc600e4010885900660e7c023933d18263caa023c045020e107c893816301a22684b1e95ac806701147818107083e05245559126805300e466797bd17c90086014802101ba065c58240218052018401c80491d5200840158b40804300840148061023200e47548047106e29c45b980331a15012601c83d9005201845b98389106e187453884790066333a023c03905a200b602281a716362b0c5a04029805200e41f589f5000e0f643aa4029804200e4014842906f60e1c012802d005e2d445a08b1b193e242a016c039004a00a41bd8859005a2f22014c039004a2dcc1ec8438804b011403280dc804300e4023805500ba0084205802507d6018c0288067009210cc01489130bca455c91188351912218c1ec85e90b421e0cb8d4049881600e41c38049176240bca1782dd01fa26b2033c025007201243b34051804a015401c805116de1d3c64d405180c600e401283eb0042011c205805d00a24b642fa84330e96244c48b9157117a603c0609903075a1afc0148adf31b9018e022802502f6011c02e81a6804b0084023805d00aa01845b9861d004a2dbc582874f0a8e146c9654025808a0092030c19b1609017e1ed8cd68043011c02e80390042014a02ec04500720194017402180723aa402c8a7b14fa2dcc010819b182d015601c805506de066c61e8abf157a008400240558072011c5b9805500b30ba4c084055807200bc57b802b00a73aa45e44051871200e2026cb73137262dc5b740478072011c0cd8b73009201341f295a8809b012401c804703362dcc0cb8bd121d6604464e896f123a2b0c21a838d18bd01261ec8038808f011401c804700ca2dcc02483d9188901260228039008e01945b98c2107ca012461d85c50c320f2c3ca4049808a00e461083e500ca05fc5b94047808e01246108ba1007218d461d85d50ef10126024803917a22a4c548802181fe0fac1c480210bd24b02024d9250071011e01c804706de2dcc02c8039008e0dbc5b98ba1184217341f29916808f00e40238cd118422f441f580ff1359011e01c8a65008a00e41e683e5034e176c3148639149630f4be38959122a2dbc8fc987528c21cac3108c39000230ec05d9403125e2e8a002c04506de0012020c389271100febb7877b0c1e5a0cb8a803f0bc6014c1cc8027029658fcb3d403f808a09cc1af403da76e0fc41c74039808a2d7a017cb731b6200bcc8d98f3007100be0af8b73005e58cc90c8477160900be01780399d5232ba017c04518760fac42c8b730056225401c83d928365a1c18a906e80572dcc015839931e61ff41ec8837134e00e41c38b05240e1f74b17867d0dfe31ca015cb73005e0e24015803987b210e4582402b96e62b1c96581130c7e1ff400a861b00d200ac06689dc80574b2c089863f0ffa186c034815f337a3fa405195fd005602ecc4e40338b9a20dc1ec8cd30fba1002017c7fd000600545b9883707b200b45d0863f081a044c96589a717ca15d431685d50c360074c5b942f01a203340429179131a12543628bb113ba2edc0de82f7337900b602283d9106e2dcc9038439134e1f741c38be52d5a2ec2014c04507ae40bc841839702a1008641b83eb02a5007e1678b7480371cc400040138f6a3912008c045003d003e010800f038e003c00e8046801f011401080150036004c39e8a6b0e6e1cec01680290bbe262ca40882930d2003c1d08011005e629c41984d1314616d451e81610fa652a42738a9e805f1f540db8353050500460108013002a00a4535802d0bbe2364414400f802a004c535802d0052177c414801b29021cdc4c5873b0e7a008400e80030efe4bd401795ad0066238c701953b009a13440078011007243d482140338bbe20a4c3498a7036e4cfc35a8bcd1b8a35cc3268d2a805f177c4148015027603b407984a722c500a601680130e761cdc00a8a6b0e7a006c010801d000600cc01487690ede1e7c74381b730fa00bc2f192f5007201740cf8fc1217a0c5c83e4039808a06dc00a8e032a765eb4007801100e256b4ae48144805f1cf400a873b1d0e1f4c39b8769036e1e7c3b7986911b2011425383650e360f646e08a9f314d00a6009873b002a00ccc34802d0e6e29ac39e801b004200743e580390cea05843e987d5007a00fc144958f00e200bc9d6802908d500be01780410acd00be02283a100ce204c0174041808a009479c834d005f0f64017403f80422364019403d8faa1f4c46c80452ac64bd42f180650cea629c6d5998731a20a240bb816f058214ac2b3403980261cec00a8033005a29ac0108a3d0fda175441886f5008a175431680152bfa3e041d081e90da6124c0b881a2806700b4009873b002a29ac01080331d0e012451e4033808a000c01080150036004c39e8a6b005a20a42ed8ccd0c96178c415873b003a3e3c01c92871aae4a2c0288d5506a2082c68682df005e) (q (ReplayFast.packedGroup 6 0x208ca0295ef20d629cc83384fd17221e04000405f81ca18843f3833680930c3c5ac83cf067252841bd954901ba33e405599bd31263e8440c905a80170084007833902b218fcce2841527762114c0a866f01ba670c38e800b10d660bca2f80ab0c5a1fe402f812b08d5002e01093bb01be039420a99c3001e671406e838305e60ce4c1787ff07b2002c60a80aa80174eec06f866f082a18fc31680f90baa453c511800a808b00840249815082a0564ce1871d008a02ac2ba862d229e1fe4a68805f25890116022926701b9017e3379815082a009c05d80b722362982024c04501ba003c1c1981112d2266c70480e52eca190401089e914c62d6c2c4841d16aa151c02480ab00be5c0c3a5983f004e528c5a9405f906a528c5a9805f004d01263fc99bd2a1a28941ec9085103221fa022d5490043003c01080dd04ca646c99e80ab07be0f64754837b246a2e4a010c00f06720f64754945f015600845c9861d024658941ec945f0156382407295fd0b9a18b42ba81590c7e0114669883517863062010c62d02b218fc00c819b2bba17445ca804900410116a2f80ab002a3aa43ee99bd01ca38245448b92801f0564007804713c60f640228b490c3a01945a6883700e636c4bde85cd024602ac59e8cd307be17543ee917305b64ecc07c826303750196001800f008a0194033954901b9019e5a5804707b22d244f185cd00b2604416789650b1213cc37191f9168a2cf49cb85472fd6332c78380ab0f0a1f745a19677337a44ecca790ba80cb011c030c3d900c90116007804707b2278c132888b061e043c06e804507be0394ca38b4c801f019c00883d900ce4e8c0cd819701ba003c055812132624a845c9400f82b24e8c0cb819b266a03440338ac301ba019400e800f00220e2400a80cd0c5a2774afe99bd1536238c35687dd102a2064030824f1d3a383c59196cf023a334a033d3a30336056499a898307de03440668197022603740338803015633e409092a080cf03944ee80ab254233e2032c02b006d016e00280ab16fa4fbc02d4061822612b201dd757055a059a00bc5750076005c71e404b81ba00543f587dd002218b407a82651f0201845c983d90096100c1bc837b070e2d745a68b27021647749e8808b01ee11dc23e406181ba099403080dd00220f640398b5905f22d241cc87fd0216330c485838705e6353c5914061802203740af8265002a1fac0398ea915422d22025c26500222e4c5ce8b5d02be012c031842f0b2e48c2025c01107ce2a845a640098fba00441ec862d02f6046407f838900c60fac615815f00962e4c026800880bb0044316962f01ba0e242ea926501ca00441ec801501fe596cc0b818517262d7431c80190062057c010855f000a173c979805d004d0086ca180211701012e087801107b2099406e80190c822b1407f85d10c72005431687dd0fd62d1c03183eb07ce30ac5a6815f00c2206402584ac80c3037407f801107b21f7403180611719018e8e8946f085d0186406881d0fd200441f583e7169a0e5ccc28b2719524282028c051007100c63208030808b0114143405d808a053202bc045030d0156022807e80a701146b14051808a1532027c0450d01013602281a6808f011459f4043808a2d3a01ec04516cd00e60228b6080670114581402f808a2da2016c04516c500ae0228894803f011420f401b87b21f9c79b400d808a00142388ddf00ea0602005c4152f5e05946ae800a800b0014001800c8027226c1ed801a801b2dd4002800d09e6007c5a8400d801a004c002801f267a10545a8400d807200341bd80dd007200140878b73059e0f5c9718038803f0014009801f14622dca00fc0390026003400297652a922bb2009c013160900360068b4080270014015800d005a001401c87f90026327400f9840805b00e401683e7000a008c01784f316a100be1f38770805b0014015c10f16e500360068005800a2dda014cb4709e500863948000801b0084087800d16090086087880500722dcc0098b512eae007e3a5803909e655d42b18b6e80270f8c0ab83cf10762e749309157120e33648fb400d949a0304aa08cb3067200e45b9877f2e5601345b78b0b15da00344d8802c801b29340ac898316a20f2c01c4005808a003403280dd003e0014010803900262af455f8b2f1d5230f49098b4a8027005400686290042176c32b800502be05e40728043003e577431c88370072004c01383d914e206141c48ea9241a0f7c01484a70346167c08a8c16805330ec9098cae80271cac1ed801300010036022801f10b22254010800d0071007e002803906de00ac00a801f00a600140178038803f00e41ec8b730c3a20dc0108a71071243ac0918caf08720f7c4df8c16800b00a401080330c52577401c8005003e011c2b48513009e2af455f8cd1187a34149ef83cf007a4b344d587f30fe21cbc393404f803e011c582803916a21d345b64047808a0194576401f808a019406e8039160a0fac01380ff0072007c4d68be719a10016019800516a200e418780e5106e0f941e792e4800b01140198029004218a4aee8065007200145e88a2b079e01245f180470ad101260138507009d011e39480011136015a019c04504c201140148859112a008479c4029803a011401c83d9002a008442c836f16e600cc0248051008e00a431685d504e2) (ReplayFast.packedGroup 5 0x42c00d82192f661bfc015401b801e0f640058b0d002e0044026810b0232006c357801d00062e4c02580ab2c121d1465380e5043e4f4200ec00b0022013400b800f07b2007497a810b00575c54015401b801e0f6400d801d902a00da00dc00b002e0044026839902164bd437d9787003a00aa00bc00b002201341cc810b0bc6003c00b8b2307b205f41c3908d211e362440a8f990bee421c1058435204a245400e82a123f22e44845878110a1005e0058011009a0e6408585e30232003c0398017006a2c9c1ec817d070e4234847804b1b1220540558f99210e082caf04017801e18740058011009a0e6408587fd0c7a000c00b977712ca25bc8fc891d08325c4401d83d909ea2d6ca0c8b16802f17142e580ab000a15d47c084b13245004600b80dd00221ff4007800b07b20e246a18f391e3e0e5c40c8823104a006c79880ab0c5a66145398dd111c63b341088afb16460086087805c802f005400887fd001e09942f191dd222a0e6407a83d91a86350478f87d1070e227c591947d00b50046007800b0c3a008400b802d00ae0f64008812300960172016c15f005a037490c8010805b005c01080110012017200bc021001e1ff40058b1107b220dc0398d431e72004408c85cd00b20e2466982c91e3e1f741cb8823002e29cc57d88e30699008631e800f0ffa002c00a80110aea051c2ea80dd04e260444b388bd07b201641c48f391e3e0e5c40c88231c7a66f47988dd101ca085c3918afa802302ac95080e523ba0482007c00f001600cc2c98011021e00f4010804308ee015431780b702be02ec31e840f2eae5b848e18777055a0bf417f862b01662532010c039005a00840178011021e00f4007862f007e0f54519872b00aa00042e185c508321474055403f804e003a01cc05500221fe401c9575008500e60108011021e1fe4007803902160e64c27802f007a1874002804f2a8a25948fc9795004d00e6005803302ae00840178011021e00f430e800f0b260374a7b896312ca455c8fc97d32f2a013c01f4021802266fc02a400f8b26004401c800f0a76043c01e80510a7e14c4016400f8022043c01e8039001600cc001802f0e52008401c8011000600bc394810f008a003c023803d0c46042c0be85e30732052cbf98965126a47e49ce923b2f16213c2328043106a3e040af8fe9081e022402940458022043c01e803901ca000c017804501ea05f499780aa808b1ca401e800b0066008606e966b12ca577c49a86f2801f0ce402a400b801e0ce402a8021021e003c010804500160124072833902b218fc5ac83cf07c2017c055991b1296528492c890120b6419443788711032))) (q (q (ReplayFast.packedGroup 4 0x4e005817d001e001457f837b000600a45874001801e0f6c44d801300021cac5bf40178016099458680051692040c00783e700230f641bd817d00c50036422800f0016013420984f302ce0b3c0678f048013001400783e707d62d32002c00d000a00940078ca1000a043c005800d0746015c00783cf1076002401285db0c522c441c48a71241a4c0c055400d80160044580815f000a043c588883713a600240078025003200c42ed82650c521ff41ec838914e202ac932840b109203940438afb2832245448b91f9117a2b5408f8b0714f20032008c00f000a009407f8011310202aa008c00900420012004c7dd000a0094087800b002e02ac0088009162100463ee8017015600540028025003200c408782650ffa003c005801107b20e240048b07168e5baca348b09136e129c27c891d185e0014012810f0012006a008c7dd002e02ac00287fd002a29e40078011004a006401885db07122d1c3bc401b800a0094007838907b20064018800b283210bc21a8afb07be0b241cb81dd14ba591a00bc621001e0014087802500160f64020993101fe2c42002c011001e002c0268119002e006c039801d00061bfc01a817d080608645ae804b08ee02ac5c089970b160394ba88004803b003c0308017001600448d5804c8037005c0058011009a) (ReplayFast.packedGroup 3 0x54055862d02f2000c0728e0917220f640aa80371e563c7c2f48bf710465c6c3c08f3080270044009815f002a02ac316810f00020464007800b009a2c340bc80e51c110056a2f800080270004007800b16025d940878b0c8023003c754800f00020e0c005800502320404588800907b2517c03180ab0fba0172000c00f00260374000800b00e62c440028b4d07ce040c0084013802e0372000c005001e002c00b861d00020f640098aff160205f41bd8b852475004e007801700020f640be861d000a003c20191d71679000600a800104aa02aa000c0170026000c00097f10031000600084f28033057c317847702f1)) (q (ReplayFast.packedGroup 2 0x14005801115fe35fc011802712062d0a00bc005002227840058aff0002003c003810f002b2cbc5a64013800a002c0088aff000204640078b3d24ae455c4b198111692043c00f80e88023005400980110002003c1c1810f2cb60d9c5ac4015801e004c1f3801100020e0c0058005023204040af810f009a) (ReplayFast.packedGroup 1 0x2801113c2002c57f8001001e001c00b80091696000c00a4009800200140088b49001e004c0058aff023200640048df90019006600780013022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40754 : (runProg 6 (evenMask 217) (s40754,get4 s40754 0) p40754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3041 107),(R Z7597 u94 94),(R u1 Z3 1)⟩,⟨Z997,(R (R Z4023 u8 8) u72 72),Z997,Z997⟩,⟨Z1604,Z5200,Z1604,Z1604⟩,⟨(R u109 Z2317 109),(R Z6820 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3263,(R Z7732 u64 64),Z175⟩,⟨(R u70 Z1124 70),Z4486,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1781,Z5447,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z7218 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3574,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1296,(R (R Z4773 u8 8) u72 72),Z1296,Z1296⟩,⟨(R u70 Z1979 70),Z5789,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2673,(R Z7332 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R Z747 u16 16),Z3799,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,(R (R Z4882 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨Z2841,Z7426,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3095 124),(R Z7634 u94 94),(R u65 Z28 65)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,⟨Z1625,Z5259,Z1625,Z1625⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6852 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z213 1),Z3328,(R Z7768 u64 64),(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),Z4550,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1852,Z5662,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z7253,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3632,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1317 26),(R (R Z4793 u8 8) u72 72),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2023,Z5972,Z2023,Z2023⟩,⟨(R u113 Z2726 113),(R Z7354 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z815 78),Z3835,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1460 u90 90),Z4928,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2224 43),(R Z6490 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,Z7451,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3143 109),Z7663,(R u65 Z65 65)⟩,⟨Z1035,Z4194,Z1035,Z1035⟩,⟨Z1661,Z5285,Z1661,Z1661⟩,⟨Z2435,(R (R Z7059 u16 16) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z300,Z3460,(R Z7788 u94 94),Z300⟩,⟨(R u87 Z1197 87),Z4608,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1879,Z5708,Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z7292 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z610,Z3691,Z610,Z610⟩,⟨Z1368,(R (R Z4840 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2052,(R (R Z6258 u16 16) u94 94),Z2052,Z2052⟩,⟨(R Z2782 u126 126),(R Z7375 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z906,Z3884,Z906,Z906⟩,⟨(R Z1514 u94 94),Z4961,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2886,(R Z7478 u64 64),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3232 u64 64),Z7695,(R u65 Z117 65)⟩,⟨Z1077,Z4252,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5367,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2497 49),(R Z7177 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3517,Z7833,(R u65 Z446 65)⟩,⟨(R u87 Z1231 87),(R (R Z4734 u8 8) u72 72),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z1930 109),Z5743,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2653 u60 60),(R (R Z7311 u16 16) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u109 Z657 109),Z3756,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1397,(R (R Z4860 u8 8) u72 72),Z1397,Z1397⟩,⟨Z2087,(R Z6314 u94 94),Z2087,Z2087⟩,⟨Z2816,Z7401,Z2816,Z2816⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4001 u8 8) u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1573,Z5020,Z1573,Z1573⟩,⟨(R u107 Z2277 107),Z6783,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7534 u94 94),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3079 124),(R Z7601 u94 94),(R u1 Z14 1)⟩,⟨Z1001,(R (R Z4028 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1608,Z5204,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z6828 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z182,Z3298,(R Z7737 u94 94),Z182⟩,⟨(R u70 Z1131 70),Z4496,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1815 107),Z5457,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z7229 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u107 Z547 107),Z3591,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1304 u90 90),(R (R Z4777 u8 8) u72 72),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1986,Z5798,Z1986,Z1986⟩,⟨(R u49 Z2682 49),(R Z7337 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z756,Z3813,Z756,Z756⟩,⟨(R u26 Z1425 26),(R (R Z4888 u8 8) u72 72),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2202,Z6422,Z2202,Z2202⟩,⟨Z2847,Z7430,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3099 124),Z7647,(R u65 Z32 65)⟩,⟨Z1023,Z4078,Z1023,Z1023⟩,⟨Z1636,Z5263,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6862 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3353,(R Z7772 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1185 87),Z4564,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7259 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z593,Z3641,Z593,Z593⟩,⟨(R u26 Z1321 26),(R (R Z4801 u8 8) u72 72),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨(R u62 Z2748 62),(R Z7360 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,Z4936,Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z6528,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2874,(R Z7456 u94 94),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3151 109),Z7674,(R u65 Z69 65)⟩,⟨Z1039,Z4214,Z1039,Z1039⟩,⟨Z1671,Z5297,Z1671,Z1671⟩,⟨(R (R Z2459 u16 16) u64 64),Z7078,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3467,(R Z7792 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨Z1201,Z4636,Z1201,Z1201⟩,⟨Z1883,Z5712,Z1883,Z1883⟩,⟨(R u113 Z2612 113),(R Z7296 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z614,Z3710,Z614,Z614⟩,⟨Z1378,(R (R Z4844 u8 8) u72 72),Z1378,Z1378⟩,⟨Z2060,(R Z6270 u16 16),Z2060,Z2060⟩,⟨(R Z2786 u126 126),(R (R Z7382 u16 16) u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z3906,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1518,Z4993,Z1518,Z1518⟩,⟨(R u43 Z2246 43),Z6758,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2890,Z7484,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3237,(R Z7701 u94 94),(R u65 Z127 65)⟩,⟨Z1095,Z4322,Z1095,Z1095⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7183 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3525,(R Z7839 u64 64),(R u26 Z473 26)⟩,⟨Z1238,(R (R Z4740 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨Z2661,(R Z7316 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u109 Z664 109),Z3761,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1401,(R (R Z4864 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2098 u72 72),Z6332,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2820 87),Z7407,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4006 u8 8) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1579,Z5032,Z1579,Z1579⟩,⟨(R u45 Z2301 45),Z6789,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2975 124),Z7552,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3085 124),Z7608,(R u65 Z20 65)⟩,⟨Z1005,(R (R Z4034 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u87 Z1612 87),Z5218,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2326 109),Z6840,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z190 u72 72),(R u124 Z3309 124),(R Z7747 u64 64),(R Z190 u72 72)⟩,⟨(R u70 Z1140 70),Z4517,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1828 107),Z5483,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z7238,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3613,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1309 26),(R (R Z4783 u8 8) u72 72),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z1990,Z5819,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z774,Z3820,Z774,Z774⟩,⟨Z1445,(R (R Z4894 u8 8) u72 72),Z1445,Z1445⟩,⟨Z2206,Z6442,Z2206,Z2206⟩,⟨Z2856,(R Z7435 u94 94),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3103 124),(R Z7653 u94 94),(R u1 Z38 1)⟩,⟨Z1027,Z4096,Z1027,Z1027⟩,⟨(R (R Z1649 u16 16) u64 64),Z5270,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6871,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3384,(R Z7777 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),Z4586,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1867,Z5675,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z599,Z3660,Z599,Z599⟩,⟨(R u26 Z1325 26),(R (R Z4805 u8 8) u72 72),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2043,(R Z6232 u64 64),Z2043,Z2043⟩,⟨(R u62 Z2754 62),(R (R Z7365 u16 16) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1490,Z4943,Z1490,Z1490⟩,⟨(R u107 Z2233 107),Z6564,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,(R (R Z7460 u64 64) u94 94),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u62 Z3180 62) u64 64),Z7679,(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),Z4228,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1675 u94 94),Z5306,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2481,(R Z7137 u94 94),Z2481,Z2481⟩⟩,⟨⟨(R u87 Z343 87),Z3495,Z7804,(R u87 Z343 87)⟩,⟨Z1219,Z4672,Z1219,Z1219⟩,⟨Z1887,Z5721,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z7300 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,⟨Z1387,(R (R Z4850 u8 8) u72 72),Z1387,Z1387⟩,⟨(R Z2072 u8 8),(R Z6282 u16 16),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2801,(R Z7388 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z936,(R (R Z3976 u8 8) u72 72),Z936,Z936⟩,⟨(R u26 Z1524 26),Z5003,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2269 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2916,Z7502,Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z141,Z3246,Z7706,Z141⟩,⟨Z1100,Z4344,Z1100,Z1100⟩,⟨Z1769,Z5382,Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z7191,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3550,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1253 u72 72),(R (R Z4744 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1964,Z5767,Z1964,Z1964⟩,⟨(R u124 Z2665 124),(R Z7322 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3765,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1409,(R (R Z4870 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6346 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2827,(R Z7414 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z989,(R (R Z4011 u8 8) u72 72),Z989,Z989⟩,⟨Z1588,Z5043,Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R Z7569 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3091 124),Z7627,(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4047 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u87 Z1616 87),Z5252,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2330 45),(R Z6847 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3320,(R Z7758 u64 64),Z194⟩,⟨(R u87 Z1177 87),Z4534,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1838,Z5499,Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z7246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z565,Z3617,Z565,Z565⟩,⟨(R u26 Z1313 26),(R (R Z4789 u8 8) u72 72),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2018,Z5843,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z7346 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z806 78),Z3826,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u124 Z1449 124),Z4922,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2217 43),Z6470,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2866 u64 64),(R Z7444 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 (R u45 Z3111 45) 62),(R Z7657 u94 94),(R u1 Z45 1)⟩,⟨Z1031,Z4118,Z1031,Z1031⟩,⟨Z1657,Z5277,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3432,(R Z7783 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1193 87),Z4600,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1875,Z5692,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z7277 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z606,Z3677,Z606,Z606⟩,⟨Z1360,(R (R Z4809 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2048,(R Z6246 u16 16),Z2048,Z2048⟩,⟨Z2772,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z883,Z3880,Z883,Z883⟩,⟨Z1507,Z4955,Z1507,Z1507⟩,⟨(R u107 Z2237 107),(R Z6588 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2882,(R Z7467 u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3211,(R Z7687 u64 64),(R u1 Z100 1)⟩,⟨(R u87 Z1070 87),Z4236,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5356,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2485,(R Z7173 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z406,Z3501,(R Z7816 u64 64),Z406⟩,⟨(R (R Z1226 u8 8) u23 23),Z4692,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u45 Z1892 45),Z5731,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u60 60),(R Z7304 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3733,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1391,(R (R Z4854 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2080,Z6300,Z2080,Z2080⟩,⟨(R Z2811 u23 23),(R (R Z7394 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z960,(R (R Z3987 u8 8) u72 72),Z960,Z960⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5011,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u107 Z2273 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2937 113),(R Z7522 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3258,Z7719,(R Z164 u8 8)⟩,⟨Z1108,Z4476,Z1108,Z1108⟩,⟨Z1775,Z5402,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z7196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3566,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1261 26),(R (R Z4750 u8 8) u72 72),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z1969 u6 6),Z5775,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2669 124),(R Z7327 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3774,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1413,(R (R Z4876 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6384,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2832 87),Z7419,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z993,(R (R Z4016 u8 8) u72 72),Z993,Z993⟩,⟨(R u87 Z1600 87),Z5053,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2313 109),(R Z6809 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7579 u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3042 107),(R Z7598 u94 94),(R u1 Z4 1)⟩,⟨Z998,(R (R Z4025 u8 8) u72 72),Z998,Z998⟩,⟨Z1605,Z5201,Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,(R u124 Z3295 124),(R Z7733 u94 94),Z176⟩,⟨Z1125,Z4488,Z1125,Z1125⟩,⟨Z1782,Z5448,Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z7223,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3575,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1299,(R (R Z4774 u8 8) u72 72),Z1299,Z1299⟩,⟨(R u70 Z1982 70),Z5791,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u124 Z2674 124),(R Z7333 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z748 u16 16),Z3800,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (R Z4883 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2177,Z6410,Z2177,Z2177⟩,⟨Z2843,Z7427,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3096 124),Z7637,(R u65 Z29 65)⟩,⟨Z1020,Z4064,Z1020,Z1020⟩,⟨Z1626,Z5260,Z1626,Z1626⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6855 u64 64) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3339,(R Z7769 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1182 87),Z4552,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z7255,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3633,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1318 26),(R (R Z4794 u8 8) u72 72),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2025,Z5976,Z2025,Z2025⟩,⟨Z2731,(R Z7355 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z816 78),Z3854,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1466,Z4929,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6492 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2871,(R Z7452 u64 64),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u109 Z3145 109),Z7664,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1036,Z4206,Z1036,Z1036⟩,⟨Z1668,Z5287,Z1668,Z1668⟩,⟨(R Z2456 u64 64),(R Z7064 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3462,(R Z7789 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1198 87),Z4624,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1880,Z5709,Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R Z7293 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z611,Z3694,Z611,Z611⟩,⟨Z1369,(R (R Z4841 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2054,(R (R Z6260 u16 16) u94 94),Z2054,Z2054⟩,⟨Z2783,(R (R Z7376 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨Z921,Z3885,Z921,Z921⟩,⟨(R Z1515 u94 94),Z4962,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2242,Z6658,Z2242,Z2242⟩,⟨Z2887,Z7479,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3234 u64 64),(R Z7696 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),Z4288,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5372,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),(R Z7178 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z455,Z3519,Z7834,Z455⟩,⟨(R u87 Z1232 87),(R (R Z4735 u8 8) u72 72),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 Z1931 109),Z5746,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2654 u60 60),(R Z7312 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z3758,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1398,(R (R Z4861 u8 8) u72 72),Z1398,Z1398⟩,⟨Z2089,(R Z6316 u94 94),Z2089,Z2089⟩,⟨(R u87 Z2817 87),(R Z7402 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z970,(R (R Z4002 u8 8) u72 72),Z970,Z970⟩,⟨Z1575,Z5021,Z1575,Z1575⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6784 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u26 Z2956 26),(R Z7535 u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3080 124),(R Z7602 u94 94),(R u1 Z16 1)⟩,⟨Z1002,(R (R Z4030 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u87 Z1609 87),Z5207,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),Z6829,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z187,Z3299,(R Z7738 u94 94),Z187⟩,⟨(R u70 Z1133 70),Z4510,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u107 Z1818 107),Z5460,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z7232,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3595,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1305 u90 90),(R (R Z4778 u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u70 Z1987 70),Z5803,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u49 Z2688 49),(R Z7338 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z758,Z3816,Z758,Z758⟩,⟨(R u26 Z1427 26),(R (R Z4889 u8 8) u72 72),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2203,Z6430,Z2203,Z2203⟩,⟨Z2850,Z7432,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3100 124),Z7648,(R u65 Z34 65)⟩,⟨Z1024,Z4086,Z1024,Z1024⟩,⟨(R Z1646 u16 16),Z5264,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3357,(R Z7773 u94 94),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),Z4568,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z7260 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z594,Z3652,Z594,Z594⟩,⟨(R u26 Z1322 26),(R (R Z4802 u8 8) u72 72),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2035,(R Z6028 u64 64),Z2035,Z2035⟩,⟨(R u62 Z2749 62),(R (R Z7362 u16 16) u94 94),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3873,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,Z4940,Z1477,Z1477⟩,⟨(R u107 Z2229 107),(R Z6532 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2875,(R Z7457 u94 94),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3153 u126 126),Z7675,(R u65 Z70 65)⟩,⟨Z1040,Z4218,Z1040,Z1040⟩,⟨(R Z1672 u94 94),Z5298,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7098 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z326 u23 23),Z3488,(R (R Z7793 u64 64) u94 94),(R Z326 u23 23)⟩,⟨Z1212,Z4652,Z1212,Z1212⟩,⟨Z1884,Z5713,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z7297 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z615,Z3712,Z615,Z615⟩,⟨Z1383,(R (R Z4845 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2061,(R Z6274 u16 16),Z2061,Z2061⟩,⟨Z2787,(R Z7383 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z932,Z3926,Z932,Z932⟩,⟨(R u26 Z1520 26),Z4996,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2247 43),(R Z6764 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2891,(R Z7485 u64 64),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3238,(R Z7702 u94 94),(R u65 Z128 65)⟩,⟨Z1096,Z4324,Z1096,Z1096⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7184 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3545,(R Z7842 u64 64),(R u26 Z475 26)⟩,⟨Z1240,(R (R Z4741 u8 8) u72 72),Z1240,Z1240⟩,⟨Z1944,Z5756,Z1944,Z1944⟩,⟨(R u124 Z2662 124),(R Z7318 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 Z698 78),Z3762,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1404,(R (R Z4867 u8 8) u72 72),Z1404,Z1404⟩,⟨(R Z2099 u72 72),Z6334,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2821,(R Z7410 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4007 u8 8) u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1582,Z5035,Z1582,Z1582⟩,⟨(R u45 Z2306 45),(R Z6792 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2986 124),(R Z7556 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3087 124),Z7619,(R u65 Z21 65)⟩,⟨Z1006,(R (R Z4035 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u87 Z1613 87),Z5247,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2327 109),Z6842,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z191,Z3310,Z7752,Z191⟩,⟨(R Z1143 u94 94),Z4519,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1830 107),Z5484,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2527 49),(R Z7239 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3614,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1310 26),(R (R Z4784 u8 8) u72 72),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z1996,Z5828,Z1996,Z1996⟩,⟨(R u113 Z2712 113),(R Z7343 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z775,Z3821,Z775,Z775⟩,⟨(R u124 Z1446 124),(R (R Z4897 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2212 43),(R Z6446 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2859,Z7436,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3104 124),(R Z7654 u94 94),(R u1 Z39 1)⟩,⟨Z1028,Z4100,Z1028,Z1028⟩,⟨(R (R Z1650 u16 16) u64 64),Z5272,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6872,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3385,(R Z7778 u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),Z4588,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1869,Z5680,Z1869,Z1869⟩,⟨Z2574,Z7266,Z2574,Z2574⟩⟩,⟨⟨Z602,Z3671,Z602,Z602⟩,⟨(R u26 Z1326 26),(R (R Z4806 u8 8) u72 72),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2044,(R Z6234 u16 16),Z2044,Z2044⟩,⟨Z2757,(R (R Z7366 u16 16) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3877,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z4946,Z1503,Z1503⟩,⟨(R u107 Z2234 107),(R Z6570 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,Z7462,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u62 Z3181 62) u64 64),Z7682,(R u1 Z90 1)⟩,⟨(R Z1064 u23 23),Z4230,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1676,Z5309,Z1676,Z1676⟩,⟨Z2482,(R Z7141 u94 94),Z2482,Z2482⟩⟩,⟨⟨(R u87 Z345 87),Z3496,Z7805,(R u87 Z345 87)⟩,⟨(R (R Z1222 u8 8) u23 23),Z4676,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z1888,Z5724,Z1888,Z1888⟩,⟨Z2626,(R Z7301 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u45 Z631 45),Z3719,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1388,(R (R Z4851 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2076,(R Z6288 u16 16),Z2076,Z2076⟩,⟨Z2808,(R Z7390 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z3982 u8 8) u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5006,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u107 Z2270 107),(R Z6773 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2924 113),(R Z7503 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z149,Z3250,Z7708,Z149⟩,⟨Z1102,Z4356,Z1102,Z1102⟩,⟨Z1771,Z5384,Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z7192,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3551,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1254,(R (R Z4745 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z1965 u6 6),Z5769,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2666,(R (R Z7323 u16 16) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z710 78),Z3767,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1410,(R (R Z4871 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6348 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u87 Z2828 87),Z7415,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z990,(R (R Z4012 u8 8) u72 72),Z990,Z990⟩,⟨Z1591,Z5046,Z1591,Z1591⟩,⟨(R u45 Z2310 45),Z6801,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3016 43),Z7574,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3092 124),Z7628,(R u65 Z25 65)⟩,⟨Z1016,(R (R Z4048 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1617,Z5253,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R Z6849 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3321,Z7759,(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),Z4536,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1841,Z5653,Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z7247 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z579,Z3618,Z579,Z579⟩,⟨(R u26 Z1314 26),(R (R Z4790 u8 8) u72 72),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2020,Z5856,Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z7351 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z807 78),Z3829,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u124 Z1457 124),Z4925,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2218 43),Z6476,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,Z7447,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u62 (R u45 Z3115 45) 62),(R Z7658 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,⟨Z1658,Z5279,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6880 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3433,(R Z7784 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1194 87),Z4604,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z7282 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z607,Z3680,Z607,Z607⟩,⟨Z1361,(R (R Z4812 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2049,(R Z6248 u16 16),Z2049,Z2049⟩,⟨Z2773,(R Z7372 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u26 Z894 26),Z3881,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1509,Z4957,Z1509,Z1509⟩,⟨(R u107 Z2238 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2883,(R Z7473 u64 64),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3224,(R Z7688 u94 94),(R u1 Z104 1)⟩,⟨(R u87 Z1071 87),Z4238,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5358,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z7174 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3503,(R Z7817 u64 64),(R u65 Z434 65)⟩,⟨(R Z1227 u8 8),Z4696,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z1899 45),Z5737,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2650 u60 60),(R Z7305 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3735,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1392,(R (R Z4855 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2081,Z6302,Z2081,Z2081⟩,⟨(R Z2812 u23 23),(R (R Z7397 u16 16) u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z3988 u8 8) u72 72),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u62 Z1534 62),Z5012,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6779,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z165,Z3260,Z7720,Z165⟩,⟨Z1110,Z4477,Z1110,Z1110⟩,⟨Z1778,Z5407,Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z7200,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3569,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1280,(R (R Z4768 u8 8) u72 72),Z1280,Z1280⟩,⟨(R u70 Z1973 70),Z5778,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2670,(R Z7328 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z724,Z3793,Z724,Z724⟩,⟨(R u26 Z1414 26),(R (R Z4877 u8 8) u72 72),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7422 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z994,(R (R Z4019 u8 8) u72 72),Z994,Z994⟩,⟨Z1601,Z5196,Z1601,Z1601⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7584,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3044 107),(R Z7599 u94 94),(R u1 Z8 1)⟩,⟨Z999,(R (R Z4026 u8 8) u72 72),Z999,Z999⟩,⟨(R u87 Z1606 87),Z5202,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),Z6824,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z177,(R u124 Z3296 124),(R Z7735 u94 94),Z177⟩,⟨(R u70 Z1127 70),Z4492,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1784,Z5453,Z1784,Z1784⟩,⟨(R u113 Z2520 113),Z7227,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3578,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1301 u90 90),(R (R Z4775 u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u70 Z1984 70),Z5792,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2677,(R (R Z7334 u16 16) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R Z749 u16 16),Z3810,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,(R (R Z4884 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2178,(R Z6414 u94 94),Z2178,Z2178⟩,⟨Z2844,Z7428,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3097 124),(R Z7643 u94 94),(R u65 Z30 65)⟩,⟨Z1021,Z4074,Z1021,Z1021⟩,⟨Z1627,Z5261,Z1627,Z1627⟩,⟨(R u109 Z2356 109),Z6857,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3351,(R Z7770 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1183 87),Z4556,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7256 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3635,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1319 26),(R (R Z4795 u8 8) u72 72),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2026,Z5978,Z2026,Z2026⟩,⟨Z2734,(R Z7357 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z819 78),Z3861,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1467,Z4931,Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z6502,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2872,(R Z7453 u94 94),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u109 Z3147 109),Z7669,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4208,Z1037,Z1037⟩,⟨Z1669,Z5291,Z1669,Z1669⟩,⟨(R Z2457 u16 16),Z7069,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3464,(R (R Z7790 u64 64) u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1199 87),Z4630,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1881,Z5710,Z1881,Z1881⟩,⟨(R u113 Z2604 113),(R Z7294 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,⟨Z1371,(R (R Z4842 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2055,(R Z6262 u16 16),Z2055,Z2055⟩,⟨(R Z2784 u126 126),(R Z7379 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z922,Z3886,Z922,Z922⟩,⟨(R Z1516 u94 94),Z4991,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6688 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2888,(R Z7482 u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3235 u64 64),(R Z7697 u94 94),(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),Z4292,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1731,Z5373,Z1731,Z1731⟩,⟨(R u49 Z2502 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z459,Z3521,(R Z7836 u64 64),Z459⟩,⟨(R u87 Z1234 87),(R (R Z4736 u8 8) u72 72),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 Z1936 109),Z5749,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2659 124),(R Z7314 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u109 Z660 109),Z3759,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1399,(R (R Z4862 u8 8) u72 72),Z1399,Z1399⟩,⟨Z2092,Z6318,Z2092,Z2092⟩,⟨Z2818,Z7405,Z2818,Z2818⟩⟩,⟨⟨Z971,(R (R Z4003 u8 8) u72 72),Z971,Z971⟩,⟨Z1576,Z5023,Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7538 u64 64) u94 94),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3082 124),(R Z7603 u94 94),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z4031 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1610,Z5210,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6833,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z188 u72 72),(R u124 Z3307 124),(R Z7739 u94 94),(R Z188 u72 72)⟩,⟨Z1134,Z4512,Z1134,Z1134⟩,⟨(R u107 Z1819 107),Z5463,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z7234,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3596,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1306,(R (R Z4779 u8 8) u72 72),Z1306,Z1306⟩,⟨(R u70 Z1988 70),Z5807,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2694 49),(R Z7339 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,⟨Z1430,(R (R Z4890 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨Z2852,(R Z7433 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3101 124),(R Z7651 u64 64),Z35⟩,⟨Z1025,Z4088,Z1025,Z1025⟩,⟨(R Z1647 u64 64),Z5267,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6869,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3359,(R Z7774 u94 94),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),Z4570,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1863,Z5672,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7261 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z596,Z3653,Z596,Z596⟩,⟨(R u26 Z1323 26),(R (R Z4803 u8 8) u72 72),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,⟨Z2750,(R (R Z7363 u16 16) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3874,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1480,Z4941,Z1480,Z1480⟩,⟨(R u107 Z2230 107),Z6538,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2876,(R Z7458 u94 94),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u62 Z3176 62),(R Z7677 u64 64),(R u65 Z71 65)⟩,⟨Z1041,Z4220,Z1041,Z1041⟩,⟨(R Z1673 u94 94),Z5299,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2479,Z7103,Z2479,Z2479⟩⟩,⟨⟨(R u87 Z340 87),Z3489,(R (R Z7795 u64 64) u94 94),(R u87 Z340 87)⟩,⟨Z1214,Z4656,Z1214,Z1214⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,⟨Z1384,(R (R Z4848 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2063,(R Z6278 u16 16),Z2063,Z2063⟩,⟨Z2792,(R Z7384 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z3974 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1521,Z4997,Z1521,Z1521⟩,⟨(R u43 Z2249 43),(R Z6766 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2892,(R Z7488 u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3239,(R Z7703 u94 94),(R u65 Z130 65)⟩,⟨Z1097,Z4326,Z1097,Z1097⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7186 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3546,Z7843,(R u78 Z486 78)⟩,⟨Z1242,(R (R Z4742 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1949,Z5763,Z1949,Z1949⟩,⟨(R u124 Z2663 124),(R (R Z7319 u16 16) u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3763,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1407,(R (R Z4868 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2100 u72 72),Z6336,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2822 87),Z7411,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z982,(R (R Z4008 u8 8) u72 72),Z982,Z982⟩,⟨Z1584,Z5036,Z1584,Z1584⟩,⟨(R u45 Z2307 45),Z6794,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7557,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3089 124),(R Z7622 u64 64),(R u65 Z22 65)⟩,⟨Z1007,(R (R Z4036 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1614,Z5248,Z1614,Z1614⟩,⟨(R u109 Z2328 109),Z6843,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z192 u72 72),(R Z3314 u126 126),Z7754,(R Z192 u72 72)⟩,⟨(R u87 Z1175 87),Z4528,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1833,Z5494,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z7240,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3615,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1311 26),(R (R Z4787 u8 8) u72 72),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2006,Z5831,Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z776,Z3823,Z776,Z776⟩,⟨Z1447,(R (R Z4900 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u43 Z2213 43),(R Z6458 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),Z7442,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3105,(R Z7655 u94 94),(R u1 Z43 1)⟩,⟨Z1029,Z4102,Z1029,Z1029⟩,⟨(R (R Z1651 u16 16) u64 64),Z5273,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3388,(R (R Z7781 u64 64) u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1191 87),Z4592,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1870,Z5682,Z1870,Z1870⟩,⟨Z2575,(R Z7271 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z603,Z3672,Z603,Z603⟩,⟨(R u26 Z1327 26),(R (R Z4807 u8 8) u72 72),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨Z2763,(R (R Z7367 u16 16) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3878,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1505,Z4951,Z1505,Z1505⟩,⟨(R u107 Z2235 107),(R Z6572 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2880,Z7464,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u62 Z3182 62) u64 64),Z7683,(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),Z4232,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1677 u94 94),Z5353,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2483,(R (R Z7144 u64 64) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R u87 Z346 87),Z3498,Z7806,(R u87 Z346 87)⟩,⟨(R Z1223 u23 23),Z4680,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1889,Z5727,Z1889,Z1889⟩,⟨Z2628,(R Z7302 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u45 Z633 45),Z3721,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1389,(R (R Z4852 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2077,Z6296,Z2077,Z2077⟩,⟨(R Z2809 u23 23),(R (R Z7391 u16 16) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z3983 u8 8) u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u62 Z1528 62),Z5007,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6774 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2928 113),Z7507,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z161,Z3252,Z7710,Z161⟩,⟨Z1104,Z4470,Z1104,Z1104⟩,⟨Z1772,Z5396,Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7193 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3557,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1255 26),(R (R Z4746 u8 8) u72 72),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1966 u6 6),Z5773,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2667,(R Z7324 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3769,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1411,(R (R Z4872 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6350,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2830,Z7417,Z2830,Z2830⟩⟩,⟨⟨Z991,(R (R Z4013 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1598 u23 23),Z5047,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2311 45),Z6802,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3018 43),Z7576,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3093 124),(R Z7629 u64 64),(R u65 Z26 65)⟩,⟨Z1017,Z4054,Z1017,Z1017⟩,⟨(R u87 Z1618 87),Z5257,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6850 u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3322,(R Z7762 u64 64),(R u1 Z207 1)⟩,⟨(R u87 Z1179 87),Z4538,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1849,Z5654,Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z7248 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z580,Z3619,Z580,Z580⟩,⟨(R u26 Z1315 26),(R (R Z4791 u8 8) u72 72),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2021,Z5859,Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z809,Z3830,Z809,Z809⟩,⟨(R u124 Z1458 124),Z4926,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2221 43),Z6478,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2868,Z7448,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3117 45),(R (R Z7659 u64 64) u94 94),(R u65 Z63 65)⟩,⟨Z1033,Z4190,Z1033,Z1033⟩,⟨Z1659,Z5281,Z1659,Z1659⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6883 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3434,(R (R Z7786 u64 64) u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1195 87),Z4605,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1877,Z5694,Z1877,Z1877⟩,⟨(R u49 Z2590 49),(R Z7286 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z608,Z3682,Z608,Z608⟩,⟨Z1362,(R (R Z4838 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2050,(R Z6254 u16 16),Z2050,Z2050⟩,⟨Z2776,(R Z7373 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z895,Z3882,Z895,Z895⟩,⟨Z1510,Z4958,Z1510,Z1510⟩,⟨(R u107 Z2239 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2884,Z7474,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3226,Z7690,(R u65 Z115 65)⟩,⟨(R u87 Z1072 87),Z4240,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5363,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R Z7175 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3505,Z7819,(R u65 Z437 65)⟩,⟨(R u87 Z1228 87),Z4706,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 Z1918 109),Z5738,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R (R Z7306 u16 16) u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3737,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,(R (R Z4858 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2083,Z6304,Z2083,Z2083⟩,⟨(R Z2813 u23 23),Z7398,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z3990 u8 8) u72 72),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5016,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u107 Z2275 107),Z6780,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2946,Z7527,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3261,(R Z7722 u64 64),(R Z166 u8 8)⟩,⟨Z1113,Z4479,Z1113,Z1113⟩,⟨Z1779,Z5414,Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z7201 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨Z1292,(R (R Z4769 u8 8) u72 72),Z1292,Z1292⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨(R u124 Z2671 124),(R Z7330 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z738,Z3794,Z738,Z738⟩,⟨(R u26 Z1415 26),(R (R Z4878 u8 8) u72 72),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2155,Z6402,Z2155,Z2155⟩,⟨Z2834,Z7424,Z2834,Z2834⟩⟩,⟨⟨Z995,(R (R Z4020 u8 8) u72 72),Z995,Z995⟩,⟨Z1602,Z5197,Z1602,Z1602⟩,⟨(R u109 Z2315 109),Z6814,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7588 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u107 Z3045 107),(R Z7600 u94 94),(R u1 Z11 1)⟩,⟨Z1000,(R (R Z4027 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u87 Z1607 87),Z5203,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z6825,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,(R u124 Z3297 124),(R Z7736 u94 94),Z181⟩,⟨Z1128,Z4494,Z1128,Z1128⟩,⟨(R u43 Z1789 43),Z5455,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z7228,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3589,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1302 u90 90),(R (R Z4776 u8 8) u72 72),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u70 Z1985 70),Z5797,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2681,(R Z7335 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z750,Z3811,Z750,Z750⟩,⟨(R u26 Z1424 26),(R (R Z4885 u8 8) u72 72),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2201,(R Z6416 u94 94),Z2201,Z2201⟩,⟨Z2846,Z7429,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3098 124),Z7646,(R u65 Z31 65)⟩,⟨Z1022,Z4076,Z1022,Z1022⟩,⟨Z1630,Z5262,Z1630,Z1630⟩,⟨(R u109 Z2357 109),Z6859,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3352,(R Z7771 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1184 87),Z4560,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7257 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3639,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1320 26),(R (R Z4798 u8 8) u72 72),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2029,Z5984,Z2029,Z2029⟩,⟨(R u62 Z2736 62),(R Z7358 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z828 u72 72),Z3866,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1468,Z4932,Z1468,Z1468⟩,⟨(R u107 Z2227 107),Z6504,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2873,(R Z7455 u94 94),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u109 Z3150 109),Z7673,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1038,Z4210,Z1038,Z1038⟩,⟨Z1670,Z5293,Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7073 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3465,(R Z7791 u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1200 87),Z4632,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1882,Z5711,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R Z7295 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨Z1377,(R (R Z4843 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2057,(R Z6266 u16 16),Z2057,Z2057⟩,⟨(R Z2785 u126 126),(R Z7381 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z3895 u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1517 u94 94),Z4992,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2244 43),Z6742,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,Z7483,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3236 u64 64),(R Z7700 u94 94),(R u65 Z126 65)⟩,⟨Z1093,Z4294,Z1093,Z1093⟩,⟨Z1742,Z5374,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z7180 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3524,Z7837,(R u26 Z469 26)⟩,⟨(R u87 Z1236 87),(R (R Z4739 u8 8) u72 72),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨Z2660,(R Z7315 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u109 Z663 109),Z3760,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1400,(R (R Z4863 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2097 u72 72),Z6320,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2819,Z7406,Z2819,Z2819⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4004 u8 8) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1578,Z5031,Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z6788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7542,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3083 124),(R (R Z7604 u64 64) u94 94),(R u65 Z19 65)⟩,⟨Z1004,(R (R Z4032 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1611,Z5211,Z1611,Z1611⟩,⟨(R u109 Z2325 109),(R Z6839 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z189 u72 72),(R u124 Z3308 124),(R (R Z7740 u64 64) u94 94),(R Z189 u72 72)⟩,⟨(R u70 Z1137 70),Z4514,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1827 107),Z5477,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z7237 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3610,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1308 26),(R (R Z4780 u8 8) u72 72),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u70 Z1989 70),Z5818,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u49 Z2700 49),(R Z7341 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z773,Z3818,Z773,Z773⟩,⟨Z1444,(R (R Z4893 u8 8) u72 72),Z1444,Z1444⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨Z2853,Z7434,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3102 124),(R Z7652 u94 94),(R u1 Z37 1)⟩,⟨Z1026,Z4092,Z1026,Z1026⟩,⟨(R (R Z1648 u16 16) u64 64),Z5269,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6870,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3382,(R (R Z7775 u64 64) u94 94),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),Z4576,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1866,Z5674,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7263 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z597,Z3654,Z597,Z597⟩,⟨(R u26 Z1324 26),(R (R Z4804 u8 8) u72 72),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2041,Z6228,Z2041,Z2041⟩,⟨(R u62 Z2751 62),(R (R Z7364 u16 16) u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3875,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1489,Z4942,Z1489,Z1489⟩,⟨(R u107 Z2232 107),Z6540,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,(R Z7459 u94 94),Z2877,Z2877⟩⟩⟩,⟨⟨⟨Z88,(R (R u62 Z3179 62) u64 64),Z7678,Z88⟩,⟨Z1042,Z4224,Z1042,Z1042⟩,⟨(R Z1674 u94 94),Z5303,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2480,(R Z7128 u94 94),Z2480,Z2480⟩⟩,⟨⟨(R u87 Z342 87),Z3491,(R (R Z7796 u64 64) u94 94),(R u87 Z342 87)⟩,⟨Z1216,Z4660,Z1216,Z1216⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z7299 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z617,Z3716,Z617,Z617⟩,⟨Z1386,(R (R Z4849 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2066,(R Z6280 u16 16),Z2066,Z2066⟩,⟨Z2795,(R (R Z7387 u16 16) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z3975 u8 8) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 Z1523 62),Z5002,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 Z2251 43),(R Z6767 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,(R Z7492 u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z139,Z3241,(R (R Z7704 u64 64) u94 94),Z139⟩,⟨Z1099,Z4340,Z1099,Z1099⟩,⟨Z1768,Z5378,Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z489,Z3547,(R Z7848 u64 64),Z489⟩,⟨Z1245,(R (R Z4743 u8 8) u72 72),Z1245,Z1245⟩,⟨Z1955,Z5764,Z1955,Z1955⟩,⟨Z2664,(R Z7320 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3764,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1408,(R (R Z4869 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2101 u72 72),Z6344,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2823 87),Z7413,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z986,(R (R Z4010 u8 8) u72 72),Z986,Z986⟩,⟨Z1585,Z5041,Z1585,Z1585⟩,⟨(R u45 Z2308 45),(R Z6797 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,Z7568,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3090 124),Z7623,(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4046 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u87 Z1615 87),Z5249,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2329,Z6844,Z2329,Z2329⟩⟩,⟨⟨(R Z193 u72 72),Z3318,Z7755,(R Z193 u72 72)⟩,⟨(R u87 Z1176 87),Z4530,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1837,Z5498,Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z7244,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z559,Z3616,Z559,Z559⟩,⟨(R u26 Z1312 26),(R (R Z4788 u8 8) u72 72),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2017,Z5834,Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z7345 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z804 78),Z3825,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u124 Z1448 124),Z4921,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2214 43),(R Z6460 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),(R Z7443 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 (R u45 Z3108 45) 62),(R Z7656 u94 94),(R u1 Z44 1)⟩,⟨Z1030,Z4108,Z1030,Z1030⟩,⟨Z1656,Z5276,Z1656,Z1656⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6874,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3390,(R Z7782 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1192 87),Z4596,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1873,Z5687,Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z7276,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z605,Z3675,Z605,Z605⟩,⟨(R u26 Z1330 26),(R (R Z4808 u8 8) u72 72),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2047,(R Z6240 u16 16),Z2047,Z2047⟩,⟨Z2764,(R (R Z7368 u16 16) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3879,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,Z4954,Z1506,Z1506⟩,⟨(R u107 Z2236 107),(R Z6586 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2881,Z7466,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u62 Z3184 62) u64 64),(R Z7684 u64 64),(R u1 Z92 1)⟩,⟨(R Z1068 u23 23),Z4234,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1678,Z5354,Z1678,Z1678⟩,⟨Z2484,Z7148,Z2484,Z2484⟩⟩,⟨⟨(R Z348 u72 72),Z3500,Z7812,(R Z348 u72 72)⟩,⟨(R (R Z1224 u8 8) u23 23),Z4690,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z1890,Z5728,Z1890,Z1890⟩,⟨Z2647,(R Z7303 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u45 Z634 45),Z3722,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1390,(R (R Z4853 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2078,Z6298,Z2078,Z2078⟩,⟨(R Z2810 u23 23),(R Z7393 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z3984 u8 8) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u26 Z1530 26),Z5008,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2272 107),(R Z6775 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2934 113),(R Z7511 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3255,(R Z7711 u64 64),(R Z162 u8 8)⟩,⟨Z1106,Z4474,Z1106,Z1106⟩,⟨Z1774,Z5398,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z7194,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z500,Z3563,Z500,Z500⟩,⟨(R u26 Z1258 26),(R (R Z4747 u8 8) u72 72),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1967 u6 6),Z5774,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u124 Z2668 124),(R Z7326 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3773,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1412,(R (R Z4875 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6356,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2831 87),Z7418,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z992,(R (R Z4015 u8 8) u72 72),Z992,Z992⟩,⟨Z1599,Z5050,Z1599,Z1599⟩,⟨(R u45 Z2312 45),(R Z6805 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7577 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3094 124),Z7633,(R u65 Z27 65)⟩,⟨Z1018,Z4056,Z1018,Z1018⟩,⟨Z1621,Z5258,Z1621,Z1621⟩,⟨(R u45 Z2334 45),(R Z6851 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3325,Z7764,(R u1 Z211 1)⟩,⟨(R u87 Z1180 87),Z4540,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z7250,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1316 26),(R (R Z4792 u8 8) u72 72),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z810,Z3831,Z810,Z810⟩,⟨(R u124 Z1459 124),Z4927,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2222 43),Z6480,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,Z7449,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3121 45),Z7662,(R u65 Z64 65)⟩,⟨Z1034,Z4192,Z1034,Z1034⟩,⟨Z1660,Z5284,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3439,(R Z7787 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R u87 Z1196 87),Z4607,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1878,Z5701,Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z7288,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z609,Z3684,Z609,Z609⟩,⟨Z1365,(R (R Z4839 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2051,(R Z6256 u16 16),Z2051,Z2051⟩,⟨(R Z2781 u126 126),(R Z7374 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u26 Z901 26),Z3883,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R Z1513 u94 94),Z4960,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z6599 u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2885,Z7475,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3229,Z7693,(R u65 Z116 65)⟩,⟨Z1076,Z4250,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5364,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7176 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3506,(R Z7822 u64 64),(R u65 Z440 65)⟩,⟨(R u87 Z1229 87),Z4708,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 Z1924 109),Z5739,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2652 u60 60),(R Z7310 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3739,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1395,(R (R Z4859 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2086,Z6308,Z2086,Z2086⟩,⟨Z2815,Z7399,Z2815,Z2815⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z3992 u8 8) u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1572,Z5017,Z1572,Z1572⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6781,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u62 Z2952 62),(R Z7531 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3262,Z7728,(R Z167 u8 8)⟩,⟨Z1122,Z4484,Z1122,Z1122⟩,⟨Z1780,Z5443,Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z7215,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3572,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1293,(R (R Z4772 u8 8) u72 72),Z1293,Z1293⟩,⟨(R u70 Z1976 70),Z5785,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2672 124),(R (R Z7331 u16 16) u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z746 u16 16),Z3795,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 Z1416 26),(R (R Z4879 u8 8) u72 72),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2175,Z6404,Z2175,Z2175⟩,⟨Z2840,(R Z7425 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z996,(R (R Z4022 u8 8) u72 72),Z996,Z996⟩,⟨(R u87 Z1603 87),Z5199,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2316 109),Z6819,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),Z7593,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40754 ok40754)
